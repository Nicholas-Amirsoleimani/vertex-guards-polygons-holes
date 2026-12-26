"""Polygons with holes: input, tests, triangulation, and the complex of a triangulation (Section 3 of the paper).

A polygon with holes is given by its closed polygons, the outer one first, each a list of vertices (x, y). The coordinates can be whole
numbers, fractions such as "1/3", or decimal numbers such as 0.25 in a JSON file, which are read exactly. Three or more vertices may lie
on a line, and a vertex may have an angle of exactly 180 degrees.
"""
import json
from fractions import Fraction
from math import lcm

from complexes import Complex


class BadPolygon(ValueError):
    """The input is not a polygon with holes in the sense of the paper."""


def turn(a, b, c):
    """> 0 if a, b, c turn to the left, < 0 if they turn to the right, 0 if they lie on a line"""
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_segment(a, b, c):
    """Does c lie on the closed segment ab?"""
    return (turn(a, b, c) == 0 and min(a[0], b[0]) <= c[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= c[1] <= max(a[1], b[1]))


def crossing(a, b, c, d):
    """Do the open segments ab and cd cross in one point, with the ends of each on the two sides of the other?"""
    return turn(a, b, c) * turn(a, b, d) < 0 and turn(c, d, a) * turn(c, d, b) < 0


def encloses(curve, q):
    """Does the point q, which does not lie on the closed polygon `curve`, lie inside it?"""
    inside = False
    for a, b in zip(curve, curve[1:] + curve[:1]):
        if (a[1] > q[1]) != (b[1] > q[1]) and (turn(a, b, q) > 0) == (b[1] > a[1]):
            inside = not inside
    return inside


class Polygon:
    """points: all vertices, as whole numbers after multiplication by `scale`; the outer polygon comes first and runs counterclockwise, the
    holes run clockwise, so that the polygon lies to the left of every edge. edges: pairs of numbers of vertices. n, h: the numbers of
    vertices and of holes. curves: the numbers of the vertices of each closed polygon."""

    def __init__(self, curves):
        curves = [[self._point(q) for q in curve] for curve in curves]
        if not curves:
            raise BadPolygon("there is no outer polygon")
        self.scale = lcm(*(c.denominator for curve in curves for q in curve for c in q))
        curves = [[(int(x * self.scale), int(y * self.scale)) for x, y in curve] for curve in curves]
        for number, curve in enumerate(curves):
            if len(curve) < 3:
                raise BadPolygon(f"{self._name(number)} has fewer than three vertices")
            area = sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(curve, curve[1:] + curve[:1]))
            if (area > 0) != (number == 0):
                curve.reverse()
        self.points = [q for curve in curves for q in curve]
        self.n, self.h = len(self.points), len(curves) - 1
        self.curves, self.edges = [], []
        for curve in curves:
            start = sum(map(len, self.curves))
            self.curves.append(list(range(start, start + len(curve))))
            self.edges += zip(self.curves[-1], self.curves[-1][1:] + self.curves[-1][:1])
        self._test(curves)

    @staticmethod
    def _point(q):
        try:
            x, y = q
            if isinstance(q, str) or isinstance(x, bool) or isinstance(y, bool):
                raise TypeError
            if isinstance(x, float) or isinstance(y, float):
                raise BadPolygon(f"{q}: write a decimal number as text or read it from a JSON file, so that it is exact; it must be finite")
            return Fraction(x), Fraction(y)
        except (TypeError, ValueError, ZeroDivisionError) as error:
            raise error if isinstance(error, BadPolygon) else BadPolygon(f"{q!r} is not a point (x, y)") from None

    @staticmethod
    def _name(number):
        return "the outer polygon" if number == 0 else f"hole {number}"

    def original(self, i):
        """The vertex i in the coordinates of the input."""
        return tuple(Fraction(c, self.scale) for c in self.points[i])

    def _test(self, curves):
        """Simple closed polygons, pairwise disjoint, all holes inside the outer one and none inside another hole."""
        p = self.points
        name = [self._name(number) for number, curve in enumerate(self.curves) for _ in curve]
        if len(set(p)) < self.n:
            i, j = next((i, j) for j in range(self.n) for i in range(j) if p[i] == p[j])
            raise BadPolygon(f"the vertex {self._show(i)} occurs twice, in {name[i]} and in {name[j]}")
        order = sorted((min(p[a][0], p[b][0]), max(p[a][0], p[b][0]), a, b) for a, b in self.edges)
        for m, (_, right, a, b) in enumerate(order):
            for left, _, c, d in order[m + 1:]:
                if left > right:
                    break
                common = {a, b} & {c, d}
                if common:                                                      # neighbors must not lie on top of each other
                    (u,), (v,) = {a, b} - common, {c, d} - common
                    bad = on_segment(p[a], p[b], p[v]) or on_segment(p[c], p[d], p[u])
                else:
                    bad = (crossing(p[a], p[b], p[c], p[d]) or any(on_segment(p[a], p[b], p[q]) for q in (c, d))
                           or any(on_segment(p[c], p[d], p[q]) for q in (a, b)))
                if bad:
                    raise BadPolygon(f"the edge from {self._show(a)} to {self._show(b)} of {name[a]} meets the edge from {self._show(c)} to "
                                     f"{self._show(d)} of {name[c]}")
        for number in range(1, len(curves)):
            if not encloses(curves[0], curves[number][0]):
                raise BadPolygon(f"{self._name(number)} does not lie inside the outer polygon")
            for other in range(1, len(curves)):
                if other != number and encloses(curves[other], curves[number][0]):
                    raise BadPolygon(f"{self._name(number)} lies inside {self._name(other)}")

    def _show(self, i):
        return "(" + ", ".join(map(str, self.original(i))) + ")"


def read_polygon(text):
    """Reads {"outer": [[x, y], ...], "holes": [[[x, y], ...], ...]}, or a list of closed polygons with the outer one first."""
    try:
        data = json.loads(text, parse_float=Fraction)
    except json.JSONDecodeError as error:
        raise BadPolygon(f"this is not JSON: {error}") from None
    if isinstance(data, dict):
        if "outer" not in data:
            raise BadPolygon('there is no entry "outer"')
        unknown = sorted(data.keys() - {"outer", "holes"})
        if unknown:
            raise BadPolygon(f'unknown entry "{unknown[0]}"; only "outer" and "holes" are allowed')
        holes = data.get("holes", [])
        data = [data["outer"], *holes] if isinstance(holes, list) else None
    if not isinstance(data, list) or not all(isinstance(curve, list) for curve in data):
        raise BadPolygon("the input must be a list of closed polygons, each a list of vertices")
    return Polygon(data)


def triangulate(P, rng=None):
    """A triangulation of P (Lemma 3.1) as a list of triangles (i, j, k), counterclockwise.

    We choose diagonals until no more can be added, one triangle after the other. A SEGMENT is an edge or a diagonal that was chosen. If a
    segment ab has no triangle on its left side yet, we look for a vertex c to the left of ab such that the closed triangle abc contains no
    other vertex and no segment crosses ac or bc. Then no segment meets the inside of abc, and ac and bc are segments or can be chosen.
    There is always such a vertex: complete the chosen diagonals to as many as possible; by Lemma 3.1 this gives a triangulation, and c is
    the third vertex of its triangle at ab. We take the vertex c that sees ab under the largest angle, or a random one if rng is given."""
    p = P.points
    segments = set(P.edges)                                                     # directed; both directions for a diagonal
    open_sides, triangles = list(P.edges), []
    done = set()
    while open_sides:
        a, b = open_sides.pop()
        if (a, b) in done:
            continue
        candidates = [c for c in range(P.n) if turn(p[a], p[b], p[c]) > 0]
        if rng:
            rng.shuffle(candidates)
        else:
            candidates.sort(key=lambda c: Fraction((p[a][0] - p[c][0]) * (p[b][0] - p[c][0]) + (p[a][1] - p[c][1]) * (p[b][1] - p[c][1]),
                                                   turn(p[a], p[b], p[c])))     # the cotangent of the angle at c
        c = next(c for c in candidates if _fits(p, segments, a, b, c))
        triangles.append((a, b, c))
        done |= {(a, b), (b, c), (c, a)}
        for x, y in ((b, c), (c, a)):
            if (x, y) not in segments:
                segments |= {(x, y), (y, x)}
                open_sides.append((y, x))
    if len(triangles) != P.n + 2 * P.h - 2:
        raise AssertionError("a triangulation has n + 2h - 2 triangles")
    return triangles


def _fits(p, segments, a, b, c):
    A, B, C = p[a], p[b], p[c]
    left, right, low, high = min(A[0], B[0], C[0]), max(A[0], B[0], C[0]), min(A[1], B[1], C[1]), max(A[1], B[1], C[1])
    for q in p:
        if left <= q[0] <= right and low <= q[1] <= high and q not in (A, B, C):
            if turn(A, B, q) >= 0 and turn(B, C, q) >= 0 and turn(C, A, q) >= 0:
                return False
    return not any(crossing(A, C, p[x], p[y]) or crossing(B, C, p[x], p[y]) for x, y in segments
                   if (x < y or (y, x) not in segments) and not (max(p[x][0], p[y][0]) < left or min(p[x][0], p[y][0]) > right))


def complex_of(P, triangles):
    """The complex of a triangulation, Lemma 3.2. Its vertices are the numbers of the vertices of P, and w(S) = n + h."""
    return Complex.glue(triangles, [[P.points[i] for i in t] for t in triangles])
