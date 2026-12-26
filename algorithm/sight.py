"""An exact test whether guards see all of a polygon with holes. It knows nothing about triangulations, complexes, or good sets, and it
shares no code with the other files, so that an error there cannot hide here.

A guard g sees a point q if the segment gq lies in the closed polygon P. First P is cut into convex cells that no edge of P enters. For a
cell and a guard g we take away what each edge ab hides: the points q on the far side of the line ab whose direction from g lies strictly
between those of a and b. What is left is seen from g, except perhaps for points on finitely many lines; since the set of the points seen
from g is closed, all of it is seen. The hidden pieces, which are convex again, are given to the next guard. If a piece with positive area
is left after the last guard, no guard sees the points inside it.

A point is a triple (x, y, w) of whole numbers with w > 0, which means (x/w, y/w), and a line is a triple (a, b, c), which means
ax + by + c = 0. So nothing is rounded.
"""
from fractions import Fraction
from math import gcd, lcm


def reduced(x, y, w):
    g = gcd(gcd(x, y), w)
    return x // g, y // g, w // g


def line(p, q):
    """The line through two points; it is positive to the left of the direction from p to q."""
    (x1, y1, w1), (x2, y2, w2) = p, q
    return reduced(y1 * w2 - y2 * w1, x2 * w1 - x1 * w2, x1 * y2 - x2 * y1)


def value(ln, p):
    return ln[0] * p[0] + ln[1] * p[1] + ln[2] * p[2]


def cut(cell, ln):
    """The parts of a convex polygon on the positive and on the negative side of a line; a part without area is None."""
    s = [value(ln, p) for p in cell]
    if min(s) >= 0:
        return (cell if max(s) > 0 else None), None
    if max(s) <= 0:
        return None, cell
    positive, negative = [], []
    for k, p in enumerate(cell):
        if s[k] >= 0:
            positive.append(p)
        if s[k] <= 0:
            negative.append(p)
        q, t = cell[k - len(cell) + 1], s[k - len(cell) + 1]
        if (s[k] > 0 > t) or (s[k] < 0 < t):
            m = reduced(*(abs(t) * u + abs(s[k]) * v for u, v in zip(p, q)))
            positive.append(m)
            negative.append(m)
    return positive, negative


def middle(cell):
    """A point inside a convex polygon."""
    (x1, y1, w1), (x2, y2, w2), (x3, y3, w3) = cell[:3]
    return reduced(x1 * w2 * w3 + x2 * w1 * w3 + x3 * w1 * w2, y1 * w2 * w3 + y2 * w1 * w3 + y3 * w1 * w2, 3 * w1 * w2 * w3)


def convex_cells(edges):
    """Convex polygons that cover P and lie in P, such that no edge meets the inside of one of them."""
    xs, ys = [p[0] for p, _ in edges], [p[1] for p, _ in edges]
    box = [(min(xs), min(ys), 1), (max(xs), min(ys), 1), (max(xs), max(ys), 1), (min(xs), max(ys), 1)]
    todo, found = [(box, edges)], []
    while todo:
        cell, near = todo.pop()
        walls = [line(cell[k - 1], cell[k]) for k in range(len(cell))]
        near = [(p, q) for p, q in near if enters(cell, walls, p, q)]
        if near:
            p, q = near[len(near) // 2]
            todo += [(piece, near) for piece in cut(cell, line(p, q)) if piece]
        elif crossings(edges, middle(cell)) % 2:
            found.append(cell)
    return found


def enters(cell, walls, p, q):
    """Does the segment pq contain a point inside the convex polygon?"""
    ln = line(p, q)
    s = [value(ln, r) for r in cell]
    if min(s) >= 0 or max(s) <= 0:
        return False                                                            # the polygon lies on one side of the line pq
    low, high = Fraction(0), Fraction(1)                                        # the part of the segment on the inner side of all walls
    for wall in walls:
        a, b = value(wall, p), value(wall, q)
        if a <= 0 and b <= 0:
            return False
        if a < 0:
            low = max(low, Fraction(a, a - b))
        elif b < 0:
            high = min(high, Fraction(a, a - b))
    return low < high


def crossings(edges, point):
    """The number of edges that a ray from the point to the left meets."""
    x, y, w = point
    number = 0
    for (x1, y1, _), (x2, y2, _) in edges:
        if (y1 * w > y) != (y2 * w > y):
            number += ((x2 - x1) * (y - y1 * w) - (y2 - y1) * (x - x1 * w) < 0) == (y2 > y1)
    return number


def hidden(cell, g, shadows):
    """The parts of the cell that are not seen from g."""
    seen, found = [cell], []
    for far, side1, side2 in shadows:
        still_seen = []
        for piece in seen:
            behind, rest = cut(piece, far)
            for ln in (side1, side2):
                if behind:
                    if rest:
                        still_seen.append(rest)
                    behind, rest = cut(behind, ln)
            if rest:
                still_seen.append(rest)
            if behind:
                found.append(behind)
        seen = still_seen
        if not seen:
            break
    return found


def shadows_of(g, edges):
    """For each edge ab that is not on a line with g, three lines that are all positive exactly at the points hidden behind ab."""
    found = []
    for a, b in edges:
        far = line(a, b)
        s = value(far, g)
        if s == 0:
            continue
        if s > 0:
            far = tuple(-c for c in far)
        else:
            a, b = b, a                                                         # now g, a, b turn to the left
        found.append((far, line(g, a), line(b, g)))
    return found


def unseen_point(curves, guards):
    """curves: the closed polygons of P, each a list of points (x, y); guards: points of P. Returns a point of P that no guard sees, or None
    if the guards see all of P. Coordinates are whole numbers or fractions."""
    scale = lcm(*(Fraction(c).denominator for curve in curves for q in curve for c in q))
    whole = [[(int(Fraction(x) * scale), int(Fraction(y) * scale), 1) for x, y in curve] for curve in curves]
    edges = [(curve[k - 1], curve[k]) for curve in whole for k in range(len(curve))]
    guards = [reduced(Fraction(x).numerator * Fraction(y).denominator * scale, Fraction(y).numerator * Fraction(x).denominator * scale,
                      Fraction(x).denominator * Fraction(y).denominator) for x, y in guards]
    shadows = {g: shadows_of(g, edges) for g in guards}
    for cell in convex_cells(edges):
        x, y, w = middle(cell)
        pieces = [cell]
        for g in sorted(guards, key=lambda g: Fraction(g[0] * w - x * g[2], g[2] * w) ** 2 + Fraction(g[1] * w - y * g[2], g[2] * w) ** 2):
            pieces = [part for piece in pieces for part in hidden(piece, g, shadows[g])]
            if not pieces:
                break
        if pieces:
            x, y, w = middle(pieces[0])
            return Fraction(x, w * scale), Fraction(y, w * scale)
    return None
