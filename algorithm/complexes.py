"""Complexes: triangles with angles, glued along sides (Section 2 of the paper).

A triangle has three corners 0, 1, 2 in counterclockwise order. Its side i lies opposite corner i, between the corners i+1 and i+2
(always modulo 3). A side is glued to a side of another triangle (then it is a LINK) or not (then it is a WALL).

Angles are never rounded. The shape of a triangle is given by three points with whole coordinates, up to moving, turning and scaling. An
angle between 0 and 180 degrees is a vector (a, b) of whole numbers with b > 0: the angle between the directions (1, 0) and (a, b). To
add two angles we multiply their vectors as complex numbers.
"""
from collections import Counter
from itertools import count
from math import gcd

new_name = count(1).__next__                                              # names for triangles; no name is given twice


# ------------------------------------------------------------------------------------------------------------------------- angles

def angle_sum(vectors):
    """The sum of angles as (h, u), which means h * 180 degrees + the angle of the vector u, and u has an angle of at least 0 and less
    than 180 degrees. So a sum is less than 180 degrees exactly if h = 0, and less than 360 degrees exactly if h <= 1."""
    h, a, b = 0, 1, 0
    for c, d in vectors:
        a, b = a * c - b * d, a * d + b * c
        if b < 0 or (b == 0 and a < 0):
            h, a, b = h + 1, -a, -b
        g = gcd(a, b)
        a, b = a // g, b // g
    return h, (a, b)


def corner_angles(shape):
    """The angles of a triangle, given by three points in counterclockwise order, as reduced vectors."""
    angles = []
    for i in range(3):
        (px, py), (qx, qy), (rx, ry) = shape[i], shape[(i + 1) % 3], shape[(i + 2) % 3]
        a = (qx - px) * (rx - px) + (qy - py) * (ry - py)
        b = (qx - px) * (ry - py) - (qy - py) * (rx - px)
        if b <= 0:
            raise ValueError(f"the points {shape} are not a triangle in counterclockwise order")
        g = gcd(a, b)
        angles.append((a // g, b // g))
    return tuple(angles)


def triangle_with_angles(u, v):
    """Three points of a triangle with the angle u at the first and the angle v at the second one; u + v < 180 degrees."""
    x, y = u[0] * v[1] + u[1] * v[0], v[1]
    if x <= 0:
        raise ValueError("two angles of a triangle have a sum of at least 180 degrees")
    return smaller(((0, 0), (x, 0), (y * u[0], y * u[1])))


# Points of the plane as complex numbers with whole coordinates.

def minus(p, q):
    return p[0] - q[0], p[1] - q[1]


def times(p, q):
    return p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0]


def over(p, q):
    """The point with whole coordinates that is closest to p / q."""
    a, b = times(p, (q[0], -q[1]))
    m = q[0] ** 2 + q[1] ** 2
    return (2 * a + m) // (2 * m), (2 * b + m) // (2 * m)


def smaller(points):
    """Similar points with small coordinates; the first one goes to (0, 0). We divide by the greatest common divisor of all differences
    among the complex numbers with whole coordinates, which Euclid's algorithm finds."""
    points = [minus(p, points[0]) for p in points]
    g = (0, 0)
    for p in points:
        while p != (0, 0):
            g, p = p, minus(g, times(p, over(g, p)))
    return tuple(over(p, g) for p in points)


def side_by_side(T, U):
    """Draws the triangles T = (z, x, y) and U = (w, y, x) with the common side xy; returns the points z, x, w, y."""
    (z, x, y), (w, y2, x2) = T, U
    if (x, y) == (x2, y2):                                                     # they lie side by side, as in a triangulated polygon
        return z, x, w, y
    a, b = minus(y, x), minus(y2, x2)
    turn, scale = times(a, (b[0], -b[1])), (b[0] ** 2 + b[1] ** 2, 0)          # turn / scale takes y2 - x2 to y - x
    return smaller((times(minus(z, x), scale), (0, 0), times(minus(w, x2), turn), times(a, scale)))


# ----------------------------------------------------------------------------------------------------------------------- complexes

class Triangle:
    """v[i]: the vertex at corner i.  nb[i]: the name of the triangle behind side i, or None if side i is a wall.
    shape: three points.  angle[i]: the angle at corner i."""
    __slots__ = ("v", "nb", "shape", "angle")

    def __init__(self, v, nb, shape, angle=None):
        self.v, self.nb, self.shape = list(v), list(nb), shape
        self.angle = corner_angles(shape) if angle is None else angle


class Complex:
    """tri: the triangles by name.  load[t, i]: the number of demands on the wall i of the triangle t.  need[x]: the number of demands
    at the vertex x.  up[x]: if this complex is a part of another one, the vertex of the other one from which x comes (Lemma 2.4)."""

    def __init__(self):
        self.tri, self.load, self.need, self.up = {}, Counter(), Counter(), None
        self._fans = None

    @staticmethod
    def glue(triangles, shapes, load=()):
        """The complex of triangles (x, y, z), each counterclockwise. Two sides are glued if they have the same two ends. load: pairs
        (x, y), the walls with a demand; a pair that occurs twice gives two demands."""
        S, side = Complex(), {}
        for v, shape in zip(triangles, shapes, strict=True):
            t = new_name()
            S.tri[t] = Triangle(v, (None, None, None), tuple(shape))
            for i in range(3):
                if side.setdefault((v[(i + 1) % 3], v[(i + 2) % 3]), (t, i)) != (t, i):
                    raise ValueError(f"two triangles lie on the same side of {v[(i + 1) % 3]}, {v[(i + 2) % 3]}")
        for (x, y), (t, i) in side.items():
            if (y, x) in side:
                S.tri[t].nb[i] = side[y, x][0]
        for x, y in load:
            t, i = side[x, y] if (x, y) in side else side[y, x]
            if S.tri[t].nb[i] is not None:
                raise ValueError(f"the side {x}, {y} is not a wall")
            S.load[t, i] += 1
        return S

    def copy(self):
        S = Complex()
        S.tri = {t: Triangle(T.v, T.nb, T.shape, T.angle) for t, T in self.tri.items()}
        S.load, S.need, S.up = Counter(self.load), Counter(self.need), self.up
        return S

    # --- numbers

    def links(self):
        """The number L(S) of links."""
        return sum(u is not None for T in self.tri.values() for u in T.nb) // 2

    def weight(self):
        """The weight w(S), equation (2.3)."""
        return 2 * len(self.tri) - self.links() + 1 + sum(self.load.values()) + 2 * sum(self.need.values())

    def weight_of(self, names):
        """The weight of a connected set of triangles, with the demands on its walls. Demands at vertices are not counted."""
        ends = sum(u in names for t in names for u in self.tri[t].nb)           # every link is counted twice
        return 2 * len(names) - ends // 2 + 1 + sum(self.load[t, i] for t in names for i in range(3))

    # --- sides and vertices

    def side_to(self, t, u):
        """The side of the triangle t that is glued to the triangle u. (Two triangles have at most one common link: by Lemma 2.5 their
        corners are different vertices, and by (C2) no fan closes up.)"""
        return self.tri[t].nb.index(u)

    def fans(self):
        """{x: the fan of the vertex x}. A fan is the list of pairs (triangle, corner at x), counterclockwise around x."""
        if self._fans is None:
            self._fans = {}
            for t, T in self.tri.items():
                for i in range(3):
                    if T.nb[(i + 2) % 3] is None:                               # a wall: the fan of T.v[i] begins here
                        self._fans[T.v[i]] = list(self._turn(t, i))
        return self._fans

    def _turn(self, t, i):
        """Turns counterclockwise around corner i of the triangle t, up to the next wall."""
        for _ in range(len(self.tri) + 1):
            yield t, i
            u = self.tri[t].nb[(i + 1) % 3]
            if u is None:
                return
            t, i = u, (self.side_to(u, t) + 1) % 3
        raise ValueError("a fan closes up, against (C2)")

    def angle(self, corners):
        """The sum of the angles at some corners (triangle, corner), see angle_sum."""
        return angle_sum(self.tri[t].angle[i] for t, i in corners)

    def reflex_at(self, t, i):
        """The end at which the link i of the triangle t is reflex, or None if the link is flippable (Section 2.2)."""
        T = self.tri[t]
        U, j = self.tri[T.nb[i]], self.side_to(T.nb[i], t)
        for a, b in (((i + 1) % 3, (j + 2) % 3), ((i + 2) % 3, (j + 1) % 3)):   # the corners of t and of the other triangle at one end
            if angle_sum((T.angle[a], U.angle[b]))[0] >= 1:
                return T.v[a]
        return None

    # --- sets of triangles

    def components(self, without=()):
        """The connected components of the complex without some triangles, as sets of names."""
        left, found = set(self.tri).difference(without), []
        for start in self.tri:                                                  # in this order, so that the result is always the same
            if start not in left:
                continue
            left.remove(start)
            component, todo = {start}, [start]
            while todo:
                for u in self.tri[todo.pop()].nb:
                    if u in left:
                        left.remove(u)
                        component.add(u)
                        todo.append(u)
            found.append(component)
        return found

    def side_of_link(self, t, i):
        """The triangles that can be reached from the triangle t without passing over its link i."""
        behind, self.tri[t].nb[i] = self.tri[t].nb[i], None
        reached, todo = {t}, [t]
        while todo:
            for u in self.tri[todo.pop()].nb:
                if u is not None and u not in reached:
                    reached.add(u)
                    todo.append(u)
        self.tri[t].nb[i] = behind
        return reached

    def part(self, names):
        """The set `names` of triangles as a complex of its own, with the demands on its walls (Section 2.1). It gets new vertices, because a
        vertex x can give several vertices of the part, one for each stretch of the fan of x. Demands at vertices are not passed on."""
        Y = Complex()
        Y.up = []
        for t in sorted(names):
            T = self.tri[t]
            Y.tri[t] = Triangle((None,) * 3, (u if u in names else None for u in T.nb), T.shape, T.angle)
        for t, T in Y.tri.items():
            for i in range(3):
                if T.nb[(i + 2) % 3] is None:
                    for u, j in Y._turn(t, i):
                        Y.tri[u].v[j] = len(Y.up)
                    Y.up.append(self.tri[t].v[i])
        Y.load = Counter({(t, i): m for (t, i), m in self.load.items() if m and t in names})
        return Y

    # --- flips

    def flip(self, t, u, names=None):
        """Flips the link between the triangles t and u (Section 2.2, Figure 3). Returns (t, u, t', u') with the names of the two new
        triangles; `names` fixes them, so that a flip in a part can be repeated in the whole complex."""
        T, U = self.tri[t], self.tri[u]
        i, j = self.side_to(t, u), self.side_to(u, t)
        if self.reflex_at(t, i) is not None:
            raise ValueError("only a flippable link can be flipped")
        t2, u2 = names or (new_name(), new_name())
        z, x, y = (T.v[(i + a) % 3] for a in range(3))                          # T = (z, x, y), U = (w, y, x), the link is xy
        w = U.v[j]
        pz, px, pw, py = side_by_side([T.shape[(i + a) % 3] for a in range(3)], [U.shape[(j + a) % 3] for a in range(3)])
        behind_x, behind_y = T.nb[(i + 1) % 3], T.nb[(i + 2) % 3]               # behind the sides yz and zx of T
        beyond_y, beyond_x = U.nb[(j + 1) % 3], U.nb[(j + 2) % 3]               # behind the sides xw and wy of U
        del self.tri[t], self.tri[u]
        self.tri[t2] = Triangle((z, x, w), (beyond_y, u2, behind_y), (pz, px, pw))
        self.tri[u2] = Triangle((z, w, y), (beyond_x, behind_x, t2), (pz, pw, py))
        for old, new, neighbors in ((t, t2, (behind_y,)), (t, u2, (behind_x,)), (u, t2, (beyond_y,)), (u, u2, (beyond_x,))):
            for v in neighbors:
                if v is not None:
                    self.tri[v].nb[self.side_to(v, old)] = new
        self._fans = None
        return t, u, t2, u2
