"""Polygons with holes and exact visibility, in whole numbers only. Used by guards.py and flips.py.

A polygon with holes is a list of closed polygons, the outer one first, each a list of corners (x, y) with whole coordinates.
A corner g sees a point q if the segment gq lies in the closed region.
"""
import random
from math import gcd

# ---------------------------------------------------------------- the plane

def turn(a, b, c):
    """> 0 if a, b, c turn to the left, < 0 if to the right, 0 if they lie on one line"""
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

def between(a, b, c):
    """does c lie on the closed segment ab?"""
    return (turn(a, b, c) == 0 and min(a[0], b[0]) <= c[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= c[1] <= max(a[1], b[1]))

def cross(a, b, c, d):
    """do the open segments ab and cd cross in one point?"""
    return turn(a, b, c) * turn(a, b, d) < 0 and turn(c, d, a) * turn(c, d, b) < 0

def meet(a, b, c, d):
    """do the closed segments ab and cd have a common point?"""
    return cross(a, b, c, d) or between(a, b, c) or between(a, b, d) or between(c, d, a) or between(c, d, b)

def encloses(C, x, y, w=1):
    """does the point (x/w, y/w), which is not on the closed polygon C, lie inside C? (parity of crossings of a ray)"""
    odd = False
    for a, b in zip(C, C[1:] + C[:1]):
        if (a[1] * w > y) != (b[1] * w > y):
            t = (b[0] - a[0]) * (y - a[1] * w) - (b[1] - a[1]) * (x - a[0] * w)
            odd ^= (t > 0) == (b[1] > a[1])
    return odd

# ---------------------------------------------------------------- polygons with holes

class Region:
    """corners 0, ..., n-1; ring[i] = number of the closed polygon of corner i (0 = outer);
    edges (i, j) are directed so that the region lies to the left"""
    def __init__(self, polygons):
        self.polygons = [list(map(tuple, C)) for C in polygons]
        for k, C in enumerate(self.polygons):
            area2 = sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(C, C[1:] + C[:1]))
            if (area2 > 0) != (k == 0):
                C.reverse()
        self.pt = [p for C in self.polygons for p in C]
        self.ring = [k for k, C in enumerate(self.polygons) for _ in C]
        self.edges, start = [], 0
        for C in self.polygons:
            self.edges += [(start + i, start + (i + 1) % len(C)) for i in range(len(C))]
            start += len(C)
        self.n, self.h = len(self.pt), len(self.polygons) - 1

    def valid(self):
        """simple closed polygons, pairwise disjoint, the holes inside the outer one and not inside each other"""
        p = self.pt
        if len(set(p)) < self.n or any(len(C) < 3 for C in self.polygons):
            return False
        for a, b in self.edges:
            for c, d in self.edges:
                if len({a, b, c, d}) == 4 and meet(p[a], p[b], p[c], p[d]):
                    return False
                if b == c and (between(p[a], p[b], p[d]) or between(p[c], p[d], p[a])):
                    return False
        return (all(encloses(self.polygons[0], *C[0]) for C in self.polygons[1:])
                and not any(encloses(C, *D[0]) for C in self.polygons[1:] for D in self.polygons[1:] if C is not D))

    def contains(self, x, y, w):
        """is (x/w, y/w), a point on none of the polygons, in the region?"""
        return encloses(self.polygons[0], x, y, w) and not any(encloses(C, x, y, w) for C in self.polygons[1:])

# ---------------------------------------------------------------- exact visibility

def views(P):
    """{set of corners: a point of P that is seen from exactly these corners}, minimal sets only.

    Draw the line through every two corners. In an open cell of this arrangement all points are seen from the same corners, so one
    point for each cell is enough: the set of points seen from a corner is closed, and P is the closure of its cells. For a point q in
    a cell and a corner g the segment gq passes through no other corner; so it lies in P exactly if it crosses no edge.
    Points are written (x, y, w), which means (x/w, y/w), w > 0; so all numbers are whole."""
    p, n = P.pt, P.n
    lines = {}
    for i in range(n):
        for j in range(i):
            a, b, c = p[i][1] - p[j][1], p[j][0] - p[i][0], turn(p[i], p[j], (0, 0))
            t = gcd(gcd(a, b), c) * (1 if (a, b) > (0, 0) else -1)
            lines[a // t, b // t, c // t] = None
    X, Y = [q[0] for q in p], [q[1] for q in p]
    cells = [[(min(X), min(Y), 1), (max(X), min(Y), 1), (max(X), max(Y), 1), (min(X), max(Y), 1)]]
    for a, b, c in lines:
        new = []
        for cell in cells:
            s = [a * x + b * y + c * w for x, y, w in cell]
            if min(s) >= 0 or max(s) <= 0:
                new.append(cell)
                continue
            left, right = [], []
            for k, q in enumerate(cell):
                if s[k] >= 0: left.append(q)
                if s[k] <= 0: right.append(q)
                r, t = cell[(k + 1) % len(cell)], s[(k + 1) % len(cell)]
                if s[k] * t < 0:                                             # the line cuts the side qr
                    m = [abs(t) * u + abs(s[k]) * v for u, v in zip(q, r)]
                    g = gcd(gcd(m[0], m[1]), m[2])
                    left.append(tuple(u // g for u in m)); right.append(left[-1])
            new += [left, right]
        cells = new
    seen = {}
    for cell in cells:
        (x1, y1, w1), (x2, y2, w2), (x3, y3, w3) = cell[:3]                    # the centroid of three corners of the cell
        q = (x1 * w2 * w3 + x2 * w1 * w3 + x3 * w1 * w2, y1 * w2 * w3 + y2 * w1 * w3 + y3 * w1 * w2, 3 * w1 * w2 * w3)
        if P.contains(*q):
            seen.setdefault(frozenset(g for g in range(n) if sees(P, g, q)), q)
    return {S: q for S, q in seen.items() if not any(T < S for T in seen)}

def sees(P, g, q):
    """does corner g see q = (x, y, w), a point on no line through two corners?"""
    x, y, w = q
    side = lambda a, b: (b[0] - a[0]) * (y - a[1] * w) - (b[1] - a[1]) * (x - a[0] * w)      # the sign of turn(a, b, q)
    p = P.pt
    return not any(side(p[a], p[b]) * turn(p[a], p[b], p[g]) < 0 and side(p[g], p[a]) * side(p[g], p[b]) < 0 for a, b in P.edges)

def unseen(view, G):
    """a point that no corner of G sees, or None; view = views(P)"""
    return next((q for S, q in view.items() if not S & G), None)

# ---------------------------------------------------------------- examples and random polygons

EXAMPLES = {
    "a triangle": [[(0, 0), (4, 0), (0, 3)]],
    "comb, no holes, bound attained": [[(0, 0), (20, 0), (21, 10), (18, 2), (11, 2), (10, 10), (9, 2), (2, 2), (-1, 10)]],
    "square ring": [[(0, 0), (9, 0), (9, 9), (0, 9)], [(3, 3), (6, 3), (6, 6), (3, 6)]],
    "square ring, a flat corner": [[(0, 0), (3, 0), (9, 0), (9, 9), (0, 9)], [(3, 3), (6, 3), (6, 6), (3, 6)]],
    "one hole, bound attained": [[(5, 1), (9, 8), (0, 6)], [(3, 5), (4, 6), (6, 4), (5, 3), (3, 4)]],
    "one hole, support needed": [[(-6, 3), (29, 2), (19, 10), (21, 26), (1, 24)], [(18, 17), (12, 5), (8, 4), (4, 15), (11, 21)]],
    "two holes, bound attained": [[(1, 8), (14, 1), (9, 13)], [(6, 6), (8, 10), (8, 6)], [(9, 11), (4, 7), (6, 11)]],
    "two holes, twelve corners": [[(1, 26), (5, 5), (1, -1), (36, 32), (9, 11)], [(12, 13), (13, 12), (6, 8), (7, 9)],
                                  [(7, 8), (9, 7), (4, 3)]],
}

def random_region(rng, sizes, box=60):
    """a random polygon with holes; sizes = numbers of corners, the outer polygon first. Every shape with whole coordinates in the box
    can come up, though not with equal chances"""
    def closed(k, x, y, d):
        """k random points in a square, joined to a simple polygon by undoing crossings"""
        while True:
            C = [(rng.randint(x, x + d), rng.randint(y, y + d)) for _ in range(k)]
            for _ in range(50):
                bad = [(i, j) for i in range(k) for j in range(i + 2, k) if (j + 1) % k != i and meet(C[i], C[i + 1], C[j], C[(j + 1) % k])]
                if not bad: return C
                i, j = rng.choice(bad)
                C[i + 1:j + 1] = reversed(C[i + 1:j + 1])
    while True:
        outer = closed(sizes[0], 0, 0, box)
        holes = []
        for k in sizes[1:]:
            d = rng.randint(4, box)
            holes.append(closed(k, rng.randint(0, box - d), rng.randint(0, box - d), d))
        P = Region([outer] + holes)
        if P.valid(): return P
