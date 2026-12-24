"""Tests the main construction of the proof on triangulated polygons: flip some diagonals, then find a good set of vertices.

The words are those of the paper. Let T be a triangulation of a polygon with n vertices and h holes. A side shared by two triangles is a
link; any other side is a wall. A leaf is a triangle with at most one link. A link xy is reflex at x if the two triangles beside it have
at least 180 degrees together at x. It is flippable if it is reflex at neither end; the two triangles then form a strictly convex
quadrilateral, and the diagonal xy can be replaced by the other one. A set G of vertices hits a triangle if it contains one of its
vertices. A triangle that is not hit is supported if
  (S1) it has a flippable link and the triangle behind it is hit, or
  (S2) two of its links are reflex at their common vertex and both triangles behind them are hit.
G is good if every triangle is hit or supported, and the root d and every leaf are hit.

THE RULES OF THIS PROGRAM ARE STRICTER than those of the paper (Definition 2.7). So a success here is also a success in the sense of
the paper, but a failure here would not refute Theorem 2.8. The differences:
  * Only a link whose ends lie on different boundary polygons (a "cross link" below) may be flipped or support a triangle. A triangle
    without such a link must be hit; this includes every leaf.
  * A triangle beside a leaf is never flipped. In the paper only the leaf itself, the root, and the triangles with a demand on a wall stay.
  * In place of demands, up to two extra triangles are glued to a wall uw of T, so that n + h + (extra triangles) = 3k + 2, where
    k = floor((n+h)/3). One extra triangle has the same effect as a demand on the wall uw, two have the same effect as a demand at the
    vertex u: the last extra triangle is a leaf, so it is hit, and a guard at one of its new vertices can be moved to u.

For several triangulations T of each polygon the program checks, in whole numbers only:
  1. for EVERY triangle d there is, perhaps after flips that change neither d nor a neighbor of a leaf, a good set of k vertices that hits d;
  2. every good set of k vertices that was met sees every point of the polygon (exact visibility, see polygons.py).

usage: flips.py [SEED [COUNT]] [--no-support] [--fault]
--no-support: a good set must hit every triangle, so that only the flips are left.
--fault is a control: a triangle counts as supported as soon as one neighbor across a cross link is hit, whatever the angles are. Then
some good set must leave a point unseen.
"""
import random, sys
from fractions import Fraction
from itertools import combinations
from polygons import EXAMPLES, Region, between, cross, random_region, turn, unseen, views

SIZES = [(8,), (5, 3), (3, 5), (4, 5), (3, 3, 3), (6, 4), (4, 3, 3), (5, 5), (4, 4, 3)]      # vertices of the outer polygon and of the holes

def triangulation(P, rng):
    """diagonals are added in random order as long as they cross no other one; triangles (i, j, k) with vertices counterclockwise"""
    p, n = P.pt, P.n
    pairs = [e for e in combinations(range(n), 2) if e not in P.edges and e[::-1] not in P.edges]
    rng.shuffle(pairs)
    chosen = []
    for i, j in pairs:
        if (not any(cross(p[i], p[j], p[a], p[b]) for a, b in P.edges + chosen)
                and not any(between(p[i], p[j], p[k]) for k in range(n) if k not in (i, j))
                and P.contains(p[i][0] + p[j][0], p[i][1] + p[j][1], 2)):                # the midpoint of the diagonal
            chosen.append((i, j))
    sides = set(P.edges + chosen + [e[::-1] for e in chosen])
    T = [t for i, j, k in combinations(range(n), 3) for t in ((i, j, k), (i, k, j)) if {t[:2], t[1:], (t[2], t[0])} <= sides
         and turn(*(p[v] for v in t)) > 0 and not any(all(turn(p[a], p[b], p[m]) >= 0 for a, b in around(t)) for m in range(n) if m not in t)]
    assert len(chosen) == n + 3 * P.h - 3 and len(T) == n + 2 * P.h - 2
    return T

def around(t):
    """the three sides of a triangle, counterclockwise"""
    return (t[0], t[1]), (t[1], t[2]), (t[2], t[0])

def first_smallest(t):
    i = t.index(min(t))
    return t[i:] + t[:i]

class Glued:
    """the triangles T with up to two extra ones, and their links"""
    def __init__(self, P, T, extra):
        self.P, self.T, self.extra = P, T, extra
        curve = P.ring + [P.ring[extra[0][1]]] * len(extra) if extra else P.ring      # which boundary polygon a vertex lies on
        self.all = T + extra
        side = {s: t for t in self.all for s in around(t)}
        self.behind = {t: {s: side[s[::-1]] for s in around(t) if s[::-1] in side} for t in self.all}
        self.cross_links = {t: [s for s in self.behind[t] if curve[s[0]] != curve[s[1]]] for t in self.all}
        self.beside_leaf = {u for t in self.all if len(self.behind[t]) == 1 for u in self.behind[t].values()}

    def reflex(self, t, s, x):
        """is the cross link s of t reflex at its end x?"""
        p, y = self.P.pt, s[0] + s[1] - x
        z, w = sum(t) - x - y, sum(self.behind[t][s]) - x - y
        left_first = (w, z) if x == s[0] else (z, w)                         # z and w in counterclockwise order around x
        return turn(p[x], p[left_first[0]], p[left_first[1]]) <= 0

    def flippable(self, t, s):
        return not self.reflex(t, s, s[0]) and not self.reflex(t, s, s[1])

    def ways(self, t, rule):
        """lists of triangles: t is hit or supported if all triangles of one of the lists are hit"""
        yield [t]
        if rule == "no support": return
        links = self.cross_links[t]
        for s in links:
            if rule == "fault" or self.flippable(t, s): yield [self.behind[t][s]]
        for s, r in combinations(links, 2):
            x = (set(s) & set(r)).pop()
            if self.reflex(t, s, x) and self.reflex(t, r, x): yield [self.behind[t][s], self.behind[t][r]]

    def good_sets(self, k, rule):
        """all good sets of k vertices"""
        ways = [list(self.ways(t, rule)) for t in self.all]
        for G in combinations(range(self.P.n + len(self.extra)), k):
            hit = {t: t[0] in G or t[1] in G or t[2] in G for t in self.all}
            if all(any(all(hit[u] for u in way) for way in w) for w in ways): yield G

    def flips(self, d):
        """all triangulations that arise by one flip that changes neither d nor a neighbor of a leaf"""
        for t in self.T:
            for s in self.cross_links[t]:
                u = self.behind[t][s]
                if s[0] < s[1] and not {t, u} & (self.beside_leaf | {d}) and self.flippable(t, s):
                    (x, y), z, w = s, sum(t) - sum(s), sum(u) - sum(s)
                    new = [first_smallest((x, w, z)), first_smallest((y, z, w))]
                    yield Glued(self.P, [v for v in self.T if v not in (t, u)] + new, self.extra)

def study(P, rng, rule, tries, count):
    """checks 1 and 2 for some triangulations of P; returns a message if something fails"""
    k, view, known = (P.n + P.h) // 3, views(P), {}

    def solve(S):
        """the good sets of S; each of them is tested by exact visibility"""
        key = frozenset(S.T)
        if key not in known:
            known[key] = list(S.good_sets(k, rule))
            for G in known[key]:
                seen_from = {g if g < P.n else S.extra[0][1] for g in G}      # a vertex of an extra triangle is moved to u
                q = unseen(view, seen_from)
                count["good sets seen to work"] += q is None
                if q: raise AssertionError(f"{P.polygons}: the good set {[P.pt[g] for g in sorted(seen_from)]} does not see "
                                           f"({Fraction(q[0], q[2])}, {Fraction(q[1], q[2])})")
        return known[key]

    for _ in range(tries):
        T = [first_smallest(t) for t in triangulation(P, rng)]
        u, w = P.edges[0]                                                     # the extra triangles hang on the wall uw
        extra = [(w, u, P.n), (P.n, u, P.n + 1)][:3 * k + 2 - P.n - P.h]
        start = Glued(P, T, extra)
        for d in start.all:
            count["pairs (T, d)"] += 1
            level, met, steps = [start], {frozenset(T)}, 0
            while level and not any(set(G) & set(d) for S in level for G in solve(S)):
                level = [S for R in level for S in R.flips(d) if frozenset(S.T) not in met and not met.add(frozenset(S.T))]
                steps += 1
            if not level: count["pairs without a good set"] += 1
            elif steps: count["pairs that needed flips"] += 1
            elif rule == "" and not any(set(G) & set(d) for G in start.good_sets(k, "no support")): count["pairs that needed support"] += 1

def main():
    flags = [a for a in sys.argv[1:] if a.startswith("--")]
    args = [int(a) for a in sys.argv[1:] if not a.startswith("--")]
    seed, number = (args + [1, 60][len(args):])[:2]
    rule = "fault" if "--fault" in flags else "no support" if "--no-support" in flags else ""
    rng = random.Random(seed)
    count = dict.fromkeys(["pairs (T, d)", "pairs that needed support", "pairs that needed flips", "pairs without a good set", "good sets seen to work"], 0)
    polygons = [Region(E) for E in EXAMPLES.values()] + [random_region(rng, SIZES[i % len(SIZES)]) for i in range(number)]
    unseen_point = None
    for P in polygons:
        try: study(P, rng, rule, 3, count)
        except AssertionError as e:
            unseen_point = e
            break
    print(f"{len(polygons)} polygons, {len(EXAMPLES)} of them from the list of examples (seed {seed}){', ' + rule if rule else ''}")
    for name, c in count.items(): print(f"{name:28} {c}")
    if unseen_point: print("a point is not seen:", unseen_point)
    if rule == "fault":
        print("control:", "passed, the false rule was refuted" if unseen_point else "FAILED, the false rule was not refuted")
        return not unseen_point
    return bool(unseen_point) or (rule == "" and count["pairs without a good set"] > 0)

if __name__ == "__main__":
    sys.exit(main())
