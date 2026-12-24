"""Tests the theorem: a polygon with n corners and h holes can be guarded from at most floor((n+h)/3) of its corners.

For each polygon the program finds the smallest number of corners that see everything (all sets of corners are tried, visibility is
exact) and compares it with the bound. First the examples in polygons.py, then random polygons with up to 11 corners.

usage: guards.py [SEED [COUNT]] [--fault]
--fault is a control: the program then tests the false bound floor(n/3), which forgets the holes, and has to find a counterexample.
"""
import random, sys
from itertools import combinations
from polygons import EXAMPLES, Region, random_region, views

SIZES = [(7,), (9,), (4, 4), (5, 3), (5, 4), (3, 3, 3), (6, 4), (4, 3, 3), (4, 4, 3)]      # corners of the outer polygon and of the holes

def fewest_guards(P):
    """a smallest set of corners that sees all of P"""
    sets = list(views(P))
    for k in range(1, P.n + 1):
        for G in combinations(range(P.n), k):
            if all(not S.isdisjoint(G) for S in sets): return G

def main():
    fault = "--fault" in sys.argv
    args = [int(a) for a in sys.argv[1:] if a != "--fault"]
    seed, count = (args + [1, 100][len(args):])[:2]
    bound = lambda P: P.n // 3 if fault else (P.n + P.h) // 3
    too_many, attained, h_total = [], 0, [0, 0, 0]

    print("example                          n  h  bound  fewest guards")
    for name, polygons in EXAMPLES.items():
        P = Region(polygons)
        assert P.valid()
        G = fewest_guards(P)
        print(f"{name:32} {P.n:2} {P.h:2} {bound(P):4} {len(G):8}   {[P.pt[g] for g in G]}")
        if len(G) > bound(P): too_many.append(P)
    rng = random.Random(seed)
    for i in range(count):
        P = random_region(rng, SIZES[i % len(SIZES)])
        G = fewest_guards(P)
        attained += len(G) == bound(P)
        h_total[P.h] += 1
        if len(G) > bound(P): too_many.append(P)
    print(f"random polygons (seed {seed}): {count}, with 0, 1, 2 holes: {h_total}; the bound is attained by {attained}")
    print(f"polygons that need more guards than the bound: {len(too_many)}" + (f", the first: {too_many[0].polygons}" if too_many else ""))
    if fault:
        print("control:", "passed, the false bound was refuted" if too_many else "FAILED, the false bound was not refuted")
    return bool(too_many) != fault

if __name__ == "__main__":
    sys.exit(main())
