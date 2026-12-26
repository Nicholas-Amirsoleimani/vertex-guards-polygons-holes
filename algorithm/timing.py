"""How do the running time and the number of recursive calls grow? usage: python3 timing.py [LARGEST_H [SEED]]

Three tables: large triangles with h random triangular holes, so n = 3h + 3; chains, in which one fragment lies inside of another one again
and again and no early step applies at the start; and random nested fragments (late_cases.py for both). For the last two kinds, the program
is also asked to replace fragments before anything else. The number of calls is at most 2(F-1)^2 + 1 for a complex with F triangles, as
explained in Solver.solve; the tables show how far it stays below this.
"""
import random
import sys
import time

from construct import LATE_STEPS_FIRST, ORDER_OF_THE_PAPER, Solver
from late_cases import chain, nested
from polygon import Polygon, complex_of, triangulate
from random_polygons import random_triangles

EXAMPLES = 5
ORDERS = ("in the order of the paper", ORDER_OF_THE_PAPER), ("fragments are replaced first", LATE_STEPS_FIRST)


def averages(rows):
    return [sum(column) / len(rows) for column in zip(*rows)]


def polygons(largest, rng):
    print(f"triangles with h triangular holes: averages of {EXAMPLES}")
    print(f"{'n':>5} {'h':>4} {'triangles':>9} {'calls':>7} {'depth':>6} {'triangulation':>14} {'guards':>8}  (seconds)")
    h = 5
    while h <= largest:
        rows = []
        for _ in range(EXAMPLES):
            P = Polygon(random_triangles(rng, h, box=100 * h))
            start = time.perf_counter()
            S = complex_of(P, triangulate(P))
            middle = time.perf_counter()
            solver = Solver()
            solver.solve(S, min(S.tri))
            rows.append((len(S.tri), solver.calls, solver.deepest, middle - start, time.perf_counter() - middle))
        triangles, calls, depth, first, second = averages(rows)
        print(f"{P.n:5} {h:4} {triangles:9.0f} {calls:7.0f} {depth:6.0f} {first:14.2f} {second:8.2f}", flush=True)
        h *= 2


def fragments_in_fragments(title, make, number, sizes):
    """make(times, i) is the example number i in which a fragment was put in `times` times."""
    examples = {times: [make(times, i) for i in range(number)] for times in sizes}
    for name, order in ORDERS:
        print(f"\n{title}, {name}: averages of {number}")
        print(f"{'times':>5} {'triangles':>9} {'replaced':>9} {'calls':>7} {'calls/triangles':>16} {'depth':>6} {'digits':>7} {'seconds':>8}")
        for times, complexes in examples.items():
            rows = []
            for S, d in complexes:
                start = time.perf_counter()
                solver = Solver(order=order)
                solver.solve(S, d)
                rows.append((len(S.tri), solver.used["a triangle in place of a fragment, Section 10"], solver.calls, solver.deepest,
                             solver.digits, time.perf_counter() - start))
            triangles, replaced, calls, depth, _, seconds = averages(rows)
            print(f"{times:5} {triangles:9.0f} {replaced:9.1f} {calls:7.0f} {calls / triangles:16.2f} {depth:6.0f} "
                  f"{max(row[4] for row in rows):7} {seconds:8.2f}", flush=True)


if __name__ == "__main__":
    largest, seed = (list(map(int, sys.argv[1:])) + [80, 1][len(sys.argv) - 1:])[:2]
    generator = random.Random(seed)
    polygons(largest, generator)
    fragments_in_fragments("one fragment inside of itself", lambda times, i: chain(i, times), 4, (1, 2, 4, 8, 16, 32))
    fragments_in_fragments("random fragments inside of fragments", lambda times, i: nested(generator, times), EXAMPLES, (1, 2, 4, 8, 16))
