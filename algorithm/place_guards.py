"""Places at most floor((n+h)/3) guards at vertices of a polygon with n vertices and h holes, so that they see all of it.

usage: python3 place_guards.py FILE [--svg PICTURE] [--no-test]        FILE is a JSON file, or - for the standard input

The file contains {"outer": [[x, y], ...], "holes": [[[x, y], ...], ...]}. The program prints the guards, one point in a line. It follows
the proof of the paper (construct.py); at the end an independent program (sight.py) tests that the guards see every point of the polygon.

From Python:  from place_guards import place_guards
              result = place_guards([[(0, 0), (9, 0), (9, 9), (0, 9)], [(3, 3), (6, 3), (6, 6), (3, 6)]])
              result.guards                                             # the points
"""
import argparse
import sys
from dataclasses import dataclass

from check import check_solution
from construct import Solver
from picture import picture
from polygon import BadPolygon, Polygon, complex_of, read_polygon, triangulate
from sight import unseen_point


@dataclass
class Result:
    """guards: the points; numbers: their numbers in polygon.points; bound: floor((n+h)/3); before, after: the complexes of the triangulation
    before and after the flips; flips: the flips; solver: the Solver, with its counts."""
    polygon: Polygon
    guards: list
    numbers: list
    bound: int
    before: object
    after: object
    flips: list
    solver: Solver


def place_guards(polygon, test=True, rng=None, solver=None):
    """polygon: a Polygon or a list of closed polygons, the outer one first. test: use the independent test at the end. rng: a random.Random
    for a random triangulation instead of the usual one."""
    P = polygon if isinstance(polygon, Polygon) else Polygon(polygon)
    solver = solver or Solver()
    before = complex_of(P, triangulate(P, rng))
    root = min(before.tri)                                                      # the proof works for every root
    flips, G = solver.solve(before, root)
    after = before.copy()
    check_solution(after, root, flips, G)
    numbers, bound = sorted(G), (P.n + P.h) // 3
    if len(numbers) > bound:
        raise AssertionError("too many guards")
    if test:
        point = unseen_point([[P.points[i] for i in curve] for curve in P.curves], [P.points[i] for i in numbers])
        if point:
            raise AssertionError(f"no guard sees the point {point}")
    return Result(P, [P.original(i) for i in numbers], numbers, bound, before, after, flips, solver)


def main():
    parser = argparse.ArgumentParser(description="Places at most floor((n+h)/3) guards at vertices of a polygon with holes.")
    parser.add_argument("file", help='JSON file with {"outer": [[x, y], ...], "holes": [...]}, or - for the standard input')
    parser.add_argument("--svg", metavar="PICTURE", help="draw the triangulation after the flips and the guards")
    parser.add_argument("--no-test", action="store_true", help="leave out the independent test at the end")
    options = parser.parse_args()
    try:
        text = sys.stdin.read() if options.file == "-" else open(options.file, encoding="utf-8").read()
        result = place_guards(read_polygon(text), test=not options.no_test)
    except (OSError, UnicodeDecodeError, BadPolygon) as error:
        sys.exit(f"error: {error}")
    P = result.polygon
    print(f"# n = {P.n}, h = {P.h}, floor((n+h)/3) = {result.bound}, {len(result.guards)} guards, {len(result.flips)} flips")
    for x, y in result.guards:
        print(x, y)
    print("# not tested" if options.no_test else "# tested: every point of the polygon is seen")
    if options.svg:
        with open(options.svg, "w", encoding="utf-8") as file:
            file.write(picture(P, result.after, result.numbers))


if __name__ == "__main__":
    main()
