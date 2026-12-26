"""Tests. usage: python3 test_algorithm.py            (about a minute; ROUNDS=10 python3 test_algorithm.py takes ten times as many examples)

Three kinds of tests: (1) polygons with holes, where the guards are tested at the end by sight.py, which shares no code with the
construction; (2) complexes without coordinates (late_cases.json), on which none of the early steps applies, so that fragments must be
replaced; (3) controls, in which something is wrong on purpose and a test has to notice it. In (1) and (2), all complexes in the recursion
are tested against Definition 2.1, and all solutions against Definition 2.7.
"""
import importlib.util
import json
import os
import random
import unittest
from collections import Counter
from math import atan2, pi
from pathlib import Path

from check import Wrong, check_complex, check_good, check_solution
from complexes import Complex, angle_sum, side_by_side, triangle_with_angles
from construct import (LATE_STEPS_FIRST, ORDER_OF_THE_PAPER, NoStep, Solver, flips_of_the_proof, fragments, is_rigid,
                       plain_triangles)
from late_cases import chain, late_cases, nested, polygon_with_fragment
from place_guards import place_guards
from polygon import BadPolygon, Polygon, complex_of, read_polygon, triangulate, turn
from random_polygons import grid, random_polygon, random_triangles
from sight import unseen_point

HERE = Path(__file__).resolve().parent
ROUNDS = int(os.environ.get("ROUNDS", "1"))
PUBLISHED = HERE.parent / "programs" / "polygons.py"                            # the exact visibility and the examples of the other programs


def published():
    """programs/polygons.py, or None if it is not there"""
    if not PUBLISHED.exists():
        return None
    spec = importlib.util.spec_from_file_location("polygons", PUBLISHED)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def examples():
    """The polygons in the folder examples."""
    return {path.stem: read_polygon(path.read_text(encoding="utf-8")) for path in sorted((HERE / "examples").glob("*.json"))}


def random_polygons(rng, number):
    """Polygons of several kinds, with up to 16 holes."""
    for i in range(number):
        yield (random_triangles(rng, rng.randint(1, 16)), grid(rng, rng.randint(1, 4), rng.randint(1, 4), rng.random() < 0.5),
               random_polygon(rng, rng.randint(3, 14), [rng.randint(3, 6) for _ in range(rng.randint(0, 9))]),
               random_polygon(rng, rng.randint(3, 5), [3] * rng.randint(1, 14)))[i % 4]


class Pieces(unittest.TestCase):
    """The parts of the program, one by one."""

    def test_angle_sum(self):
        rng = random.Random(1)
        for _ in range(500):
            vectors = [(rng.randint(-50, 50), rng.randint(1, 50)) for _ in range(rng.randint(0, 6))]
            h, (a, b) = angle_sum(vectors)
            self.assertAlmostEqual(h * pi + atan2(b, a), sum(atan2(y, x) for x, y in vectors), places=9)
        self.assertEqual(angle_sum([(0, 1), (0, 1)]), (1, (1, 0)))              # 90 + 90 degrees are exactly 180 degrees

    def test_side_by_side(self):
        """Two triangles whose shapes were moved, turned, and scaled give a quadrilateral with the same angles."""
        rng = random.Random(2)
        for _ in range(200):
            T = triangle_with_angles((rng.randint(0, 9), rng.randint(9, 20)), (rng.randint(5, 9), rng.randint(1, 9)))
            z, x, y = T
            w = (x[0] + y[0] - z[0], x[1] + y[1] - z[1])                        # a parallelogram
            moved = [(3 * a - 2 * b + 7, 2 * a + 3 * b - 1) for a, b in (w, y, x)]
            z2, x2, w2, y2 = side_by_side(T, moved)
            self.assertEqual((x2[0] - z2[0], x2[1] - z2[1]), (w2[0] - y2[0], w2[1] - y2[1]))
            self.assertGreater(turn(z2, x2, w2), 0)

    def test_flips(self):
        """Lemma 2.6: a flip gives a complex with the same walls and the same angle at every vertex; the second flip undoes the first."""
        rng = random.Random(3)
        for curves in random_polygons(rng, 12):
            P = Polygon(curves)
            S = complex_of(P, triangulate(P, rng))
            before = {x: S.angle(fan) for x, fan in S.fans().items()}
            for _ in range(30):
                t = rng.choice(list(S.tri))
                i = rng.randrange(3)
                u = S.tri[t].nb[i]
                if u is not None and S.reflex_at(t, i) is None:
                    old = {frozenset(S.tri[s].v) for s in (t, u)}
                    _, _, t2, u2 = S.flip(t, u)
                    check_complex(S)
                    self.assertEqual({x: S.angle(fan) for x, fan in S.fans().items()}, before)
                    if rng.random() < 0.5:
                        _, _, t3, u3 = S.flip(t2, u2)
                        self.assertEqual({frozenset(S.tri[s].v) for s in (t3, u3)}, old)

    def test_triangulation(self):
        """Lemmas 3.1 and 3.2, also with many vertices on common lines."""
        rng = random.Random(4)
        for curves in [*random_polygons(rng, 24), grid(rng, 5, 5, shifted=False)]:
            P = Polygon(curves)
            for order in (None, rng):
                T = triangulate(P, order)
                area = sum(turn(*(P.points[i] for i in t)) for t in T)
                self.assertEqual(area, sum(P.points[a][0] * P.points[b][1] - P.points[a][1] * P.points[b][0] for a, b in P.edges))
                S = complex_of(P, T)
                check_complex(S)
                self.assertEqual(S.weight(), P.n + P.h)

    def test_input(self):
        square = [(0, 0), (9, 0), (9, 9), (0, 9)]
        bad = {
            "fewer than three": [[(0, 0), (1, 1)]],
            "occurs twice": [square, [(1, 1), (2, 1), (1, 2)], [(3, 3), (1, 1), (3, 1)]],
            "meets": [[(0, 0), (9, 9), (9, 0), (0, 9)]],
            "does not lie inside": [square, [(10, 1), (12, 1), (11, 2)]],
            "lies inside hole": [square, [(1, 1), (8, 1), (1, 8)], [(2, 2), (3, 2), (2, 3)]],
            "is not a point": [[(0, 0), (1, 2, 3), (4, 4)]],
            "no outer polygon": [],
            "exact": [[(0, 0), (0.5, 0), (0, 1)]],
        }
        for message, curves in bad.items():
            with self.subTest(message), self.assertRaisesRegex(BadPolygon, message):
                Polygon(curves)
        with self.assertRaisesRegex(BadPolygon, "meets"):                       # a hole that touches the outer polygon
            Polygon([square, [(0, 3), (3, 3), (3, 6)]])
        with self.assertRaisesRegex(BadPolygon, "meets"):                       # an edge that runs back over its neighbor
            Polygon([[(0, 0), (9, 0), (4, 0), (4, 5)]])
        for text in ("{", "3", '{"holes": []}', '["a"]', '{"outer": [], "holes": 5}', '[["00", "90", "99"]]',
                     '[[[0, 0], [true, 0], [0, 1]]]', '[[[0, 0], [NaN, 0], [0, 1]]]'):
            with self.subTest(text), self.assertRaises(BadPolygon):
                read_polygon(text)
        with self.assertRaisesRegex(BadPolygon, "hole"):                        # a misspelled entry is not ignored
            read_polygon('{"outer": [[0, 0], [9, 0], [0, 9]], "hole": []}')
        P = read_polygon('{"outer": [[0, 0], [0.1, 0], ["1/3", "1/2"]]}')
        self.assertEqual((P.scale, P.n, P.h), (30, 3, 0))

    def test_same_guards_every_time(self):
        """The names of the triangles go on counting; the guards must not depend on them."""
        for P in random_polygons(random.Random(12), 20 * ROUNDS):
            self.assertEqual(place_guards(P, test=False).numbers, place_guards(P, test=False).numbers)

    @unittest.skipUnless(PUBLISHED.exists(), "programs/polygons.py is not there")
    def test_sight(self):
        """sight.py and the visibility in programs/polygons.py, which works in another way, give the same answers."""
        old, rng, answers = published(), random.Random(5), Counter()
        for i in range(40 * ROUNDS):
            P = old.random_region(rng, [(6,), (8,), (4, 4), (5, 3), (3, 3, 3), (6, 4)][i % 6], box=(8, 20, 60)[i % 3])
            views = old.views(P)
            for _ in range(6):
                G = set(rng.sample(range(P.n), rng.randint(1, P.n // 3 + 1)))
                point = unseen_point(P.polygons, [P.pt[g] for g in G])
                self.assertEqual(point is None, old.unseen(views, G) is None, (P.polygons, G))
                answers[point is None] += 1
        self.assertGreater(min(answers[True], answers[False]), 20)


class WholeConstruction(unittest.TestCase):
    """Polygons with holes, from the input to the independent test."""

    def test_examples(self):
        polygons = examples()
        self.assertGreater(len(polygons), 5)
        for name, P in polygons.items():
            for order in (ORDER_OF_THE_PAPER, LATE_STEPS_FIRST):
                with self.subTest(name):
                    place_guards(P, solver=Solver(strict=True, order=order))

    @unittest.skipUnless(PUBLISHED.exists(), "programs/polygons.py is not there")
    def test_examples_of_the_other_programs(self):
        for name, curves in published().EXAMPLES.items():
            with self.subTest(name):
                place_guards(curves, solver=Solver(strict=True))

    def test_random_polygons(self):
        rng = random.Random(6)
        for i, curves in enumerate(random_polygons(rng, 200 * ROUNDS)):
            solver = Solver(strict=True, order=LATE_STEPS_FIRST if i % 8 >= 4 else ORDER_OF_THE_PAPER)
            with self.subTest(curves=curves):
                place_guards(curves, rng=rng if rng.random() < 0.6 else None, solver=solver)

    def test_every_root(self):
        rng = random.Random(7)
        for curves in random_polygons(rng, 16 * ROUNDS):
            P = Polygon(curves)
            S = complex_of(P, triangulate(P, rng))
            for d in S.tri:
                Solver().solve(S, d)                                            # tests the solution, or raises an error


class LateSteps(unittest.TestCase):
    """Complexes without coordinates, on which no step of Sections 4 and 5 applies, or on which fragments are replaced first."""

    def solve_all(self, complexes, order):
        used = Counter()
        for S, roots in complexes:
            for d in roots:
                used += self.solve(S, d, order)
        return used

    def test_late_cases(self):
        """In the order of the paper: the first step is one of the last ones."""
        cases = late_cases()
        for S, d in cases:
            self.assertIsNone(self.first_early_step(S, d))
        used = self.solve_all([(S, [d]) for S, d in cases], ORDER_OF_THE_PAPER)
        self.assertGreater(used["a triangle in place of a fragment, Section 10"], 0)
        self.assertGreater(used["after 1 flip(s): one of these steps"], 0)

    @staticmethod
    def first_early_step(S, d):
        class Applies(Exception):
            pass

        class Probe(Solver):
            def solve_part(self, *_, **__):
                raise Applies
        for name in ORDER_OF_THE_PAPER:
            try:
                getattr(Probe(), name)(S, d, S.weight() // 3)
            except Applies:
                return name
        return None

    def test_replacement(self):
        """Fragments are replaced before anything else is tried: every case of Section 10 occurs."""
        used = self.solve_all([(S, S.tri) for S, _ in late_cases()], LATE_STEPS_FIRST)
        for case in ("  going back: two of p, x, y, case (1)", "  going back: only x, case (2)", "  going back: only y, case (3)",
                     "  a solution of X with the center p, Lemma 10.2(a)"):
            self.assertGreater(used[case], 0, case)

    def test_nested(self):
        """Fragments inside of fragments."""
        rng = random.Random(8)
        for _ in range(6 * ROUNDS):
            S, d = nested(rng, rng.randint(2, 6))
            for order in (ORDER_OF_THE_PAPER, LATE_STEPS_FIRST):
                self.solve(S, d, order)

    def solve(self, S, d, order):
        """solves S and compares the number of calls with the bound in Solver.solve"""
        solver = Solver(strict=True, order=order)
        solver.solve(S, d)
        self.assertLessEqual(solver.calls, 2 * (len(S.tri) - 1) ** 2 + 1)
        return solver.used

    def test_chain(self):
        """A fragment inside of itself, again and again: no early step applies, however long the chain is."""
        for number in range(4):
            for times in (1, 3, 7):
                S, d = chain(number, times)
                self.assertIsNone(self.first_early_step(S, d))
                for order in (ORDER_OF_THE_PAPER, LATE_STEPS_FIRST):
                    self.assertGreater(self.solve(S, d, order)["a triangle in place of a fragment, Section 10"], 0)

    def test_flips_of_the_proof(self):
        """All flips in the list are allowed, lead to complexes, and a solution after the flips gives a solution before them; here for all
        roots, also for those to which an early step applies. The construction itself has never needed two flips or the flip for a reflex
        pair, so this is the only test of them."""
        lengths = Counter()
        for S, _ in late_cases():
            for d in S.tri:
                for X in [None, *fragments(S, d, sure=False)]:
                    if X is None or (d not in X.triangles and len(X.triangles) >= 2):
                        for flips, S1 in flips_of_the_proof(S, d, X):
                            check_complex(S1)
                            more, G = Solver().solve(S1, d)
                            check_solution(S.copy(), d, flips + more, G)
                            lengths[len(flips)] += 1
        self.assertGreater(min(lengths[1], lengths[2]), 0)

    def test_fragment_in_a_polygon(self):
        """A rigid fragment A in a real polygon is replaced, for every root outside of it; the guards see the whole polygon."""
        P, triangles, p, _, y = polygon_with_fragment()
        S = complex_of(P, triangles)
        check_complex(S)
        replaced = 0
        for d in S.tri:
            solver = Solver(strict=True, order=LATE_STEPS_FIRST)
            solutions = [solver.solve(S, d)]
            for X in fragments(S, d, sure=False):
                if X.kind == "A" and d not in X.triangles:
                    self.assertTrue(is_rigid(S, X))
                    self.assertEqual(solver.used["a triangle in place of a fragment, Section 10"], 1)
                    replaced += 1
                    Y = S.part(X.triangles)
                    check_good(Y, min(Y.tri), {Y.up.index(p), Y.up.index(y)})
                    solutions.append(solver.around_center(S, d, X, ([], {p, y})))                  # Lemma 10.2(a) for a fragment A
            for flips, G in solutions:
                after = S.copy()
                check_solution(after, d, flips, G)
                self.assertIsNone(unseen_point([[P.points[i] for i in curve] for curve in P.curves], [P.points[i] for i in G]))
        self.assertGreater(replaced, 10)

    def test_kinds_of_fragments(self):
        """M, Q, an inner Z, and an outer A occur, with the weights that Corollaries 5.4 and 5.7 give. An inner A and an outer Z do not
        occur in the late cases."""
        kinds = Counter()
        weight = {("M", True): 1, ("Q", False): 2, ("A", True): 1, ("A", False): 2, ("Z", True): 2, ("Z", False): 0}
        for S, d in late_cases():
            for X in fragments(S, d):
                kinds[X.kind, X.inner] += 1
                self.assertEqual(S.weight_of(X.triangles) % 3, weight[X.kind, X.inner])
        self.assertEqual(set(kinds), {("M", True), ("Q", False), ("Z", True), ("A", False)})


class Controls(unittest.TestCase):
    """Something is wrong on purpose. The tests must notice it."""

    def test_missing_guard(self):
        """Polygons that need floor((n+h)/3) guards: without one of them, a point is not seen, and the set is not good."""
        for name, P in examples().items():
            if "bound_attained" in name:
                result = place_guards(P)
                self.assertEqual(len(result.guards), result.bound)
                for g in result.numbers:
                    rest = [P.points[i] for i in result.numbers if i != g]
                    self.assertIsNotNone(unseen_point([[P.points[i] for i in curve] for curve in P.curves], rest))
                    with self.assertRaises(Wrong):
                        check_good(result.after, min(result.before.tri), set(result.numbers) - {g})

    def test_wrong_count(self):
        """A step that uses the counting of groups although it saves nothing gives too many guards."""
        class WrongSolver(Solver):
            def guard_at(self, S, d, k, z, K, step):
                return super().guard_at(S, d, k + 1, z, K, step)
        rng = random.Random(9)
        with self.assertRaisesRegex(Wrong, "are allowed"):
            for curves in random_polygons(rng, 200):
                place_guards(curves, solver=WrongSolver(order=LATE_STEPS_FIRST))

    def test_wrong_angles(self):
        """Lemma 4.7 without its condition on the angles: a triangle is neither hit nor supported."""
        class WrongSolver(Solver):
            def plain_triangle(self, S, d, k):
                for t, _ in plain_triangles(S):
                    if t != d:
                        return self.solve_part(S, S.tri.keys() - {t}, d)
                return None
        rng = random.Random(10)
        with self.assertRaisesRegex(Wrong, "G2"):
            for curves in random_polygons(rng, 200):
                place_guards(curves, solver=WrongSolver())

    def test_missing_step(self):
        """Without the steps of Section 5, the program must say at some point that it does not know how to go on, and show the complex."""
        rng, errors = random.Random(12), []
        for curves in random_polygons(rng, 200):
            P = Polygon(curves)
            S = complex_of(P, triangulate(P, rng))
            try:
                Solver(order=("one_link", "two_demands", "plain_triangle")).solve(S, min(S.tri))
            except NoStep as error:
                errors.append(error)
        self.assertGreater(len(errors), 0)
        for error in errors:
            check_complex(error.complex)
            self.assertIn(error.root, error.complex.tri)

    def test_wrong_flips(self):
        rng = random.Random(11)
        P = Polygon(random_triangles(rng, 6))
        S = complex_of(P, triangulate(P))
        reflex = [(t, T.nb[i]) for t, T in S.tri.items() for i in range(3) if T.nb[i] is not None and S.reflex_at(t, i) is not None]
        with self.assertRaises(ValueError):
            S.copy().flip(*reflex[0])
        flippable = [(t, T.nb[i]) for t, T in S.tri.items() for i in range(3) if T.nb[i] is not None and S.reflex_at(t, i) is None]
        with self.assertRaisesRegex(Wrong, "not allowed"):
            check_solution(S.copy(), flippable[0][0], [(*flippable[0], -1, -2)], set())

    def test_wrong_complex(self):
        """A hole curve with a turning of more than -360 degrees is found."""
        ring = [(0, 4, 3), (0, 1, 4), (1, 5, 4), (1, 2, 5), (2, 3, 5), (2, 0, 3)]
        S = Complex.glue(ring, [triangle_with_angles((1, 2), (1, 2))] * 6)
        with self.assertRaises(Wrong):
            check_complex(S)


if __name__ == "__main__":
    unittest.main(verbosity=2)
