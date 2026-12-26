"""Complexes for which the last steps of the proof are needed.

For real polygons, the early steps nearly always apply, so that fragments are hardly ever replaced. The file late_cases.json contains
complexes without coordinates, found by a computer search, on which no step of Sections 4 and 5 applies. (Theorem 2.8 is a statement about
all complexes, whether they come from a polygon or not.) Larger examples arise from them by the reverse of the step of Section 10: `insert`
puts a fragment into the place of a loaded triangle. `chain` does it again and again with the same fragment, `nested` with random ones.

`polygon_with_fragment` is a polygon with a triangulation that has a rigid fragment A. Early steps apply to it, too.
"""
import json
from pathlib import Path

from check import Wrong, check_complex
from complexes import Complex, Triangle, new_name
from construct import gates, smallest_fragment
from polygon import Polygon


def read_cases():
    """Triples (complex, root, place). For some of the cases, place is a loaded triangle in the smallest fragment into whose place this fragment
    fits again; it is None for all others."""
    cases = []
    for case in json.loads((Path(__file__).resolve().parent / "late_cases.json").read_text(encoding="utf-8")):
        S = Complex.glue(case["triangles"], [[tuple(q) for q in shape] for shape in case["shapes"]], case["demands"])
        names = list(S.tri)
        cases.append((S, names[case["root"]], names[case["place"]] if "place" in case else None))
    return cases


def late_cases():
    """Pairs (complex, root)."""
    return [(S, d) for S, d, _ in read_cases()]


def insert(S, E, S1, X):
    """Puts the inner fragment X of the complex S1 into the place of the triangle E = (p, x, y) of S with the loaded wall xy. This is the
    reverse of the step of Section 10, but the angles of E are not compared with (10.1), so the result may violate (C3) or (C4). Returns
    the new complex and the new names of the triangles of X."""
    S2 = S.copy()
    T = S2.tri.pop(E)
    i = next(i for i in range(3) if S2.load[E, i])
    del S2.load[E, i]
    x, y = gates(S1, X)
    vertex = {X.p: T.v[i], x.end: T.v[(i + 1) % 3], y.end: T.v[(i + 2) % 3]}
    name = {t: new_name() for t in sorted(X.triangles)}
    free = max(S.fans()) + 1
    for t in name:
        old = S1.tri[t]
        for q in old.v:
            if q not in vertex:
                vertex[q], free = free, free + 1
        S2.tri[name[t]] = Triangle([vertex[q] for q in old.v], [name.get(u) for u in old.nb], old.shape, old.angle)
        for j in range(3):
            if S1.load[t, j]:
                S2.load[name[t], j] = S1.load[t, j]
    for gate, behind in ((x, T.nb[(i + 2) % 3]), (y, T.nb[(i + 1) % 3])):
        S2.tri[name[gate.t]].nb[gate.side] = behind
        S2.tri[behind].nb[S.side_to(behind, E)] = name[gate.t]
    return S2, name


def chain(number, times):
    """The case with this number among those that have a place, with its smallest fragment put into itself `times` times. No step of Sections 4
    and 5 applies to these complexes, however long the chain is; the tests check it. Returns (complex, root)."""
    S1, d, place = [case for case in read_cases() if case[2] is not None][number]
    X = smallest_fragment(S1, d)
    S, E = S1, place
    for _ in range(times):
        S, name = insert(S, E, S1, X)
        E = name[place]
    return S, d


def nested(rng, times):
    """A complex in which a loaded triangle was replaced by a fragment `times` times, at random. Returns (complex, root)."""
    cases = [(S, d, smallest_fragment(S, d)) for S, d in late_cases()]
    cases = [(S, d, X) for S, d, X in cases if X and X.inner and X.kind in "MA"]
    built = []                                                                  # the complexes so far, each with its root
    while len(built) <= times:
        if not built:
            built.append(rng.choice(cases)[:2])
        S, d = built[-1]
        places = [t for (t, i), m in S.load.items() if m and t != d and all(u is not None for j, u in enumerate(S.tri[t].nb) if j != i)]
        choices = [(E, S1, X) for E in places for S1, _, X in cases]
        rng.shuffle(choices)
        for E, S1, X in choices:
            S2, _ = insert(S, E, S1, X)
            try:
                check_complex(S2)
            except Wrong:
                continue
            built.append((S2, d))
            break
        else:
            del built[rng.randrange(len(built)):]                               # nothing fits; we go back, sometimes to the start
    return built[-1]


def polygon_with_fragment():
    """A polygon with three holes, and one of its triangulations. The triangle p, x, y with the hole in it is a rigid fragment A with center p.
    It belongs to the reflex pair ((z, x, b), (z, x, p)), and t' = (z, b, e). Returns (polygon, triangles, p, x, y)."""
    p, x, y, z, b, e = (-10, -1), (-3, 9), (-12, 10), (0, 0), (10, -1), (4, -15)
    w, u1, u2, u3 = (-20, 5), (-21, -6), (-18, -16), (-6, -17)
    in_A, at_p, at_z = [(-9, 4), (-6, 8), (-10, 8)], [(-14, -3), (-12, -6)], [(0, -4), (-3, -4)]
    P = Polygon([[b, x, y, w, u1, u2, u3, e], in_A, [p, *at_p], [z, *at_z]])
    q1, q2, q3 = in_A
    triangles = [(p, z, x), (x, z, b), (z, e, b), (p, x, q1), (p, q1, y), (y, q1, q3), (y, q3, q2), (y, q2, x), (x, q2, q1), (p, y, w),
                 (p, w, at_p[0]), (at_p[0], w, u1), (at_p[0], u1, at_p[1]), (at_p[1], u1, u2), (at_p[1], u2, u3), (p, at_p[1], z),
                 (z, at_p[1], at_z[1]), (at_z[1], at_p[1], u3), (at_z[1], u3, e), (at_z[1], e, at_z[0]), (at_z[0], e, z)]
    number = {q: i for i, q in enumerate(P.points)}
    return P, [tuple(number[q] for q in t) for t in triangles], number[p], number[x], number[y]
