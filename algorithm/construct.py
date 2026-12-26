"""The proof of Theorem 2.8 as an algorithm.

solve(S, d) takes a complex S with demands and one of its triangles, the root d. It returns allowed flips and a good set of at most w(S)/3
vertices. The paper looks at a smallest counterexample and shows step by step what it cannot contain. Read the other way round, every
such step says: if S does contain this, we get a solution of S from solutions of smaller complexes. So the program tries the steps in
the order of the paper and calls itself for the smaller complexes. In this order, the names in brackets are the functions below:

  a single triangle and a set with only one link       Lemma 4.2      (single_triangle, one_link)
  two demands at one place                             Lemma 4.4      (two_demands)
  a plain triangle that is supported anyway            Lemma 4.7      (plain_triangle)
  counting groups at a vertex                          Lemma 5.1      (count_at_vertex)
  counting groups at the target of a critical pair     Prop. 5.6      (count_at_target)
  a triangle in place of a fragment                    Section 10     (replace_fragment)

If none of the steps before the last one applies, the complex has the structure that Sections 5 and 6 describe, and `fragments` finds the
fragments. The proof takes a smallest fragment X without the root that is not trivial, among all complexes reached by flips. The program
takes a smallest one in the present complex. If X is rigid (Definition 9.1), it is replaced. Otherwise the proof leads to a contradiction
after one or two flips, which are listed in `flips_of_the_proof`; this means that after these flips one of the steps applies or there is
a smaller fragment, and the program goes on there. By the proof there is always a next step. If the program does not find one, it raises
NoStep with the complex, and this would be an error in the program or in the proof.

No sets of vertices are tried out anywhere, and every solution is tested by check.py from the definitions.
"""
import sys
from collections import Counter
from dataclasses import dataclass

from check import check_complex, check_solution
from complexes import Triangle, new_name, triangle_with_angles


class NoStep(Exception):
    """No step of the proof applies. `complex` and `root` are the complex and its root."""
    def __init__(self, S, d, message="no step of the proof applies"):
        super().__init__(message)
        self.complex, self.root = S, d


@dataclass
class Pair:
    """A critical pair (t, J), Definition 4.8: t = (z, a, b) is plain with apex z, J = (z, a, p) is a junction behind za, t' lies behind
    zb, and p is the target."""
    t: int
    J: int
    t_prime: int
    z: int
    a: int
    b: int
    p: int
    flippable: bool


@dataclass
class Fragment:
    """A fragment with center p (Section 6.1). kind is "M", "Q", "A" or "Z"; inner: does it contain only inner intervals of the fan of p?
    pair: the reflex pair that defines it, for the kinds A and Z."""
    kind: str
    inner: bool
    p: int
    triangles: set
    pair: Pair | None = None


# The steps that make no flip, in the order of the paper, and another order that serves only for tests: it uses the late steps as often as
# possible. (one_link and two_demands must come first, because all other steps need Corollary 4.3 and Lemma 4.4.)
ORDER_OF_THE_PAPER = "one_link", "two_demands", "plain_triangle", "count_at_vertex", "count_at_target"
LATE_STEPS_FIRST = "one_link", "two_demands", "early_replacement", "count_at_target", "count_at_vertex", "plain_triangle"


class Solver:
    """solve(S, d) carries out the construction. used counts the steps, calls the calls of solve, deepest is the depth of the recursion, and
    digits is the largest number of binary digits in the shape of a triangle E that took the place of a fragment. With strict=True, every
    complex is tested against Definition 2.1."""

    def __init__(self, strict=False, order=ORDER_OF_THE_PAPER):
        self.strict, self.order = strict, [getattr(self, name) for name in order]
        self.used, self.calls, self.depth, self.deepest, self.digits = Counter(), 0, 0, 0, 0
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 100_000))

    def solve(self, S, d):
        """Theorem 2.8. Returns (flips, G); S is not changed.

        For a complex with F triangles there are at most C(F) = 2(F-1)^2 + 1 calls, by induction on F. Most steps call solve for disjoint sets
        of triangles, and 1 + C(f) + C(F-f) <= C(F). replace_fragment also solves some complexes more than once. If the fragment X has
        f <= F/2 triangles, it calls solve at most three times with f triangles and once with at most F-f+1. Otherwise, with r = F-f
        triangles outside of X, it calls solve once with f, once with r+1 and at most once with r or fewer triangles. In both cases the sum
        is at most C(F) - 1, because f >= 2 and r >= 2."""
        self.calls += 1
        self.depth += 1
        self.deepest = max(self.deepest, self.depth)
        if self.strict:
            check_complex(S)
        work = S.copy()
        k = work.weight() // 3
        missing = 3 * k + 2 - work.weight()
        if missing:                                                             # equation (4.1): now w(S) = 3k + 2
            work.load[next((t, i) for t, T in work.tri.items() for i in range(3) if T.nb[i] is None)] += missing
        flips, G = self.next_step(work, d, k)
        check_solution(S.copy(), d, flips, G)
        self.depth -= 1
        return flips, G

    def solve_part(self, S, triangles, root, walls=(), vertices=()):
        """Lemma 4.1: solves the set `triangles` with the demands of S on its walls, one further demand on each wall (t, i) in `walls` and one
        at each vertex of S in `vertices`. Returns the flips and the set as vertices of S."""
        Y = S.part(triangles)
        Y.load.update(walls)
        Y.need.update(Y.up.index(x) for x in vertices)                          # at one of the vertices that come from x
        flips, G = self.solve(Y, root)
        return flips, {Y.up[x] for x in G}

    def next_step(self, S, d, k):
        """One step of the proof for a complex S of weight 3k + 2, and everything that it calls."""
        if len(S.tri) == 1:
            return self.single_triangle(S, d, k)
        before = []                                                             # the flips that led to the present S
        solution = self.step_without_flip(S, d, k)
        while solution is None:
            X = smallest_fragment(S, d)
            if X and is_rigid(S, X):
                solution = self.replace_fragment(S, d, k, X)
                break
            for flips, S1 in flips_of_the_proof(S, d, X):
                solution = self.step_without_flip(S1, d, k)
                X1 = None if solution else smallest_fragment(S1, d)
                if solution or (X1 and (X is None or len(X1.triangles) < len(X.triangles))):
                    self.used[f"after {len(flips)} flip(s): " + ("one of these steps" if solution else "a smaller fragment")] += 1
                    before, S = before + flips, S1
                    break
            else:
                raise NoStep(S, d)
        flips, G = solution
        return before + flips, G

    def step_without_flip(self, S, d, k):
        """The steps of Sections 4 and 5 that make no flip. Returns None if none of them applies."""
        for step in self.order:
            solution = step(S, d, k)
            if solution:
                return solution
        return None

    # -------------------------------------------------------------------------------------------------------------------- Section 4

    def single_triangle(self, S, d, k):
        """Lemma 4.2, first part: S is one triangle, with a demands at its vertices and e demands on its walls."""
        self.used["single triangle, Lemma 4.2"] += 1
        v = S.tri[d].v
        G = {x for x in v if S.need[x]}
        loaded = [i for i in range(3) if S.load[d, i]]
        if k == 1 and not G and len(loaded) == 2:
            G = {v[3 - sum(loaded)]}                                            # sides i and j have the corner 3 - i - j in common
        elif k == 1 and not G:
            G = {v[(loaded[0] + 1) % 3]}
        for x in v:                                                             # any two vertices satisfy all demands on walls
            if len(G) < k:
                G.add(x)
        return [], G

    def one_link(self, S, d, k):
        """Lemma 4.2, second part: a set Y of triangles has only one link uv to the rest."""
        link = find_single_link(S)
        if link is None:
            return None
        self.used["a single link, Lemma 4.2"] += 1
        t, i = link
        t2 = S.tri[t].nb[i]
        u = S.tri[t].v[(i + 1) % 3]
        Y = S.side_of_link(t, i)
        halves = []                                                             # (triangles, root, demands at vertices, the wall uv)
        needs = [x for x, m in S.need.items() for _ in range(m)]
        in_Y = {x for s in Y for x in S.tri[s].v}
        for part, s, j, at in ((Y, t, i, [x for x in needs if x in in_Y]),
                               (S.tri.keys() - Y, t2, S.side_to(t2, t), [x for x in needs if x not in in_Y])):
            halves.append((part, d if d in part else s, at, (s, j)))
        weights = [S.weight_of(part) + 2 * len(at) for part, _, at, _ in halves]
        if weights[0] % 3 == weights[1] % 3 == 2:
            solutions = [self.solve_part(S, part, root, vertices=at) for part, root, at, _ in halves]
        else:                                                                   # the weights are 0 and 1 modulo 3
            if weights[0] % 3 == 1:
                halves.reverse()
            (part1, root1, at1, _), (part2, root2, at2, wall2) = halves
            flips2, G2 = self.solve_part(S, part2, root2, walls=[wall2], vertices=at2)
            x = u if u in G2 else S.tri[t].v[(i + 2) % 3]
            solutions = [(flips2, G2), self.solve_part(S, part1, root1, vertices=at1 + [x])]
        return joined(solutions)

    def two_demands(self, S, d, k):
        """Lemma 4.4: a demands at the vertex u and e demands on the wall uv with 2a + e >= 2. We take out the triangle t at uv and put one
        demand at u."""
        for (t, i), e in self.walls_with_demands(S):
            for j in (1, 2):
                u = S.tri[t].v[(i + j) % 3]
                if 2 * S.need[u] + e >= 2:
                    self.used["two demands at one place, Lemma 4.4"] += 1
                    needs = [x for x, m in S.need.items() if x != u for _ in range(m)]
                    rest = S.tri.keys() - {t}
                    return self.solve_part(S, rest, d if d != t else min(rest), vertices=needs + [u])
        return None

    @staticmethod
    def walls_with_demands(S):
        """The walls with a demand on them or at one of their ends, with the number of demands on them."""
        for x, fan in S.fans().items():
            t, i = fan[0]                                                       # the wall (i + 2) of t begins at x
            wall = t, (i + 2) % 3
            if S.load[wall] or S.need[x] or S.need[S.tri[t].v[(i + 1) % 3]]:
                yield wall, S.load[wall]

    def plain_triangle(self, S, d, k):
        """Lemma 4.7: a plain triangle t that is not the root is supported in every solution of S - t, because a neighbor that is the root or
        no junction is hit there and does not change. (a) A link of t to such a neighbor is flippable. (b) t is reflex, and both its
        neighbors are of this kind."""
        for t, z in plain_triangles(S):
            if t == d:
                continue
            links = [i for i, u in enumerate(S.tri[t].nb) if u is not None]
            firm = [S.tri[t].nb[i] == d or not is_junction(S, S.tri[t].nb[i]) for i in links]
            ends = [S.reflex_at(t, i) for i in links]
            if (firm[0] and ends[0] is None) or (firm[1] and ends[1] is None) or (all(firm) and ends == [z, z]):
                self.used["a plain triangle, Lemma 4.7"] += 1
                return self.solve_part(S, S.tri.keys() - {t}, d)
        return None

    # -------------------------------------------------------------------------------------------------------------------- Section 5

    def count_at_vertex(self, S, d, k):
        """Lemma 5.1: a guard at z hits the fan of z, and the groups at z are solved one by one. This needs at most k guards if the weights of
        the groups, each divided by 3 and rounded down, have a sum of at most k - 1. By the proof of Proposition 5.3 this can only happen
        if v(z) >= 2. (With v(z) <= 1 there is one group, and its weight is at least 3k.)"""
        apexes = v_numbers(S)
        for z in S.fans():
            if apexes[z] >= 2:
                solution = self.guard_at(S, d, k, z, {t for t, _ in S.fans()[z]}, "groups at a vertex, Lemma 5.1")
                if solution:
                    return solution
        return None

    def count_at_target(self, S, d, k):
        """Proposition 5.6 for a reflex pair (t, J) with target p: a guard at p hits J, and t' is hit in its part. So t is supported by (S2),
        and we may take out the fan of p and t. This can only help if v(p) >= 1. (Otherwise there is one group, of weight 3k.)"""
        apexes = v_numbers(S)
        for pair in critical_pairs(S, d):
            if not pair.flippable and apexes[pair.p] >= 1:
                solution = self.guard_at(S, d, k, pair.p, {t for t, _ in S.fans()[pair.p]} | {pair.t},
                                         "groups at the target of a reflex pair, Prop. 5.6")
                if solution:
                    return solution
        return None

    def guard_at(self, S, d, k, z, K, step):
        """A guard at z hits the triangles in K, or they are supported. Returns a solution of S if the groups at K need at most k - 1 guards."""
        groups = groups_at(S, K, z)
        if sum(weight // 3 for _, weight in groups) > k - 1:
            return None
        self.used[step] += 1
        return joined([([], {z})] + [self.solve_group(S, d, pieces) for pieces, _ in groups])

    def solve_group(self, S, d, pieces):
        """Lemma 4.6 for a group of pieces, where A is empty. Every piece after the first one touches an earlier one, in a vertex q. We take
        off the last piece again and again. If the weights of both sides are divisible by 3, both sides must contain q. So the demands of
        all pieces are known before the first piece is solved."""
        demands = [set() for _ in pieces]                                       # the set A of Lemma 4.6, for each piece
        weight = sum(piece.weight for piece in pieces) - (len(pieces) - 1)
        A = set()
        for c in range(len(pieces) - 1, 0, -1):
            V, others = pieces[c], set().union(*(piece.vertices for piece in pieces[:c]))
            A2 = A - others
            A -= A2
            weight = weight - V.weight + 1
            if (weight + 2 * len(A)) % 3 == 0 and (V.weight + 2 * len(A2)) % 3 == 0:
                q = min(V.vertices & others)
                A.add(q)
                A2.add(q)
            demands[c] = A2
        demands[0] = A
        solutions = []
        for piece, A in zip(pieces, demands):
            if piece.triangles is None:                                         # a loaded wall: one of its ends, or the ends in A
                solutions.append(([], A or {min(piece.vertices)}))
            else:
                root = d if d in piece.triangles else min(piece.triangles)
                solutions.append(self.solve_part(S, piece.triangles, root, vertices=A))
        return joined(solutions)

    # ------------------------------------------------------------------------------------------------------------------- Section 10

    def replace_fragment(self, S, d, k, X):
        """Section 10: X is a rigid fragment M_j or an inner fragment A with center p, without the root and not trivial, and w(X) = 3m + 1. Let
        R = S - X. We solve R together with one triangle E in place of X, and then put X back.

        If X has a solution G1 with p in G1 and at most m vertices, no replacement is needed: by Lemma 10.2(a), G1 and a solution of what
        lies behind the neighbors of X are a solution of S. By Lemma 10.2(b), X has otherwise a solution with x and one with y.

        The order of the calls keeps their number small. The smaller one of X and R may be solved a few times, the larger one only once:
        at most three calls for X and one for R with E if X is not larger than R, and one for X and at most two for R with E or for a
        part of R otherwise."""
        self.used["a triangle in place of a fragment, Section 10"] += 1
        x, y = gates(S, X)
        R = S.tri.keys() - X.triangles
        if not may_be_replaced(S, d, X):
            raise NoStep(S, d, "a rigid fragment without the properties that Section 10 uses")

        def solution_with_end_of(gate, other):
            """Lemma 10.2(b): a solution of X with p or the vertex of this gate that hits the triangle at the other gate"""
            return self.solve_part(S, X.triangles, other.t, walls=[(gate.t, gate.side)])

        ready = {}
        if len(X.triangles) <= len(R):
            for gate, other in ((x, y), (y, x)):
                ready[gate.end] = solution_with_end_of(gate, other)
                if X.p in ready[gate.end][1]:
                    return self.around_center(S, d, X, ready[gate.end])
        S0, E = with_triangle(S, X, x, y)
        self.digits = max(self.digits, *(c.bit_length() for point in S0.tri[E].shape for c in point))
        flips0, G0 = self.solve(S0, d)
        chosen = [q for q in (X.p, x.end, y.end) if q in G0]
        if len(chosen) >= 2:                                                    # case (1) of the proof of Proposition 6.2
            self.used["  going back: two of p, x, y, case (1)"] += 1
            solution = self.solve_part(S, X.triangles, x.t, vertices=chosen[:2])
        else:                                                                   # cases (2) and (3)
            gate, other = (x, y) if chosen == [x.end] else (y, x)
            self.used["  going back: only x, case (2)" if gate is x else "  going back: only y, case (3)"] += 1
            solution = ready.get(gate.end) or solution_with_end_of(gate, other)
            if X.p in solution[1]:
                return self.around_center(S, d, X, solution)
        return joined([(flips0, G0), solution])

    def around_center(self, S, d, X, solution):
        """Lemma 10.2(a): the solution of X contains p. So it also hits the two neighbors of X, and if X is a fragment A, then t is hit or
        supported. We solve the rest Y."""
        self.used["  a solution of X with the center p, Lemma 10.2(a)"] += 1
        Y = S.tri.keys() - neighborhood(S, X)
        return joined([solution, self.solve_part(S, Y, d if d in Y else min(Y))])

    def early_replacement(self, S, d, k):
        """Only for tests: the replacement of Section 10 before the other steps. Its hypotheses are tested one by one."""
        for X in fragments(S, d, sure=False):
            if may_be_replaced(S, d, X) and is_rigid(S, X):
                return self.replace_fragment(S, d, k, X)
        return None


# ------------------------------------------------------------------------------------------------------------- kinds of triangles

def is_junction(S, t):
    """Does the triangle have three links?"""
    return None not in S.tri[t].nb


def is_loaded(S, t):
    """Does the triangle have a wall with a demand?"""
    return any(S.load[t, i] for i in range(3))


def plain_triangles(S):
    """The plain triangles, each with its apex. By Corollary 4.3(a) a triangle has at most one wall, once one_link finds nothing."""
    return [(t, T.v[T.nb.index(None)]) for t, T in S.tri.items() if None in T.nb and not is_loaded(S, t)]


def v_numbers(S):
    """v(z) for every vertex z (Section 5.1): the number of plain triangles with apex z and of loaded walls that end at z."""
    v = Counter(z for _, z in plain_triangles(S))
    for (t, i), m in S.load.items():
        if m > 0:
            v.update((S.tri[t].v[(i + 1) % 3], S.tri[t].v[(i + 2) % 3]))
    return v


def critical_pairs(S, d):
    """All critical pairs, Definition 4.8."""
    pairs = []
    for t, z in plain_triangles(S):
        if t == d:
            continue
        T = S.tri[t]
        i = T.v.index(z)
        ends = {j: S.reflex_at(t, j) for j in ((i + 1) % 3, (i + 2) % 3)}
        for a, b in (((i + 1) % 3, (i + 2) % 3), ((i + 2) % 3, (i + 1) % 3)):
            J, t_prime = T.nb[b], T.nb[a]                                       # za is opposite b, and zb is opposite a
            if J == d or not is_junction(S, J):
                continue
            if ends[b] is None or (ends[a] == ends[b] == z and (t_prime == d or not is_junction(S, t_prime))):
                p = S.tri[J].v[S.side_to(J, t)]
                pairs.append(Pair(t, J, t_prime, z, T.v[a], T.v[b], p, flippable=ends[b] is None))
    return pairs


# --------------------------------------------------------------------------------------------------------------- links and groups

def find_single_link(S):
    """A link (t, i) such that the complex without this link is not connected, or None. (Depth-first search: low[t] is the earliest
    triangle that can be reached from the subtree of t over a link outside the tree.)"""
    start = next(iter(S.tri))
    order, low, todo = {start: 0}, {start: 0}, [(start, None, iter(range(3)))]
    while todo:
        t, parent, sides = todo[-1]
        for i in sides:
            u = S.tri[t].nb[i]
            if u is None or u == parent:
                continue
            if u in order:
                low[t] = min(low[t], order[u])
            else:
                order[u] = low[u] = len(order)
                todo.append((u, t, iter(range(3))))
                break
        else:
            todo.pop()
            if parent is not None:
                if low[t] == order[t]:
                    return t, S.side_to(t, parent)
                low[parent] = min(low[parent], low[t])
    return None


def joined(solutions):
    """The union of solutions of disjoint sets of triangles."""
    return [flip for flips, _ in solutions for flip in flips], set().union(*(G for _, G in solutions))


@dataclass
class Piece:
    """A piece at a set K (Section 4.2): a part of S - K, or a loaded wall of a triangle in K (then triangles is None)."""
    triangles: set | None
    vertices: set
    weight: int


def groups_at(S, K, z):
    """The groups of pieces at K that do not have the vertex z, where K contains the fan of z. Returns pairs (pieces, weight). In the list of
    pieces, every piece after the first one touches an earlier one."""
    pieces = [Piece(part, {x for t in part for x in S.tri[t].v}, S.weight_of(part)) for part in S.components(without=K)]
    for (t, i), m in S.load.items():
        if m > 0 and t in K:
            ends = {S.tri[t].v[(i + 1) % 3], S.tri[t].v[(i + 2) % 3]}
            if z not in ends:
                pieces.append(Piece(None, ends, 3))
    at = {}
    for piece in pieces:
        for x in piece.vertices:
            at.setdefault(x, []).append(piece)
    groups, met = [], set()
    for first in pieces:
        if id(first) not in met:
            met.add(id(first))
            group = [first]
            for piece in group:                                                 # the list grows while we go through it
                for x in piece.vertices:
                    for other in at[x]:
                        if id(other) not in met:
                            met.add(id(other))
                            group.append(other)
            groups.append((group, sum(piece.weight for piece in group) - (len(group) - 1)))
    return groups


# --------------------------------------------------------------------------------------------------------------------- fragments

def fragments(S, d, sure=True):
    """The fragments of S, Section 6.1. If the steps of Sections 4 and 5 do not apply to S, it has the structure of Proposition 5.3 and
    Proposition 5.6. We test this; if it is not true, there is an error, and we raise NoStep (or skip the vertex, if sure=False)."""
    found, apexes, v = [], {}, v_numbers(S)
    for t, z in plain_triangles(S):
        apexes.setdefault(z, set()).add(t)

    def intervals(p, out):
        """The components of S - out, each with the numbers of its intervals of the fan of p. The triangles in `out` that have the vertex p
        divide the fan into these intervals. If the structure is not as in the two propositions: an error, or no components at all."""
        fan = [t for t, _ in S.fans()[p]]
        number, now = {}, 0
        for t in fan:
            if t in out:
                now += 1
            else:
                number.setdefault(now, t)
        parts = S.components(without=out)
        result = [(part, sorted(n for n, t in number.items() if t in part)) for part in parts]
        expected = sorted([[0, now]] + [[n] for n in range(1, now)])
        if v[p] == len(apexes[p]) and len(number) == now + 1 and sorted(ns for _, ns in result) == expected:
            return result
        if sure:
            raise NoStep(S, d, "the structure of Proposition 5.3(b) or 5.6(b) does not hold")
        return []

    for p, s in apexes.items():
        if len(s) >= 2:                                                         # Corollary 5.4
            for part, ns in intervals(p, s):
                found.append(Fragment("M", True, p, part) if len(ns) == 1 else Fragment("Q", False, p, part))
    for pair in critical_pairs(S, d):
        if not pair.flippable and pair.p in apexes:                             # Corollary 5.7
            parts = intervals(pair.p, apexes[pair.p] | {pair.J, pair.t})
            behind_pa = S.tri[pair.J].nb[S.tri[pair.J].v.index(pair.z)]
            behind_pz = S.tri[pair.J].nb[S.tri[pair.J].v.index(pair.a)]
            for part, ns in parts:
                if behind_pa in part:
                    if behind_pz in part or pair.t_prime in part:
                        if sure:
                            raise NoStep(S, d, "the structure of Proposition 5.6(c) does not hold")
                        continue
                    found.append(Fragment("A", len(ns) == 1, pair.p, part, pair))
                if behind_pz in part:
                    if pair.t_prime not in part:
                        if sure:
                            raise NoStep(S, d, "the structure of Proposition 5.6(c) does not hold")
                        continue
                    found.append(Fragment("Z", len(ns) == 1, pair.p, part | {pair.J, pair.t}, pair))
    return found


def smallest_fragment(S, d):
    """A smallest fragment of S that does not contain the root and is not trivial, or None."""
    return min((X for X in fragments(S, d) if d not in X.triangles and len(X.triangles) >= 2),
               key=lambda X: (len(X.triangles), min(X.triangles)), default=None)


@dataclass
class Gate:
    """One of the two links between an inner fragment X and the rest R (Lemma 6.1): the link from p to `end`. t is the triangle of X at this
    link, `side` its side there, and `behind` the triangle of R behind it."""
    end: int
    t: int
    side: int
    behind: int


def gates(S, X):
    """The gates px and py of an inner fragment X, in the order of the fan of p; so the triangle E = (p, x, y) is counterclockwise. (In the
    paper the triangle behind px is always plain; here it can also be the one behind py.)"""
    fan = S.fans()[X.p]
    inside = [n for n, (t, _) in enumerate(fan) if t in X.triangles]
    (t, i), (u, j) = fan[inside[0]], fan[inside[-1]]
    return (Gate(S.tri[t].v[(i + 1) % 3], t, (i + 2) % 3, fan[inside[0] - 1][0]),
            Gate(S.tri[u].v[(j + 2) % 3], u, (j + 1) % 3, fan[inside[-1] + 1][0]))


def convex_vertices(S, X):
    """The vertices of S that are convex in the inner fragment X, each with its angle in X. (A vertex of S gives at most one vertex of X.)"""
    Y = S.part(X.triangles)
    angles = {Y.up[x]: Y.angle(fan) for x, fan in Y.fans().items()}
    return {x: u for x, (h, u) in angles.items() if h == 0}


def is_rigid(S, X):
    """Definition 9.1, for a fragment M_j or an inner fragment A. All other kinds are excluded by Section 8."""
    if not (X.inner and X.kind in "MA"):
        return False
    convex = convex_vertices(S, X)
    if len(convex) != 3 or X.p not in convex:                                   # (R1)
        return False
    for gate in gates(S, X):                                                    # (R2), inequality (9.2)
        if gate.end not in convex:
            fan = S.fans()[gate.end]
            if S.angle([(t, i) for t, i in fan if t not in X.triangles or t == gate.t])[0] >= 1:
                return False
    return True


def neighborhood(S, X):
    """The set K in the proof of Lemma 10.2(a): X with the two triangles behind its gates, and with t if X is a fragment A."""
    return X.triangles | {gate.behind for gate in gates(S, X)} | ({X.pair.t} if X.kind == "A" else set())


def may_be_replaced(S, d, X):
    """What Section 10 uses, apart from Definition 9.1: X is M_j or an inner A, it does not contain the root and is not trivial, its weight is
    1 modulo 3, it has only the links px and py to the rest, and K has two links (for M_j) or three links (for A) to S - K."""
    if not (X.inner and X.kind in "MA") or d in X.triangles or len(X.triangles) < 2 or S.weight_of(X.triangles) % 3 != 1:
        return False

    def links_out(names):
        return sum(u is not None and u not in names for t in names for u in S.tri[t].nb)

    return links_out(X.triangles) == 2 and links_out(neighborhood(S, X)) == (2 if X.kind == "M" else 3)


def with_triangle(S, X, x, y):
    """The complex S_0 of Section 10.1 and the name of its new triangle E = (p, x, y), which takes the place of X and has one demand on its
    wall xy. The angles of E satisfy (10.1).
    If neither x nor y is one of the convex vertices c_1 and c_2, E(x) can be chosen freely, and we take the angle at c_1. So every angle
    of E is a sum or difference of angles of X, each used at most once, and the numbers do not become long."""
    convex = convex_vertices(S, X)
    at_p = convex.pop(X.p)
    if y.end in convex and x.end not in convex:
        py, pp, px = triangle_with_angles(convex[y.end], at_p)
        shape = pp, px, py
    else:
        shape = triangle_with_angles(at_p, convex.get(x.end) or convex[min(convex)])
    S0, E = S.copy(), new_name()
    for t in X.triangles:
        del S0.tri[t]
    S0.load = Counter({(t, i): m for (t, i), m in S0.load.items() if t not in X.triangles})
    S0.tri[E] = Triangle((X.p, x.end, y.end), (None, y.behind, x.behind), shape)
    S0.load[E, 0] = 1
    for gate in (x, y):
        S0.tri[gate.behind].nb[S.side_to(gate.behind, gate.t)] = E
    return S0, E


# ------------------------------------------------------------------------------------------------------------------------- flips

def flips_of_the_proof(S, d, X):
    """The complexes to which the proof goes from S by one or two flips, as pairs (flips, complex). None of the steps without a flip applies to
    S, and X is a smallest fragment without the root that is not trivial (or None), and X is not rigid. We go through the proof for this S
    and this X instead of a smallest counterexample. It leads to a contradiction, unless a step applies or there is a smaller fragment
    after one of the following flips.

    X is None: any flippable pair (Lemma 11.2; the end of Section 11 shows that there is one).
    X is not an M_j or an inner A: any flippable pair in X (Lemma 6.7); if there is none, the flip of pa if X is an outer A (Lemma 8.3).
    X is an M_j or an inner A: take three critical pairs in X, or all if there are fewer. For a flippable pair, its flip (Lemma 6.7, part
    (C) of Lemma 9.6); for a reflex pair, the flip of the link between q and z_1, if it is possible inside X (Lemma 9.4). If a flippable
    pair is among them, also its flip followed by the flip of another flippable one (Lemma 9.7). The proof of Lemma 9.7 shows that X cannot
    have more than two critical pairs, and it needs only three pairs for this."""
    pairs = critical_pairs(S, d)
    flippable = [pair for pair in pairs if pair.flippable]
    if X is None:
        chosen = flippable[:1]
    else:
        inside = [pair for pair in pairs if pair.t in X.triangles and pair.J in X.triangles]
        if X.inner and X.kind in "MA":
            chosen = inside[:3]
        else:
            chosen = [pair for pair in inside if pair.flippable][:1]
            if not chosen and X.kind == "A":
                chosen = [pair for pair in flippable if pair.t in X.triangles and pair.J == X.pair.J]
    first = None
    for pair in chosen:
        t, u = pair.t, pair.J
        if not pair.flippable:                                                  # the link from p to z lies opposite a in the triangle J
            i = S.tri[u].v.index(pair.a)
            t = S.tri[u].nb[i]
            if t not in X.triangles or not is_junction(S, t) or S.reflex_at(u, i) is not None:
                continue
        S1 = S.copy()
        flip = S1.flip(t, u)
        if pair.flippable and first is None:
            first = pair, flip, S1
        yield [flip], S1.copy()
    if first:
        pair, flip, S1 = first
        for pair2 in chosen:
            if pair2.flippable and pair2.t in S1.tri and pair2.J in S1.tri:
                S2 = S1.copy()
                yield [flip, S2.flip(pair2.t, pair2.J)], S2
