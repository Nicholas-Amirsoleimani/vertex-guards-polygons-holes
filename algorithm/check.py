"""Tests from the definitions of the paper: is this a complex (Definition 2.1), and is this set of vertices good (Definition 2.7)?

construct.py calls check_solution at the end of every step of the recursion. Nothing here knows how a solution was found."""


class Wrong(Exception):
    """A test has failed. The message says which condition is violated."""


def require(condition, message):
    if not condition:
        raise Wrong(message)


# ---------------------------------------------------------------------------------------------------------------------- good sets

def is_hit(S, t, G):
    return not G.isdisjoint(S.tri[t].v)


def is_supported(S, t, G):
    """(S1) a link of t is flippable and the triangle behind it is hit, or (S2) two links of t are reflex at their common vertex and the
    triangles behind both of them are hit."""
    reflex_ends = []
    for i, u in enumerate(S.tri[t].nb):
        if u is not None and is_hit(S, u, G):
            end = S.reflex_at(t, i)
            if end is None or end in reflex_ends:
                return True
            reflex_ends.append(end)
    return False


def check_good(S, d, G):
    """Is G a good set of the complex S with the root d? (Definition 2.7)"""
    require(G <= S.fans().keys(), "a guard does not stand at a vertex")
    for t, T in S.tri.items():
        if t == d or T.nb.count(None) >= 2:
            require(is_hit(S, t, G), f"(G1) the root or the leaf {T.v} is not hit")
        else:
            require(is_hit(S, t, G) or is_supported(S, t, G), f"(G2) the triangle {T.v} is neither hit nor supported")
    for (t, i), m in S.load.items():
        ends = {S.tri[t].v[(i + 1) % 3], S.tri[t].v[(i + 2) % 3]}
        require(m == 0 or not G.isdisjoint(ends), f"(G3) the demand on the wall {ends} is not satisfied")
    for x, m in S.need.items():
        require(m == 0 or x in G, f"(G3) the demand at the vertex {x} is not satisfied")


def flip_allowed(S, d, t):
    """Is the triangle t neither the root nor a leaf, and does it have no wall with a demand?"""
    return t != d and S.tri[t].nb.count(None) <= 1 and not any(S.load[t, i] for i in range(3))


def check_solution(S, d, flips, G):
    """Are these flips allowed, one after the other, and is G then a good set of at most w(S)/3 vertices? This is what Theorem 2.8
    promises for the complex S with the root d. S is changed: afterwards it is the complex after the flips."""
    limit = S.weight() // 3
    for t, u, t2, u2 in flips:
        require(flip_allowed(S, d, t) and flip_allowed(S, d, u), "a flip is not allowed")
        S.flip(t, u, (t2, u2))                                                  # raises an error if the link is not flippable
    require(len(G) <= limit, f"{len(G)} vertices, but only {limit} are allowed")
    check_good(S, d, G)


# ---------------------------------------------------------------------------------------------------------------------- complexes

def boundary_curves(S):
    """The closed curves that are formed by the walls, as lists of vertices."""
    following = {x: S.tri[t].v[(i + 1) % 3] for x, ((t, i), *_) in S.fans().items()}     # the first wall of the fan of x leads there
    curves, left = [], set(following)
    while left:
        x = left.pop()
        curve = [x]
        while (x := following[x]) != curve[0]:
            require(x in left, "the walls do not form closed curves")
            left.remove(x)
            curve.append(x)
        curves.append(curve)
    return curves


def check_complex(S):
    """Is S a complex? (Definition 2.1)"""
    F, L = len(S.tri), S.links()
    for t, T in S.tri.items():
        require(len(set(T.v)) == 3, "a triangle has the same vertex twice, against Lemma 2.5")
        for i, u in enumerate(T.nb):
            if u is not None:
                U = S.tri[u]
                require(u != t and U.nb.count(t) == 1 and T.nb.count(u) == 1, "a side is not glued to exactly one other side")
                j = U.nb.index(t)
                require((T.v[(i + 1) % 3], T.v[(i + 2) % 3]) == (U.v[(j + 2) % 3], U.v[(j + 1) % 3]), "two glued sides have different ends")
    fans = S.fans()
    require(sum(map(len, fans.values())) == 3 * F, "(C2) a fan closes up")
    require(all(S.tri[t].v[i] == x for x, fan in fans.items() for t, i in fan), "a vertex has two fans")
    curves = boundary_curves(S)
    require(len(S.components()) == 1, "(C1) the complex is not connected")
    require(len(fans) - (3 * F - L) + F == 2 - len(curves), "(C1) the surface is not a sphere without some disks")
    for x, fan in fans.items():
        require(S.angle(fan)[0] <= 1, f"(C3) the angle at the vertex {x} is not less than 360 degrees")
    # (C4): the turning of a curve C with m vertices is m * 180 degrees minus the sum of its angles
    other = [C for C in curves if S.angle(c for x in C for c in fans[x])[0] < len(C) + 2]
    require(len(other) <= 1, "(C4) two boundary curves have a turning of more than -360 degrees")
