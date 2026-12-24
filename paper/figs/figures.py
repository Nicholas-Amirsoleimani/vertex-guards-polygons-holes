#!/usr/bin/env python3
"""Draws all figures of the paper and checks what they show.

  python figures.py            check everything, write fig_*.tex beside this file
  python figures.py --check    check only

Points have whole coordinates. Reflex links, convex vertices, flips, overlaps, and sight lines are decided with whole
numbers. Only the sums of angles at different vertices use floating point, with a margin of at least one degree.
"""
import itertools
import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))


# ------------------------------------------------------------------ geometry
def cross(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def direction(a, b):
    return math.degrees(math.atan2(b[1] - a[1], b[0] - a[0]))


def turn(x, u, v):
    """angle at x from the ray xu counterclockwise to the ray xv, in degrees, 0 <= turn < 360"""
    return (direction(x, v) - direction(x, u)) % 360


def segments_cross(a, b, c, d):
    """True if ab and cd have a common point that is interior to both"""
    s = [cross(a, b, c), cross(a, b, d), cross(c, d, a), cross(c, d, b)]
    return s[0] * s[1] < 0 and s[2] * s[3] < 0


def on_segment(a, b, c):
    return (cross(a, b, c) == 0 and min(a[0], b[0]) <= c[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= c[1] <= max(a[1], b[1]))


def touch(a, b, c, d):
    return (segments_cross(a, b, c, d) or on_segment(a, b, c) or on_segment(a, b, d)
            or on_segment(c, d, a) or on_segment(c, d, b))


def disjoint(s, t):
    """True if two counterclockwise triangles have no common interior point (separating side)"""
    for p, q in ((s, t), (t, s)):
        for i in range(3):
            if all(cross(p[i], p[(i + 1) % 3], w) <= 0 for w in q):
                return True
    return False


def inside(poly, q):
    """q in the interior of a simple polygon; q must not lie on the boundary"""
    c = False
    for i in range(len(poly)):
        (x1, y1), (x2, y2) = poly[i - 1], poly[i]
        if (y1 > q[1]) != (y2 > q[1]):
            if x1 + Fr((q[1] - y1) * (x2 - x1), y2 - y1) > q[0]:
                c = not c
    return c


def area2(poly):
    return sum(poly[i - 1][0] * poly[i][1] - poly[i][0] * poly[i - 1][1] for i in range(len(poly)))


def side(a, b):
    return frozenset((a, b))


# ------------------------------------------------------------------ triangles glued along sides
class Complex:
    """pts: name -> point. tris: strings 'a b c'. Either curves = [outer, hole, ...] (lists of names, a whole polygon),
    or walls = list of 'a b' (a detail: every other side that lies in one triangle only is a link that leads out)."""

    def __init__(self, pts, tris, curves=None, walls=(), loaded=()):
        self.p, self.curves = pts, curves
        self.t = []
        for s in tris:
            t = tuple(s.split())
            c = cross(*(pts[v] for v in t))
            assert c != 0, s
            self.t.append(t if c > 0 else (t[0], t[2], t[1]))
        self.sides = {}
        for t in self.t:
            for i in range(3):
                self.sides.setdefault(side(t[i], t[i - 1]), []).append(t)
        if curves:
            self.walls = {side(c[i], c[i - 1]) for c in curves for i in range(len(c))}
        else:
            self.walls = {side(*w.split()) for w in walls}
        self.loaded = {side(*w.split()) for w in loaded}
        assert self.loaded <= self.walls
        self.links = {e: ts for e, ts in self.sides.items() if len(ts) == 2}
        for e, ts in self.sides.items():
            assert len(ts) <= 2 and (len(ts) == 1 or e not in self.walls)
        for s, t in itertools.combinations(self.t, 2):
            assert disjoint(self.xy(s), self.xy(t)), (s, t)
        if curves:
            self.check_polygon()

    def xy(self, names):
        return [self.p[v] for v in names]

    def check_polygon(self):
        cs = [self.xy(c) for c in self.curves]
        assert area2(cs[0]) > 0
        segs = [(c[i - 1], c[i]) for c in cs for i in range(len(c))]
        for (a, b), (c, d) in itertools.combinations(segs, 2):
            assert ({a, b} & {c, d}) or not touch(a, b, c, d)
        for i, c in enumerate(cs[1:]):
            assert all(inside(cs[0], q) for q in c)
            assert not any(inside(o, q) for j, o in enumerate(cs[1:]) if j != i for q in c)
        self.n, self.h = sum(map(len, cs)), len(cs) - 1
        assert len(self.t) == self.n + 2 * self.h - 2 and len(self.links) == self.n + 3 * self.h - 3
        assert sum(area2(self.xy(t)) for t in self.t) == area2(cs[0]) - sum(abs(area2(c)) for c in cs[1:])
        assert all((len(ts) == 1) == (e in self.walls) for e, ts in self.sides.items())
        self.curve = {v: i for i, c in enumerate(self.curves) for v in c}

    def tri(self, s):
        for t in self.t:
            if set(t) == set(s.split()):
                return t
        raise KeyError(s)

    def behind(self, t, e):
        e = side(*e.split()) if isinstance(e, str) else e
        ts = self.links[e]
        return ts[0] if ts[1] == t else ts[1]

    def kind(self, t):
        w = [e for e in (side(t[i], t[i - 1]) for i in range(3)) if e in self.walls]
        return {0: 'junction', 1: 'loaded' if w and w[0] in self.loaded else 'plain'}.get(len(w), 'more walls')

    def apex(self, t):
        w, = [e for e in (side(t[i], t[i - 1]) for i in range(3)) if e in self.walls]
        x, = set(t) - w
        return x

    def angle(self, t, x):
        i = t.index(x)
        return turn(self.p[x], self.p[t[(i + 1) % 3]], self.p[t[(i + 2) % 3]])

    def fan(self, x, ys=None):
        """stretches of triangles of ys around x, each counterclockwise"""
        ts = [t for t in (self.t if ys is None else ys) if x in t]
        first = {t[(t.index(x) + 1) % 3]: t for t in ts}
        last = {t[(t.index(x) + 2) % 3] for t in ts}
        out = []
        for v in [v for v in first if v not in last]:
            run = []
            while v in first:
                run.append(first[v])
                v = first[v][(first[v].index(x) + 2) % 3]
            out.append(run)
        assert sum(map(len, out)) == len(ts), 'closed fan'
        return out

    def alpha(self, x, ys=None):
        """angle at x in the set ys (one stretch) and the sign of angle - 180, which is exact"""
        run, = self.fan(x, ys)
        a, b = run[0][(run[0].index(x) + 1) % 3], run[-1][(run[-1].index(x) + 2) % 3]
        total = sum(self.angle(t, x) for t in run)
        c = cross(self.p[x], self.p[a], self.p[b])
        sign = (c < 0) - (c > 0)
        assert total < 359 and (abs(total - 180) < 1e-6 if sign == 0 else (total > 180) == (sign > 0))
        return total, sign

    def reflex_at(self, e):
        """the end at which the link e is reflex, or None if e is flippable"""
        e = side(*e.split()) if isinstance(e, str) else e
        r = [x for x in e if self.alpha(x, self.links[e])[1] >= 0]
        assert len(r) <= 1
        return r[0] if r else None

    def flip(self, e):
        """the complex after the flip of the flippable link e"""
        x, y = e.split()
        assert self.reflex_at(e) is None
        s, t = self.links[side(x, y)]
        (z,), (w,) = set(s) - {x, y}, set(t) - {x, y}
        rest = [' '.join(u) for u in self.t if u not in (s, t)] + [f'{x} {z} {w}', f'{y} {z} {w}']
        return Complex(self.p, rest, self.curves, [' '.join(a) for a in self.walls], [' '.join(a) for a in self.loaded])

    def parts(self, taken):
        left, out = [t for t in self.t if t not in taken], []
        while left:
            comp, stack = set(), [left[0]]
            while stack:
                t = stack.pop()
                if t in comp:
                    continue
                comp.add(t)
                for ts in self.links.values():
                    if t in ts:
                        stack += [u for u in ts if u not in taken]
            out.append(comp)
            left = [t for t in left if t not in comp]
        return out

    def between(self, xs, ys):
        return [e for e, (s, t) in self.links.items() if (s in xs and t in ys) or (t in xs and s in ys)]

    def data(self, ys=None):
        """F, L, number of demands, w"""
        ys = self.t if ys is None else ys
        f = len(ys)
        lk = sum(1 for s, t in self.links.values() if s in ys and t in ys)
        d = sum(1 for e in self.loaded if self.sides[e][0] in ys)
        return f, lk, d, 2 * f - lk + 1 + d

    def like_smallest(self):
        """what Section 4 says about every triangle and every link of a smallest counterexample"""
        assert all(self.kind(t) != 'more walls' for t in self.t)
        assert all(self.curve[x] != self.curve[y] for x, y in map(tuple, self.links))

    def v(self, z):
        return (sum(1 for t in self.t if self.kind(t) == 'plain' and self.apex(t) == z)
                + sum(1 for e in self.loaded if z in e))

    # good sets
    def supported(self, t, g):
        hit = lambda s: bool(set(s) & g)
        mine = [(e, self.behind(t, e)) for e, ts in self.links.items() if t in ts]
        ends = [(self.reflex_at(e), e, hit(s)) for e, s in mine]
        s1 = any(x is None and h for x, _, h in ends)
        s2 = any(x is not None and x == y and h and k for (x, e, h), (y, f, k) in itertools.combinations(ends, 2))
        return s1, s2


def sees(cx, g, q):
    """exact: the segment from the vertex g to the point q stays in the polygon"""
    a, cs = cx.p[g], [cx.xy(c) for c in cx.curves]
    segs = [(c[i - 1], c[i]) for c in cs for i in range(len(c))]
    if any(segments_cross(a, q, u, v) for u, v in segs):
        return False
    cut = {Fr(0), Fr(1)}
    for v in cx.p.values():
        if v != a and on_segment(a, q, v):
            cut.add(Fr(v[0] - a[0]) / Fr(q[0] - a[0]) if q[0] != a[0] else Fr(v[1] - a[1]) / Fr(q[1] - a[1]))
    for lo, hi in itertools.pairwise(sorted(cut)):
        m = (lo + hi) / 2
        w = (a[0] + m * (q[0] - a[0]), a[1] + m * (q[1] - a[1]))
        if any(on_segment(u, v, w) for u, v in segs):
            continue
        if not inside(cs[0], w) or any(inside(c, w) for c in cs[1:]):
            return False
    return True


# ------------------------------------------------------------------ TikZ
ANCHOR = {0: 'west', 45: 'south west', 90: 'south', 135: 'south east', 180: 'east', 225: 'north east', 270: 'north',
          315: 'north west'}


class Pic:
    def __init__(self, scale):
        self.k, self.dx, self.dy, self.out = scale, 0, 0, []

    def at(self, dx, dy=0):
        self.dx, self.dy = dx, dy
        return self

    def c(self, q):
        x, y = float(q[0]) * self.k + self.dx, float(q[1]) * self.k + self.dy
        return '(%s,%s)' % tuple(('%.3f' % (v + 0.0)).rstrip('0').rstrip('.').replace('-0', '0') if abs(v) < 5e-4
                                 else ('%.3f' % v).rstrip('0').rstrip('.') for v in (x, y))

    def fill(self, qs, style):
        self.out.append(r'\fill[%s] %s -- cycle;' % (style, ' -- '.join(map(self.c, qs))))

    def line(self, qs, style, closed=False):
        self.out.append(r'\draw[%s] %s%s;' % (style, ' -- '.join(map(self.c, qs)), ' -- cycle' if closed else ''))

    def vertices(self, qs, style='vtx'):
        self.out += [r'\node[%s] at %s {};' % (style, self.c(q)) for q in qs]

    def label(self, q, text, where=None, style='lab'):
        """where: None = centered, else the direction (degrees) in which the text stands"""
        a = '' if where is None else ',anchor=' + ANCHOR[where]
        self.out.append(r'\node[%s%s] at %s {%s};' % (style, a, self.c(q), text))

    def in_hole(self, cx, x, a, b, text, d=0.27):
        """label of the vertex x inside the hatched hole that has the sides xa and xb there, d cm away from x"""
        x, a, b = (cx.p[v] for v in (x, a, b))
        w = turn(x, a, b)
        m = math.radians(direction(x, a) + (w / 2 if w < 180 else w / 2 + 180))
        q = (x[0] + d / self.k * math.cos(m), x[1] + d / self.k * math.sin(m))
        self.out.append(r'\node[lab,fill=white,inner sep=0.7pt] at %s {%s};' % (self.c(q), text))

    def arrow(self, x0, x1, y):
        self.out.append(r'\draw[line width=0.6pt,-{Stealth[length=5pt]}] (%.3f,%.3f) -- (%.3f,%.3f);' % (x0, y, x1, y))

    def arc(self, x, u, v, r, style='line width=0.6pt'):
        """arc with radius r cm around x from the direction of u counterclockwise to that of v"""
        a = direction(x, u)
        b = a + turn(x, u, v)
        cx, cy = float(x[0]) * self.k + self.dx, float(x[1]) * self.k + self.dy
        self.out.append(r'\draw[%s] (%.3f,%.3f) arc[start angle=%.2f,end angle=%.2f,radius=%.2f];' % (
            style, cx + r * math.cos(math.radians(a)), cy + r * math.sin(math.radians(a)), a, b, r))

    def complex(self, cx, gray=(), dark=(), holes=(), dots=None):
        for t in gray:
            self.fill(cx.xy(t), 'lightq')
        for t in dark:
            self.fill(cx.xy(t), 'darkq')
        for c in (cx.curves[1:] if cx.curves else holes):
            self.fill(cx.xy(c), 'hole')
        for e in sorted(cx.sides, key=sorted):
            if e not in cx.walls:
                self.line(cx.xy(sorted(e)), 'link')
        if cx.curves:
            for c in cx.curves:
                self.line(cx.xy(c), 'wall', True)
        else:
            for e in sorted(cx.walls, key=sorted):
                self.line(cx.xy(sorted(e)), 'wall')
        for e in sorted(cx.loaded, key=sorted):
            t, = cx.sides[e]
            self.double(cx, t, e)
        used = sorted({v for t in cx.t for v in t}) if dots is None else dots
        self.vertices(cx.xy(used))

    def double(self, cx, t, e, gap=0.075):
        """second line of a loaded wall, outside the triangle t"""
        i = next(i for i in range(3) if side(t[i], t[(i + 1) % 3]) == e)
        a, b = cx.p[t[i]], cx.p[t[(i + 1) % 3]]
        n = math.hypot(b[0] - a[0], b[1] - a[1])
        ox, oy = (b[1] - a[1]) / n * gap / self.k, -(b[0] - a[0]) / n * gap / self.k
        s = min(0.12, 0.12 / (n * self.k))
        q = [(a[0] + f * (b[0] - a[0]) + ox, a[1] + f * (b[1] - a[1]) + oy) for f in (s, 1 - s)]
        self.line(q, 'wall')

    def write(self, name, caption, label):
        body = '\n'.join(self.out)
        text = ('%% computed by figures.py; do not edit\n\\begin{figure}[ht]\n\\centering\n\\begin{tikzpicture}\n%s\n'
                '\\end{tikzpicture}\n\\caption{%s}\\label{%s}\n\\end{figure}\n' % (body, caption, label))
        if '--check' not in sys.argv:
            with open(os.path.join(HERE, name + '.tex'), 'w') as f:
                f.write(text)
        print('ok ', name)


def center(cx, s):
    q = cx.xy(s.split())
    return sum(Fr(x) for x, _ in q) / len(q), sum(Fr(y) for _, y in q) / len(q)


# ------------------------------------------------------------------ 1 a polygon with two holes, 3 a part of it
def example():
    pts = dict(zip('abcdefghijkl', [(0, 0), (12, 0), (14, 7), (7, 10), (-1, 8), (2, 3), (2, 6), (5, 6), (4, 3), (8, 3),
                                    (8, 7), (11, 4)]))
    tris = ['a b i', 'a e f', 'a f i', 'b c l', 'b i j', 'b j l', 'c d k', 'c k l', 'd e g', 'd g h', 'd h k', 'e f g',
            'h i j', 'h j k']
    return Complex(pts, tris, ['a b c d e'.split(), 'f g h i'.split(), 'j k l'.split()])


def fig_polygon():
    cx = example()
    b = (cx.n + cx.h) // 3
    assert (cx.n, cx.h, len(cx.t), b) == (12, 2, 14, 4)
    # no four vertices hit all triangles, five do
    hit_all = lambda k: [g for g in itertools.combinations(cx.p, k) if all(set(t) & set(g) for t in cx.t)]
    assert not hit_all(4) and hit_all(5)
    g = {'a', 'd', 'j', 'k'}
    assert len(g) == b
    miss = [t for t in cx.t if not set(t) & g]
    t1, t2 = cx.tri('e f g'), cx.tri('b c l')
    assert set(miss) == {t1, t2}
    assert cx.supported(t1, g) == (True, False) and cx.supported(t2, g) == (False, True)
    assert cx.reflex_at('b l') == cx.reflex_at('c l') == 'l'
    # exact test of the sight itself on a fine grid of points of the polygon
    count = 0
    for t in cx.t:
        m = 9
        for i in range(m + 1):
            for j in range(m + 1 - i):
                w = (i, j, m - i - j)
                q = tuple(sum(Fr(w[r] * cx.p[t[r]][s], m) for r in range(3)) for s in (0, 1))
                assert any(sees(cx, x, q) for x in g), (t, q)
                count += 1
    assert count == 14 * 55
    P = Pic(0.55)
    P.complex(cx, gray=miss, dots=[v for v in cx.p if v not in g])
    P.vertices(cx.xy(sorted(g)), 'grd')
    P.label(center(cx, 'e f g'), '$t_1$', None, 'slab')
    P.label(center(cx, 'b c l'), '$t_2$', None, 'slab')
    P.write('fig_polygon', r'''A polygon with $n=12$ vertices and $h=2$ holes (hatched), cut into $n+2h-2=14$ triangles by dashed
diagonals. No four vertices hit all $14$ triangles. The $\floor{(n+h)/3}=4$ black vertices hit all but the two gray ones, and these are supported: $t_1$ as in
\textup{(S1)}, $t_2$ as in \textup{(S2)} of Figure~\ref{fig:support}. So guards at the black vertices see the whole polygon''' + '.', 'fig:polygon')


def fig_part():
    cx = example()
    ys = [cx.tri(s) for s in ('b j l', 'b c l', 'c k l', 'c d k', 'd h k', 'h j k', 'h i j', 'b i j', 'd g h')]
    assert len(cx.parts([t for t in cx.t if t not in ys])) == 1
    new = cx.between(ys, [t for t in cx.t if t not in ys])
    assert {''.join(sorted(e)) for e in new} == {'bi', 'dg'}
    outer = 'b c d g h i'.split()
    y = Complex(cx.p, [' '.join(t) for t in ys], [outer, 'j k l'.split()], loaded=['d g'])
    f, lk, dem, w = y.data()
    assert (f, lk, dem, w) == (9, 9, 1, 11) and w == y.n + y.h + dem and (y.n, y.h) == (9, 1)
    turning = lambda c, s: sum(180 - s.alpha(x)[0] for x in c)
    r = [round(turning(c, cx), 6) for c in cx.curves] + [round(turning(c, y), 6) for c in y.curves]
    assert r == [360, -360, -360, 360, -360]
    P = Pic(0.46)
    P.complex(cx, gray=ys)
    P.label((6.5, -1.7), '$S$')
    P.label(((cx.p['d'][0] + cx.p['g'][0]) / 2 + 0.1, (cx.p['d'][1] + cx.p['g'][1]) / 2 + 0.1), '$e$', 135)
    P.arrow(7.05, 7.75, 2.2)
    P.at(7.75)
    P.complex(y, gray=ys)
    P.label((9.5, -1.7), '$Y$')
    P.label(((cx.p['d'][0] + cx.p['g'][0]) / 2, (cx.p['d'][1] + cx.p['g'][1]) / 2 + 0.2), '$e$', 135)
    P.write('fig_part', r'''Left: the complex $S$ of the triangulation in Figure~\ref{fig:polygon}; dashed sides are links, solid sides are walls. The gray
triangles form a connected set $Y$ with two links to the rest of $S$. Right: $Y$ as a complex. These two links, one of them $e$, have become walls; the outer curve of $S$ and one of its hole curves have
merged into the outer curve of $Y$, and $360\dg-360\dg+360\dg=360\dg$ as in Lemma~\ref{lem:parts}. The double line means that $e$ carries a demand. Here $F(Y)=9$, $L(Y)=9$, and
$w(Y)=2\cdot9-9+1+1=11$''' + '.', 'fig:part')


# ------------------------------------------------------------------ 2 supported triangles
def fig_support():
    s1 = Complex(dict(x=(-15, 0), y=(15, 1), z=(-3, 13), g=(3, -14)), ['x y z', 'x y g'], walls=['y z'])
    assert s1.reflex_at('x y') is None
    s2 = Complex(dict(c=(0, 0), a=(12, 14), b=(-12, 14), g=(5, -14), k=(-5, -14)), ['c a b', 'c a g', 'c b k'],
                 walls=['a b', 'c g', 'c k'])
    assert s2.reflex_at('c a') == s2.reflex_at('c b') == 'c'
    # the lines gc and kc meet ab in s and r; g sees a c s, k sees b c r; they overlap because alpha(c) < 360
    s, r = (Fr(-5), Fr(14)), (Fr(5), Fr(14))
    assert cross(s2.p['g'], s2.p['c'], s) == 0 == cross(s2.p['k'], s2.p['c'], r)
    assert s2.p['b'][0] < s[0] < r[0] < s2.p['a'][0] and s2.alpha('c')[0] < 360
    # exact test on a grid: g sees a point of t exactly if it is on the side of a of the line gc or on this line, the same for k
    p1 = Complex(s1.p, ['x y z', 'x y g'], ['x g y z'.split()])
    p2 = Complex(s2.p, ['c a b', 'c a g', 'c b k'], ['c g a b k'.split()])
    m = 12
    for i in range(m + 1):
        for j in range(m + 1 - i):
            q = [tuple(sum(Fr(w * c.p[v][o], m) for w, v in zip((i, j, m - i - j), t)) for o in (0, 1))
                 for c, t in ((p1, 'xyz'), (p2, 'cab'))]
            assert sees(p1, 'g', q[0])
            if q[1] != s2.p['c']:
                right, left = cross(s2.p['g'], s2.p['c'], q[1]) <= 0, cross(s2.p['k'], s2.p['c'], q[1]) >= 0
                assert (sees(p2, 'g', q[1]), sees(p2, 'k', q[1])) == (right, left) and (right or left)
    P = Pic(0.1)
    P.complex(s1, gray=[s1.tri('x y z')], dots=['x', 'y', 'z'])
    for q in ((-9, 5), (-3, 11), (5, 5.5)):
        P.line([s1.p['g'], q], 'sight')
    P.vertices([s1.p['g']], 'grd')
    P.label(s1.p['x'], '$x$', 180)
    P.label(s1.p['y'], '$y$', 0)
    P.label((9, 2.7), '$t$')
    P.label(s1.p['g'], '$g$', 0)
    P.label((0, -21), '(S1)')
    P.at(5.4)
    P.fill([(0, 0), (-5, -14), (5, -14)], 'hole')
    P.complex(s2, gray=[s2.tri('c a b')], dots=['a', 'b', 'c'])
    P.fill([(0, 0), r, s], 'darkq')
    P.line([s2.p['a'], s2.p['b']], 'wall')
    P.line([s2.p['c'], s2.p['a']], 'link')
    P.line([s2.p['c'], s2.p['b']], 'link')
    P.line([s2.p['c'], (Fr(-9, 2), Fr(63, 5))], 'sight')
    P.line([s2.p['c'], (Fr(9, 2), Fr(63, 5))], 'sight')
    P.vertices([s2.p['c'], s2.p['a'], s2.p['b']])
    P.vertices([s2.p['g'], s2.p['k']], 'grd')
    P.label(s2.p['a'], '$a$', 0)
    P.label(s2.p['b'], '$b$', 180)
    P.label((1.6, -0.5), '$c$', 0)
    P.label((0, 9.5), '$t$')
    P.label(s2.p['g'], '$g$', 0)
    P.label(s2.p['k'], "$g'$", 180)
    P.label((0, -21), '(S2)')
    P.write('fig_support', r'''The two ways to support a triangle $t$ (gray) that no guard hits; guards are black, diagonals dashed. \textup{(S1)} The diagonal
$xy$ is flippable, so $g$ sees all of $t$. \textup{(S2)} The diagonals $ca$ and $cb$ are reflex at $c$. The guard $g$ sees the part of $t$ between $ca$ and the line $gc$, and
$g'$ sees the part between $cb$ and the line $g'c$. The angles at $c$ add up to less than $360\dg$, so the two parts overlap (dark)''' + '.', 'fig:support')


# ------------------------------------------------------------------ 4 the flip
def fig_flip():
    a = Complex(dict(x=(1, 14), y=(-1, -12), z=(-15, 2), w=(14, 0)), ['x y z', 'x y w'])
    assert a.reflex_at('x y') is None
    b = a.flip('x y')
    assert {frozenset(t) for t in b.t} == {frozenset('xzw'), frozenset('yzw')}
    for v in 'xyzw':
        assert abs(a.alpha(v)[0] - b.alpha(v)[0]) < 1e-9
    r = Complex(dict(x=(0, 0), y=(1, 14), z=(-15, -9), w=(14, -10)), ['x y z', 'x y w'])
    assert r.reflex_at('x y') == 'x' and r.alpha('x')[0] > 181
    P = Pic(0.1)
    for cx, dx in ((a, 0), (b, 4.9), (r, 10.1)):
        P.at(dx)
        P.complex(cx)
        P.label(cx.p['z'], '$z$', 180)
        P.label(cx.p['w'], "$z'$", 0)
        P.label(cx.p['y'], '$y$', 270 if cx is not r else 90)
        P.label((cx.p['x'][0], cx.p['x'][1] - (0.5 if cx is r else 0)), '$x$', 90 if cx is not r else 270)
    P.label((-2.9, 4.2), '$t$')
    P.label((3.1, 4.2), "$t'$")
    P.arc(r.p['x'], r.p['w'], r.p['z'], 0.25)
    P.at(0)
    P.label(center(a, 'x y z'), '$t$')
    P.label(center(a, 'x y w'), "$t'$")
    P.arrow(2.1, 2.8, 0.1)
    P.write('fig_flip', r'''Left and middle: the flip of a flippable link $xy$. The four outer sides and the four angles of the quadrilateral stay the same.
Right: a link $xy$ that is reflex at $x$; the two angles at $x$ have a sum of at least $180\dg$''' + '.', 'fig:flip')


# ------------------------------------------------------------------ 5 critical pairs
def fig_critical():
    pts = dict(z=(2, 0), a=(-8, 15), b=(12, 16), p=(-20, -1), q=(22, 3), z1=(-3, -11), z2=(7, -11), p1=(-28, -10),
               p2=(-18, -13))
    cx = Complex(pts, ['z a b', 'z a p', 'z b q'], walls=['a b'])
    t, j = cx.tri('z a b'), cx.tri('z a p')
    assert cx.kind(t) == 'plain' and cx.apex(t) == 'z' and cx.kind(j) == 'junction'
    assert cx.reflex_at('z a') is None and len(cx.fan('z')) == 1 and cx.alpha('z')[0] < 300
    f = cx.flip('z a')
    v, n = f.tri('p a b'), f.tri('p b z')
    assert f.kind(v) == 'plain' and f.apex(v) == 'p' and f.kind(n) == 'junction'
    hz, hp = ['z', 'z1', 'z2'], ['p', 'p1', 'p2']

    def holes_free(c, hs):
        for h in hs:
            q = c.xy(h)
            q = q if cross(*q) > 0 else q[::-1]
            assert all(disjoint(q, c.xy(s)) for s in c.t)
    holes_free(cx, (hz, hp))
    holes_free(f, (hz, hp))
    pr = dict(z=(0, 8), a=(-15, 16), b=(15, 15), p=(-19, -5), q=(21, -5), z1=(-5, -7), z2=(5, -7), p1=(-26, -13),
              p2=(-16, -17))
    r = Complex(pr, ['z a b', 'z a p', 'z b q'], walls=['a b', 'b q'])
    assert r.reflex_at('z a') == r.reflex_at('z b') == 'z' and r.kind(r.tri('z b q')) == 'plain'
    assert r.kind(r.tri('z a p')) == 'junction'
    assert min(r.alpha('z', r.links[side('z', s)])[0] for s in 'ab') > 181 and r.alpha('z')[0] < 330
    holes_free(r, (hz, hp))
    P = Pic(0.094)

    def names(c, at):
        for x, w in at:
            P.label(c.p[x], '$%s$' % x, w)
    for c, dx, tags in ((cx, 0, {'z a b': '$t$', 'z a p': '$J$', 'z b q': "$t'$"}),
                        (f, 5.55, {'p a b': '$V$', 'p b z': '$N$', 'z b q': "$t'$"}),
                        (r, 11.1, {'z a b': '$t$', 'z a p': '$J$', 'z b q': "$t'$"})):
        P.at(dx)
        keys = list(tags)
        P.complex(c, gray=[c.tri(keys[0])], dark=[c.tri(keys[1])], holes=(hz, hp), dots=['a', 'b', 'p', 'z'])
        for h in (hz, hp):
            P.line([c.p[h[1]], c.p[h[0]], c.p[h[2]]], 'wall')
        P.vertices(c.xy('abpz'))
        for s, text in tags.items():
            q = center(c, s)
            if s == 'p a b':
                q = (q[0] - 1.2, q[1] + 1.6)
            if s == 'z a b' and c is r:
                q = (q[0], q[1] + 0.8)
            P.label(q, text)
        names(c, [('a', 90), ('b', 90), ('p', 180)])
        P.label((c.p['z'][0] + 1.4, c.p['z'][1] - 1.0) if c is not r else (6.0, 1.2), '$z$', 0 if c is not r else None)
    P.arc(pr['z'], pr['b'], pr['p'], 0.30)
    P.arc(pr['z'], pr['q'], pr['a'], 0.40)
    for dx, s in ((0, '(a)'), (5.55, '(b)'), (11.1, '(c)')):
        P.at(dx).label((0, -21), s)
    P.at(0)
    P.arrow(2.35, 2.95, 0.75)
    P.write('fig_critical', r'''Critical pairs $(t,J)$ with target $p$. The solid line $ab$ is the wall of $t$; the vertices $z$ and $p$ lie on two other
boundary curves, here on holes (hatched). \textup{(a)} A flippable pair. \textup{(b)} The flip of $za$ gives the plain triangle $V$ with apex $p$ and the junction $N$.
\textup{(c)} A reflex pair: both links $za$ and $zb$ of $t$ are reflex at $z$, and $t'$ is not a junction''' + '.', 'fig:critical')


# ------------------------------------------------------------------ 6 a hub
def fig_hub():
    pts = dict(z=(0, 0), h1=(8, -13), h2=(-8, -13), w0=(40, -2), w1=(34, 20), w2=(3, 40), w3=(-15, 35), w4=(-33, 21),
               w5=(-40, -2), c2=(-22, -30), c1=(22, -30), q1=(9, 15), q2=(21, 20), q3=(11, 28))
    tris = ['c1 c2 h1', 'c1 h1 w0', 'c2 h1 h2', 'c2 h2 w5', 'h1 w0 z', 'h2 w5 z', 'q1 q2 w1', 'q1 q3 w2', 'q1 w1 z',
            'q1 w2 z', 'q2 q3 w1', 'q3 w1 w2', 'w0 w1 z', 'w2 w3 z', 'w3 w4 z', 'w4 w5 z']
    cx = Complex(pts, tris, ['w0 w1 w2 w3 w4 w5 c2 c1'.split(), 'z h1 h2'.split(), 'q1 q2 q3'.split()], loaded=['w3 w4'])
    cx.like_smallest()
    ts = [cx.tri(s) for s in ('z w0 w1', 'z w2 w3', 'z w4 w5')]
    assert cx.v('z') == 3 and all(cx.kind(t) == 'plain' and cx.apex(t) == 'z' for t in ts)
    run, = cx.fan('z')
    i = [run.index(t) for t in ts]
    assert i[0] > 0 and i[-1] < len(run) - 1 and all(b - a > 1 for a, b in itertools.pairwise(i))
    parts = cx.parts(ts)
    assert len(parts) == 3
    m1 = next(p for p in parts if cx.tri('q1 w1 z') in p)
    m2 = next(p for p in parts if p == {cx.tri('w3 w4 z')})
    q = next(p for p in parts if cx.tri('h1 w0 z') in p and cx.tri('h2 w5 z') in p)
    for p in parts:
        e = cx.between(p, ts)
        assert len(e) == 2 and all('z' in x for x in e)
    assert [cx.data(p)[3] % 3 for p in (m1, m2, q)] == [1, 1, 2] and cx.data(m2)[3] == 4 and cx.data()[3] % 3 == 2
    assert len({cx.curve[x] for t in ts for x in t if x != 'z'}) == 1 and cx.curve['z'] != cx.curve['w0']
    P = Pic(0.085)
    P.complex(cx, gray=sorted(m1 | m2 | q))
    for s, text in (('z w0 w1', '$s_1$'), ('z w2 w3', '$s_2$'), ('z w4 w5', '$s_3$')):
        P.label(center(cx, s), text)
    P.label((19, 31), '$M_1$', 45)
    P.label((-25, 29), '$M_2$', 135)
    P.label((0, -30), '$Q$', 270)
    P.in_hole(cx, 'z', 'h1', 'h2', '$z$', 0.32)
    P.write('fig_hub', r'''A hub $z$ with $v(z)=3$, drawn in a polygon with two holes. If the plain triangles $s_1,s_2,s_3$ (white) are taken out, the three gray components
$M_1$, $M_2$, $Q$ remain. Each of them has exactly two links to the $s_i$, and these end at $z$. The component $M_2$ is a single triangle with a loaded wall (double line)''' + '.', 'fig:hub')


# ------------------------------------------------------------------ 7 the target of a reflex pair
def fig_target():
    pts = dict(a=(-7, 38), u=(-42, 25), v=(-44, 0), m1=(-28, -27), m2=(17, -35), m3=(56, -10), b=(58, 34), p=(0, 0),
               k1=(-13, -6), k2=(-12, -19), k3=(1, -17), z=(20, 24), g2=(24, 3), g1=(33, 5), q1=(-10, 13), q2=(-25, 22),
               q3=(-13, 29))
    tris = ['a b z', 'a p q1', 'a p z', 'a q1 q3', 'a q2 q3', 'a q2 u', 'b m3 z', 'g1 g2 m3', 'g1 m3 z', 'g2 m2 m3',
            'g2 m2 z', 'k1 k2 m1', 'k1 m1 v', 'k1 p v', 'k2 k3 m1', 'k3 m1 m2', 'k3 m2 p', 'm2 p z', 'p q1 u', 'p u v',
            'q1 q2 u']
    cx = Complex(pts, tris, ['a u v m1 m2 m3 b'.split(), 'p k1 k2 k3'.split(), 'z g2 g1'.split(), 'q1 q2 q3'.split()])
    cx.like_smallest()
    t, j, t1, tt = (cx.tri(s) for s in ('z a b', 'z a p', 'p u v', 'z b m3'))
    assert cx.kind(t) == 'plain' and cx.apex(t) == 'z' and cx.reflex_at('z a') == cx.reflex_at('z b') == 'z'
    assert cx.kind(j) == 'junction' and cx.kind(tt) == 'plain' and len({cx.curve[x] for x in 'zap'}) == 3
    assert cx.v('p') == 1 and cx.apex(t1) == 'p' and cx.kind(cx.behind(j, 'z p')) == 'junction'
    parts = cx.parts([t1, j, t])
    assert len(parts) == 2
    a = next(p for p in parts if cx.behind(j, 'p a') in p)
    zo = next(p for p in parts if cx.behind(j, 'p z') in p)
    run, = cx.fan('p')
    assert a is not zo and tt in zo and run[0] in zo and run[-1] in zo and {run.index(t1), run.index(j)}.isdisjoint({0, len(run) - 1})
    for p in parts:
        e = cx.between(p, [t1, j])
        assert len(e) == 2 and all('p' in x for x in e)
    zz = zo | {j, t}
    for p in (a, zz):
        e = cx.between(p, [s for s in cx.t if s not in p])
        assert len(e) == 2 and side('p', 'a') in e and all('p' in x for x in e)
    assert (cx.data(a)[3] % 3, cx.data(zz)[3] % 3, cx.data()[3] % 3) == (1, 0, 2)
    P = Pic(0.08)
    P.complex(cx, gray=sorted(a | zo), dark=[j, t])
    P.label(center(cx, 'z a p'), '$J$')
    P.label(center(cx, 'z a b'), '$t$')
    P.label(center(cx, 'z b m3'), "$t'$")
    P.label(center(cx, 'p u v'), '$s_1$')
    P.label((-24, 32), '$A$', 135)
    P.label((-6, -31), r'$\Zo$', 270)
    P.label((0.8, -0.3), '$p$', 0)
    P.label(pts['a'], '$a$', 90)
    P.label(pts['b'], '$b$', 90)
    P.label((17.3, 17), '$z$')
    P.write('fig_target', r'''A reflex pair $(t,J)$ (dark) whose target $p$ is the apex of one plain triangle, $s_1$, drawn in a polygon with three holes. If $s_1$, $J$,
and $t$ are taken out, the two gray components $A$ and $\Zo$ remain. Each of them has exactly two links to $s_1$ and $J$, and these end at $p$. The set $Z$ consists of $\Zo$, $J$, and $t$. Here $A$ is
inner and $Z$ is outer''' + '.', 'fig:target')


# ------------------------------------------------------------------ 8 trivial fragments
def fig_trivial():
    hub = ['u', 'k1', 'k2']
    one = Complex(dict(u=(0, 0), c1=(16, 11), c2=(-16, 11), x1=(19, -16), x2=(-19, -16), k1=(-7, -10), k2=(7, -10)),
                  ['u c1 c2', 'u c1 x1', 'u c2 x2'], walls=['c1 c2', 'c1 x1', 'c2 x2'], loaded=['c1 c2'])
    two = Complex(dict(u=(0, 0), c1=(16, 13), c2=(-9, 9), x1=(17, -20), x2=(-26, 9), k1=(-9, -8), k2=(4, -11)),
                  ['u c1 c2', 'u c1 x1', 'u c2 x2'], walls=['c1 c2', 'c1 x1', 'c2 x2'], loaded=['c1 c2'])
    assert one.reflex_at('u c1') == one.reflex_at('u c2') == 'u' and one.alpha('c1')[1] < 0 and one.alpha('c2')[1] < 0
    assert two.reflex_at('u c1') == 'u' and two.reflex_at('u c2') == 'c2' and two.alpha('c1')[1] < 0
    for c in (one, two):
        assert c.kind(c.tri('u c1 c2')) == 'loaded'
        assert all(c.kind(c.tri(s)) == 'plain' and c.apex(c.tri(s)) == 'u' for s in ('u c1 x1', 'u c2 x2'))
        assert min(abs(c.alpha(v, c.links[e])[0] - 180) for e in c.links for v in e) > 2
        q = c.xy(hub)
        assert all(disjoint(q if cross(*q) > 0 else q[::-1], c.xy(t)) for t in c.t)

    def charge(c, v):   # 2 - u(v) - l(v), from the three triangles alone; both plain ones count
        u = sum(1 for e, ts in c.links.items() for t in ts if c.kind(t) == 'plain' and c.reflex_at(e) == v)
        return 2 - u - sum(1 for e in c.loaded if v in e)
    assert [charge(one, v) for v in ('c1', 'c2')] == [1, 1]
    assert [charge(two, v) for v in ('c1', 'c2', 'u')] == [1, 0, 1]
    P = Pic(0.095)
    for c, dx, tag in ((one, 0, '(i)'), (two, 6.4, '(ii)')):
        P.at(dx)
        P.complex(c, dark=[c.tri('u c1 c2')], holes=[hub], dots=['u', 'c1', 'c2', 'x1', 'x2'])
        P.line([c.p['k1'], c.p['u'], c.p['k2']], 'wall')
        P.vertices([c.p['u']])
        P.label(center(c, 'u c1 c2'), '$E_0$')
        P.label(center(c, 'u c1 x1'), '$g_1$')
        P.label(center(c, 'u c2 x2') if c is one else (-14.3, 7), '$g_2$', None, 'lab' if c is one else 'slab')
        P.in_hole(c, 'u', 'k1', 'k2', '$u$', 0.36)
        P.label(c.p['c1'], '$c_1$: $1$', 0)
        if c is one:
            P.label(c.p['c2'], '$c_2$: $1$', 180)
            P.arc(c.p['u'], c.p['x1'], c.p['c2'], 0.30)
            P.arc(c.p['u'], c.p['c1'], c.p['x2'], 0.38)
        else:
            P.label((c.p['c2'][0], c.p['c2'][1] + 0.8), '$c_2$: $0$', 90)
            P.arc(c.p['u'], c.p['x1'], c.p['c2'], 0.30)
            P.arc(c.p['c2'], c.p['x2'], c.p['c1'], 0.24)
        P.label((0, -18), tag)
    P.write('fig_trivial', r'''Two possibilities in Lemma~\ref{lem:pay} for a trivial fragment $E_0$ (dark) with center $u$ and a convex vertex $c_1$. The double line is its loaded
wall, arcs show angles of at least $180\dg$, and the numbers are the charges of $c_1$ and $c_2$. \textup{(i)} Both links of $E_0$ are reflex at $u$, and $c_2$ has the charge~$1$, too.
\textup{(ii)} The link $uc_2$ is reflex at $c_2$. Then $c_2$ has the charge~$0$, but only one link of $E_0$ is reflex at $u$''' + '.', 'fig:trivial')


# ------------------------------------------------------------------ 9 a critical pair beside an exceptional wall
def fig_wallcase():
    def make(pts, more, walls, loaded):
        c = Complex(pts, ['z a b', 'z a q', 'q a u', 'q u o'] + more, walls=['a b', 'a u', 'u o'] + walls, loaded=['a u'] + loaded)
        t, j, e, g = (c.tri(x) for x in ('z a b', 'z a q', 'q a u', 'q u o'))
        assert c.kind(t) == 'plain' and c.apex(t) == 'z' and c.kind(j) == 'junction' and c.kind(e) == 'loaded'
        assert c.kind(g) == 'plain' and c.apex(g) == 'q'
        for h in ('z z1 z2', 'q q1 q2'):
            k = c.xy(h.split())
            assert all(disjoint(k if cross(*k) > 0 else k[::-1], c.xy(x)) for x in c.t)
        assert all(min(abs(c.alpha(v, c.links[x])[0] - 180) for v in x) > 1.5 for x in c.links)
        return c
    # a flippable pair with a and u convex: case (D) in the proof of Lemma 9.6
    fl = make(dict(q=(0, 0), z=(17, -8), a=(3, 16), b=(27, -3), u=(-18, 1), o=(-2, -17), z1=(12, -19), z2=(21, -19),
                   q1=(0, -12), q2=(12, -8)), [], [], [])
    assert fl.reflex_at('z a') is None and fl.reflex_at('q a') == fl.reflex_at('q u') == 'q'
    assert fl.alpha('a')[1] < 0 and fl.alpha('u')[1] < 0
    after = fl.flip('z a')
    v, e = after.tri('q a b'), after.tri('q a u')
    assert after.kind(v) == 'plain' and after.apex(v) == 'q' and after.reflex_at('q a') == 'q'
    run, = after.fan('q')
    assert run.index(v) + 1 == run.index(e) == run.index(after.tri('q u o')) - 1
    # a reflex pair that is not counted: case (A)
    re = make(dict(q=(0, 0), z=(12, 0), a=(-3, 16), b=(38, -1), u=(-9, 11), o=(-21, 9), c=(28, -18), w=(3, -20),
                   z1=(9, -12), z2=(21, -12), q1=(-12, -4), q2=(-5, -13)), ['z b c', 'q z w'], ['b c'], ['b c'])
    assert re.reflex_at('z a') == re.reflex_at('z b') == 'z' and re.reflex_at('q z') == 'q' and re.reflex_at('q u') == 'u'
    assert re.kind(re.tri('q z w')) == 'junction' and re.kind(re.tri('z b c')) == 'loaded'
    assert re.alpha('a')[1] < 0 and re.alpha('b')[1] < 0
    assert max(re.alpha(x)[0] for x in 'zqu') < 340
    P = Pic(0.105)
    tags = {'z a b': '$t_1$', 'z a q': '$J_1$', 'q a u': '$E_1$', 'q u o': '$g_1$'}
    for c, dx, more in ((fl, 0, {}), (re, 7.0, {'q z w': '$J_2$', 'z b c': "$t_1'$"})):
        P.at(dx)
        P.complex(c, gray=[c.tri('z a b'), c.tri('z a q')], dark=[c.tri('q a u')], holes=(['z', 'z1', 'z2'], ['q', 'q1', 'q2']), dots=[])
        for h in ('z z1 z2', 'q q1 q2'):
            x, y1, y2 = h.split()
            P.line([c.p[y1], c.p[x], c.p[y2]], 'wall')
        P.vertices(c.xy(v for v in c.p if v not in ('z1', 'z2', 'q1', 'q2')))
        for s, text in {**tags, **more}.items():
            P.label(center(c, s) if (c, s) != (re, 'q u o') else (-11.2, 6.8), text)
    P.at(0)
    for x, text, w in (('a', '$a_1$', 90), ('b', '$b_1$', 0), ('u', '$u_1$', 180), ('z', '$z_1$', 0)):
        P.label(fl.p[x], text, w)
    P.in_hole(fl, 'q', 'q1', 'q2', '$q$', 0.42)
    P.arc(fl.p['q'], fl.p['z'], fl.p['u'], 0.30)
    P.arc(fl.p['q'], fl.p['a'], fl.p['o'], 0.40)
    P.label((3, -25), '(a)')
    P.at(7.0)
    for x, text, w in (('a', '$a_1$', 90), ('b', '$b_1$', 0), ('u', '$u_1$', 135)):
        P.label(re.p[x], text, w)
    P.in_hole(re, 'q', 'q1', 'q2', '$q$', 0.36)
    P.in_hole(re, 'z', 'z1', 'z2', '$z_1$', 0.56)
    P.arc(re.p['q'], re.p['w'], re.p['a'], 0.30)
    P.arc(re.p['z'], re.p['b'], re.p['q'], 0.30)
    P.arc(re.p['z'], re.p['c'], re.p['a'], 0.40)
    P.label((3, -25), '(b)')
    P.write('fig_wallcase', r'''Case \be{}: the critical pair $(t_1,J_1)$ (light gray) has the target $q$, and the exceptional wall $a_1u_1$ (double line) belongs to the
neighbor $E_1$ of $J_1$. The triangle $g_1$ is plain with apex $q$. Arcs show angles of at least $180\dg$. \textup{(a)} A flippable pair with $a_1$ and $u_1$ convex; the links $qa_1$ and $qu_1$ are reflex at
$q$. \textup{(b)} A reflex pair; the triangle $J_2$ behind $qz_1$ is a junction, and $qz_1$ is reflex at $q$. In \textup{(b)}, $t_1'$ is loaded, too''' + '.', 'fig:wallcase')


# ------------------------------------------------------------------ 10, 11 a rigid fragment, and one triangle in its place
XPTS = dict(p=(0, 0), x=(12, 17), s=(21, 27), c1=(34, 38), c2=(-34, 38), r=(-21, 27), y=(-12, 17), q1=(0, 15), q2=(7, 23),
            q3=(0, 31), q4=(-7, 23))
XTRI = ['p x q1', 'q1 q2 x', 'x s q2', 'q2 q3 s', 's c1 q3', 'c1 c2 q3', 'c2 r q3', 'q3 q4 r', 'r y q4', 'q4 q1 y', 'y p q1']


def check_rigid(cx, xs, at):
    """X has weight 1 mod 3, exactly the convex vertices p, c1, c2, whose angles fit into one triangle, and (R2);
    Proposition 5.3 for the vertices of X except p, and Lemma 6.5(b): exactly one exception, here the vertex q1"""
    rest = [t for t in cx.t if t not in xs]
    assert cx.data(xs)[3] == 13
    apex = {t: cx.apex(t) for t in xs if cx.kind(t) == 'plain'}
    v = {u: list(apex.values()).count(u) for u in XPTS}
    ends = {u for e in cx.loaded for u in e}
    assert ends == {'c1', 'c2'} and all(v[u] == 0 for u in ends) and v['p'] == 0 and v['q3'] == 2
    assert [u for u in XPTS if u != 'p' and u not in ends and v[u] == 0] == ['q1']
    assert all(apex.get(a, 1) != apex.get(b, 2) for a, b in cx.links.values() if a in xs and b in xs)
    e0 = cx.tri('c1 c2 q3')
    assert all(apex[cx.behind(e0, e)] == 'q3' for e in ('c1 q3', 'c2 q3'))
    assert {v for v in XPTS if cx.alpha(v, xs)[1] < 0} == {'p', 'c1', 'c2'}
    total = sum(cx.alpha(v, xs)[0] for v in ('p', 'c1', 'c2'))
    assert total < 179
    for v in at:
        inner = [t for t in xs if set(t) >= {'p', v}]
        outer = [t for t in rest if v in t]
        assert len(inner) == 1 and cx.alpha(v, outer + inner)[1] < 0 and cx.alpha(v, outer + inner)[0] < 178
        assert abs(cx.alpha(v)[0] - cx.alpha(v, outer)[0] - cx.alpha(v, xs)[0]) < 1e-6
    return total


def fig_gate():
    pts = dict(XPTS, x1=(31, 5), z=(-30, 7), b=(-46, 9), k1=(-7, -10), k2=(7, -10), z1=(-36, -5), z2=(-25, -6))
    cx = Complex(pts, XTRI + ['p x x1', 'z y p', 'z y b'],
                 walls=['c1 c2', 'x s', 's c1', 'c2 r', 'r y', 'q1 q2', 'q2 q3', 'q3 q4', 'q1 q4', 'x x1', 'y b'], loaded=['c1 c2'])
    xs = [cx.tri(s) for s in XTRI]
    check_rigid(cx, xs, 'xy')
    t, j = cx.tri('z y b'), cx.tri('z y p')
    assert cx.kind(t) == 'plain' and cx.apex(t) == 'z' and cx.kind(j) == 'junction' and cx.reflex_at('z y') == 'z'
    assert cx.apex(cx.tri('p x x1')) == 'p' and len(cx.between(xs, [s for s in cx.t if s not in xs])) == 2
    for h in ('p k1 k2', 'z z1 z2'):
        k = cx.xy(h.split())
        assert all(disjoint(k if cross(*k) > 0 else k[::-1], cx.xy(s)) for s in cx.t)
    P = Pic(0.088)
    ends = [cx.tri('p q1 x'), cx.tri('p q1 y')]
    P.complex(cx, gray=xs, dark=ends, holes=(['p', 'k1', 'k2'], ['z', 'z1', 'z2'], ['q1', 'q2', 'q3', 'q4']))
    for a, b, c in ('k1 p k2'.split(), 'z1 z z2'.split()):
        P.line([pts[a], pts[b], pts[c]], 'wall')
    P.vertices([pts['p'], pts['z']])
    P.arc(pts['x'], pts['q1'], pts['x1'], 0.36)
    P.arc(pts['y'], pts['b'], pts['q1'], 0.36)
    P.in_hole(cx, 'p', 'k1', 'k2', '$p$', 0.34)
    P.label((13.2, 18), '$x$', 0)
    P.label((-13.2, 18), '$y=a$', 180)
    P.label(pts['c1'], '$c_1$', 0)
    P.label(pts['c2'], '$c_2$', 180)
    P.label((-31, 5), '$z$', 180)
    P.label(pts['b'], '$b$', 180)
    P.label((3.6, 11.6), '$E_x$')
    P.label((-3.6, 11.6), '$E_y$')
    P.label((17, 6), '$R_x$')
    P.label((-16.5, 7), '$J$')
    P.label((-29.7, 10.6), '$t$', None, 'slab')
    P.label((-28.2, 32), '$X$', 225)
    P.write('fig_gate', r'''A rigid fragment $X$ (gray), here an inner $A$ with $y=a$. Only $p$, $c_1$, and $c_2$ are convex in $X$; the wall $c_1c_2$ is loaded. The arcs show the angles
in \eqref{eq:gate}: at $x$ the angle of $R_x$ and $E_x$, at $a$ that of $t$, $J$, and $E_y$. Both are less than $180\dg$''' + '.', 'fig:gate')


def fig_replace():
    pts = dict(XPTS, y1=(-32, 6), m2=(-22, -20), m1=(22, -20), x1=(32, 6), h1=(7, -9), h2=(-7, -9))
    rt = ['h1 h2 m2', 'h1 m1 m2', 'h1 m1 x1', 'h1 p x1', 'h2 m2 y1', 'h2 p y1', 'p x x1', 'p y y1']
    s = Complex(pts, XTRI + rt, ['x s c1 c2 r y y1 m2 m1 x1'.split(), 'p h1 h2'.split(), 'q1 q2 q3 q4'.split()], loaded=['c1 c2'])
    s.like_smallest()
    xs = [s.tri(t) for t in XTRI]
    total = check_rigid(s, xs, 'xy')
    r = [t for t in s.t if t not in xs]
    e = s.between(xs, r)
    assert len(e) == 2 and set(e) == {side('p', 'x'), side('p', 'y')}
    assert s.v('p') == 2 and all(s.apex(s.tri(t)) == 'p' for t in ('p x x1', 'p y y1'))
    s0 = Complex({v: q for v, q in pts.items() if v not in 's c1 c2 r q1 q2 q3 q4'.split()}, rt + ['p x y'],
                 ['x y y1 m2 m1 x1'.split(), 'p h1 h2'.split()], loaded=['x y'])
    tri = s0.tri('p x y')
    k, m = (s.data()[3] - 2) // 3, (s.data(xs)[3] - 1) // 3
    assert s.data()[3] == 3 * k + 2 == 20 and s.data(xs)[3] == 3 * m + 1 == 13 and s0.data()[3] == 3 * (k - m + 1) + 2 == 11
    assert abs(s0.angle(tri, 'p') - s.alpha('p', xs)[0]) < 1e-9
    assert s0.angle(tri, 'x') + s0.angle(tri, 'y') > s.alpha('c1', xs)[0] + s.alpha('c2', xs)[0] + 1 and total < 179
    P = Pic(0.085)
    for c, dx in ((s, 0), (s0, 7.4)):
        P.at(dx)
        P.complex(c, gray=xs if c is s else [tri])
        P.in_hole(c, 'p', 'h1', 'h2', '$p$', 0.32)
        P.label((13, 17.5), '$x$', 0)
        P.label((-13, 17.5), '$y$', 180)
        P.label(center(c, 'p x x1'), '$R_x$')
        P.label(center(c, 'p y y1'), '$R_y$')
        P.label((0, -20), '$S$' if c is s else '$S_0$', 270)
        if c is s:
            P.label(pts['c1'], '$c_1$', 0)
            P.label(pts['c2'], '$c_2$', 180)
            P.label((-28.2, 32), '$X$', 225)
        else:
            P.label((0, 11.5), '$E$')
    P.at(0)
    P.arrow(3.35, 4.05, 1.7)
    P.write('fig_replace', r'''The triangle $E$ takes the place of the rigid fragment $X$ (gray), here an $M_j$. The angles of $X$ at its three convex vertices $p$, $c_1$, and $c_2$ have a
sum of at most $180\dg$, so they fit into $E$. The wall $xy$ of $E$ is loaded. In this example, $w(S)=20$, $w(X)=13$, and $w(S_0)=11$, so $k=6$ and $m=4$''' + '.', 'fig:replace')


if __name__ == '__main__':
    fig_polygon()
    fig_support()
    fig_part()
    fig_flip()
    fig_critical()
    fig_hub()
    fig_target()
    fig_trivial()
    fig_wallcase()
    fig_gate()
    fig_replace()
