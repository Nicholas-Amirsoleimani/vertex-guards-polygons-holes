"""Random polygons with holes for the tests and for the timing, as lists of closed polygons with whole coordinates, the outer one first."""
from polygon import crossing, encloses, on_segment, turn


def edges(curve):
    return list(zip(curve, curve[1:] + curve[:1]))


def meet(a, b, c, d):
    """Do the closed segments ab and cd have a common point?"""
    return crossing(a, b, c, d) or on_segment(a, b, c) or on_segment(a, b, d) or on_segment(c, d, a) or on_segment(c, d, b)


def simple_polygon(rng, m, x, y, size):
    """m random points in a square, joined to a simple closed polygon by undoing crossings; None if this takes too long"""
    curve = list(dict.fromkeys((rng.randint(x, x + size), rng.randint(y, y + size)) for _ in range(m)))
    if len(curve) < m:
        return None
    for _ in range(20 * m):
        side = edges(curve)
        bad = [(i, j) for i in range(m) for j in range(i + 2, m) if (j + 1) % m != i and meet(*side[i], *side[j])]
        if not bad:
            flat = any(on_segment(curve[i - 1], curve[i], curve[(i + 1) % m]) or on_segment(curve[i], curve[(i + 1) % m], curve[i - 1])
                       for i in range(m))
            return None if flat else curve
        i, j = rng.choice(bad)
        curve[i + 1:j + 1] = reversed(curve[i + 1:j + 1])
    return None


def fits(curve, polygon):
    """Can this closed polygon be one more hole?"""
    if not encloses(polygon[0], curve[0]) or any(encloses(hole, curve[0]) or encloses(curve, hole[0]) for hole in polygon[1:]):
        return False
    return not any(meet(*e, *f) for e in edges(curve) for other in polygon for f in edges(other))


def random_polygon(rng, outer, holes, box=1000):
    """`outer`: number of vertices of the outer polygon; holes: list of the numbers of vertices of the holes. The holes are placed one after
    the other at random, smaller ones if there is no room."""
    while True:
        first = simple_polygon(rng, outer, 0, 0, box)
        if first is None:
            continue
        if sum(a[0] * b[1] - a[1] * b[0] for a, b in edges(first)) < 0:
            first.reverse()
        polygon = [first]
        size = box // 2
        for m in holes:
            for _ in range(400):
                s = rng.randint(max(6, size // 4), size)
                hole = simple_polygon(rng, m, rng.randint(0, box - s), rng.randint(0, box - s), s)
                if hole and fits(hole, polygon):
                    polygon.append(hole)
                    break
                size = max(8, size * 49 // 50)
            else:
                break
        if len(polygon) == len(holes) + 1:
            return polygon


def random_triangles(rng, h, box=1000):
    """A large triangle with h triangular holes that lie close to each other: every hole joins a random point to two of its nearest neighbors.
    So n = 3h + 3, and most triangles of a triangulation have three links."""
    polygon = [[(-2 * box, -box), (3 * box, -box), (box // 2, 4 * box)]]
    points = [(rng.randint(0, box), rng.randint(0, box)) for _ in range(6 * h)]
    while len(polygon) <= h:
        a = rng.choice(points)
        near = sorted(set(points) - {a}, key=lambda q: (q[0] - a[0]) ** 2 + (q[1] - a[1]) ** 2)[:6]
        if len(near) >= 2:
            hole = [a, *rng.sample(near, 2)]
            if turn(*hole) != 0 and fits(hole, polygon):
                polygon.append(hole)
                points = [q for q in points if q not in hole]
                continue
        points = [(rng.randint(0, box), rng.randint(0, box)) for _ in range(6 * h)]
    return polygon


def grid(rng, rows, columns, shifted=True):
    """A rectangle with rows * columns quadrilateral holes in a grid; many vertices lie on common lines if shifted=False."""
    polygon = [[(0, 0), (10 * columns, 0), (10 * columns, 10 * rows), (0, 10 * rows)]]
    for r in range(rows):
        for c in range(columns):
            move = (lambda: rng.randint(-1, 1)) if shifted else (lambda: 0)
            polygon.append([(10 * c + x + move(), 10 * r + y + move()) for x, y in ((3, 3), (7, 3), (7, 7), (3, 7))])
    return polygon
