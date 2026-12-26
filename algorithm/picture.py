"""Draws a polygon with its triangulation and guards as an SVG picture. White triangles are hit: a guard stands at one of their vertices.
Gray triangles are not hit, but supported: guards at vertices of neighboring triangles see all of them."""


def picture(P, S, guards, width=800):
    """P: the Polygon; S: the complex of a triangulation of P; guards: numbers of vertices."""
    xs, ys = zip(*P.points)
    left, top, size = min(xs), max(ys), max(max(xs) - min(xs), max(ys) - min(ys))
    margin, unit = width * 0.04, width * 0.92 / size                            # rounded numbers are good enough for a picture

    def at(i):
        x, y = P.points[i]
        return f"{margin + (x - left) * unit:.2f},{margin + (top - y) * unit:.2f}"

    def dot(i, radius, color):
        x, y = at(i).split(",")
        return f'<circle cx="{x}" cy="{y}" r="{radius}" fill="{color}" stroke="black"/>'

    right, bottom = 2 * margin + (max(xs) - left) * unit, 2 * margin + (top - min(ys)) * unit
    lines = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {right:.2f} {bottom:.2f}" width="{right:.0f}" height="{bottom:.0f}">',
             f'<rect width="{right:.2f}" height="{bottom:.2f}" fill="white"/>']
    for T in S.tri.values():
        color = "white" if set(T.v) & set(guards) else "#c8c8c8"
        lines.append(f'<polygon points="{" ".join(map(at, T.v))}" fill="{color}" stroke="#808080" stroke-width="0.8" stroke-dasharray="4 3"/>')
    for number, curve in enumerate(P.curves):
        fill = "none" if number == 0 else "#606060"
        lines.append(f'<polygon points="{" ".join(map(at, curve))}" fill="{fill}" stroke="black" stroke-width="2.4" stroke-linejoin="round"/>')
    lines += [dot(i, 2.2, "white") for i in range(P.n)] + [dot(i, 6, "black") for i in guards]
    return "\n".join(lines + ["</svg>", ""])
