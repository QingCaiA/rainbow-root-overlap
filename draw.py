"""Draw the labelled edges directly from the three test inputs."""
from pathlib import Path
from inspect_cut import examples

out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 300" role="img">',
       '<title>Three one-vertex unions on vertices 0 through 8</title>',
       '<desc>Vertex 8 joins the pieces. The left path and its centre 6 stay fixed.</desc>',
       '<rect width="1080" height="300" fill="#f5f7f8"/>',
       '<g font-family="DejaVu Sans,Arial,sans-serif" fill="#183448">']


def label(x, y, content, size, colour="#183448", align="middle"):
    out.append(f'<text x="{x}" y="{y}" text-anchor="{align}" font-size="{size}" '
               f'font-weight="600" fill="{colour}">{content}</text>')


for n, (name, edges) in enumerate(examples().items()):
    out.append(f'<g transform="translate({360*n} 0)">')
    if n:
        out.append('<path d="M0 23V277" stroke="#c3d1d8"/>')
    label(180, 38, ["A   Two path ends", "B   End and centre", "C   End and book"][n], 19)
    pos = {0: (36, 176), 1: (84, 176), 2: (132, 176), 6: (95, 83), 8: (180, 176)}
    pos.update([{3: (324, 176), 4: (276, 176), 5: (228, 176), 7: (265, 83)},
                {3: (210, 78), 4: (274, 92), 5: (316, 138), 7: (314, 197)},
                {3: (243, 77), 4: (251, 135), 5: (242, 212), 7: (322, 176)}][n])
    assert len({frozenset(e) for e in edges}) == 14
    for a, b in edges:
        x, y = pos[a]
        u, v = pos[b]
        colour = "#316b82" if a in (0, 1, 2, 6) else "#936024"
        out.append(f'<path d="M{x} {y}L{u} {v}" fill="none" stroke="{colour}" stroke-width="2.3"/>')
    for i, (x, y) in sorted(pos.items()):
        colour = "#183448" if i == 8 else ("#206680" if i in (0, 1, 2, 6) else "#945618")
        out.append(f'<circle cx="{x}" cy="{y}" r="14" fill="{colour}" stroke="white" stroke-width="2"/>')
        label(x, y + 5, i, 14, "white")
    label(180, 268, ["Linear   ·   2k cutoff", "Linear   ·   8k cutoff", "Order unresolved"][n], 17)
    out.append("</g>")
out.extend(["</g>", "</svg>"])
Path(__file__).with_name("examples.svg").write_bytes(("\n".join(out) + "\n").encode())
