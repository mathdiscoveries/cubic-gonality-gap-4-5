#!/usr/bin/env python3
"""Generate Page-1 dedicated 1:1 print-scale wide hero graphic (figures/hero_graphic.png).

Canvas: 6.51 in x 1.60 in at 300 DPI (aspect ratio 4.07:1), drawn in 1:1 inch coordinates
matching width=0.96\\linewidth (6.513 in) so every circle is exact, every font renders at
>= 8.2 pt at true print size, and every edge of W_0 clears every non-endpoint vertex by
> 1.5 node radii.
"""

import math
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Circle, FancyArrowPatch

OUT_DIR = Path(__file__).resolve().parent
OUT_PNG = OUT_DIR / "hero_graphic.png"
OUT_LOG = OUT_DIR / "hero_graphic.out"

FIG_W = 6.51
FIG_H = 1.60
MIN_FONT_PT = 8.2

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
AMBER_BG = "#FDF6E7"
GREEN = "#1E6B45"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"

CORE_W_E = [
    (0, 3), (0, 5), (3, 5), (1, 4), (1, 7), (4, 7),
    (1, 5), (2, 6), (2, 7), (3, 6), (4, 6),
]
W0_DIAMOND_E = [
    (2, 8), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11), (11, 0),
]

W0_POS = {
    2: (3.31, 1.15),   # port p
    0: (3.31, 0.42),   # port q
    6: (2.84, 1.16),
    7: (3.07, 0.87),
    3: (2.85, 0.63),
    4: (2.39, 1.03),
    1: (2.32, 0.69),
    5: (2.54, 0.42),
    8: (3.70, 1.15),   # a_0
    9: (4.13, 0.96),   # x_0
    10: (4.13, 0.60),  # y_0
    11: (3.70, 0.42),  # b_0
}
W0_NODE_R = 0.092


def point_seg_dist(px, py, ax, ay, bx, by):
    """Euclidean distance from point (px, py) to segment (ax, ay)-(bx, by)."""
    vx, vy = bx - ax, by - ay
    wx, wy = px - ax, py - ay
    seg_len2 = vx * vx + vy * vy
    assert seg_len2 > 0
    t = max(0.0, min(1.0, (wx * vx + wy * vy) / seg_len2))
    cx, cy = ax + t * vx, ay + t * vy
    return math.hypot(px - cx, py - cy)


def verify_w0_geometry():
    """Verify exact W_0 edge set (12 vertices, 18 edges, 3-regular) and non-collinear layout."""
    edges = CORE_W_E + W0_DIAMOND_E
    assert len(W0_POS) == 12
    assert len(edges) == 18
    deg = {v: 0 for v in W0_POS}
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    assert all(d == 3 for d in deg.values()), f"Non-cubic degrees: {deg}"

    min_node_gap = float("inf")
    verts = sorted(W0_POS)
    for i, u in enumerate(verts):
        for v in verts[i + 1:]:
            d = math.hypot(W0_POS[u][0] - W0_POS[v][0], W0_POS[u][1] - W0_POS[v][1])
            min_node_gap = min(min_node_gap, d)
    assert min_node_gap >= 2.5 * W0_NODE_R, (
        f"Nodes too close: {min_node_gap:.4f} in < {2.5 * W0_NODE_R:.4f} in"
    )

    min_edge_clear = float("inf")
    worst = None
    for u, v in edges:
        ax, ay = W0_POS[u]
        bx, by = W0_POS[v]
        for w, (px, py) in W0_POS.items():
            if w in (u, v):
                continue
            d = point_seg_dist(px, py, ax, ay, bx, by)
            if d < min_edge_clear:
                min_edge_clear = d
                worst = (u, v, w)
    assert min_edge_clear >= 1.5 * W0_NODE_R, (
        f"Edge {worst[:2]} passes too close to vertex {worst[2]}: "
        f"{min_edge_clear:.4f} in ({min_edge_clear / W0_NODE_R:.2f} R)"
    )
    return min_node_gap, min_edge_clear, worst


def draw_panel_a(ax):
    """Panel A (x in [0.04, 2.04]): Order spectrum of simple connected cubic graphs."""
    ax.text(0.06, 1.54, "A. Order Spectrum (Cubic)", fontsize=8.6,
            fontweight="bold", color=DARK_NAVY, va="top", ha="left")

    x_thr = 0.95
    ax.add_patch(FancyBboxPatch((0.03, 0.30), x_thr - 0.07, 0.98,
                                boxstyle="round,pad=0.015,rounding_size=0.05",
                                facecolor=PANEL, edgecolor="none", zorder=0))
    ax.add_patch(FancyBboxPatch((x_thr + 0.04, 0.30), 2.06 - (x_thr + 0.04), 0.98,
                                boxstyle="round,pad=0.015,rounding_size=0.05",
                                facecolor=TINT, edgecolor="none", zorder=0))
    ax.plot([x_thr, x_thr], [0.29, 1.29], color=GOLD, lw=1.2, ls="--", zorder=2)

    ax.text(0.47, 1.24, r"No gap: $n<12$", fontsize=8.2, fontweight="bold",
            color=MUTED, ha="center", va="top")
    ax.text(1.525, 1.24, r"Gap (4,5): $n\geq 12$", fontsize=8.2, fontweight="bold",
            color=NAVY, ha="center", va="top")

    y_ax = 0.81
    ax.plot([0.07, 2.03], [y_ax, y_ax], color=MUTED, lw=0.95, zorder=1)

    for x, n in zip([0.16, 0.37, 0.58, 0.79], [4, 6, 8, 10]):
        ax.add_patch(Circle((x, y_ax), 0.048, facecolor="white", edgecolor=MUTED, lw=1.1, zorder=4))
        ax.text(x, y_ax - 0.10, str(n), fontsize=8.2, color=MUTED, ha="center", va="top")

    for x, n, col in [(1.11, 12, NAVY), (1.33, 14, GOLD), (1.55, 16, NAVY), (1.77, 18, GOLD)]:
        ax.add_patch(Circle((x, y_ax), 0.055, facecolor=col, edgecolor=DARK_NAVY, lw=0.85, zorder=5))
        ax.text(x, y_ax - 0.10, str(n), fontsize=8.2, fontweight="bold", color=INK, ha="center", va="top")
    ax.text(1.96, y_ax, "...", fontsize=9.0, fontweight="bold", color=NAVY, ha="center", va="center")

    ax.text(0.47, 0.34, "27 classes", fontsize=8.2, color=MUTED, ha="center", va="bottom")
    ax.text(1.525, 0.34, r"even $n$: $W_t, X_t$", fontsize=8.2, color=NAVY, ha="center", va="bottom")

    ax.add_patch(Circle((0.12, 0.13), 0.043, facecolor=NAVY, edgecolor=DARK_NAVY, lw=0.75, zorder=5))
    ax.text(0.20, 0.13, r"$W_t\,(12+4t)$", fontsize=8.2, color=NAVY, va="center", ha="left")
    ax.add_patch(Circle((1.10, 0.13), 0.043, facecolor=GOLD, edgecolor=DARK_NAVY, lw=0.75, zorder=5))
    ax.text(1.18, 0.13, r"$X_t\,(14+4t)$", fontsize=8.2, color=DARK_NAVY, va="center", ha="left")


def draw_panel_b(ax):
    """Panel B (x in [2.16, 4.30]): Minimal 12-vertex witness W_0 (graphW 0)."""
    ax.text(2.18, 1.54, r"B. Minimal Witness $W_0$ ($n = 12$)", fontsize=8.6,
            fontweight="bold", color=DARK_NAVY, va="top", ha="left")

    ax.add_patch(FancyBboxPatch((2.19, 0.27), 1.25, 1.03,
                                boxstyle="round,pad=0.015,rounding_size=0.06",
                                facecolor=TINT, edgecolor=RULE, lw=0.75, zorder=0))
    ax.add_patch(FancyBboxPatch((3.55, 0.28), 0.72, 1.01,
                                boxstyle="round,pad=0.015,rounding_size=0.06",
                                facecolor=AMBER_BG, edgecolor=GOLD, lw=0.85, zorder=0))

    for u, v in CORE_W_E:
        ax.plot([W0_POS[u][0], W0_POS[v][0]], [W0_POS[u][1], W0_POS[v][1]],
                color=NAVY, lw=1.1, zorder=2)
    for u, v in W0_DIAMOND_E:
        is_port = (u in (2, 11) and v in (8, 0))
        ax.plot([W0_POS[u][0], W0_POS[v][0]], [W0_POS[u][1], W0_POS[v][1]],
                color=GOLD if is_port else DARK_NAVY, lw=1.4 if is_port else 1.15, zorder=2)

    for v, (x, y) in W0_POS.items():
        if v in (0, 2):
            fc, ec, tc = GOLD, DARK_NAVY, INK
        elif v >= 8:
            fc, ec, tc = NAVY, DARK_NAVY, "white"
        else:
            fc, ec, tc = "white", NAVY, INK
        ax.add_patch(Circle((x, y), W0_NODE_R, facecolor=fc, edgecolor=ec, lw=0.95, zorder=4))
        ax.text(x, y, str(v), fontsize=8.2, fontweight="bold", color=tc,
                ha="center", va="center", zorder=5)

    ax.text(2.22, 1.27, r"$H_W$", fontsize=8.2, fontweight="bold", color=NAVY, ha="left", va="top")
    ax.text(3.23, 0.13, r"$\mathrm{gon}(W_0) = 4 < 5 = \mathrm{mfgon}(W_0)$",
            fontsize=8.2, fontweight="bold", color=GREEN, ha="center", va="center")


def draw_panel_c(ax):
    """Panel C (x in [4.42, 6.47]): Series diamond chains and harmonic proof."""
    ax.text(4.44, 1.54, "C. Series Diamond Chains", fontsize=8.6,
            fontweight="bold", color=DARK_NAVY, va="top", ha="left")

    ax.add_patch(FancyBboxPatch((4.43, 0.56), 0.61, 0.68,
                                boxstyle="round,pad=0.015,rounding_size=0.06",
                                facecolor=TINT, edgecolor=NAVY, lw=1.0, zorder=2))
    ax.text(4.68, 1.03, r"$H$", fontsize=8.8, fontweight="bold", color=NAVY, ha="center", va="center")
    ax.text(4.68, 0.75, r"$H_W,H_X$", fontsize=8.2, color=MUTED, ha="center", va="center")

    p_xy = (5.04, 1.06)
    q_xy = (5.04, 0.72)
    port_r = 0.078
    for (x, y), lbl in [(p_xy, "p"), (q_xy, "q")]:
        ax.add_patch(Circle((x, y), port_r, facecolor=GOLD, edgecolor=DARK_NAVY, lw=0.9, zorder=5))
        ax.text(x, y, lbl, fontsize=8.2, fontweight="bold", color=INK, ha="center", va="center", zorder=6)

    def draw_diamond(cx, cy, label, highlight=False):
        dx, dy = 0.130, 0.135
        a = (cx - dx, cy)
        x = (cx, cy + dy)
        y = (cx, cy - dy)
        b = (cx + dx, cy)
        ec = GOLD if highlight else DARK_NAVY
        for u, v in [(a, x), (a, y), (x, y), (x, b), (y, b)]:
            ax.plot([u[0], v[0]], [u[1], v[1]], color=ec, lw=1.05, zorder=2)
        for pt in (a, x, y, b):
            ax.add_patch(Circle(pt, 0.035, facecolor=GOLD if highlight else NAVY,
                                edgecolor=DARK_NAVY, lw=0.7, zorder=4))
        ax.text(cx, cy + dy + 0.04, label, fontsize=8.2, color=INK, ha="center", va="bottom")
        return a, b

    a1, b1 = draw_diamond(5.36, 1.06, r"$D_0$", highlight=False)
    a2, b2 = draw_diamond(5.73, 1.06, r"$D_i$", highlight=True)
    a3, b3 = draw_diamond(6.24, 1.06, r"$D_{k-1}$", highlight=False)

    ax.plot([p_xy[0] + port_r, a1[0]], [p_xy[1], a1[1]], color=DARK_NAVY, lw=1.05, zorder=2)
    ax.plot([b1[0], a2[0]], [b1[1], a2[1]], color=DARK_NAVY, lw=1.05, zorder=2)
    ax.text((b2[0] + a3[0]) / 2, 1.06, "...", fontsize=8.6, fontweight="bold",
            color=MUTED, ha="center", va="center")

    rx = b3[0] + 0.06
    ax.plot([b3[0], rx, rx, q_xy[0] + port_r], [b3[1], b3[1], q_xy[1], q_xy[1]],
            color=DARK_NAVY, lw=1.05, zorder=2)

    ax.add_patch(FancyArrowPatch((5.20, 0.59), (6.40, 0.59),
                                 arrowstyle="-|>,head_length=4.0,head_width=2.3",
                                 color=NAVY, lw=0.95, zorder=3))
    # The degree-4 exclusion needs the whole character set: J_j and K_i fix
    # the shapes, g (mod 4sk + c_0) pins the fold class, and the parity lift
    # G_1 (W_t and X_t) and the X twin h_a close the surviving candidates
    # (Step 5). No single character does it alone.
    ax.text(5.45, 0.37, r"Characters $J_j, K_i, g, G_1, h_a$", fontsize=8.2,
            fontweight="bold", color=NAVY, ha="center", va="center")
    ax.text(5.45, 0.13, r"exclude 0/1 deg-4 for $k \geq 4$", fontsize=8.2,
            color=MUTED, ha="center", va="center")


def main():
    min_node_gap, min_edge_clear, worst = verify_w0_geometry()

    fig = plt.figure(figsize=(FIG_W, FIG_H), dpi=300)
    fig.patch.set_facecolor("white")
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, FIG_W)
    ax.set_ylim(0, FIG_H)
    ax.set_aspect("equal")
    ax.axis("off")

    draw_panel_a(ax)
    draw_panel_b(ax)
    draw_panel_c(ax)

    for xv in (2.10, 4.36):
        ax.plot([xv, xv], [0.06, 1.54], color=RULE, lw=0.75, zorder=1)

    # Assert every single rendered text artist is >= MIN_FONT_PT
    fonts = [t.get_fontsize() for t in ax.texts]
    assert fonts and min(fonts) >= MIN_FONT_PT, f"Font below {MIN_FONT_PT}pt: {min(fonts)}"

    # Every text artist stays inside its panel (separators at x = 2.10, 4.36).
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    to_in = ax.transData.inverted()
    panels = ((0.0, 2.10), (2.10, 4.36), (4.36, FIG_W))
    for t in ax.texts:
        bb = t.get_window_extent(renderer).transformed(to_in)
        x0, x1 = bb.x0, bb.x1
        assert any(lo + 0.005 <= x0 and x1 <= hi - 0.005 for lo, hi in panels), (
            f"Text {t.get_text()!r} spans x = {x0:.3f}..{x1:.3f} in, crossing a panel edge"
        )
        assert 0.0 <= bb.y0 and bb.y1 <= FIG_H, f"Text {t.get_text()!r} clipped vertically"

    fig.savefig(OUT_PNG, dpi=300, facecolor="white")
    plt.close(fig)

    from PIL import Image
    im = Image.open(OUT_PNG)
    w, h = im.size
    ar = w / h
    assert 3.2 <= ar <= 4.2, f"Aspect ratio {ar:.2f} outside [3.2, 4.2]"
    OUT_LOG.write_text(
        f"hero_graphic.png: {w}x{h} px (300 DPI, {w/300:.2f}in x {h/300:.2f}in, ar={ar:.2f}, "
        f"min_font={min(fonts):.1f}pt, W0_min_node_gap={min_node_gap:.3f}in, "
        f"W0_min_edge_clear={min_edge_clear:.3f}in={min_edge_clear/W0_NODE_R:.2f}R at {worst})\n",
        encoding="utf-8",
    )
    print(OUT_LOG.read_text(encoding="utf-8").strip())


if __name__ == "__main__":
    main()
