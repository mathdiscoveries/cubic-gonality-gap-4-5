#!/usr/bin/env python3
"""Generate Section 2/4 core structures and quantitative verification figure (figures/graph_families.png).

Panel A: Core graphs H_W (8 vertices, 11 edges) and H_X (14 vertices, 20 edges) with exact
         Lean Defs.lean vertex labels in 1:1 inch coordinates.
Panel B: Exact count of winning multiplicity-free degree-5 divisors on W_t and X_t (t = 0..6).
         The values are computed once, by compute.py (Dhar burning), and read here from the
         paper's numbers.json (keys w{t}_mf5_win, x{t}_mf5_win, fig_t_max); this script does
         no mathematics of its own.
"""

import json
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyBboxPatch

OUT_DIR = Path(__file__).resolve().parent
OUT_PNG = OUT_DIR / "graph_families.png"
OUT_LOG = OUT_DIR / "graph_families.out"
NUMBERS = OUT_DIR.parent / "numbers.json"  # emitted by compute.py

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
AMBER_BG = "#FDF6E7"
GREEN = "#1E6B45"
TINT = "#EDF3F7"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"

CORE_W_E = [
    (0, 3), (0, 5), (3, 5), (1, 4), (1, 7), (4, 7),
    (1, 5), (2, 6), (2, 7), (3, 6), (4, 6),
]
CORE_X_E = [
    (0, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 8),
    (3, 9), (4, 9), (5, 9), (1, 10), (3, 10), (4, 10),
    (0, 11), (1, 11), (7, 11), (2, 12), (5, 12), (6, 12),
    (0, 13), (6, 13),
]


def draw_cores(ax):
    ax.set_xlim(0, 4.25)
    ax.set_ylim(0, 2.74)
    ax.set_aspect("equal")
    ax.axis("off")

    ax.text(0.04, 2.69, r"A. Core Graphs $H_W$ ($8$ vertices) and $H_X$ ($14$ vertices)",
            fontsize=8.5, fontweight="bold", color=DARK_NAVY, ha="left", va="top")

    # Left sub-panel: H_W
    ax.add_patch(FancyBboxPatch((0.04, 0.30), 1.62, 2.18,
                                boxstyle="round,pad=0.01,rounding_size=0.06",
                                facecolor=TINT, edgecolor=RULE, lw=0.8, zorder=0))
    ax.text(0.85, 2.43, r"Core $H_W$ ($11$ edges)", fontsize=8.3,
            fontweight="bold", color=NAVY, ha="center", va="top")
    ax.text(0.85, 2.26, r"$p=2$, $q=0$, $v^*=4$", fontsize=8.0,
            color=MUTED, ha="center", va="top")

    pos_w = {
        2: (1.42, 1.94),   # port p
        0: (1.42, 0.64),   # port q
        6: (0.86, 1.80),
        7: (1.06, 1.30),
        3: (0.84, 0.82),
        4: (0.34, 1.66),   # anchor v*
        1: (0.30, 1.11),
        5: (0.64, 0.50),
    }
    for u, v in CORE_W_E:
        ax.plot([pos_w[u][0], pos_w[v][0]], [pos_w[u][1], pos_w[v][1]],
                color=NAVY, lw=1.1, zorder=2)
    ax.plot([1.42, 1.63], [1.94, 1.94], color=GOLD, lw=1.35, ls="--", zorder=2)
    ax.plot([1.42, 1.63], [0.64, 0.64], color=GOLD, lw=1.35, ls="--", zorder=2)

    for v, (x, y) in pos_w.items():
        if v in (0, 2):
            fc, ec, tc = GOLD, DARK_NAVY, INK
        elif v == 4:
            fc, ec, tc = GREEN, DARK_NAVY, "white"
        else:
            fc, ec, tc = "white", NAVY, INK
        ax.add_patch(Circle((x, y), 0.115, facecolor=fc, edgecolor=ec, lw=1.0, zorder=4))
        ax.text(x, y, str(v), fontsize=8.0, fontweight="bold", color=tc,
                ha="center", va="center", zorder=5)

    # Right sub-panel: H_X
    ax.add_patch(FancyBboxPatch((1.78, 0.30), 2.43, 2.18,
                                boxstyle="round,pad=0.01,rounding_size=0.06",
                                facecolor=TINT, edgecolor=RULE, lw=0.8, zorder=0))
    ax.text(2.995, 2.43, r"Core $H_X$ ($20$ edges)", fontsize=8.3,
            fontweight="bold", color=NAVY, ha="center", va="top")
    ax.text(2.995, 2.26, r"$p=2$, $q=13$, $v^*=1$, twins $\{3,4\}$", fontsize=8.0,
            color=MUTED, ha="center", va="top")

    pos_x = {
        2: (3.96, 1.94),   # port p
        13: (3.96, 0.64),  # port q
        7: (3.34, 1.98),
        12: (3.36, 1.32),
        6: (3.55, 0.78),
        0: (3.26, 0.48),
        11: (2.94, 1.62),
        1: (2.68, 1.97),   # anchor v*
        5: (2.82, 1.03),
        10: (2.24, 1.91),
        8: (2.58, 1.37),
        9: (2.46, 0.61),
        3: (1.98, 1.53),   # twin
        4: (1.98, 0.94),   # twin
    }
    for u, v in CORE_X_E:
        ax.plot([pos_x[u][0], pos_x[v][0]], [pos_x[u][1], pos_x[v][1]],
                color=NAVY, lw=1.0, zorder=2)
    ax.plot([3.96, 4.18], [1.94, 1.94], color=GOLD, lw=1.35, ls="--", zorder=2)
    ax.plot([3.96, 4.18], [0.64, 0.64], color=GOLD, lw=1.35, ls="--", zorder=2)

    for v, (x, y) in pos_x.items():
        if v in (2, 13):
            fc, ec, tc = GOLD, DARK_NAVY, INK
        elif v == 1:
            fc, ec, tc = GREEN, DARK_NAVY, "white"
        elif v in (3, 4):
            fc, ec, tc = AMBER_BG, GOLD, DARK_NAVY
        else:
            fc, ec, tc = "white", NAVY, INK
        ax.add_patch(Circle((x, y), 0.115, facecolor=fc, edgecolor=ec, lw=0.95, zorder=4))
        ax.text(x, y, str(v), fontsize=8.0, fontweight="bold", color=tc,
                ha="center", va="center", zorder=5)

    # Compact non-overlapping legend below both boxes
    legend_items = [
        (0.14, GOLD, DARK_NAVY, "Ports (p, q)"),
        (1.12, GREEN, DARK_NAVY, r"Anchor $v^*$"),
        (2.02, AMBER_BG, GOLD, r"Twins $\{3,4\}$"),
        (3.04, "white", NAVY, "Core vertex"),
    ]
    for lx, fc, ec, txt in legend_items:
        ax.add_patch(Circle((lx, 0.12), 0.055, facecolor=fc, edgecolor=ec, lw=0.85, zorder=4))
        ax.text(lx + 0.095, 0.12, txt, fontsize=8.0, color=MUTED, ha="left", va="center")


def load_mf5_series():
    """Figure 2B series from numbers.json, exactly as compute.py emitted them."""
    vals = json.loads(NUMBERS.read_text(encoding="utf-8"))["values"]
    t_max = int(vals["fig_t_max"]["raw"])
    ts = list(range(t_max + 1))
    w_mf5 = [int(vals[f"w{t}_mf5_win"]["raw"]) for t in ts]
    x_mf5 = [int(vals[f"x{t}_mf5_win"]["raw"]) for t in ts]
    return ts, w_mf5, x_mf5


def draw_mf5_chart(ax):
    ts, w_mf5, x_mf5 = load_mf5_series()
    print('W_t mf5 winners:', w_mf5)
    print('X_t mf5 winners:', x_mf5)

    ax.plot(ts, w_mf5, marker="o", ms=5.0, lw=1.7, color=NAVY, label=r"$W_t$ ($n = 12 + 4t$)")
    ax.plot(ts, x_mf5, marker="s", ms=4.8, lw=1.7, color=GOLD, markeredgecolor=DARK_NAVY,
            markeredgewidth=0.7, label=r"$X_t$ ($n = 14 + 4t$)")

    for t, y in zip(ts, w_mf5):
        dy = 9 if t != 0 else 10
        ax.annotate(str(y), (t, y), xytext=(0, dy), textcoords="offset points",
                    ha="center", va="bottom", fontsize=8.0, fontweight="bold", color=NAVY)
    for t, y in zip(ts, x_mf5):
        if t == 0:
            ax.annotate(str(y), (t, y), xytext=(0, -9), textcoords="offset points",
                        ha="center", va="top", fontsize=8.0, fontweight="bold", color=DARK_NAVY)
        else:
            ax.annotate(str(y), (t, y), xytext=(0, 8), textcoords="offset points",
                        ha="center", va="bottom", fontsize=8.0, fontweight="bold", color=DARK_NAVY)

    ax.set_title("B. Winning 0/1 Deg-5 Divisors", fontsize=8.4, fontweight="bold",
                 color=DARK_NAVY, loc="left", pad=8)
    ax.set_xlabel(r"Chain parameter $t$", fontsize=8.1, color=INK)
    ax.set_ylabel("Positive-rank 0/1 divisors (deg 5)", fontsize=8.0, color=INK)
    ax.set_xticks(ts)
    ax.set_yticks([0, 50, 100, 150, 200, 250, 300, 350])
    ax.set_xlim(-0.55, 6.45)
    ax.set_ylim(-15, 380)
    ax.grid(axis="y", color=RULE, lw=0.45, alpha=0.65)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.spines["left"].set_color(MUTED)
    ax.spines["bottom"].set_color(MUTED)
    ax.tick_params(labelsize=8.0, colors=INK)
    ax.legend(frameon=True, facecolor="white", edgecolor=RULE, fontsize=8.0, loc="upper left")


def main():
    fig = plt.figure(figsize=(7.00, 2.76), dpi=300)
    fig.patch.set_facecolor("white")

    ax1 = fig.add_axes([0.005, 0.01, 0.595, 0.98])
    ax2 = fig.add_axes([0.680, 0.18, 0.302, 0.72])

    draw_cores(ax1)
    draw_mf5_chart(ax2)

    fig.savefig(OUT_PNG, dpi=300, facecolor="white")
    plt.close(fig)

    from PIL import Image
    im = Image.open(OUT_PNG)
    w, h = im.size
    OUT_LOG.write_text(
        f"graph_families.png: {w}x{h} px (300 DPI, {w/300:.2f}in x {h/300:.2f}in, ar={w/h:.2f})\n",
        encoding="utf-8",
    )
    print(OUT_LOG.read_text(encoding="utf-8").strip())


if __name__ == "__main__":
    main()
