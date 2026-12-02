"""Figure for the draft paper: how each idea moved the base-10 growth rate.

Every number is from ../density.md and ../proof_b10_357/exact_11_8.txt.
Run:  python sequences/A080035/paper/make_figures.py
Writes fig_growth.pdf (for LaTeX), fig_growth.svg (for the HTML version) and fig_growth.png next to this file.
"""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))

# (label, growth per digit of distinct values, certified exactly?)
ROWS = [
    ("Brand's towers, pieces up to 7 digits*", 5.85, False),
    ("slot encoding x^E*u + y, 7 digits*", 7.62, False),
    ("nested sums, 64-bit cap, 9 digits", 8.49, False),
    ("fingerprints to 4096 bits, 10 digits", 9.23, False),
    ("contexts + second moment, 10 digits", 9.950, False),
    ("same, 11 digits (floating point)", 10.025, False),
    ("same, exact rational check", 10.0022, True),
]

BLUE = "#2a78d6"
DARK = "#184f95"
INK = "#0b0b0b"
MUTED = "#52514e"
GRID = "#dcdcd8"


def main():
    fig, ax = plt.subplots(figsize=(6.4, 3.2), dpi=150)
    ys = list(range(len(ROWS)))[::-1]
    for y, (label, v, exact) in zip(ys, ROWS):
        ax.plot([5.5, v], [y, y], color=GRID, lw=1, zorder=1)
        ax.scatter([v], [y], s=46, color=DARK if exact else BLUE, zorder=3,
                   edgecolor="white", linewidth=1.2)
        txt = f"{v:.4f}" if exact else (f"{v:.3f}" if v > 9.9 else f"{v:.2f}")
        ax.text(v - 0.08, y + 0.28, txt, ha="right", va="center", fontsize=7.5, color=INK)
    ax.axvline(10, color=INK, lw=1, ls=(0, (4, 3)), zorder=2)
    ax.text(10.04, len(ROWS) - 0.55, "needed: 10", fontsize=7.5, color=INK, va="center")
    ax.set_yticks(ys)
    ax.set_yticklabels([r[0] for r in ROWS], fontsize=7.5, color=INK)
    ax.set_xlim(5.5, 10.6)
    ax.set_ylim(-0.6, len(ROWS) - 0.3)
    ax.set_xlabel("growth per digit of the distinct values counted (base 10; pattern 357, *2357)",
                  fontsize=7.5, color=MUTED)
    ax.tick_params(axis="x", labelsize=7.5, colors=MUTED, length=0)
    ax.tick_params(axis="y", length=0)
    for side in ("top", "right", "left"):
        ax.spines[side].set_visible(False)
    ax.spines["bottom"].set_color(GRID)
    ax.grid(axis="x", color=GRID, lw=0.5)
    ax.set_axisbelow(True)
    fig.tight_layout()
    for ext in ("pdf", "svg"):
        fig.savefig(os.path.join(HERE, f"fig_growth.{ext}"))
    fig.savefig(os.path.join(HERE, "fig_growth.png"), dpi=200)


if __name__ == "__main__":
    main()
