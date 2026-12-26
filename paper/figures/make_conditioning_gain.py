"""Generate layer-one charging and relative conditioning gain figure."""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

NAVY = '#143059'
TEAL = '#0F766E'
AMBER = '#C27803'
CRIMSON = '#B91C1C'
SLATE = '#64748B'
LIGHT_BG = '#F8FAFC'
BORDER = '#CBD5E1'
INK = '#0F172A'


def main() -> None:
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'axes.edgecolor': BORDER,
        'axes.linewidth': 0.9,
    })

    fig = plt.figure(figsize=(10.4, 2.95), dpi=240, facecolor='white')
    gs = fig.add_gridspec(1, 2, width_ratios=[1.15, 1.0], wspace=0.22,
                          left=0.015, right=0.985, top=0.85, bottom=0.18)

    # Panel (a): Charging support schematic inside W_1 = X union {1^n}
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.set_xlim(0, 1)
    ax1.set_ylim(0, 1)
    ax1.axis('off')
    ax1.set_title(
        r'(a) Proof Split for $|Z(H,d,g) \cap X| \geq n(d-1)^{n-1}$ ($X = W_1 \setminus \{1^n\}$)',
        fontsize=9.1, fontweight='bold', color=NAVY, pad=9, loc='left',
    )

    # Outer box W_1
    outer = mpatches.FancyBboxPatch(
        (0.015, 0.04), 0.97, 0.91,
        boxstyle='round,pad=0.0,rounding_size=0.03',
        facecolor=LIGHT_BG, edgecolor=BORDER, linewidth=1.0,
    )
    ax1.add_patch(outer)

    # Sources box (left)
    src = mpatches.FancyBboxPatch(
        (0.035, 0.29), 0.28, 0.45,
        boxstyle='round,pad=0.0,rounding_size=0.025',
        facecolor='#EFF6FF', edgecolor=NAVY, linewidth=1.3,
    )
    ax1.add_patch(src)
    ax1.text(
        0.175, 0.61, 'Unique-1 Sources\n' + r'$\mathcal{U} \subseteq X$',
        ha='center', va='center', fontsize=8.1, fontweight='bold', color=NAVY,
    )
    ax1.text(
        0.175, 0.41, r'$|\mathcal{U}| = n(d-1)^{n-1}$' + '\n' + r'(since $n, d \geq 2$)',
        ha='center', va='center', fontsize=7.3, color=INK,
    )

    # Branch 1 (top right): Cases 1 & 3 (original Faber-Harris charge preserved)
    c13 = mpatches.FancyBboxPatch(
        (0.465, 0.52), 0.50, 0.37,
        boxstyle='round,pad=0.0,rounding_size=0.025',
        facecolor='#F0FDFA', edgecolor=TEAL, linewidth=1.3,
    )
    ax1.add_patch(c13)
    ax1.text(
        0.715, 0.80, 'Cases 1 & 3: Original Charge',
        ha='center', va='center', fontsize=8.0, fontweight='bold', color=TEAL,
    )
    ax1.text(
        0.715, 0.65,
        r'$1^n$ ties, or unique min $|e| \leq n-2$' + '\n'
        + r'$1^n$ receives $0$; 100% of $a(w,u)$' + '\n'
        + r'lands in $Z(H,d,g) \cap X$',
        ha='center', va='center', fontsize=7.0, color=INK, linespacing=1.28,
    )

    # Branch 2 (bottom right): Case 2 (direct count / unit self-charge)
    c2 = mpatches.FancyBboxPatch(
        (0.465, 0.09), 0.50, 0.37,
        boxstyle='round,pad=0.0,rounding_size=0.025',
        facecolor='#FFFBEB', edgecolor=AMBER, linewidth=1.3,
    )
    ax1.add_patch(c2)
    ax1.text(
        0.715, 0.38, 'Case 2: Direct Single-Edge Count',
        ha='center', va='center', fontsize=7.9, fontweight='bold', color=AMBER,
    )
    ax1.text(
        0.715, 0.22,
        r'Unique min $|e| \geq n-1 \Rightarrow \min(H)=\{e\}$' + '\n'
        + r'Every $x \in X$ isolates ($|Z \cap X| = |X|$);' + '\n'
        + r'replaces $a$ ($n=2, w=(1,2), H=\{\{2\}\}$ hits $1^2$)',
        ha='center', va='center', fontsize=6.4, color=INK, linespacing=1.28,
    )

    # Arrows from sources to both branches
    ax1.annotate(
        '', xy=(0.460, 0.70), xytext=(0.320, 0.58),
        arrowprops={'arrowstyle': '->', 'color': TEAL, 'lw': 1.9},
    )
    ax1.text(
        0.388, 0.67, r'$a(w,u)$',
        ha='center', va='bottom', fontsize=7.2, fontweight='bold', color=TEAL,
    )
    ax1.annotate(
        '', xy=(0.460, 0.28), xytext=(0.320, 0.45),
        arrowprops={'arrowstyle': '->', 'color': AMBER, 'lw': 1.9},
    )
    ax1.text(
        0.388, 0.30, r'$\mathcal{U} \subseteq X$',
        ha='center', va='top', fontsize=7.2, fontweight='bold', color=AMBER,
    )

    # Panel (b): Exact relative gain 1 / |X| across n and d
    ax2 = fig.add_subplot(gs[0, 1])
    ns = np.array([2, 3, 4, 5, 6])
    styles = [
        (2, TEAL, 'o', r'$d = 2$'),
        (3, NAVY, 's', r'$d = 3$'),
        (4, AMBER, '^', r'$d = 4$'),
    ]
    for d, col, mk, lbl in styles:
        gains = [100.0 / (d ** n - (d - 1) ** n - 1) for n in ns]
        ax2.plot(ns, gains, color=col, marker=mk, linewidth=2.0, markersize=6, label=lbl)

    ax2.annotate(
        r'$(2,2)$: $+50.0\%$ ($p_X = 1$, exact)',
        xy=(2, 50.0), xytext=(2.48, 72.0),
        ha='left', va='center',
        fontsize=7.6, fontweight='bold', color=TEAL,
        bbox={'boxstyle': 'round,pad=0.14', 'facecolor': 'white', 'edgecolor': 'none', 'alpha': 0.92},
        arrowprops={'arrowstyle': '->', 'color': TEAL, 'lw': 1.1},
        zorder=5,
    )
    ax2.annotate(
        r'$(4,2)$: $\approx +7.14\%$ ($1/14$)',
        xy=(4, 100.0 / 14), xytext=(4.32, 16.5),
        fontsize=7.5, color=TEAL,
        bbox={'boxstyle': 'round,pad=0.14', 'facecolor': 'white', 'edgecolor': 'none', 'alpha': 0.92},
        arrowprops={'arrowstyle': '->', 'color': TEAL, 'lw': 1.0},
        zorder=5,
    )

    ax2.set_yscale('log')
    ax2.set_xticks(ns)
    ax2.set_xlabel(r'Number of vertices $n$', fontsize=8.6, color=INK)
    ax2.set_ylabel(r'Relative gain $(p_X - p_{W_1})/p_{W_1} = 1/|X|$ (%)', fontsize=8.3, color=INK)
    ax2.set_ylim(0.02, 155)
    ax2.grid(True, which='both', linestyle='--', alpha=0.32, color=SLATE)
    ax2.set_axisbelow(True)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)
    ax2.legend(loc='lower left', frameon=True, facecolor='white',
               edgecolor=BORDER, fontsize=8.0)
    ax2.set_title(
        r'(b) Exact Relative Worst-Case Gain $1 / (d^n - (d-1)^n - 1)$',
        fontsize=9.4, fontweight='bold', color=NAVY, pad=9, loc='left',
    )

    out = Path(__file__).resolve().parent / 'fig_conditioning_gain.png'
    fig.savefig(out, dpi=240)
    plt.close(fig)
    print(f'wrote {out}')


if __name__ == '__main__':
    main()
