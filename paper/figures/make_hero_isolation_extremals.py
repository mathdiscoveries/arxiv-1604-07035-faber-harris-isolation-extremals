"""Generate wide-banner hero graphical abstract for Isolation Lemma extremals."""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

NAVY = '#143059'
TEAL = '#0F766E'
AMBER = '#C27803'
SLATE = '#64748B'
LIGHT_BG = '#F8FAFC'
BORDER = '#CBD5E1'
INK = '#0F172A'


def draw_hypergraph_card(ax, x0, y0, w, h, title, subtitle, kind, aspect):
    """Draw one clean schematic card for S_n, bar(S)_n, or C_4."""
    card = mpatches.FancyBboxPatch(
        (x0, y0), w, h,
        boxstyle='round,pad=0.0,rounding_size=0.025',
        facecolor='white', edgecolor=BORDER, linewidth=1.0,
    )
    ax.add_patch(card)

    cx = x0 + w / 2.0
    cy = y0 + h * 0.49
    ry = h * 0.165
    # Keep graph geometry visually square given panel physical aspect (H/W)
    rx = ry * aspect
    pts = [
        (cx - rx, cy + ry),
        (cx + rx, cy + ry),
        (cx + rx, cy - ry),
        (cx - rx, cy - ry),
    ]

    if kind == 'S4':
        for px, py in pts:
            halo_ry = ry * 0.68
            halo = mpatches.Ellipse(
                (px, py), width=2.0 * halo_ry * aspect, height=2.0 * halo_ry,
                facecolor='#DBEAFE', edgecolor=NAVY, linewidth=1.3, zorder=2,
            )
            ax.add_patch(halo)
    elif kind == 'S4bar':
        tri_colors = ['#DBEAFE', '#CCFBF1', '#FEF3C7', '#E2E8F0']
        tri_edges = [NAVY, TEAL, AMBER, SLATE]
        for omit in range(4):
            tri = [pts[i] for i in range(4) if i != omit]
            poly = mpatches.Polygon(
                tri, closed=True,
                facecolor=tri_colors[omit], edgecolor=tri_edges[omit],
                alpha=0.38, linewidth=1.2, zorder=2,
            )
            ax.add_patch(poly)
    elif kind == 'C4':
        cycle = [(0, 1), (1, 2), (2, 3), (3, 0)]
        for i, j in cycle:
            ax.plot(
                [pts[i][0], pts[j][0]], [pts[i][1], pts[j][1]],
                color=AMBER, linewidth=2.6, solid_capstyle='round', zorder=2,
            )
        ax.plot(
            [pts[0][0], pts[2][0]], [pts[0][1], pts[2][1]],
            color=SLATE, linewidth=0.85, linestyle=':', zorder=1,
        )
        ax.plot(
            [pts[1][0], pts[3][0]], [pts[1][1], pts[3][1]],
            color=SLATE, linewidth=0.85, linestyle=':', zorder=1,
        )

    for idx, (px, py) in enumerate(pts):
        vcol = NAVY if kind != 'C4' else (NAVY if idx % 2 == 0 else TEAL)
        ax.scatter([px], [py], s=32, color=vcol, edgecolor='white', linewidth=0.8, zorder=4)

    ax.text(
        cx, y0 + h - 0.035, title,
        ha='center', va='top', fontsize=8.6, fontweight='bold', color=INK,
    )
    ax.text(
        cx, y0 + 0.030, subtitle,
        ha='center', va='bottom', fontsize=6.9, color=SLATE, linespacing=1.15,
    )


def main() -> None:
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'axes.edgecolor': BORDER,
        'axes.linewidth': 0.85,
    })

    fig_w, fig_h = 11.6, 2.95
    fig = plt.figure(figsize=(fig_w, fig_h), dpi=240, facecolor='white')
    gs = fig.add_gridspec(1, 2, width_ratios=[1.22, 1.0], wspace=0.17,
                          left=0.015, right=0.985, top=0.84, bottom=0.18)

    # Left panel: The Three Extremal Clutters
    ax_l = fig.add_subplot(gs[0, 0])
    ax_l.set_xlim(0, 1)
    ax_l.set_ylim(0, 1)
    ax_l.axis('off')
    bbox = ax_l.get_position()
    panel_aspect = (bbox.height * fig_h) / (bbox.width * fig_w)

    ax_l.set_title(
        r'(a) Only Three Extremal Clutters ($\forall\,d \geq 2$, any strictly increasing $g>0$)',
        fontsize=9.4, fontweight='bold', color=NAVY, pad=7, loc='left',
    )

    bg = mpatches.FancyBboxPatch(
        (0.0, 0.0), 1.0, 1.0,
        boxstyle='round,pad=0.0,rounding_size=0.025',
        facecolor=LIGHT_BG, edgecolor=BORDER, linewidth=0.9, zorder=0,
    )
    ax_l.add_patch(bg)

    card_w = 0.305
    card_h = 0.695
    card_y = 0.265
    draw_hypergraph_card(
        ax_l, 0.02, card_y, card_w, card_h,
        r'$S_n$ (singletons)', 'Unique min; all $n \\geq 2$', 'S4', panel_aspect,
    )
    draw_hypergraph_card(
        ax_l, 0.347, card_y, card_w, card_h,
        r'$\overline{S}_n$ (co-singletons)', 'Unique max ($\\overline{S}_2=S_2$)', 'S4bar', panel_aspect,
    )
    draw_hypergraph_card(
        ax_l, 0.675, card_y, card_w, card_h,
        r'$C_4 = K_{2,2}$', 'Nicomachus; only $n=4$', 'C4', panel_aspect,
    )

    banner = mpatches.FancyBboxPatch(
        (0.02, 0.03), 0.96, 0.20,
        boxstyle='round,pad=0.0,rounding_size=0.018',
        facecolor='#EFF6FF', edgecolor='#93C5FD', linewidth=0.85, zorder=1,
    )
    ax_l.add_patch(banner)
    ax_l.text(
        0.50, 0.13,
        r'$|Z(H,d,g)| = n\sum_{j=0}^{d-1} j^{n-1}$'
        + '     '
        + r'($C_4$: $d^2(d-1)^2 = 4\sum_{j=0}^{d-1} j^3$)',
        ha='center', va='center', fontsize=7.6, fontweight='bold', color=NAVY,
    )

    # Right panel: Universal Conditioning Improvement on X = W_1 \ {1^n}
    ax_r = fig.add_subplot(gs[0, 1])
    pairs = [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (4, 3)]
    labels = [f'({n},{d})' for n, d in pairs]
    p_w1, p_x, rel_pct = [], [], []
    for n, d in pairs:
        w1 = d ** n - (d - 1) ** n
        x_c = w1 - 1
        num = n * ((d - 1) ** (n - 1))
        p_w1.append(100.0 * num / w1)
        p_x.append(100.0 * num / x_c)
        rel_pct.append(100.0 / x_c)

    x = np.arange(len(pairs))
    bw = 0.36
    ax_r.bar(x - bw / 2, p_w1, width=bw, color=SLATE, alpha=0.82,
             label=r'Layer $W_1$ ($\min w=1$)')
    ax_r.bar(x + bw / 2, p_x, width=bw, color=TEAL,
             label=r'$X = W_1 \setminus \{1^n\}$')

    for i, ((n, d), yx, rg) in enumerate(zip(pairs, p_x, rel_pct)):
        x_c = d ** n - (d - 1) ** n - 1
        lbl = f'+{rg:.1f}%' if (1000 % x_c) == 0 else f'≈+{rg:.1f}%'
        ax_r.text(
            x[i] + bw / 2, yx + 2.2, lbl,
            ha='center', va='bottom', fontsize=6.9, fontweight='bold', color=TEAL,
        )

    ax_r.set_xticks(x)
    ax_r.set_xticklabels(labels, fontsize=8.2)
    ax_r.set_xlabel(r'Parameters $(n, d)$', fontsize=8.3, color=INK, labelpad=2)
    ax_r.set_ylabel('Worst-case prob. (%)', fontsize=8.2, color=INK)
    ax_r.set_ylim(0, 118)
    ax_r.grid(axis='y', linestyle='--', alpha=0.35, color=SLATE)
    ax_r.set_axisbelow(True)
    ax_r.spines['top'].set_visible(False)
    ax_r.spines['right'].set_visible(False)
    ax_r.legend(loc='upper right', frameon=True, facecolor='white',
                edgecolor=BORDER, fontsize=7.3, ncol=2, columnspacing=0.9)
    ax_r.set_title(
        r'(b) Strict Conditioning Gain on $X = W_1 \setminus \{1^n\}$',
        fontsize=9.4, fontweight='bold', color=NAVY, pad=7, loc='left',
    )

    out = Path(__file__).resolve().parent / 'hero_isolation_extremals.png'
    fig.savefig(out, dpi=240)
    plt.close(fig)
    print(f'wrote {out}')


if __name__ == '__main__':
    main()
