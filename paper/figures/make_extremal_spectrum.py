"""Generate exhaustive isolating-count spectrum figure for n=4 and n=5 clutters."""

# Standard Library
from collections import Counter
from itertools import product
from pathlib import Path

# Third Party
import matplotlib.pyplot as plt
import numpy as np

NAVY = '#143059'
TEAL = '#0F766E'
AMBER = '#C27803'
SLATE = '#64748B'
BORDER = '#CBD5E1'
INK = '#0F172A'


def iter_clutters(choices, used=()):
    if used:
        yield used
    while choices:
        x, *choices = choices
        others = [y for y in choices if x & y not in (x, y)]
        yield from iter_clutters(others, used + (x,))


def count_spectrum(n, levels):
    num_subsets = 1 << n
    rows = []
    for w in product(levels, repeat=n):
        costs = [0] * num_subsets
        for mask in range(1, num_subsets):
            lsb = mask & -mask
            costs[mask] = costs[mask ^ lsb] + w[lsb.bit_length() - 1]
        rows.append(tuple(costs))
    counts = Counter()
    for edges in iter_clutters(list(range(num_subsets))):
        total = 0
        for costs in rows:
            best = costs[edges[0]]
            ties = 1
            for e in edges[1:]:
                c = costs[e]
                if c < best:
                    best = c
                    ties = 1
                elif c == best:
                    ties += 1
            if ties == 1:
                total += 1
        counts[total] += 1
    return counts


def main() -> None:
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'axes.edgecolor': BORDER,
        'axes.linewidth': 0.9,
    })

    c_n4_d3 = count_spectrum(4, (1, 2, 3))
    c_n5_d2 = count_spectrum(5, (1, 2))

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(10.4, 2.85), dpi=240, facecolor='white',
        gridspec_kw={'wspace': 0.24, 'left': 0.065, 'right': 0.985,
                     'top': 0.84, 'bottom': 0.19},
    )

    # Panel (a): n = 4, d = 3 (167 clutters, floor = 36)
    xs1 = sorted(c_n4_d3)
    ys1 = [c_n4_d3[k] for k in xs1]
    colors1 = [AMBER if k == 36 else NAVY for k in xs1]
    ax1.bar(xs1, ys1, width=1.1, color=colors1, edgecolor='none', alpha=0.90)
    ax1.axvline(36, color=AMBER, linestyle='--', linewidth=1.2)
    next1 = min(k for k in xs1 if k > 36)
    ax1.text(
        38.5, 30.2,
        'Floor = 36 (5 extremals: $S_4, \\overline{S}_4, 3\\times C_4$)',
        ha='left', va='center',
        fontsize=7.8, fontweight='bold', color=AMBER,
        bbox={'boxstyle': 'round,pad=0.25', 'facecolor': 'white', 'edgecolor': AMBER, 'alpha': 0.96, 'lw': 0.8},
        zorder=5,
    )
    ax1.annotate(
        '', xy=(36.25, c_n4_d3[36] + 0.5), xytext=(38.3, 29.8),
        arrowprops={'arrowstyle': '->', 'color': AMBER, 'lw': 1.2, 'connectionstyle': 'arc3,rad=0.12'},
        zorder=4,
    )
    ax1.text(
        40.2, 20.5,
        f'Next: {next1} (gap +{next1 - 36})',
        ha='left', va='center',
        fontsize=7.3, color=NAVY,
        bbox={'boxstyle': 'round,pad=0.22', 'facecolor': 'white', 'edgecolor': BORDER, 'alpha': 0.96, 'lw': 0.8},
        zorder=5,
    )
    ax1.annotate(
        '', xy=(next1, c_n4_d3[next1] + 0.5), xytext=(40.8, 18.8),
        arrowprops={'arrowstyle': '->', 'color': NAVY, 'lw': 1.0, 'connectionstyle': 'arc3,rad=0.08'},
        zorder=4,
    )
    ax1.set_ylim(0, 34.5)
    ax1.set_title(
        r'(a) All $D(4)-1 = 167$ Clutters ($n=4$, $g=(1,2,3)$)',
        fontsize=9.6, fontweight='bold', color=NAVY, pad=9, loc='left',
    )
    ax1.set_xlabel(r'Total isolating assignments $|Z(H,3,g)|$', fontsize=8.6, color=INK)
    ax1.set_ylabel('Number of labeled clutters', fontsize=8.6, color=INK)
    ax1.grid(axis='y', linestyle='--', alpha=0.35, color=SLATE)
    ax1.set_axisbelow(True)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # Panel (b): n = 5, d = 2 (7,580 clutters, floor = 5)
    xs2 = sorted(c_n5_d2)
    ys2 = [c_n5_d2[k] for k in xs2]
    colors2 = [TEAL if k == 5 else NAVY for k in xs2]
    ax2.bar(xs2, ys2, width=0.72, color=colors2, edgecolor='none', alpha=0.90)
    ax2.set_yscale('log')
    ax2.axvline(5, color=TEAL, linestyle='--', linewidth=1.2)
    next2 = min(k for k in xs2 if k > 5)
    ax2.text(
        6.8, 16500,
        'Floor = 5 (only 2 extremals: $S_5, \\overline{S}_5$)',
        ha='left', va='center',
        fontsize=7.8, fontweight='bold', color=TEAL,
        bbox={'boxstyle': 'round,pad=0.25', 'facecolor': 'white', 'edgecolor': TEAL, 'alpha': 0.96, 'lw': 0.8},
        zorder=5,
    )
    ax2.annotate(
        '', xy=(5.18, c_n5_d2[5] + 0.4), xytext=(6.6, 15500),
        arrowprops={'arrowstyle': '->', 'color': TEAL, 'lw': 1.2, 'connectionstyle': 'arc3,rad=0.06'},
        zorder=4,
    )
    ax2.text(
        8.2, 3600,
        f'Next: {next2} ({c_n5_d2[next2]} clutters)',
        ha='left', va='center',
        fontsize=7.6, color=NAVY,
        bbox={'boxstyle': 'round,pad=0.23', 'facecolor': 'white', 'edgecolor': BORDER, 'alpha': 0.96, 'lw': 0.8},
        zorder=5,
    )
    ax2.annotate(
        '', xy=(next2, c_n5_d2[next2] * 1.25), xytext=(8.0, 3400),
        arrowprops={'arrowstyle': '->', 'color': NAVY, 'lw': 1.0, 'connectionstyle': 'arc3,rad=0.10'},
        zorder=4,
    )
    ax2.set_title(
        r'(b) All $D(5)-1 = 7{,}580$ Clutters ($n=5$, $g=(1,2)$)',
        fontsize=9.6, fontweight='bold', color=NAVY, pad=9, loc='left',
    )
    ax2.set_xlabel(r'Total isolating assignments $|Z(H,2,g)|$', fontsize=8.6, color=INK)
    ax2.set_ylabel('Number of labeled clutters (log scale)', fontsize=8.6, color=INK)
    ax2.set_ylim(0.8, 38000)
    ax2.grid(axis='y', linestyle='--', alpha=0.35, color=SLATE)
    ax2.set_axisbelow(True)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    out = Path(__file__).resolve().parent / 'fig_extremal_spectrum.png'
    fig.savefig(out, dpi=240)
    plt.close(fig)
    print(f'wrote {out}')


if __name__ == '__main__':
    main()
