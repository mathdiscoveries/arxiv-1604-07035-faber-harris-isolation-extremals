"""Hermetic exact computation script for Isolation Lemma extremals."""

# Standard Library
from fractions import Fraction
from itertools import product

# First Party
from ouropen_emit import Emitter


def iter_clutters(choices, used=()):
    """Yield every nonempty clutter over a subset of bitmask choices."""
    if used:
        yield used
    while choices:
        x, *choices = choices
        others = [y for y in choices if x & y not in (x, y)]
        yield from iter_clutters(others, used + (x,))


def is_extremal_clutter(edges, n):
    """Test whether a clutter is S_n, bar(S)_n, or (at n = 4) C_4."""
    if len(edges) != n:
        return False
    sizes = {e.bit_count() for e in edges}
    if sizes in ({1}, {n - 1}):
        return True
    return (
        n == 4 and sizes == {2} and all(
            sum((e >> i) & 1 for e in edges) == 2 for i in range(n)
        )
    )


def enumerate_clutters(n, levels):
    """Exhaustively count isolating vectors for all nonempty clutters on [n]."""
    d = len(levels)
    num_subsets = 1 << n
    rows = []
    for w in product(levels, repeat=n):
        costs = [0] * num_subsets
        for mask in range(1, num_subsets):
            lsb = mask & -mask
            costs[mask] = costs[mask ^ lsb] + w[lsb.bit_length() - 1]
        in_x = min(w) == levels[0] < max(w)
        rows.append((in_x, tuple(costs)))

    base = n * sum(j ** (n - 1) for j in range(d))
    layer_limit = n * ((d - 1) ** (n - 1))
    all_clutters = list(iter_clutters(list(range(num_subsets))))

    seen = 0
    eq_total = 0
    eq_cond = 0
    min_nonext = None
    hist_keys = set()
    for edges in all_clutters:
        total = 0
        cond = 0
        for in_x, costs in rows:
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
                if in_x:
                    cond += 1
        seen += 1
        hist_keys.add(total)
        assert total >= base
        assert cond >= layer_limit
        pred = is_extremal_clutter(edges, n)
        assert (total == base) == pred
        if pred:
            eq_total += 1
        else:
            if min_nonext is None or total < min_nonext:
                min_nonext = total
        if cond == layer_limit:
            eq_cond += 1

    sorted_keys = sorted(hist_keys)
    assert sorted_keys[0] == base
    if len(sorted_keys) > 1:
        assert sorted_keys[1] == min_nonext

    return {
        'clutters': seen,
        'base': base,
        'layer_limit': layer_limit,
        'eq_total': eq_total,
        'eq_cond': eq_cond,
        'min_nonext': min_nonext,
    }


def run_box1_checks():
    """Execute the exact mathematical checks shown in Box 1."""
    nicomachus_vals = []
    for d in range(2, 6):
        c4_iso = sum(
            1 for w in product(range(1, d + 1), repeat=4)
            if w[0] != w[2] and w[1] != w[3]
        )
        bound = 4 * sum(j**3 for j in range(d))
        assert c4_iso == d * d * (d - 1) * (d - 1) == bound
        print(f"d={d}: |Z(C_4, d, g)| = {c4_iso}")
        nicomachus_vals.append(c4_iso)
    return nicomachus_vals


def main() -> None:
    em = Emitter()

    # 1. Exhaustive clutter census across n = 2..5 and five score profiles
    two_level_scores = ((1, 2), (1, 100), (5, 6))
    multi_level_scores = ((1, 2, 3), (1, 5, 6, 99))

    census = {}
    for n in range(2, 6):
        profiles = two_level_scores + (multi_level_scores if n <= 4 else ())
        for levels in profiles:
            census[(n, levels)] = enumerate_clutters(n, levels)

    for n in range(2, 6):
        ref = census[(n, (1, 2))]
        for levels in two_level_scores[1:]:
            cur = census[(n, levels)]
            assert cur['clutters'] == ref['clutters']
            assert cur['eq_total'] == ref['eq_total']
            assert cur['eq_cond'] == ref['eq_cond']

    em.check(
        'exhaustive_clutter_rigidity_and_conditioning',
        all(
            census[(n, (1, 2))]['eq_total'] == exp
            for n, exp in ((2, 1), (3, 2), (4, 5), (5, 2))
        ),
    )

    for n in range(2, 6):
        em.emit(
            f'dedekind_nonempty_n{n}',
            census[(n, (1, 2))]['clutters'],
            note=f'Number of nonempty clutters on [{n}] (D({n}) - 1)',
        )
        em.emit(
            f'extremal_labeled_n{n}',
            census[(n, (1, 2))]['eq_total'],
            note=f'Number of labeled extremal clutters on [{n}]',
        )

    for n, levels, tag in (
        (2, (1, 2), 'n2_d2'),
        (3, (1, 2), 'n3_d2'),
        (4, (1, 2), 'n4_d2'),
        (4, (1, 2, 3), 'n4_d3'),
        (4, (1, 5, 6, 99), 'n4_d4'),
        (5, (1, 2), 'n5_d2'),
    ):
        row = census[(n, levels)]
        em.emit(
            f'iso_floor_{tag}',
            row['base'],
            note=f'Faber-Harris extremal floor for {tag}',
        )
        em.emit(
            f'nonext_min_{tag}',
            row['min_nonext'],
            note=f'Smallest isolating count among non-extremal clutters ({tag})',
        )
        em.emit(
            f'nonext_gap_{tag}',
            row['min_nonext'] - row['base'],
            note=f'Spectral gap above extremal floor ({tag})',
        )

    # 2. Nicomachus identity for C_4 = K_{2,2}
    box1_vals = run_box1_checks()
    nic_ok = all(
        d * d * (d - 1) * (d - 1) == 4 * sum(j ** 3 for j in range(d))
        for d in range(2, 21)
    )
    em.check('nicomachus_identity_d2_to_20', nic_ok)
    for d, val in zip(range(2, 6), box1_vals):
        em.emit(
            f'c4_iso_d{d}',
            val,
            note=f'Exact isolating count d^2(d-1)^2 = 4 sum j^3 for C_4 at d={d}',
        )

    # 3. Private (k-1)-set double-count inequality and exact excess identity
    ineq_ok = True
    for k in range(2, 13):
        best_excess = None
        for t in range(1, 16):
            lhs = Fraction(t, k) + Fraction(t * max(0, k - t), k - 1)
            if t == k:
                if lhs != 1:
                    ineq_ok = False
            else:
                if lhs <= 1:
                    ineq_ok = False
                exc = lhs - 1
                if t < k:
                    exact_exc = Fraction(1, k) + Fraction(
                        (t - 1) * (k * (k - t) - 1), k * (k - 1)
                    )
                    if exc != exact_exc:
                        ineq_ok = False
                if best_excess is None or exc < best_excess:
                    best_excess = exc
        if best_excess != Fraction(1, k):
            ineq_ok = False
    em.check('private_subset_inequality_k2_to_12', ineq_ok)

    # 4. Universal conditioning improvement on X = W_1 \ {1^n} vs W_1
    def fmt_floor_pct(frac: Fraction) -> str:
        """Return exact downward-floored two-decimal percentage floor(10^4 * frac)/100."""
        scaled = (10000 * frac.numerator) // frac.denominator
        assert Fraction(scaled, 10000) <= frac
        return f'{scaled // 100}.{scaled % 100:02d}'

    cond_grid = (
        (2, 2), (2, 3), (3, 2), (3, 3),
        (4, 2), (4, 3), (4, 4), (5, 2),
    )
    cond_ok = True
    for n, d in cond_grid:
        w1 = d ** n - (d - 1) ** n
        x_card = w1 - 1
        num = n * ((d - 1) ** (n - 1))
        p_w1 = Fraction(num, w1)
        p_x = Fraction(num, x_card)
        if not (x_card > 0 and p_x > p_w1):
            cond_ok = False
        em.emit(f'w1_n{n}_d{d}', w1, note=f'|W_1| for n={n}, d={d}')
        em.emit(f'x_n{n}_d{d}', x_card, note=f'|X| for n={n}, d={d}')
        em.emit(f'num_n{n}_d{d}', num, note=f'n(d-1)^(n-1) for n={n}, d={d}')
        em.emit(
            f'pw1_pct_n{n}_d{d}',
            fmt_floor_pct(p_w1),
            note=f'Exact downward-floored 2-dp worst-case W_1 probability (%) for n={n}, d={d}',
        )
        em.emit(
            f'px_pct_n{n}_d{d}',
            fmt_floor_pct(p_x),
            note=f'Exact downward-floored 2-dp worst-case X probability (%) for n={n}, d={d}',
        )
        em.emit(
            f'rel_gain_pct_n{n}_d{d}',
            fmt_floor_pct(Fraction(1, x_card)),
            note=f'Exact downward-floored 2-dp relative gain 1/|X| (%) for n={n}, d={d}',
        )
    em.check('strict_conditioning_improvement_grid', cond_ok)

    # 5. Printed formula defects in arXiv:1604.07035v4 section 7(3)
    n_ex, d_ex = 2, 3
    w1_ex = d_ex ** n_ex - (d_ex - 1) ** n_ex
    printed_denom_ex = d_ex ** n_ex - (d_ex - 1) ** (n_ex - 1)
    num_ex = n_ex * ((d_ex - 1) ** (n_ex - 1))
    em.check(
        'printed_denom_typo_witness_n2_d3',
        w1_ex < printed_denom_ex and Fraction(num_ex, w1_ex) > Fraction(num_ex, printed_denom_ex),
    )
    em.emit(
        'printed_denom_n2_d3',
        printed_denom_ex,
        note='Printed denominator 3^2 - 2^1 in arXiv:1604.07035v4 §7(3)',
    )
    em.emit(
        'total_sweep_profiles',
        len(census),
        note='Total (n, g) exhaustive clutter sweeps verified',
    )

    em.save()


if __name__ == '__main__':
    main()
