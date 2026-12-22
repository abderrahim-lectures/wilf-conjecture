#!/usr/bin/env python3
"""Independent exact verification of the d3 P* family and P14 witnesses.

All checks use exact Python integers.  For each witness we enumerate all
multiset sums of the relevant degrees over B={m+t_i}, verify distinct residues
mod m, the prescribed levels and binomial counts, the conductor gap c-1, and
recompute alpha, d_q, |L|, W0, Phi and the strong gap.
"""
from itertools import combinations_with_replacement
from math import comb


def check_witness(name, m, rho, q, ts, expected_gap, exp_level):
    b = len(ts)
    c = q * m - rho
    gens = [m + t for t in ts]
    assert all(0 < t < m - rho for t in ts) and len(set(ts)) == b
    seen = {}
    alpha = [0] * (q + 1)
    alpha[0] = 1
    all_sums = set()
    rmax = q - 2
    for r in range(1, rmax + 1):
        vals = []
        for idx in combinations_with_replacement(range(b), r):
            z = sum(gens[i] for i in idx)
            res = z % m
            assert res not in seen, (name, 'residue collision', r, res)
            seen[res] = (r, z)
            all_sums.add(z)
            vals.append(z)
            lev = (z + rho) // m
            assert lev == exp_level(r), (name, r, lev, exp_level(r))
            assert z < c + m, (name, 'sum too large', r, z)
        assert len(vals) == comb(b + r - 1, r)
        lev = exp_level(r)
        alpha[lev] += len(vals)
    assert (rmax + 1) * min(gens) > c + m, (name, 'degree bound')
    assert (rmax + 1) * min(gens) > c
    assert (c - 1) % m not in seen, (name, 'c-1 residue covered')
    dq = sum(alpha)
    Lsize = sum((q - i) * alpha[i] for i in range(q))
    W0 = (b + 1) * Lsize - q * dq + rho
    Phi = -comb(b + 1, 3) - sum(comb(b + 1 + r - 2, r) for r in range(4, q))
    gap = W0 - rho - Phi
    assert gap == expected_gap, (name, gap, expected_gap)
    print(f"{name}: OK m={m} rho={rho} c={c} n={b+1} dq={dq} |L|={Lsize} "
          f"W0-rho={W0-rho} Phi={Phi} strong_gap={gap}")
    return dict(m=m, rho=rho, c=c, q=q, n=b + 1, dq=dq, L=Lsize, W0=W0, Phi=Phi, gap=gap)


def main():
    # q=12 P* family, n=6..9
    fam = {
        6: (10_000_000, 7_500_000,
            [2099886, 2114254, 2118565, 2150207, 2232556], -126),
        7: (120_000_000_000_000, 90_000_000_000_000,
            [25105874957492, 25208460025999, 25868231286171,
             26281470876252, 26804197375895, 26997408896217], -406),
        8: (120_000_000_000_000, 90_000_000_000_000,
            [25097516446270, 25301013578757, 25421449382197, 25812722513303,
             25828766746635, 26116687754176, 26783474178872], -736),
        9: (120_000_000_000_000, 90_000_000_000_000,
            [25408616915470, 25585718914900, 25734786503995, 25743056980660,
             26020066681834, 26331003054977, 26346313365202, 26489780539321], -351),
    }
    for n, (m, rho, ts, gap) in fam.items():
        check_witness(f"P* q=12,n={n}", m, rho, 12, ts, gap,
                      lambda r: 1 if r == 1 else (r + 1 if r <= 5 else r + 2))
    # q=14 P14 n=4
    m = 112 * 10**12
    rho = 3 * m // 4
    ts = [20071999864748, 20623347348957, 20884107996871]
    check_witness("P14 q=14,n=4", m, rho, 14, ts, -14,
                  lambda r: 1 if r == 1 else (r + 1 if r <= 6 else r + 2))


if __name__ == '__main__':
    main()
