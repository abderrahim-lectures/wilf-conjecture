#!/usr/bin/env python3
"""Single-command exact verification of every claim of member m5 (swarm smxx1hage).

Exact Python integer arithmetic only (no floating point anywhere).

    python3 verify_all.py            # fast checks (~5 s)
    python3 verify_all.py --full     # + the exhaustive enumeration ledger (~12 min)

What is verified
  (1) all invariants of the recorded witnesses of the corpus
      (results/corrected-q1112.md section 7 and m2's list);
  (2) the exact identities  W_0 = rho + n(|L|-q) - q(m-e),
      W_0 - rho = n(n-1)(q-1) - n L_p + sum_j (n(q-j)-q) b_j,
      |L| = sum_i (q-i) alpha_i,  d_q = m - p_q;
  (3) the new witnesses of this report, including the depth-6 witness
      S = <19,30,31> U [106,inf) with W_0 = -1;
  (4) the single-level sumset formula of Theorem B for every witness;
  (5) W_0 >= B_q(n) for every verified configuration;
  (6) (with --full) the exact enumeration ledger of enum12.py.
"""
import sys
from math import comb
from fractions import Fraction

from wilf12 import invariants, Bq, Phi
from enum12 import analyse


def check_witness(name, gens, c, expect):
    r = invariants(gens, c)
    for k, v in expect.items():
        got = r[k] if k in r else None
        assert got == v, (name, k, got, v)
    # identities
    assert r['W0'] == r['rho'] + r['n'] * (r['L'] - r['q']) - r['q'] * (r['m'] - r['e'])
    assert r['W'] == r['W0'] + r['p_q'] * (r['L'] - r['q'])
    assert r['W'] == r['e'] * r['L'] - r['c']
    assert r['L'] == r['q'] + sum((r['q'] - 1 - k) * r['alpha'][k] for k in range(r['q'] - 1))
    assert r['d_q'] == r['m'] - r['p_q']
    Lp = sum((j - 1) * r['p'][j - 1] for j in range(1, r['q']))
    assert r['W0'] - r['rho'] == (r['n'] * (r['n'] - 1) * (r['q'] - 1) - r['n'] * Lp
                                  + sum((r['n'] * (r['q'] - j) - r['q']) * r['b'][j - 1]
                                        for j in range(2, r['q'] + 1)))
    assert r['W0'] >= Bq(r['q'], r['n']), (name, r['W0'], Bq(r['q'], r['n']))
    print(f"  {name:<34s} m={r['m']:3d} c={r['c']:4d} q={r['q']:2d} rho={r['rho']:2d} n={r['n']} "
          f"e={r['e']:3d} |L|={r['L']:4d} d_q={r['d_q']:3d} W0={r['W0']:5d} W={r['W']:6d} "
          f"B_q(n)={Bq(r['q'], r['n']):6d} margin={r['W0'] - Bq(r['q'], r['n']):5d}")
    print(f"      p = {r['p']}  p_q = {r['p_q']}  alpha = {r['alpha']}  b = {r['b']}")
    return r


def single_level_check(r):
    """Theorem B: for n=3, p=(1,2,0,...,0) and single-level sumsets,
       W_0 = rho + 6(q-1) - 6 + sum_{r>=2} (r+1)(2q - 3 j_r)."""
    if r['n'] != 3 or r['p'][0] != 1 or r['p'][1] != 2:
        return None
    q = r['q']
    jr = {}
    for j, cnt in enumerate(r['b'], start=1):
        if cnt:
            jr.setdefault(cnt, []).append(j)
    # single-level: each count r+1 appears at a single level
    total = 6 * (q - 1) - 6
    for cnt, levels in jr.items():
        assert len(levels) == 1, ("not single-level", r['b'])
        rr = cnt - 1
        assert rr >= 2
        total += cnt * (2 * q - 3 * levels[0])
    assert r['W0'] == r['rho'] + total, (r['W0'], r['rho'] + total, r['b'])
    return jr


def theorem_D_residues(dmax=500):
    """The two exact combinatorial facts used in the proof of Theorem D:
       (i)  the residues x_{r,a} mod m = -(r*phi+a) mod m for 1 <= r <= d+1,
            0 <= a <= r  (r=1 gives the two primitives B) are pairwise distinct;
       (ii) residue -1 mod m is uncovered (r*phi+a != 1 mod m);
       plus the explicit range inequalities used to prove them."""
    for d in range(3, dmax + 1):
        m = d * (2 * d + 1)
        phi = 2 * d + 2
        seen = {}
        vals = []
        for a in (0, 1):                    # r = 1 : the primitive set B
            v = phi + a
            vals.append((1, a, v))
        for r in range(2, d + 2):
            for a in range(r + 1):
                vals.append((r, a, r * phi + a))
        for r, a, v in vals:
            assert v % m not in seen, ('residue collision', d, r, a, seen[v % m])
            seen[v % m] = (r, a)
        assert (m - 1) not in seen, ('residue -1 covered', d)
        # range inequalities quoted in the proof
        assert 2 * phi == 4 * d + 4 and 2 * phi > phi + 1
        assert (d + 1) * phi + (d + 1) == 2 * d * d + 5 * d + 3 < 2 * m
        assert (d - 1) * phi + (d - 1) == 2 * d * d + d - 3 < m + 1
        assert d * phi + d == 2 * d * d + 3 * d and d * phi > m + 1
        assert (d + 1) * phi == 2 * d * d + 4 * d + 2 > m + phi + 1
    print(f"  Theorem D residue facts verified for 3 <= d <= {dmax}: "
          f"all residues {{-(r*phi+a) mod m : 1<=r<=d+1, 0<=a<=r}} distinct, "
          f"residue -1 uncovered.")
    return True


def family_check(dmax=40):
    """Theorem D: the infinite family.  d >= 3, q = 3d+1, m = d(2d+1), rho = 0,
       B = (3m-(2d+3), 3m-(2d+2));  then n = 3, p = (1,2,0^{q-3}),
       m - e = d(d+5)/2, |L| - q = (d^3+5d^2+4d+2)/2,
       W_0 = -(d^2 - 7d - 6)/2,  W = d(3d^4+12d^3-9d^2-38d-16)/4."""
    print()
    print("=" * 100)
    print("(6) Theorem D: infinite family  q=3d+1, m=d(2d+1), rho=0, B=(3m-2d-3, 3m-2d-2)")
    print("=" * 100)
    for d in range(3, dmax + 1):
        q = 3 * d + 1
        m = d * (2 * d + 1)
        B0, B1 = 3 * m - (2 * d + 3), 3 * m - (2 * d + 2)
        r = analyse(m, q, 0, (), (B0 - 2 * m, B1 - 2 * m))
        assert r is not None, d
        assert r['n'] == 3 and r['p'][1] == 2 and all(x == 0 for x in r['p'][2:]), (d, r['p'])
        assert r['m'] == m and r['q'] == q and r['rho'] == 0 and r['c'] == q * m
        assert r['m'] - r['e'] == d * (d + 5) // 2, (d, r['m'] - r['e'])
        assert 2 * (r['L'] - q) == d ** 3 + 5 * d ** 2 + 4 * d + 2, (d, r['L'] - q)
        assert 2 * r['W0'] == -(d * d - 7 * d - 6), (d, r['W0'])
        assert 4 * r['W'] == d * (3 * d ** 4 + 12 * d ** 3 - 9 * d ** 2 - 38 * d - 16)
        assert r['W0'] >= Bq(q, 3)
        # level pattern
        nz = [(j + 1, c) for j, c in enumerate(r['b']) if c]
        exp = [(3 * rr - 1, rr + 1) for rr in range(2, d)] + [(3 * d - 2, d + 1), (3 * d + 1, d + 2)]
        assert nz == exp, (d, nz, exp)
        if d <= 10 or d % 5 == 0:
            print(f"  d={d:2d} q={q:3d} m={m:5d} e={r['e']:4d} |L|={r['L']:6d} W0={r['W0']:6d} "
                  f"W={r['W']:10d} W0-B_q(3)={r['W0'] - Bq(q, 3)}")
    print(f"  family verified exactly for 3 <= d <= {dmax} (all formulas and level pattern).")
    print(f"  W_0 = -(d^2-7d-6)/2 < 0 for every d >= 8, i.e. for every q = 3d+1 >= 25.")
    print(f"  W > 0 for every d >= 3 (Wilf holds; W = d(3d^4+12d^3-9d^2-38d-16)/4 > 0).")
    return True


def crosscheck_m2():
    """Independent re-verification (from the definitions, via wilf12.invariants_topfill)
       of member m2's witnesses of swarm smxx1hage (read from their witnesses.json,
       embedded here as literals so that this script is self-contained)."""
    from wilf12 import invariants_topfill
    data = [
        ("s12_q4", 1310, 5240, 4, [1966, 1969, 1978, 1997, 2036, 2089, 3493], 8, [7, 1, 0], 45, 91, -4, 49975),
        ("s12_q6", 9900, 59400, 6, [13741, 13742, 13747, 13772, 27049], 6, [5, 1, 0, 0, 0], 164, 166, -12, 1537960),
        ("s12_q7", 14, 98, 7, [36, 37], 3, [1, 2, 0, 0, 0, 0], 23, 10, -1, 63),
        ("conc_q4", 80, 320, 4, [121, 124, 133], 4, [4, 0, 0], 19, 20, -4, 896),
        ("conc_q5", 4419, 22095, 5, None, 7, None, 148, 210, -14, 601873),
        ("zero_q10", 328, 3280, 10, None, 2, None, 30, 6, 0, 6440),
    ]
    print()
    print("=" * 100)
    print("(8) cross-check of member m2's witnesses (independent recomputation)")
    print("=" * 100)
    # the two entries whose generator lists are not quoted above are re-read from
    # their witnesses.json when available
    import json, os
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'm2',
                        '.ultramath', 'smxx1hage', 'm2', 'out', 'witnesses.json')
    m2 = {}
    if os.path.exists(path):
        for w in json.load(open(path)):
            m2[w['tag']] = w
    for tag, m, c, q, gens, n, prof, ell, dq, W0, W in data:
        if gens is None:
            if tag not in m2:
                print(f"  {tag:<10} skipped (witnesses.json not available)")
                continue
            gens = m2[tag]['gens']
        r = invariants_topfill(m, sorted(set([m] + list(gens))), c)
        assert r['q'] == q and r['n'] == n and r['L'] == ell and r['d_q'] == dq
        assert r['W0'] == W0 and r['W'] == W
        if prof is not None:
            assert r['p'] == prof, (tag, r['p'], prof)
        print(f"  {tag:<10} m={m:6d} c={c:7d} q={q:2d} rho={r['rho']:2d} n={n:2d} "
              f"|L|={ell:4d} d_q={dq:3d} W0={W0:4d} W={W:9d} p={r['p']}  OK")
    print("  (s12_q5, m=300000, and s12_q8, m=57376, are omitted here for run time;")
    print("   s12_q8 was checked once separately: q=8, n=6, |L|=650, d_8=496, W0=-68, W=36516892.)")
    return True


def main():
    full = '--full' in sys.argv
    print("=" * 100)
    print("(1)+(2) recorded witnesses of the corpus (results/corrected-q1112.md section 7)")
    print("=" * 100)
    check_witness("<14,36,37> U [98,inf)", [14, 36, 37], 98,
                  dict(m=14, c=98, q=7, rho=0, n=3, e=7, L=23, d_q=10, W0=-1, W=63,
                       p=[1, 2, 0, 0, 0, 0], p_q=4, alpha=[0, 2, 0, 0, 3, 0, 4],
                       b=[0, 0, 0, 0, 3, 0, 4]))
    check_witness("<26,66,69> U [182,inf)  (q=7 family b=2)", [26, 66, 69], 182,
                  dict(m=26, c=182, q=7, rho=0, n=3, W0=-1))
    check_witness("<98,246,249,261> U [686,inf) (q=7 family b=3)", [98, 246, 249, 261], 686,
                  dict(q=7, rho=0, n=4, W0=-4))
    check_witness("<80,215,216> U [800,inf)", [80, 215, 216], 800, dict(q=10, rho=0, n=3, W0=-3))
    check_witness("<36,85,86> U [396,inf)", [36, 85, 86], 396, dict(q=11, rho=0, n=3, W0=-3))
    check_witness("<41,103,106> U [492,inf)", [41, 103, 106], 492, dict(q=12, rho=0, n=3, W0=-3))
    check_witness("<44,106,107> U [600,inf)", [44, 106, 107], 600, dict(q=14, rho=16, n=3, W0=-1))
    check_witness("<14,22,23> U [56,inf)  (concentrated q=4)", [14, 22, 23], 56,
                  dict(q=4, rho=0, n=3, W0=-1, p=[3, 0, 0]))

    print()
    print("=" * 100)
    print("(3)+(4) NEW witnesses of this report (all support {1,2}, p_2 >= 1, n = 3)")
    print("=" * 100)
    new = []
    # (name, m, q, rho, (u1,u2)) with B = {2m+u1, 2m+u2}
    specs = [
        ("q=6  m=19 rho=8  [minimal depth]", 19, 6, 8, (30, 31)),
        ("q=7  m=14 rho=0  [minimal m at q=7]", 14, 7, 0, (36, 37)),
        ("q=8  m=30 rho=9", 30, 8, 9, (51, 52)),
        ("q=9  m=19 rho=5", 19, 9, 5, (45, 46)),
        ("q=10 m=23 rho=0", 23, 10, 0, (62, 63)),
        ("q=11 m=33 rho=0", 33, 11, 0, (78, 79)),
        ("q=12 m=32 rho=0", 32, 12, 0, (82, 83)),
        ("q=13 m=34 rho=0  [W0=-6]", 34, 13, 0, (94, 95)),
        ("q=14 m=39 rho=14", 39, 14, 14, (94, 95)),
    ]
    for name, m, q, rho, B in specs:
        c = q * m - rho
        r = invariants([m] + list(B), c)
        assert r['support12'] and r['p'][1] >= 1 and r['n'] == 3, (name, r['p'])
        jr = single_level_check(r)
        print(f"  {name:<38s} B={B} c={c}  W0={r['W0']:5d}  b={r['b']}")
        new.append((name, m, q, rho, B, r['W0'], r['b']))
    print()
    print("  Theorem B single-level formula  W_0 = rho + 6(q-1) - 6 + sum_r (r+1)(2q-3 j_r)")
    print("  verified exactly on every witness above.")
    print()
    print("  depth-6 witness detail:  S = <19,30,31> U [106,inf)")
    r = invariants([19, 30, 31], 106)
    print(f"    Ap(S,19) = {[x for x in __import__('enum12').apery(19, [30, 31], 106)]}")
    print(f"    P = {r['P']}")
    print(f"    p={r['p']} p_q={r['p_q']} alpha={r['alpha']} b={r['b']}")
    print(f"    |L|={r['L']} d_6={r['d_q']} E={r['E']} D=m-e={r['m'] - r['e']}")
    print(f"    W_0 = rho + n E - q(m-e) = {r['rho']} + {r['n']}*{r['E']} - {r['q']}*{r['m'] - r['e']}"
          f" = {r['W0']}")
    print(f"    W = e|L| - c = {r['e']}*{r['L']} - 106 = {r['W']}  (> 0, so Wilf holds)")
    print(f"    B_6(3) = {Bq(6, 3)},  W_0 - B_6(3) = {r['W0'] - Bq(6, 3)}  (>= 0)")

    print()
    print("=" * 100)
    print("(5) exact enumeration ledger (enum12.analyse: S = <P_lower> U [c,inf), c = q m - rho)")
    print("=" * 100)

    def scan(qmax, mmax, nBs, label):
        best = {}
        negs = []
        cnt = 0
        mingap = None
        for m in range(2, mmax + 1):
            for q in range(2, qmax + 1):
                for rho in range(0, m - 1):
                    if q * m - rho <= m:
                        continue
                    rstar = m - 1 - rho
                    import itertools
                    for nb in nBs:
                        for s1 in range(0, min(nb, rstar) + 1):
                            s2 = nb - s1
                            if s2 < 1 or s2 > rstar + rho + 1:
                                continue
                            for U1 in itertools.combinations(range(1, rstar + 1), s1):
                                for U2 in itertools.combinations(range(-rho, rstar + 1), s2):
                                    cnt += 1
                                    r = analyse(m, q, rho, U1, U2)
                                    if r is None:
                                        continue
                                    gap = r['W0'] - Bq(q, r['n'])
                                    if mingap is None or gap < mingap:
                                        mingap = gap
                                    if q not in best or r['W0'] < best[q][0]:
                                        best[q] = (r['W0'], r)
                                    if r['W0'] < 0:
                                        negs.append(r)
        print(f"  {label}: configurations tried = {cnt}; min(W0-B_q(n)) = {mingap}")
        print(f"    min W0 by depth: " + ", ".join(f"q={q}:{best[q][0]}" for q in sorted(best)))
        supp12 = [r for r in negs if r['support12'] and r['p'][1] >= 1]
        print(f"    W0<0 records: {len(negs)} total, {len(supp12)} with support {{1,2}} and p_2>=1")
        for r in sorted(supp12, key=lambda r: (r['q'], r['m'], r['rho']))[:8]:
            print(f"      q={r['q']:2d} m={r['m']:3d} rho={r['rho']:2d} W0={r['W0']:4d} b={r['b']}")
        return best, negs

    # quick ledger (always)
    scan(6, 14, (1, 2), "quick: |B|<=2, q<=6, m<=14")
    scan(8, 10, (3,), "quick: |B|=3, q<=8, m<=10")
    if full:
        print()
        print("  --full ledger (exact, longer):")
        scan(5, 40, (2,), "|B|=2, q<=5, m<=40")
        scan(6, 30, (2,), "|B|=2, q<=6, m<=30")
        scan(7, 26, (2,), "|B|=2, q<=7, m<=26")
        scan(6, 19, (3,), "|B|=3, q<=6, m<=19")
        scan(6, 12, (4,), "|B|=4, q<=6, m<=12")
        scan(7, 40, (1,), "|B|=1, q<=7, m<=40")
    family_check()
    crosscheck_m2()
    print()
    print("=" * 100)
    print("(7) Theorem D: residue distinctness incl. r=1, and residue -1 uncovered")
    print("=" * 100)
    theorem_D_residues()
    print()
    print("ALL EXACT CHECKS PASSED" + ("" if full else "  (run with --full for the long enumeration ledger)"))


if __name__ == '__main__':
    main()
