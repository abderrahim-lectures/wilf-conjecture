#!/usr/bin/env python3
"""Independent audit of the m7 (d3) additive-constraint findings.

1. Reimplements the Boolean activation table enumeration and the four
   constraints (C), two-sided k-sumset exclusion (C+-), level-1 shift (S1),
   residue-sum packing (RS), and pure-power carry (PP) from the definitions.
2. Verifies the screening claims for q=8..12, n=2..q.
3. Independently verifies the explicit q=12, n=6 P* witness.
All arithmetic exact (int / fractions.Fraction).
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb
import json, os


def Bc(n, r):
    return comb(n + r - 2, r)


def phi(q, n):
    return -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))


def iter_paths(q):
    inf = q + 1

    def rec(r, start, cur):
        if r == q + 1:
            yield tuple(cur)
            return
        mx = min(r, q - r + 1)
        for a in range(start, mx + 1):
            yield from rec(r + 1, a, cur + [a])
        yield from rec(r + 1, inf, cur + [inf])

    yield from rec(2, 1, [])


def beta_of(q, n, path):
    beta = {}
    for r in range(2, q + 1):
        a = path[r - 2]
        if a <= q - r + 1:
            beta[(r + a - 1, r)] = Bc(n, r)
    return beta


def gap(q, n, beta):
    val = n * (n - 1) * (q - 1)
    for (j, r), v in beta.items():
        val += (n * (q - j) - q) * v
    return val - phi(q, n)


def check_C(q, n, beta):
    es = list(beta.items())
    for (u, r), bu in es:
        for (v, s), bv in es:
            t = r + s
            if t > q:
                continue
            K = min(q, u + v - 2)
            lhs = bu + bv - 1 + sum(beta.get((j, t), 0) for j in range(t, K + 1))
            if lhs > Bc(n, t):
                return False
    return True


def check_Ctwo(q, n, beta, kmax=None):
    """Two-sided k-sumset exclusion (C+-), for all 2<=k<=q by default."""
    es = [(u, r, v) for (u, r), v in beta.items()]
    qlim = kmax if kmax is not None else q
    for k in range(2, qlim + 1):
        for src in combinations_with_replacement(es, k):
            t = sum(x[1] for x in src)
            if t > q:
                continue
            U = sum(x[0] for x in src)
            lhs = sum(x[2] for x in src) - (k - 1)
            for (j, r), w in beta.items():
                if r == t and (j <= U - k or j >= U + k):
                    lhs += w
            if lhs > Bc(n, t):
                return False
    return True


def check_S1(q, n, beta):
    b = n - 1
    entries = [(1, 1, b)] + [(u, r, v) for (u, r), v in beta.items()]
    for (u, r, v) in entries:
        for h in range(1, q - r + 1):
            t = r + h
            lo, hi = u + h, u + 2 * h
            lhs = v + h * b - h
            for (j, rr), w in beta.items():
                if rr == t and not (lo <= j <= hi):
                    lhs += w
            if lhs > Bc(n, t):
                return False
    return True


# ---- independent exact Fourier--Motzkin (strict inequalities) ----

def fm_eliminate(rows, var):
    pos, neg, zero = [], [], []
    for co, rhs, st in rows:
        c = co[var]
        if c > 0:
            pos.append((co, rhs, st))
        elif c < 0:
            neg.append((co, rhs, st))
        else:
            zero.append((co, rhs, st))
    out = list(zero)
    nv = len(rows[0][0])
    for coP, rP, stP in pos:
        cP = coP[var]
        for coN, rN, stN in neg:
            cN = coN[var]
            wP, wN = -cN, cP
            co = tuple(wP * coP[i] + wN * coN[i] for i in range(nv))
            out.append((co, wP * rP + wN * rN, stP or stN))
    return out


def fm_feasible(rows, nvars):
    rows = [(tuple(F(x) for x in co), F(rhs), bool(st)) for co, rhs, st in rows]
    cur = rows
    for iv in range(nvars - 1, -1, -1):
        cur = fm_eliminate(cur, iv)
        nxt = []
        for co, rhs, st in cur:
            if all(c == 0 for c in co):
                if rhs < 0 or (rhs == 0 and st):
                    return False
            else:
                nxt.append((co, rhs, st))
        cur = nxt
    return all(not (rhs < 0 or (rhs == 0 and st)) for co, rhs, st in cur)


def pp_feasible(q, n, path):
    b = n - 1
    rows = [
        ([-1, 0, 0], 0, False),   # s >= 0
        ([1, 0, 0], 1, True),     # s < 1
        ([-1, 0, 0], 0, True),    # A > 0
        ([1, 0, 1], 1, True),     # B+s < 1
    ]
    if b >= 2:
        rows.append(([0, 1, -1], 0, True))  # A < B
    for idx, r in enumerate(range(2, q + 1)):
        a = path[idx]
        if a <= q - r + 1:
            k = a - 1
            rows.append(([-1, -r, 0], -k, False))   # k <= rA+s
            rows.append(([1, 0, r], k + 1, True))   # rB+s < k+1
    return fm_feasible(rows, 3)


def rs_feasible(q, n, path):
    b = n - 1
    Bsum = b * (b + 1) // 2
    rows = [
        ([-1, 0, 0], -1, False),           # m>=1
        ([0, -1, 0], 0, False),            # rho>=0
        ([-1, 1, 0], -1, False),           # rho<=m-1
        ([0, 0, -1], -Bsum, False),        # T>=b(b+1)/2
        ([-b, b, 1], -Bsum, False),        # T<=b(m-rho)-b(b+1)/2
    ]
    for idx, r in enumerate(range(2, q + 1)):
        a = path[idx]
        if a <= q - r + 1:
            k = a - 1
            Br = Bc(n, r)
            rows.append(([b * k, -b, -r], F(-b * (Br - 1), 2), False))
            rows.append(([-b * (k + 1), b, r], F(-b * (Br + 1), 2), False))
    return fm_feasible(rows, 3)


def screen_boolean():
    out = {}
    problems = []
    for q in range(8, 13):
        paths = list(iter_paths(q))
        for n in range(2, q + 1):
            survivors = []
            for p in paths:
                beta = beta_of(q, n, p)
                g = gap(q, n, beta)
                if g >= 0:
                    continue
                if not check_C(q, n, beta):
                    continue
                c2 = check_Ctwo(q, n, beta)
                s1 = check_S1(q, n, beta)
                rs = rs_feasible(q, n, p)
                pp = pp_feasible(q, n, p)
                survivors.append(dict(path=list(p), gap=g, C2=c2, S1=s1, RS=rs, PP=pp))
            out[f"{q},{n}"] = survivors
            if survivors:
                print(f"q={q} n={n}: C-survivors={len(survivors)}; "
                      f"C2={sum(x['C2'] for x in survivors)}, "
                      f"S1={sum(x['S1'] for x in survivors)}, "
                      f"RS={sum(x['RS'] for x in survivors)}, "
                      f"PP={sum(x['PP'] for x in survivors)}")
                # check the specific claims: after C+ C2+S1+RS+PP at most P*
                for x in survivors:
                    if x['C2'] and x['S1'] and x['RS'] and x['PP']:
                        print("   full survivor:", x)
                        if not (q == 12 and tuple(x['path']) == (2,2,2,2,3,3,3,3,3,13,13)):
                            problems.append(("unexpected full survivor", q, n, x))
    assert not problems, problems
    # Assertions matching d3's reported screen
    assert all(len(out[f"11,{n}"]) and not any(x['RS'] or x['PP'] for x in out[f"11,{n}"])
               for n in range(4, 10))
    Pstar = (2, 2, 2, 2, 3, 3, 3, 3, 3, 13, 13)
    for n in range(5, 10):
        full = [x for x in out[f"12,{n}"] if x['C2'] and x['S1'] and x['RS'] and x['PP']]
        assert len(full) == 1 and tuple(full[0]['path']) == Pstar, (n, full)
        assert full[0]['gap'] == {5: -7, 6: -126, 7: -406, 8: -736, 9: -351}[n]
    print("Boolean screening independently reproduced: (C)+C2+S1+RS+PP leaves only P* at q=12, n=5..9.")
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'd3_screen_audit.json'), 'w') as f:
        json.dump(out, f, indent=1)


def verify_pstar_n6():
    """Independent exact verification of the q=12,n=6 P* witness.

    S = <m, m+t_1,...,m+t_5> union [c, inf), with m=10^7, rho=7.5*10^6,
    c=12m-rho=112,500,000, t=(2099886,2114254,2118565,2150207,2232556).
    We reconstruct the Apéry set from the multiset sums and prove c-1 is a gap.
    """
    m = 10_000_000
    rho = 7_500_000
    q = 12
    c = q * m - rho
    ts = [2_099_886, 2_114_254, 2_118_565, 2_150_207, 2_232_556]
    gens = [m + t for t in ts]
    assert c == 112_500_000 and q == 12 and rho == 7_500_000
    assert all(0 < t < m - rho for t in ts)
    assert len(set(ts)) == 5
    # enumerate all B-multiset sums of degree 1..10
    sums = {}
    res = {}
    for r in range(1, 11):
        vals = []
        for idx in combinations_with_replacement(range(5), r):
            z = sum(gens[i] for i in idx)
            vals.append(z)
            lev = (z + rho) // m
            expect = 1 if r == 1 else (r + 1 if r <= 5 else r + 2)
            assert lev == expect, (r, lev, expect, z)
            assert z % m not in res, (r, z % m)
            res[z % m] = (r, z)
        assert len(set(vals)) == len(vals) == comb(5 + r - 1, r)
        assert all(z < c + m for z in vals)
        sums[r] = vals
    # degree >= 11 sums exceed c+m, so cannot be Apéry
    assert 11 * min(gens) > c + m
    # conductor: c-1 is not in the monoid generated by gens
    assert (c - 1) % m not in res
    # all S elements below c are sums of degree <=10 (since 11 gens > c)
    assert 11 * min(gens) > c
    # x>=c: if x not congruent to a covered residue, x-m<c hence x is Apéry
    # (minimal in its class).  Compute alpha exactly.
    alpha = [0] * (q + 1)
    alpha[0] = 1                     # element 0
    for rr, (r, z) in res.items():
        alpha[(z + rho) // m] += 1
    # covered residues include all degree10 sums (level 12).  Uncovered residues
    # give top primitives P_q (not counted in alpha_q = |X_q \ P|).
    covered_q = sum(1 for r, z in res.values() if (z + rho) // m == q)
    Pq = m - len(res)
    alpha[q] = covered_q
    dq = sum(alpha)
    Lsize = sum((q - i) * alpha[i] for i in range(q))
    Phi = -comb(6, 3) - sum(comb(6 + r - 2, r) for r in range(4, q))
    W0 = 6 * Lsize - q * dq + rho
    assert alpha == [1, 5, 0, 15, 35, 70, 126, 0, 210, 330, 495, 715, 1001], alpha
    assert dq == 3003 and Lsize == 5263 and Phi == -4332
    assert W0 - rho == -4458 and W0 - rho - Phi == -126
    # primitives in L are m and m+t_i (all < 2m and > m), n=6
    assert len(ts) + 1 == 6
    print(f"q=12,n=6 P* witness verified exactly: m={m}, c={c}, rho={rho}, n=6, "
          f"d_q={dq}, |L|={Lsize}, W0-rho={W0-rho}, Phi={Phi}, strong gap={W0-rho-Phi}, "
          f"|P_q|={Pq}, W=(6+Pq)L-c={(6+Pq)*Lsize-c}")


if __name__ == '__main__':
    screen_boolean()
    verify_pstar_n6()
