#!/usr/bin/env python3
"""Exact-rational verification of the 2500 dual certificates for the q=6,
2 <= n <= 6, p_5 = 0, general-profile LP relaxation.

The certificates in q6_lp_certs.json were found with an LP solver oracle.
This script contains no floating point: it reconstructs every LP in
fractions.Fraction and checks weak duality exactly (dual feasibility and
the resulting lower bound > -1; since G = W_0 - Phi_6(n) is an integer,
G > -1 implies G >= 0).
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
import json, sys, time

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)

def profiles_q6(n):
    for p1 in range(1, n + 1):
        for p2 in range(0, n - p1 + 1):
            for p3 in range(0, n - p1 - p2 + 1):
                p4 = n - p1 - p2 - p3
                yield (p1, p2, p3, p4)

def build_lp(p, alpha, lam):
    q = 6
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, 5))
    bcounts = {1: p[0] - 1, 2: p[1], 3: p[2], 4: p[3]}
    levels = [j for j in range(1, 5) if bcounts[j] > 0]
    types = []
    for r in range(2, 7):
        for cl in combinations_with_replacement(levels, r):
            counts = {}
            for u in cl: counts[u] = counts.get(u, 0) + 1
            cnt = 1
            for u, k in counts.items():
                cnt *= comb(bcounts[u] + k - 1, k)
            if cnt <= 0: continue
            n1 = counts.get(1, 0); S = sum(cl)
            # sound lower/upper level bounds (n_1/m >= 0 dropped in lower bound)
            tmin = ffloor(F(S) + (n1 - r + 1) * alpha)
            tmax = fceil(F(S + r) - (r - 1) * alpha) - 1
            lo = max(r, tmin, 2); hi = min(q, tmax)
            if lo <= hi:
                types.append((r, dict(counts), cnt, S, lo, hi))
    vars = []
    for ti, (r, counts, cnt, S, lo, hi) in enumerate(types):
        for j in range(lo, hi + 1):
            vars.append((ti, j))
    N = len(vars)
    Phi = -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))
    const = F(n * (n - 1) * (q - 1) - Phi) + lam * n - n * Lp
    c = [F(n * (q - j) - q if j <= q - 1 else -q) + lam for (ti, j) in vars]
    A = []; b = []
    # type capacities
    for ti, T in enumerate(types):
        row = [F(0)] * N
        for k, (tt, j) in enumerate(vars):
            if tt == ti: row[k] = F(1)
        A.append(row); b.append(F(T[2]))
    # sumset caps T_r <= C(n+r-2, r)
    for r in range(2, 7):
        row = [F(0)] * N
        for k, (ti, j) in enumerate(vars):
            if types[ti][0] == r: row[k] = F(1)
        A.append(row); b.append(F(comb(n + r - 2, r)))
    # condensed Macaulay band inequalities
    pfull = {j: p[j - 1] for j in range(1, 5)}
    def h1(w): return sum(pfull.get(j, 0) for j in range(1, min(w, 5) + 1)) - 1
    def hrow(w, r):
        row = [F(0)] * N
        for k, (ti, j) in enumerate(vars):
            if types[ti][0] == r and r <= j <= min(q, r + w - 1):
                row[k] += 1
        return row
    for w in range(1, 7):
        H1 = h1(w)
        for r in range(2, 7):
            lhs = hrow(w, r)
            if r == 2:
                A.append([r * x for x in lhs]); b.append(F((H1 + r - 1) * H1))
            else:
                prev = hrow(w, r - 1)
                A.append([r * lhs[k] - (H1 + r - 1) * prev[k] for k in range(N)])
                b.append(F(0))
    return const, c, A, b

def main(path='research/general-profiles/q6_lp_certs.json'):
    certs = json.load(open(path))
    t0 = time.time(); minmargin = None
    for cert in certs:
        n = cert['n']; p = tuple(cert['p']); typ = cert['typ']
        a = F(cert['a']); al = F(cert['al']); lam = a
        const, c, A, B = build_lp(p, al, lam)
        M = len(B); N = len(c)
        y = [F(0)] * M
        for i, num, den in cert['y']:
            assert 0 <= i < M
            y[i] = F(num, den)
        # dual feasibility: y <= 0, A^T y <= c
        assert all(yi <= 0 for yi in y)
        for k in range(N):
            lhs = sum((y[i] * A[i][k] for i in range(M)), F(0))
            assert lhs <= c[k]
        dual = sum((y[i] * B[i] for i in range(M)), F(0))
        lower = const + dual
        assert lower == F(cert['lower_num'], cert['lower_den'])
        extra = F(cert['extra_n'], cert['extra_d'])
        margin = lower + extra + 1
        assert margin > 0, (n, p, typ, cert['a'], lower, extra)
        if minmargin is None or margin < minmargin[0]:
            minmargin = (margin, n, p, typ, cert['a'], lower, extra)
    print("EXACT VERIFICATION PASSED:", len(certs), "certificates; min(lower+extra+1) =", minmargin,
          "; time %.2fs" % (time.time() - t0))

if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'research/general-profiles/q6_lp_certs.json')
