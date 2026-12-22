#!/usr/bin/env python3
"""Exact chain reduction of the cap LP (see chain_lemma.md).

Chain order (L = 2q-3 variables):
  b_2, a_2, b_3, a_3, ..., b_{q-1}, a_{q-1}, b_q
with b_r = lambda_{r,W_r}, a_r = lambda_{r,W_r-1}, W_r = q+1-r.
Objective: F_q(n;lam) = const + sum_r q B_r (b_r - a_r) - (n-1) sum_{r<=q-1} B_r a_r
  const = -(n-1)n - C(n+q-3, q-1).
Caps: cap(cell (r,w)) = 1 if w>=J else (n-2)/(n+r-2).
Chain constraints: b_2 >= a_2 >= b_3 >= ... >= a_{q-1} >= b_q >= 0, y_i <= cap_i.

max over the chain polytope of sum gamma_i y_i is computed exactly by layer cake:
  sum_i gamma_i y_i = int_0^infty S_{K(theta)} dtheta,
  S_k = sum_{i<=k} gamma_i, K(theta) = max{k : min_{i<=k} cap_i >= theta}.
"""
from fractions import Fraction as F
from math import comb

def Br(n, r): return comb(n + r - 2, r)
def Bfun(q, n): return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))
def Phi(q, n): return n * n - comb(n + q - 2, q - 1)
def Slack(q, n): return (Phi(q, n) - Bfun(q, n)) - (Phi(q - 1, n) - Bfun(q - 1, n))

def chain(q, n, J):
    out = []
    for r in range(2, q + 1):
        Wr = q + 1 - r
        cb = F(1) if Wr >= J else F(n - 2, n + r - 2)
        out.append((q * Br(n, r), cb))
        if r <= q - 1:
            ca = F(1) if Wr - 1 >= J else F(n - 2, n + r - 2)
            out.append((-(q + n - 1) * Br(n, r), ca))
    return out

def const_term(q, n):
    return -(n - 1) * n - comb(n + q - 3, q - 1)

def chain_max_exact(q, n, J):
    ch = chain(q, n, J)
    L = len(ch)
    S = [0] * (L + 1)
    for i, (g, c) in enumerate(ch):
        S[i + 1] = S[i] + g
    m = []
    cur = None
    for (g, c) in ch:
        cur = c if cur is None else min(cur, c)
        m.append(cur)
    bps = sorted(set(m), reverse=True) + [F(0)]
    total = F(0)
    for i in range(len(bps) - 1):
        hi, lo = bps[i], bps[i + 1]
        K = max(k for k in range(1, L + 1) if m[k - 1] >= hi)
        best = max([0] + S[1:K + 1])
        total += best * (hi - lo)
    return const_term(q, n) + total

def optimal_chain_profile(q, n, J):
    """Return list of (k, segment) achieving the layer-cake max (for witness construction)."""
    ch = chain(q, n, J)
    L = len(ch)
    S = [0] * (L + 1)
    for i, (g, c) in enumerate(ch):
        S[i + 1] = S[i] + g
    m = []
    cur = None
    for (g, c) in ch:
        cur = c if cur is None else min(cur, c)
        m.append(cur)
    bps = sorted(set(m), reverse=True) + [F(0)]
    segs = []
    for i in range(len(bps) - 1):
        hi, lo = bps[i], bps[i + 1]
        K = max(k for k in range(1, L + 1) if m[k - 1] >= hi)
        bk = max(range(0, K + 1), key=lambda k: S[k])
        segs.append((hi, lo, bk))
    return segs, ch, S, m

if __name__ == '__main__':
    import json
    from caplp import solve_cap
    T = json.load(open('../../../smxxp7k8a/m6/out/cap_table.json'))
    bad = 0; tot = 0
    for q in range(17, 27):
        for n in range(3, q - 1):
            for J in range(2, q):
                cm = chain_max_exact(q, n, J)
                lp = solve_cap(q, n, J)[0]
                tot += 1
                if abs(float(cm) - lp) > 1e-7 * max(1.0, abs(lp)):
                    if bad < 10: print('q=%d n=%d J=%d chain=%s lp=%.10g' % (q, n, J, cm, lp))
                    bad += 1
    print('tested', tot, 'mismatches', bad)
