#!/usr/bin/env python3
"""Profile-wise (P_w)-cap LP: max F_q(n;lambda) over
   lambda_{r,w} in [0,1], monotone (w and r), lambda_{r,w} <= C(P_w+r-2,r)/B_r,
where P_w = sum_{j<=w} p_j is the ACTUAL cumulative profile.
Soundness: results/corrected-q1112-2.md (7.1)-(7.3) with (7.2) exact.
"""
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from caplp import idx_map, F_coeffs, Slack, Bfun, Phi, Br

def prof_rows(q, p):
    """rows A lam<=b using exact P_w from profile p=(p_1..p_{q-2}) padded."""
    idx = idx_map(q)
    n = sum(p)
    P = [0] * (q + 2)
    for j in range(1, q):
        P[j] = P[j - 1] + (p[j - 1] if j - 1 < len(p) else 0)
    rows = []
    for (r, w), i in idx.items():
        if (r, w + 1) in idx:
            rows.append(({i: 1, idx[(r, w + 1)]: -1}, 0))
        if (r - 1, w) in idx:
            rows.append(({i: 1, idx[(r - 1, w)]: -1}, 0))
    for (r, w), i in idx.items():
        Pw = P[w]
        h1 = Pw - 1
        num = comb(h1 + r - 1, r) if h1 >= 0 else 0
        den = Br(n, r)
        if num < den:
            rows.append(({i: 1}, F(num, den)))
    return rows

def solve_profcap(q, p):
    n = sum(p)
    idx = idx_map(q); N = len(idx)
    const, c = F_coeffs(q, n)
    rows = prof_rows(q, p)
    A = lil_matrix((len(rows), N)); b = np.zeros(len(rows))
    for ii, (d, rhs) in enumerate(rows):
        for k, v in d.items(): A[ii, k] = v
        b[ii] = float(rhs)
    sc = max(1, max(abs(x) for x in c))
    res = linprog(-np.array(c, dtype=float) / sc, A_ub=A.tocsr(), b_ub=b,
                  bounds=[(0, 1)] * N, method='highs')
    if not res.success:
        return None, None
    return (-res.fun * sc + const), res

if __name__ == '__main__':
    import json, sys
    REPO = '../..'
    T = json.load(open('../../../smxxp7k8a/m6/out/cap_table.json'))
    q = int(sys.argv[1])
    ent = T[str(q)]
    def comps_fixed(total, length, p1min=True):
        if length == 1:
            yield (total,); return
        if not p1min:
            for v in range(total + 1):
                for tail in comps_fixed(total - v, length - 1, False):
                    yield (v,) + tail
            return
        for p1 in range(1, total + 1):
            for rest in comps_fixed(total - p1, length - 1, False):
                yield (p1,) + rest
    profs = []
    for n in range(3, q - 1):
        e = ent.get(str(n))
        if not e: continue
        J = e['Jmin']
        if not J or J <= 2: continue
        L = J - 1
        for c in comps_fixed(n, L, True):
            if c[0] == n: continue
            profs.append(tuple(c) + (0,) * (q - 2 - L))
    for n in (q - 1, q):
        for p2 in range(1, n):
            profs.append((n - p2, p2) + (0,) * (q - 4))
    print('q=%d residual profiles: %d' % (q, len(profs)), flush=True)
    from collections import defaultdict
    stat = defaultdict(lambda: [0, 0, 0])  # n -> [total, ok, fail]
    worst = {}
    for p in profs:
        n = sum(p)
        v, res = solve_profcap(q, p)
        sl = Slack(q, n)
        st = stat[n]; st[0] += 1
        if v is not None and v <= sl:
            st[1] += 1
        else:
            st[2] += 1
            if n not in worst or (v is not None and v - sl > worst[n][0]):
                worst[n] = (v - sl if v is not None else float('inf'), p)
    tot = [0, 0, 0]
    for n in sorted(stat):
        a, b_, c_ = stat[n]; tot = [tot[0]+a, tot[1]+b_, tot[2]+c_]
        print('  n=%2d total=%5d capLP_ok=%5d fail=%5d  worst gap=%s' % (n, a, b_, c_, ('%.4g' % worst[n][0]) if n in worst else '-'))
    print('TOTAL', tot)
