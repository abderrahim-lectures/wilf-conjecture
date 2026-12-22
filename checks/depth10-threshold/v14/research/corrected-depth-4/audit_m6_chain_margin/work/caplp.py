#!/usr/bin/env python3
"""Cap LP utilities: max F_q(n;lambda) over the cap polytope C(q,n,J).

Definitions (from results/corrected-q1112-2.md Sec. 7.1):
  lambda_{r,w}, 2<=r<=q, 1<=w<=q+1-r;
  0<=lambda<=1; lambda_{r,w}<=lambda_{r,w+1}; lambda_{r,w}<=lambda_{r-1,w} (r>=3);
  lambda_{r,w} <= eta_{r,w} := C(h1(w)+r-1, r)/B_r,  h1(w)=P_w-1,
  P_w = n-1 (w<J), n (w>=J).
  F_q(n;lam) = -(n-1)n - C(n+q-3,q-1)
     + q sum_{r=2}^q B_r (lam_{r,Wr} - lam_{r,Wr-1})
     - (n-1) sum_{r=2}^{q-1} B_r lam_{r,Wr-1},   Wr = q+1-r, lam_{r,0}=0.
  Slack_q(n) = (Phi_q(n)-B_q(n)) - (Phi_{q-1}(n)-B_{q-1}(n)).
"""
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def Br(n, r): return comb(n + r - 2, r)
def Bfun(q, n): return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))
def Phi(q, n): return n * n - comb(n + q - 2, q - 1)
def Slack(q, n): return (Phi(q, n) - Bfun(q, n)) - (Phi(q - 1, n) - Bfun(q - 1, n))

def idx_map(q):
    idx = {}
    for r in range(2, q + 1):
        for w in range(1, q + 2 - r):
            idx[(r, w)] = len(idx)
    return idx

def F_coeffs(q, n):
    """Return (const, coeff list over idx_map order)."""
    idx = idx_map(q)
    N = len(idx)
    c = [0] * N
    const = -(n - 1) * n - comb(n + q - 3, q - 1)
    for r in range(2, q + 1):
        Wr = q + 1 - r
        c[idx[(r, Wr)]] += q * Br(n, r)
        if Wr - 1 >= 1:
            c[idx[(r, Wr - 1)]] -= q * Br(n, r)
            if r <= q - 1:
                c[idx[(r, Wr - 1)]] -= (n - 1) * Br(n, r)
    return const, c

def cap_rows(q, n, J):
    """Rows A lam <= b of the cap polytope (excluding 0<=lam<=1 bounds).
    Return list of (dict col->int coeff, int rhs)."""
    idx = idx_map(q)
    rows = []
    for (r, w), i in idx.items():
        if (r, w + 1) in idx:
            rows.append(({i: 1, idx[(r, w + 1)]: -1}, 0))
        if (r - 1, w) in idx:
            rows.append(({i: 1, idx[(r - 1, w)]: -1}, 0))
    # cap rows: lam_{r,w} <= eta; clear denominators: B_r lam_{r,w} <= C(P_w-1+r-1, r)
    for (r, w), i in idx.items():
        Pw = n - 1 if w < J else n
        h1 = Pw - 1
        num = comb(h1 + r - 1, r) if h1 >= 0 else 0
        den = Br(n, r)
        if num < den:
            rows.append(({i: 1}, F(num, den)))
    return rows

def solve_cap(q, n, J):
    """Float LP: return (maxF, x, duals) with duals as list (row_index, value)."""
    idx = idx_map(q)
    N = len(idx)
    const, c = F_coeffs(q, n)
    rows = cap_rows(q, n, J)
    A = lil_matrix((len(rows), N))
    b = np.zeros(len(rows))
    for ii, (d, rhs) in enumerate(rows):
        for k, v in d.items():
            A[ii, k] = v
        b[ii] = float(rhs)
    sc = max(1, max(abs(x) for x in c))
    res = linprog(-np.array(c, dtype=float) / sc, A_ub=A.tocsr(), b_ub=b,
                  bounds=[(0, 1)] * N, method='highs')
    if not res.success:
        return None
    return (-res.fun * sc + const, res.x, res)

if __name__ == '__main__':
    import sys, json
    qlo, qhi = int(sys.argv[1]), int(sys.argv[2])
    for q in range(qlo, qhi + 1):
        out = []
        for n in range(3, q - 1):
            sl = Slack(q, n)
            Jmin = None
            for J in range(2, q):
                r = solve_cap(q, n, J)
                if r is not None and r[0] <= sl + 1e-7:
                    Jmin = J
                    break
            out.append((n, Jmin, sl))
        print('q=%d' % q, ' '.join('n%d:J%s' % (n, J) for n, J, _ in out), flush=True)
