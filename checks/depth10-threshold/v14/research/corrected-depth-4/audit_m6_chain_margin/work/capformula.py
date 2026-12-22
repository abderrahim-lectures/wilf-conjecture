#!/usr/bin/env python3
"""Closed-form exact evaluation of the diagonal-chain bound for the cap LP.

Theorem (chain reduction, see CHAIN_LEMMA.md).  For q>=4, n>=3, 2<=J<=q-1 put
  B_r = C(n+r-2, r),  H_r = q*C(n+r-2,r) - (n-1)*C(n+r-2,r-1) + n*(n-1),
  theta_r = 1 if r <= q+1-J else (n-2)/(n+r-2),   theta_{q+1} := 0,
  M_r = max(0, H_2, ..., H_r),  M_{r0} with r0 = q+1-J (M_0 := 0),
  const = -(n-1)n - C(n+q-3, q-1).
Then every lambda in the cap polytope C(q,n,J) satisfies
  F_q(n;lambda) <= CH(q,n,J)
     := const + max(0, H_2, ..., H_{r0}) * (1 - theta_{r0+1})
              + sum_{r=r0+1}^{q} M_r * (theta_r - theta_{r+1}).
"""
from fractions import Fraction as F
from math import comb

def Bfun(q, n): return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))
def Phi(q, n): return n * n - comb(n + q - 2, q - 1)
def Slack(q, n): return (Phi(q, n) - Bfun(q, n)) - (Phi(q - 1, n) - Bfun(q - 1, n))

def const_term(q, n): return -(n - 1) * n - comb(n + q - 3, q - 1)

def H(q, n, r):
    return q * comb(n + r - 2, r) - (n - 1) * comb(n + r - 2, r - 1) + n * (n - 1)

def CH(q, n, J):
    """Exact Fraction upper bound of F_q(n;.) over the cap polytope C(q,n,J)."""
    r0 = q + 1 - J                      # 2 <= r0 <= q-1 for 2 <= J <= q-1
    if r0 < 2: r0 = 2
    if r0 > q: r0 = q
    # theta_r
    def theta(r):
        if r > q: return F(0)
        return F(1) if r <= r0 else F(n - 2, n + r - 2)
    # M_r = max(0, H_2..H_r)
    M = [0] * (q + 1)
    cur = 0
    for r in range(2, q + 1):
        cur = max(cur, H(q, n, r))
        M[r] = cur
    M0 = M[r0] if r0 >= 2 else 0
    tot = F(0)
    tot += M0 * (F(1) - theta(r0 + 1))
    for r in range(r0 + 1, q + 1):
        tot += M[r] * (theta(r) - theta(r + 1))
    return F(const_term(q, n)) + tot

if __name__ == '__main__':
    import random
    from chaincap import chain_max_exact
    random.seed(3)
    bad = 0; ntest = 0
    for trial in range(400):
        q = random.randint(5, 14)
        n = random.randint(3, q - 1)
        J = random.randint(2, q - 1)
        a = CH(q, n, J); b = chain_max_exact(q, n, J)
        ntest += 1
        if a != b:
            bad += 1
            if bad < 6: print('DIFF q=%d n=%d J=%d CH=%s chain=%s' % (q, n, J, a, b))
    print('tested', ntest, 'bad', bad)
