#!/usr/bin/env python3
"""Exact diagonal-chain reduction of the cap LP  (see CHAIN_LEMMA.md).

Two independent exact implementations of the chain bound CH(q,n,J):

  CH_layer(q,n,J)  : builds the diagonal chain b_2,a_2,...,a_{q-1},b_q of the
                     cap polytope C(q,n,J) straight from definition (7.2)
                     (eta_{r,w} = C(P_w+r-2,r)/C(n+r-2,r), P_w = n-1 for w<J,
                     P_w = n for w>=J), takes prefix sums/minima and integrates
                     the layer-cake formula exactly over {0,1}-rational caps.

  CH_closed(q,n,J) : the closed form  const + sum_r M_r (theta_r - theta_{r+1}).

All arithmetic is integer / fractions.Fraction; no floating point anywhere.
"""
from fractions import Fraction as F
from math import comb

# ---------------------------------------------------------------- definitions
def Br(n, r):
    return comb(n + r - 2, r)

def Bfun(q, n):
    """B_q(n) = min_{1<=k<=q} (q-k)(n^2 - C(n+k-1,k))."""
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Delta(q, n):
    return Phi(q, n) - Bfun(q, n)

def Slack(q, n):
    return Delta(q, n) - Delta(q - 1, n)

def const_term(q, n):
    return -(n - 1) * n - comb(n + q - 3, q - 1)

# ------------------------------------------------------------- chain bound (a)
def chain_cells(q, n, J):
    """Diagonal chain of C(q,n,J): list of (gamma, cap) in chain order."""
    out = []
    for r in range(2, q + 1):
        W = q + 1 - r                      # W_r
        for w, kind in ((W, 'b'), (W - 1, 'a')):
            if kind == 'a' and r == q:
                continue                   # a_q does not exist (w = 0)
            Pw = n - 1 if w < J else n
            cap = F(comb(Pw + r - 2, r), Br(n, r))   # eta_{r,w}, (7.2)
            gamma = q * Br(n, r) if kind == 'b' else -(q + n - 1) * Br(n, r)
            out.append((gamma, cap))
    return out

def CH_layer(q, n, J):
    """Layer-cake maximum of sum gamma_i y_i over the chain polytope."""
    cells = chain_cells(q, n, J)
    L = len(cells)
    S = [0] * (L + 1)
    m = []
    cur = None
    for i, (g, c) in enumerate(cells):
        S[i + 1] = S[i] + g
        cur = c if cur is None else min(cur, c)
        m.append(cur)
    bps = sorted(set(m), reverse=True) + [F(0)]
    tot = F(0)
    for i in range(len(bps) - 1):
        hi, lo = bps[i], bps[i + 1]
        # on (lo,hi]: allowed prefixes are k with m_{k-1} >= hi
        K = max(k for k in range(1, L + 1) if m[k - 1] >= hi)
        best = max([0] + S[1:K + 1])
        tot += best * (hi - lo)
    return F(const_term(q, n)) + tot

# ------------------------------------------------------------- chain bound (b)
def H(q, n, r):
    """S_{2r-3} = q*C(n+r-2,r) - (n-1)*C(n+r-2,r-1) + n(n-1)."""
    return q * comb(n + r - 2, r) - (n - 1) * comb(n + r - 2, r - 1) + n * (n - 1)

def CH_closed(q, n, J):
    r0 = q + 1 - J
    assert 2 <= r0 <= q - 1
    def theta(r):
        if r > q:
            return F(0)
        return F(1) if r <= r0 else F(n - 2, n + r - 2)
    M = [0] * (q + 1)
    cur = 0
    for r in range(2, q + 1):
        cur = max(cur, H(q, n, r))
        M[r] = cur
    tot = M[r0] * (F(1) - theta(r0 + 1))
    for r in range(r0 + 1, q + 1):
        tot += M[r] * (theta(r) - theta(r + 1))
    return F(const_term(q, n)) + tot

# ---------------------------------------------------------------- J minimisation
def Jmin(q, n, ch=CH_closed):
    """Least J in [2,q-1] with CH(q,n,J) <= Slack(q,n), else None."""
    sl = Slack(q, n)
    for J in range(2, q):
        if ch(q, n, J) <= sl:
            return J
    return None

def residual_count(q, n, J):
    """# residual profiles at (q,n) given support cutoff J:
    compositions of n into J-1 parts with p_1>=1, minus the concentrated one."""
    if J is None or J <= 2:
        return 0
    return comb(n + J - 3, J - 2) - 1

if __name__ == '__main__':
    import random, sys
    random.seed(11)
    for trial in range(200):
        q = random.randint(5, 16); n = random.randint(3, q - 1); J = random.randint(2, q - 1)
        a = CH_layer(q, n, J); b = CH_closed(q, n, J)
        assert a == b, (q, n, J, a, b)
    print('CH_layer == CH_closed on 200 random (q,n,J): OK')
