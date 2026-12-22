#!/usr/bin/env python3
"""Exact finite check of top-layer propagation p_9>0 => p_9=0 for B_10.

Uses the exact per-n margins mu(n) certified by verify_independent_q10.py
(minimum over all non-concentrated profiles and 56 cells of the exact
weak-duality lower bound on W_0 - B_10(n)), plus the cited concentrated
theorem at the single concentrated profile for each n and the boundary
values n=1,2 and Corollary 4.4 for n>=11 (p_9=0).

All arithmetic is Fraction/integer.
"""
from fractions import Fraction as F
from math import comb

def Phi(n): return n * n - comb(n + 8, 9)
def Bfun(n): return min((10 - k) * (n * n - comb(n + k - 1, k)) for k in range(1, 11))

MU = {
    1: F(0) - Bfun(1),          # W_0 >= 0 = B_10(1)
    2: F(0) - Bfun(2),          # W_0 >= 0 >= B_10(2)
    3: F(25, 2),
    4: F(255, 7),
    5: F(4547, 77),
    6: F(7037, 55),
    7: F(103951, 429),
    8: F(59673, 143),
    9: F(191621, 286),
    10: F(1039382, 1547),
}
def margin(nu):
    # for nu >= 11 Corollary 4.4 gives W0 >= Phi_10(nu) = B_10(nu), margin 0
    return MU.get(nu, F(0))

def req(n, p):
    """Required lower bound on W_0(U)-B_10(n_u), U of depth 10 and n_U=n-p."""
    nu = n - p
    gain = F(p * (3 * p + 1), 2)
    return F(Bfun(n) - Bfun(nu) - Phi(n) + Phi(nu)) - gain

def main():
    # stationary range n=3..9 (p_9>0 -> U with n_U<n)
    print('n=3..9:')
    for n in range(3, 10):
        worst = max((req(n, p) - margin(n - p), n, p, n - p) for p in range(1, n))
        assert worst[0] <= 0, ('failed', worst)
        print('  n', n, 'max(req-margin) =', worst[0], 'at p9=', worst[2], 'n_U=', worst[3])
    print('  ALL PASS (n=3..9)')
    # n=10
    print('n=10:')
    fails10 = []
    for p in range(1, 10):
        nu = 10 - p
        d = req(10, p) - margin(nu)
        ok = d <= 0
        print('  p9', p, 'n_U', nu, 'req', req(10, p), 'margin', margin(nu),
              'slack', -d, 'PASS' if ok else 'FAIL')
        if not ok: fails10.append((10, p))
    # n>=11 finite failures
    fails = []
    for n in range(11, 100):
        for p in range(1, n):
            if margin(n - p) < req(n, p):
                fails.append((n, p, n - p))
    maxf = max(f[0] for f in fails) if fails else 10
    N0 = maxf + 1
    print('n>=11: finite failure pairs with n<100:', len(fails), 'max n =', maxf, '=> N0 =', N0)
    from collections import defaultdict
    byn = defaultdict(list)
    for n, p, nu in fails: byn[n].append((p, nu))
    for n in sorted(byn):
        print('  n', n, 'failing p9,n_U:', byn[n])
    # Prove all n >= N0 pass: for n_U<=9 check gain(N0-nu)+margin(nu) >= shift(nu);
    # for n_U>=10 both B=Phi and margin>=0, giving req=-gain<=0.
    print('Stationary proof for all n >=', N0)
    for nu in range(1, 10):
        p = N0 - nu
        lhs = F(p * (3 * p + 1), 2) + margin(nu) - (Phi(nu) - Bfun(nu))
        assert lhs >= 0, ('stationary inequality failed', nu, p, lhs)
        print('  n_U', nu, 'p=', p, 'gain+margin-shift =', lhs, '>=0')
    assert not any(margin(nu) < req(n, p) for n in range(N0, 200) for p in range(1, n))
    print('TOP-LAYER PROPAGATION: PASS for n=3..9 and all n>=%d; FAIL pairs are n=10 (p9=1..6) and %d pairs in 11<=n<=%d'
          % (N0, len(fails), maxf))

if __name__ == '__main__':
    main()
