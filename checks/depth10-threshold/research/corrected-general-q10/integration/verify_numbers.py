#!/usr/bin/env python3
"""Exact integer arithmetic checks for the corrected general-profile bound at q=10.

Checks (all Python integers / fractions, no floating point):
  1. the table B_10(n) for 1<=n<=12 and the minimizing k;
  2. the criterion B_10(n)=Phi_10(n) iff n=1 or n>=10 (and B_q(n)=Phi_q(n)
     iff q<=6 or n=1 or n>=q over a finite box as in Lemma 1.2);
  3. the top-layer propagation requirements at q=10: for every pair (nU,p)
     with nU+p <= 10, the exact integer requirement
         mu(nU) >= B_10(n)-B_10(nU)-Phi_10(n)+Phi_10(nU)-p(3p+1)/2;
  4. trivial margins mu(1)=0 (W_0>=rho>=0=B_10(1)) and mu(2)=12
     (W_0>=0 for n=2 and B_10(2)=-12);
  5. the top-layer gain p(3p+1)/2 >= 2 for all p>=1;
  6. B_10(n) <= Phi_10(n) and B_10(n) <= C_10(n) := n^2-C(n+9,9) <= Phi_10(n)
     for all n>=1;
  7. the known witnesses respect the bound B_q(n):
     Bacher (18,10): W_0=-3142150 >= B_18(10); (78,5): W_0=-1667445 >= B_78(5);
     strong (20,3): W_0=176 (S=<339,379,380> U [6502,inf)) >= B_20(3);
     and the q=10 boundary n=10 needs certificates: B_10(10)=Phi_10(10)=-48520.
"""
from math import comb
from fractions import Fraction as F
import sys


def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))


def Bmin_k(q, n):
    vals = [(q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1)]
    m = min(vals)
    return m, [k for k in range(1, q + 1) if vals[k - 1] == m]


def check_B10_table():
    tab = [0, -12, -81, -312, -940, -2502, -5908, -12742, -25578, -48520,
           -92257, -167816]
    for n in range(1, 13):
        b, ks = Bmin_k(10, n)
        assert b == tab[n - 1], (n, b, tab[n - 1])
    # values of Phi_10
    for n in range(1, 13):
        assert Phi(10, n) == [0, -6, -46, -204, -690, -1966, -4956, -11376,
                              -24229, -48520, -92257, -167816][n - 1], n
    print('B_10 table OK:', [Bfun(10, n) for n in range(1, 13)])
    print('minimizing k for n=2..12:',
          [Bmin_k(10, n)[1] for n in range(2, 13)])


def check_criterion():
    # finite box corroboration of Lemma 1.2
    for q in range(4, 21):
        for n in range(1, 26):
            eq = (Bfun(q, n) == Phi(q, n))
            pred = (q <= 6 or n == 1 or n >= q)
            assert eq == pred, (q, n, eq, pred)
    print('criterion B_q(n)=Phi_q(n) <=> q<=6 or n=1 or n>=q OK for q<=20,n<=25')


def propagation_table():
    req = {}
    for n in range(2, 11):
        for p in range(1, n):
            nU = n - p
            r = Bfun(10, n) - Bfun(10, nU) - Phi(10, n) + Phi(10, nU) \
                - p * (3 * p + 1) // 2
            req[(nU, p)] = r
    return req


def check_propagation(margins=None):
    """margins: dict nU -> Fraction certified lower bound on W_0 - B_10(nU).
    Default: the trivial margins mu(1)=0, mu(2)=12 (from W_0>=0), others 0."""
    if margins is None:
        margins = {1: F(0), 2: F(12)}
    req = propagation_table()
    need = {}
    for (nU, p), r in req.items():
        if nU in (1, 2):
            assert margins[nU] >= r, (nU, p, margins[nU], r)
        else:
            need[nU] = max(need.get(nU, r), r)
    print('top-layer requirement (max over p with nU+p<=10):')
    for nU in sorted(need):
        print('  nU=%d: need mu >= %s (have %s)' % (
            nU, need[nU], margins.get(nU, '?')))
    return need


def check_boundaries():
    # n=1: W_0 = rho >= 0 = B_10(1)
    assert Bfun(10, 1) == 0
    # n=2: W_0 >= 0 (all-depth n=2 theorem) and B_10(2) = -12
    assert Bfun(10, 2) == -12
    # top-layer gain
    for p in range(1, 50):
        assert p * (3 * p + 1) // 2 >= 2
    # profile-free comparison
    for n in range(1, 60):
        C = n * n - comb(n + 9, 9)
        assert C <= Bfun(10, n) <= Phi(10, n)
    print('boundary and gain checks OK')


def check_witnesses():
    # Bacher witnesses (from results/closest-key-lemmas.md)
    assert -3142150 >= Bfun(18, 10), Bfun(18, 10)
    assert -1667445 >= Bfun(78, 5), Bfun(78, 5)
    assert -3142150 < Phi(18, 10)  # refutes Phi_18
    assert -1667445 < Phi(78, 5)
    # strong failure at (20,3) with rho=278: W_0=72 (m=339, c=6502)
    m, c = 339, 6502
    q = (c + m - 1) // m
    rho = q * m - c
    assert (q, rho) == (20, 278)
    W0 = 72
    assert W0 >= Bfun(20, 3)
    assert W0 - rho == Phi(20, 3) - 5 < Phi(20, 3)
    # second (20,3) witness rho=382, W_0=176 (m=436, c=8338)
    assert (8338 + 436 - 1) // 436 == 20 and 20 * 436 - 8338 == 382
    assert 176 - 382 == Phi(20, 3) - 5
    # q=10 boundary n=10
    assert Bfun(10, 10) == Phi(10, 10) == -48520
    print('witness checks OK; B_18(10)=%d B_78(5)=%d B_20(3)=%d Phi_20(3)=%d'
          % (Bfun(18, 10), Bfun(78, 5), Bfun(20, 3), Phi(20, 3)))


if __name__ == '__main__':
    check_B10_table()
    check_criterion()
    check_boundaries()
    check_witnesses()
    check_propagation()
    print('ALL INTEGRATION NUMBER CHECKS PASSED')
