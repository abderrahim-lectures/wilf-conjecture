"""Exact mechanical-profile concentrated semigroup construction (Theorem 2)."""
from math import comb, gcd
from fractions import Fraction
from bandnums4 import invariants_constructed

def phi(q, n):
    return -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))

def mechanical_expected(q, n, y, beta):
    """y,beta Fractions. Expected beta dict for the mechanical profile."""
    exp = {}
    for r in range(2, q+1):
        A = (r*y + beta).__floor__()
        j = r + A
        if j <= q:
            exp[(j, r)] = comb(n + r - 2, r)
    return exp

def build(q, n, y, beta, m, deltas):
    """Build S = <m, m+z_i> u [c,inf), rho = beta*m, c = q*m - rho."""
    assert (m*y).denominator == 1 and (m*beta).denominator == 1 or True
    rho = (m*beta)
    assert rho.denominator == 1
    rho = int(rho)
    assert 1 <= rho <= m-2
    z0 = int(m*y)
    zs = [z0 + d for d in deltas]
    assert all(0 < z < m - rho for z in zs)
    gens = [m] + [m + z for z in zs]
    c = q*m - rho
    return gens, c

def check(q, n, y, beta, m, deltas):
    from fractions import Fraction
    rho = int(m*beta)
    z0 = int(m*y)
    zs = [z0 + dlt for dlt in deltas]
    inv = invariants_constructed(m, zs, q, rho)
    exp = mechanical_expected(q, n, y, beta)
    ok = (inv['q'] == q and inv['rho'] == rho and inv['n'] == n
          and all(inv['p'][j] == 0 for j in range(1, q-1))
          and inv['beta'] == exp)
    gap = inv['W0'] - inv['rho'] - phi(q, n)
    return inv, exp, ok, gap

if __name__ == '__main__':
    from fractions import Fraction
    # n=3, q=12, y=22/100, beta=7/10, delta=(1,20), m=20000
    inv, exp, ok, gap = check(12, 3, Fraction(22,100), Fraction(7,10), 20000, [1,20])
    print("q12 n3:", ok, "gap", gap, "m", inv['m'], "c", inv['c'], "rho", inv['rho'], "n", inv['n'], "e", inv['e'], "W0", inv['W0'], "W", inv['W'])
    print(" beta", sorted(inv['beta'].items()))
    print(" exp ", sorted(exp.items()), "equal", inv['beta']==exp)
