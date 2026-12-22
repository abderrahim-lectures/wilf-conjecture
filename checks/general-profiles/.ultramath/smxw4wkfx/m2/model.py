"""Saturated concentrated model: all r-sums of the n-1 level-1 generators are
distinct and land at level s_r = r + floor(r*u + sigma).

G_q = n*A - q*D + C(n+q-2,q-1) - n^2 + rho,  A = (q-1)(n-1) + sum_r (q - s_r) B_r
(min over (u,sigma) in a fine rational grid; exact Fractions -> integer bounds).
"""
from fractions import Fraction
from math import comb
import sys


def G_model(q, n, u, sigma):
    """u = t/m, sigma = rho/m as Fractions; returns exact Fraction G and data."""
    B = {r: comb(n + r - 2, r) for r in range(2, q + 1)}
    # r-sums exist while x = r*m + T < c + m = (q+1)m - rho  ->  r(1+u) + sigma <= q + 1 - 1/m
    # use continuous bound: r*(1+u) + sigma <= q+1
    s = {}
    A = (q - 1) * (n - 1)
    D = 0
    bq = 0
    for r in range(2, q + 1):
        sr = r + (r * u + sigma).numerator // (r * u + sigma).denominator
        if sr > q:
            continue
        # x < c + m  <=>  r + r*u + sigma < q+1  (strict since integer x <= c+m-1)
        if r + r * u + sigma >= q + 1:
            continue
        s[r] = sr
        A += (q - sr) * B[r]
        D += B[r]
        if sr == q:
            bq += B[r]
    C = comb(n + q - 2, q - 1)
    G = n * A - q * D + C - n * n  # rho = sigma*m not included (rho>=0 helps)
    return G, A, D, bq, s


def scan(q, n, N=120):
    best = None
    for a in range(0, N + 1):
        for b in range(0, N + 1):
            u = Fraction(a, N)
            sigma = Fraction(b, N)
            if u + sigma >= 1:
                continue
            G, A, D, bq, s = G_model(q, n, u, sigma)
            if best is None or G < best[0]:
                best = (G, u, sigma, A, D, bq, s)
    return best


if __name__ == "__main__":
    for q in [8, 9, 10]:
        for n in range(3, q + 1):
            G, u, sigma, A, D, bq, s = scan(q, n, N=60)
            print(f"q={q} n={n}: min G_model={float(G):.2f} at u={u} sigma={sigma} A={A} D={D} bq={bq}")
            print(f"      levels={s}")
