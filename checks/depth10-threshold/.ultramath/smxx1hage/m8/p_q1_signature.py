#!/usr/bin/env python3
"""Exact verification of the first formal p_q=1 top-heavy minimal-depth
counterexample signature beyond |L|<=2q+35.

Parameters: q=26, n=5, alpha_q=2, H=18, delta=45, so
m=H+alpha_q+1=21, |L_T|=q-1+delta=70, |L|=88=2q+36, e=n+1=6, D=H-n=13.
The p_q-interval criterion gives p_min<=p_q=1<=p_max and
A=18, B=-35, so every rho in [0,17] satisfies
  W(S)=rho-A<0,  W(T)=rho-B>0,  0<=rho<=m-1.
"""
from fractions import Fraction

def cdiv(a, b):
    # exact ceil(a/b), b>0
    return -((-a) // b)

q, n, alpha, H, delta, pq = 26, 5, 2, 18, 45, 1
D = H - n
m = H + alpha + pq
e = n + pq
L = H + q - 1 + delta
LT = q - 1 + delta
assert m == 21 and L == 88 and LT == 70 and L == 2*q + 36
assert e == 6 and D == 13
A0 = (q - n) * D + q * alpha - n * (n - 1 + delta)
B0 = (q - 1) * D - (n + alpha) * delta
pmin = max(0, cdiv(B0 - m + 1, delta + 1))
pmax = min((A0 - 1) // (H + delta - 1), (A0 - B0 - 1) // (H - 1))
assert pmin <= pq <= pmax
A = A0 - pq * (H + delta - 1)
B = B0 - pq * delta
assert (A, B) == (18, -35)
rhos = [r for r in range(0, m) if max(0, B) <= r <= min(A - 1, m - 1)]
assert rhos == list(range(0, 18))
# localization inequalities
assert q * alpha > n * n - 1
assert alpha * (L - H + 1) >= n * H
assert delta >= q // 2 - 1
for rho in rhos:
    W = rho - A
    WT = rho - B
    assert W < 0 <= WT
    c = q * m - rho
    assert e * L - c == W
print("p_q=1 formal signature: q=%d n=%d alpha_q=%d H=%d delta=%d m=%d |L|=%d e=%d D=%d"
      % (q, n, alpha, H, delta, m, L, e, D))
print("p_min=%d p_max=%d p_q=%d A=%d B=%d rho in [%d,%d]; W=rho-%d, W(T)=rho+%d"
      % (pmin, pmax, pq, A, B, rhos[0], rhos[-1], A, -B))
print("localization: q*alpha_q=%d>%d=n^2-1; alpha_q(|L|-H+1)=%d>=%d=nH"
      % (q*alpha, n*n-1, alpha*(L-H+1), n*H))
print("PASS")
