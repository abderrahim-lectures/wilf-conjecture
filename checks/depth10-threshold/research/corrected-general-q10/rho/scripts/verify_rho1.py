#!/usr/bin/env python3
"""Independent exact verifier (definitions only, arbitrary-precision Python ints)
for the concentrated strong-only failure with rho=1:
  h=23, a/b=26/23, predecessor 9/8, ell=8, Delta={0,1,24,...,24^5} scaled by 1000,
  m=1461141688539, c=25m-1, Gamma=gamma1+Delta, gamma1=1643762763044,
  S = < {m} U Gamma > U [c,inf).
Checks B_h sumsets, distinct residues mod m, h-regularity, conductor,
concentrated profile, |L|, d_q, W0, Phi_q(n), strong-only inequality, W>0."""
from itertools import combinations_with_replacement
from math import comb
import sys,time

m = 1461141688539
rho = 1
q = 25
c = q*m - rho
Gamma = [1643762763044, 1643762764044, 1643762787044, 1643763339044,
         1643776587044, 1644094539044, 1651725387044]
r = len(Gamma)
n = r + 1
h = 23
assert r == 7 and n == 8
assert c == 36528542213474
assert all(m < g < 2*m - rho for g in Gamma)
assert h == 23 and q == 25

# Verify Gamma is 23-regular and collision-free: generate all multiset sums i*Gamma
t0 = time.time()
sums_by_i = []
all_res = []
lev = [0]*(q+1)
total = 0
for i in range(h+1):
    if i == 0:
        arr = [0]
    else:
        arr = sorted({sum(Gamma[j] for j in combi) for combi in combinations_with_replacement(range(r), i)})
    expect = comb(r+i-1, i)
    assert len(arr) == expect, (i, len(arr), expect)
    sums_by_i.append(arr)
    for lam in arr:
        all_res.append(lam % m)
        j = (lam + rho)//m
        assert 0 <= j <= q, (lam,j)
        lev[j] += 1
    total += len(arr)
print(f"generated h+1={h+1} sumsets, total={total}, expected C({n+h-1},{h})={comb(n+h-1,h)}, time={time.time()-t0:.1f}s")
assert total == comb(n+h-1, h) == 2035800

# h-regular: h*Gamma subset [c,c+m)
hmin = h*Gamma[0]; hmax = h*Gamma[-1]
print("h*Gamma range:", hmin, hmax, "c:", c, "c+m:", c+m)
assert c <= hmin and hmax < c + m

# collision-free: distinct residues mod m
all_res.sort()
assert all(all_res[i] != all_res[i-1] for i in range(1,len(all_res))), "residue collision"
print("collision-free: all", len(all_res), "residues distinct mod m")

# conductor condition c-1 not in S: smallest sum in residue (c-1) mod m must exceed c-1
rescm1 = (c-1) % m
min_sum_cm1 = None
for arr in sums_by_i:
    for lam in arr:
        if lam % m == rescm1:
            if min_sum_cm1 is None or lam < min_sum_cm1:
                min_sum_cm1 = lam
print("min sum with residue (c-1) mod m:", min_sum_cm1, "c-1:", c-1)
assert min_sum_cm1 is None or min_sum_cm1 > c - 1
assert c % m == (-rho) % m  # q=ceil(c/m)
assert c - 1 >= 0

# For a collision-free h-regular concentrated semigroup, the Apéry elements not in P_q
# are exactly the sums in union_{i=0}^h i Gamma; the remaining m-total residues have
# primitive top elements in I_q.  Eliahou identities:
#   |L| = sum_{j=0}^{q-1} (q-j) alpha_j,  d_q = sum_{j=0}^q alpha_j = total,
#   p_q = m - d_q,  W0 = n|L| - q d_q + rho,  W = (n+p_q)|L| - c.
Lsize = sum((q-j)*lev[j] for j in range(q))
dq = sum(lev)
pq = m - dq
W0 = n*Lsize - q*dq + rho
Phi = n*n - comb(n+q-2, q-1)
W = (n+pq)*Lsize - c
print("level counts:", lev)
print(f"n={n} |L|={Lsize} d_q={dq} p_q={pq}")
print(f"W0={W0} Phi_q(n)={Phi} G=W0-Phi={W0-Phi} S=W0-rho-Phi={W0-rho-Phi} W={W}")

# Sanity: direct count of L by generating all lambda+k*m < c
# (independent of the |L| formula)
Lcount = 0
for arr in sums_by_i:
    for lam in arr:
        if lam < c:
            Lcount += (c - 1 - lam)//m + 1
print("direct |L| count:", Lcount)
assert Lcount == Lsize == 6033186

# Direct W0 check with an independently generated L? d_q from total sums is the
# proved Eliahou identity d_q = m-p_q; check both strong-only inequalities.
assert W0 >= Phi
assert W0 - rho < Phi
assert W0 - rho - Phi == -1
G = W0 - Phi
assert G >= 0
assert W > 0
print("EXACT VERIFICATION PASSED: concentrated strong-only failure with rho = 1; W > 0")
