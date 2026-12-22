"""Exact verifier for clean-allocation facts (swarm smxwhtr8z, m5).

Run: python3 verify_clean.py   (exact Python integer arithmetic)
"""
import random
from math import comb
from itertools import combinations
from clean_tools import clean_ok

CHECKS = [0]
def ok(cond, msg=""):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError("FAILED: " + str(msg))

def delgado(p):
    """Clean allocation of Theorem 3.2 (Delgado family) at even depth p=2r."""
    r = p // 2
    mu = p * p // 4 + 2 * p + 2
    gamma = 2 * mu - p // 2 - 4
    alpha = gamma - mu
    Delta = (alpha, alpha + 1)
    res = clean_ok(mu, 0, Delta, r)
    assert res is not None
    return res

print("== 1. Delgado family at even depth p=4,6,8,10,12 ==")
for p in [4, 6, 8, 10, 12]:
    r = p // 2
    res = delgado(p)
    L = (p**3 + 9*p**2 + 26*p) // 24
    dp = (p*p + 10*p + 24) // 8
    pp = comb(r + 2, 2) - 2
    W0 = -comb(r, 2)
    ok(res['m'] == p*p//4 + 2*p + 2)
    ok(res['K'] == 2 and res['L'] == L and res['pq'] == pp)
    ok(res['W0'] == W0 and res['W'] > 0)
    ok(res['sd'] == [0] + [s + 1 for s in range(1, r + 2)])
    print(f"  p={p}: m={res['m']}, L={res['L']}, pq={pp}, W0={W0}, W={res['W']}")

print("== 2. K=1: W = r^2 p_q + rho on exhaustive small clean allocations ==")
cnt1 = 0
for r in [2, 3, 4]:
    for m in range(4, 28):
        for rho in range(m):
            M = m - rho
            for a in range((M + 1) // 2, M):
                res = clean_ok(m, rho, (a,), r)
                if res:
                    cnt1 += 1
                    ok(res['W'] == r * r * res['pq'] + rho, "K=1 W formula")
print("  checked", cnt1, "K=1 clean allocations")

print("== 3. K=2: W = p_q*T + rho - C(r,2), T=r(2r^2+9r+1)/6 ==")
cnt2 = 0
pq0 = 0
for r in [2, 3, 4]:
    T = r * (2*r*r + 9*r + 1) // 6
    for m in range(6, 28):
        for rho in range(m):
            M = m - rho
            bmax = min(M - 1, min((s*m - rho - 1)//s for s in range(1, r+1)),
                       (r*m - rho - 1)//(r+1))
            amin = (M + 1) // 2
            if bmax - amin < 1:
                continue
            for a in range(amin, bmax):
                for b in range(a + 1, bmax + 1):
                    res = clean_ok(m, rho, (a, b), r)
                    if res:
                        cnt2 += 1
                        ok(res['sd'] == [0, 2] + [s + 1 for s in range(2, r + 2)])
                        ok(res['W'] == res['pq'] * T + rho - comb(r, 2), "K=2 W formula")
                        if res['pq'] == 0:
                            pq0 += 1
print("  checked", cnt2, "K=2 clean allocations; p_q=0 count:", pq0)
ok(pq0 == 0, "p_q>=1 observed for K=2 in box")

print("== 4. r=2 reduced conditions equivalence and p4 >= 3K-3 box ==")
# equivalence of clean_ok with the reduced r=2 condition set
def cond_r2(m, rho, D):
    D = tuple(sorted(D))
    if not D: return False
    a, b = D[0], D[-1]
    if not (b < m - rho): return False
    if not (m - rho <= 2*a and 2*b < 2*m - rho): return False
    if not (3*b < 2*m - rho): return False
    if m - rho - 1 in D: return False
    two = set(x + y for x in D for y in D)
    three = set(x + y + z for x in D for y in D for z in D)
    mset = {m} | {m + d for d in D}
    if two & mset: return False
    if three & (two | mset): return False
    return True

equiv = 0
for m in range(4, 16):
    for rho in range(m):
        for K in [1, 2, 3]:
            for D in combinations(range(1, m), K):
                c1 = clean_ok(m, rho, D, 2) is not None
                c2 = cond_r2(m, rho, D)
                ok(c1 == c2, f"cond equivalence {m} {rho} {D}")
                equiv += 1
print("  equivalence checked on", equiv, "triples")

cnt4 = 0
min_margin = 10**9
minW = 10**9
for m in range(4, 33):
    for rho in range(m):
        M = m - rho
        bmax = min(M - 1, (2*m - rho - 1)//2, (2*m - rho - 1)//3)
        amin = (M + 1) // 2
        if bmax < amin:
            continue
        for K in range(1, min(4, bmax - amin + 2)):
            for D in combinations(range(amin, bmax + 1), K):
                res = clean_ok(m, rho, D, 2)
                if res:
                    cnt4 += 1
                    ok(res['W'] >= 0, "W>=0")
                    margin = res['pq'] - (3*K - 3)
                    min_margin = min(min_margin, margin)
                    minW = min(minW, res['W'])
print("  r=2 box m<=32: clean count", cnt4, "minW", minW, "min(p4-(3K-3))", min_margin)
ok(min_margin >= 0)

print("== 5. Random clean allocations (r=2..5, m<=250, K<=6): W>=0, p_q>=3K-3 for r=2 ==")
random.seed(20261221)
rc = 0
for it in range(4000):
    r = random.randint(2, 5)
    m = random.randint(8, 250)
    rho = random.randint(0, m - 1)
    M = m - rho
    bmax = min(M - 1, min((s*m - rho - 1)//s for s in range(1, r+1)),
               (r*m - rho - 1)//(r+1))
    amin = (M + 1) // 2
    if bmax - amin + 1 < 1:
        continue
    K = random.randint(1, min(6, bmax - amin + 1))
    D = tuple(sorted(random.sample(range(amin, bmax + 1), K)))
    res = clean_ok(m, rho, D, r)
    if res:
        rc += 1
        ok(res['W'] >= 0, "random W>=0")
        if r == 2 and K >= 1:
            ok(res['pq'] >= 3*K - 3, f"random p4>=3K-3 {m} {rho} {D}")
print("  random clean allocations checked:", rc)

print("ALL CHECKS PASSED (%d)" % CHECKS[0])
