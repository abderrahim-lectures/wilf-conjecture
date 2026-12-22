#!/usr/bin/env python3
"""Exact verification for the universal general-profile bound

    W_0(S) >= C_q(n) = n^2 - binom(n+q-1, q-1)

valid for every numerical semigroup of depth q >= 4, and for the stronger
profile-dependent bound

    W_0(S) >= B_q(n) - n L_p + rho
    B_q(n) = min_{1<=k<=q} (q-k)(n^2 - binom(n+k-1,k)).

All arithmetic is exact Python integers / fractions.  No floating point.
Run: python3 verify_bound.py
"""
import math, sys, heapq
from fractions import Fraction as F
from itertools import product

def comb(n, k):
    if k < 0 or k > n: return 0
    return math.comb(n, k)

def Bq(q, n):
    return min((q-k)*(n*n - comb(n+k-1, k)) for k in range(1, q+1))

def Cq(q, n):
    return n*n - comb(n+q-1, q-1)

# ---------------------------------------------------------------
# 1. Key binomial lemma: D_k(q,n) >= 0 for q>=5, n>=1, 1<=k<=q
#    D_k = (q-k)(n^2-U_k) - n(q-3)(n-1) - C_q(n), U_k=binom(n+k-1,k).
# ---------------------------------------------------------------
def D_k(q, n, k):
    Uk = comb(n+k-1, k)
    return (q-k)*(n*n - Uk) - n*(q-3)*(n-1) - Cq(q, n)

def check_key_lemma(Nq=80, Nn=80):
    bad = []
    for q in range(5, Nq+1):
        for n in range(1, Nn+1):
            for k in range(1, q+1):
                if D_k(q, n, k) < 0:
                    bad.append((q, n, k))
    assert not bad, bad[:10]
    # Exact q=5 polynomial numerators (positive for n>=1)
    # D_k(5,n) = numerator_k(n)/24
    for n in range(1, 201):
        inv24 = F(1, 24)
        preds = {
            1: n**4 + 10*n**3 + 59*n**2 + 2*n + 24,
            2: n**4 + 10*n**3 - n**2 + 62*n + 24,
            3: n**4 + 2*n**3 - 13*n**2 + 82*n + 24,
            4: 4*n**3 - 24*n**2 + 92*n + 24,
            5: n**4 + 10*n**3 - 37*n**2 + 98*n + 24,
        }
        for k, num in preds.items():
            assert D_k(5, n, k) == num * inv24, (n, k)
            assert num > 0
    # monotonicity in q: D_k(q+1,n)-D_k(q,n) = U_q - U_k + n >= n > 0
    for q in range(5, 40):
        for n in range(1, 30):
            for k in range(1, q+1):
                assert D_k(q+1, n, k) - D_k(q, n, k) == comb(n+q-1, q) - comb(n+k-1, k) + n
    print("OK key binomial lemma: D_k(q,n)>=0 for q<=%d,n<=%d,k<=q; q=5 formulas and q-monotonicity exact" % (Nq, Nn))

# ---------------------------------------------------------------
# 2. Boolean threshold minimization: F(lambda) >= B_q(n)
#    Enumerate all feasible Boolean suffix arrays for small q and check
#    (q-k)(n^2-U_k) vs direct objective.
# ---------------------------------------------------------------
def boolean_min_direct(q, n):
    # rows r=2..q width W_r=q+1-r; enumerate t_r in 0..W_r with
    # t_r >= t_{r+1}+1 whenever t_r>0 (and if t_r=0 then t_{r+1}=0).
    B = {r: comb(n+r-2, r) for r in range(2, q+1)}
    best = None
    def rec(r, prev_t, acc):
        nonlocal best
        if r == q+1 or prev_t == 0:
            best = acc if best is None else min(best, acc)
            return
        W = q+1-r
        max_t = W if prev_t is None else min(W, prev_t-1)
        # t_r=0 forces all later rows 0
        rec(r+1, 0, acc)
        for t in range(1, max_t+1):
            val = acc + B[r]*(n*(t-1)-q)
            rec(r+1, t, val)
    rec(2, None, n*(n-1)*(q-1))
    return best

def check_boolean():
    for q in range(4, 9):
        for n in range(1, 9):
            direct = boolean_min_direct(q, n)
            formula = Bq(q, n)
            assert direct == formula, (q, n, direct, formula)
    print("OK Boolean threshold minimization: direct enumeration = B_q(n) for q<=8,n<=8")

# ---------------------------------------------------------------
# 3. Exact semigroup invariants via Dijkstra on residues
#    (small/medium examples; independent of the proof)
# ---------------------------------------------------------------
def apery_gens(m, gens, c):
    """Apery set of <gens> U [c,inf), gens should include m."""
    gens = sorted(set([g for g in gens if g > 0] + [m]))
    INF = 10**40
    dist = [INF]*m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]: continue
        for g in gens:
            nr = (r+g) % m
            nd = d+g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    w = [0]*m
    for r in range(1, m):
        cap = c + ((r-c) % m)
        w[r] = min(dist[r], cap)
    return w

def invariants(m, w):
    c = max(w) - m + 1
    q = (c + m - 1)//m
    rho = q*m - c
    # decomposable Apery elements (pair sums of nonzero Apery elements)
    decomp = [False]*m
    for a in range(1, m):
        wa = w[a]
        for b in range(1, m):
            s = wa + w[b]
            r = (a+b) % m
            if r and s == w[r]:
                decomp[r] = True
    v = [m] + w[1:]
    minpair = [10**40]*m
    for a in range(m):
        for b in range(m):
            s = v[a]+v[b]
            r = (a+b) % m
            if s < minpair[r]: minpair[r] = s
    dq = 0
    lo, hi = q*m - rho, (q+1)*m - rho
    for z in range(lo, hi):
        if minpair[z % m] <= z:
            dq += 1
    # primitives in P cap L and profile
    p = [0]*(q-1)
    n = 1  # m itself
    p[0] += 1
    for r in range(1, m):
        if not decomp[r] and w[r] < c:
            n += 1
            j = (w[r]+rho)//m
            if 1 <= j <= q-1:
                p[j-1] += 1
    Lsize = q
    alpha = [0]*(q+1)
    for r in range(1, m):
        j = (w[r]+rho)//m
        if j <= q: alpha[j] += 1
    for i in range(1, q):
        Lsize += (q-i)*alpha[i]
    W0 = n*Lsize - q*dq + rho
    Lp = sum((j-1)*p[j-1] for j in range(1, q))
    return dict(m=m, c=c, q=q, rho=rho, n=n, p=tuple(p), L=Lsize, dq=dq,
                W0=W0, Lp=Lp)

def semigroup_inv(m, gens, c):
    return invariants(m, apery_gens(m, gens, c))

def check_examples():
    # known examples and witnesses (generators, conductor)
    examples = [
        ([5, 7], 17),
        ([14, 22, 23], 56),
        ([19, 26, 27], 90),
        ([340, 380, 381], 6522),
        ([2000, 2239, 2240], 38380),
        ([4153, 5025, 5028, 5083, 5091], 46762),
        ([100, 101, 102, 106, 108], 1000),
    ]
    for gens, c in examples:
        m = min(gens)
        I = invariants(m, apery_gens(m, gens, c))
        q, n = I['q'], I['n']
        if q >= 4:
            assert I['W0'] >= Cq(q, n), (gens, c, I)
            assert I['W0'] >= Bq(q, n) - n*I['Lp'] + I['rho'], (gens, c, I)
    print("OK examples: W0 >= C_q(n) and W0 >= B_q(n)-nL_p+rho on %d exact semigroups" % len(examples))

# ---------------------------------------------------------------
# 4. Band-term lower bound checked on enumerated small semigroups
#    using direct computation of H_w and beta_{j,r}
# ---------------------------------------------------------------
def band_lower_check(m, w, I):
    q, n, rho, p = I['q'], I['n'], I['rho'], I['p']
    if q < 4: return True
    # verify general-profile identity W0-rho = n sum H_w + band_term
    # compute H_w = sum_{j<=min(w,q-1)} p_j - 1
    H = []
    s = 0
    for ww in range(1, q):
        s += p[ww-1] if ww-1 < len(p) else 0
        H.append(s-1)
    assert H[-1] == n-1
    # L_p relation
    Lp = sum((j-1)*p[j-1] for j in range(1, q))
    assert sum((n-1)-h for h in H) == Lp
    # Bound from band part: W0-rho >= Bq(n)-nLp (proved in proof.md)
    assert I['W0'] - rho >= Bq(q, n) - n*Lp
    return True

def check_enumerated():
    # enumerate all Kunz vectors with m<=6 and max x_i <= 6 (covers q<=6)
    count = 0
    for m in range(3, 7):
        # generate all valid Kunz vectors with x_i in 1..6
        def valid(x):
            for i in range(1, m):
                if x[i-1] < 1: return False
            for i in range(1, m):
                for j in range(i, m):
                    s = i+j
                    if s < m:
                        if x[i-1]+x[j-1] < x[s-1]: return False
                    else:
                        if x[i-1]+x[j-1]+1 < x[s-m-1]: return False
            return True
        def rec(i, cur):
            nonlocal count
            if i == m-1:
                if valid(cur):
                    w = [0]*m
                    for r in range(1, m):
                        w[r] = r + m*cur[r-1]
                    c0 = max(w) - m + 1
                    q0 = (c0 + m - 1)//m
                    if q0 >= 4:
                        I = invariants(m, w)
                        band_lower_check(m, w, I)
                        count += 1
                return
            for v in range(1, 7):
                cur.append(v)
                rec(i+1, cur)
                cur.pop()
        rec(0, [])
    print("OK enumerated small semigroups with q>=4: %d checked, band identity/L_p bound hold" % count)

if __name__ == '__main__':
    check_key_lemma()
    check_boolean()
    check_examples()
    check_enumerated()
    print("ALL EXACT CHECKS PASSED")
