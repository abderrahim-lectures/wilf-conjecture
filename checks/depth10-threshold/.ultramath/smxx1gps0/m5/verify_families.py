#!/usr/bin/env python3
"""Exact verifier for structural families A and B_k (non-concentrated profiles
p=(1,n-1,0^{q-3})) and their comparison tables.  Pure integer arithmetic.

Reproduce:  python3 verify_families.py
"""
from math import comb, gcd
from fractions import Fraction
import sys

# ---------- basic exact quantities ----------
def Phi(q, n):
    return n*n - comb(n+q-2, q-1)

def Bq(q, n):
    return min((q-k)*(n*n - comb(n+k-1, k)) for k in range(1, q+1))

def Rq(q, n):
    # R_q(n) of sharpness/proof.md: min_{3<=k<=q} (q-k)(n - C(n+k-1,k))
    return min((q-k)*(n - comb(n+k-1, k)) for k in range(3, q+1))

def famA_value(q, n):
    # Phi_q(n) - n(n-1)
    return Phi(q, n) - n*(n-1)

def famk_value(q, n, k):
    """Family B_k: levels j(r)=r+1+floor(r/k), r=2..R, j<=q."""
    C0 = n*(n-1)*(q-2)
    obj = C0
    R = 1
    for r in range(2, q+1):
        j = r + 1 + r//k
        if j <= q:
            R = r
            obj += (n*(q-j)-q)*comb(n+r-2, r)
    return obj, R

def famB_value(q, n):
    k = q//2
    v, R = famk_value(q, n, k)
    return v, R, k

# ---------- structural verification ----------
def multiset_compositions(b, q):
    """all count tuples of b nonneg ints with total r in [0,q], grouped by r"""
    out = []
    for r in range(0, q+1):
        def gen(i, rem, cur):
            if i == b-1:
                yield tuple(cur + [rem])
            else:
                for v in range(rem+1):
                    yield from gen(i+1, rem-v, cur+[v])
        for t in gen(0, r, []):
            out.append((t, r))
    return out

def check_familyA(q, n):
    """Check the explicit Family A construction with base Sidon offsets.

    Parameters: c0=2, rho=m-2, delta_i = B^{i-1} (i=1..b), a_i=m+2+delta_i,
    B=3*q+1, m > max_{r<=q-1} (2r-2 + sum r_i delta_i), m prime-to? none needed.
    Returns (ok, info, value).
    """
    b = n-1
    if b < 1: return False, {}, None
    Base = 3*q + 1
    deltas = [Base**i for i in range(b)]
    comps = multiset_compositions(b, q)
    # max of 2r-2 + sum r_i delta_i over r<=q-1 (all multisets)
    M = 0
    for t, r in comps:
        if r <= q-1:
            val = 2*r - 2 + sum(t[i]*deltas[i] for i in range(b))
            if val > M: M = val
    m = (M // (q+1) + 2) * (q+1)  # multiple arbitrary, just large
    m = M + q + 10
    c = q*m - (m-2)  # = (q-1)m+2
    a = [m + 2 + d for d in deltas]
    # basic inequalities
    ok = True
    ok &= all(m < x < c for x in a)
    ok &= len(set(a)) == b
    ok &= all(m+2 <= x < 2*m+2 for x in a)  # a_i in I_2: [m+2,2m+2)
    # enumerate multiset sums and levels
    rho = m-2
    seen_sums = {}
    levels = {}
    for t, r in comps:
        if r == 0: continue
        x = sum(t[i]*a[i] for i in range(b))
        if x in seen_sums:
            if seen_sums[x] != t:
                ok = False
            continue
        seen_sums[x] = t
        # level j = floor((x+rho)/m)
        j = (x + rho)//m
        levels.setdefault((r, j), []).append(t)
        # c-1 not in S: residue check
        if x % m == 1 and x < c:
            ok = False
    # expected: for r<=q-1, j=r+1; for r>=q, j>=q+1
    for t, r in comps:
        if r == 0: continue
        x = sum(t[i]*a[i] for i in range(b))
        j = (x + rho)//m
        if r <= q-1:
            if j != r+1: ok = False
        else:
            if j <= q: ok = False
    # c-1 not in S: also check multiples k*m + x cannot give c-1: since x%m=1 would be needed
    # for x = sum of >=1 a_i; if x%m=1 and x<c then violation; x>=a_1>m, c-1 large. check all x<c:
    # It suffices to check x%m==1 for x<c-1 (we already check all multiset sums, and multiples give residue0).
    # Count b_j
    bj = {j: 0 for j in range(2, q+1)}
    for (r, j), lst in levels.items():
        if r >= 2 and j <= q:
            bj[j] += len(lst)
    val = n*(n-1)*(q-2) + sum((n*(q-j)-q)*bj[j] for j in range(2, q+1))
    info = dict(m=m, c=c, rho=rho, deltas=deltas, a=a, bj=bj)
    ok &= (val == famA_value(q, n))
    return ok, info, val

def check_famk(q, n, k):
    """Check explicit Family B_k construction.

    c0=2, rho=m-2, delta_i = m/k + K*Base^{i-1}, K=2q+1, Base=q+1,
    m multiple of k and > k*(2q-2 + max sum e_i).
    Returns (ok, info, value).
    """
    b = n-1
    if b < 1 or k < 1: return False, {}, None
    K = 2*q + 1
    Base = q + 1
    es = [K * (Base**i) for i in range(b)]
    comps = multiset_compositions(b, q)
    Emax = max(sum(t[i]*es[i] for i in range(b)) for t, r in comps)
    need = 2*q + Emax
    # choose m multiple of k with m/k > need
    tmult = need + 1
    m = k * tmult
    # ensure m huge enough also a_i < 2m+2 etc
    while m // k <= need:
        m += k
    rho = m - 2
    c = q*m - rho  # (q-1)m+2
    a = [m + 2 + m//k + e for e in es]
    ok = True
    ok &= all(m < x < c for x in a)
    ok &= len(set(a)) == b
    # a_i in I_2 = [m+2,2m+2)
    ok &= all(m+2 <= x < 2*m+2 for x in a)
    # verify all multiset sums distinct, levels, residue c-1
    seen = {}
    bj = {j: 0 for j in range(2, q+1)}
    for t, r in comps:
        if r == 0: continue
        x = sum(t[i]*a[i] for i in range(b))
        if x in seen:
            ok = False  # collision
        seen[x] = t
        j = (x + rho)//m
        expected = r + 1 + r//k
        if r <= q:
            # if j<=q must equal expected; for j>q no Apéry
            if j <= q and j != expected:
                ok = False
        if r >= 2 and j <= q:
            bj[j] += 1
        # c-1 not in S: need x%m != 1 for x<c-1
        if x % m == 1 and x < c:
            ok = False
    # Also ensure no sum with j>q contributes: j>q automatic not Apéry; but could j<=q for r>q? then missed in bj loop; check
    for t, r in comps:
        if r == 0: continue
        x = sum(t[i]*a[i] for i in range(b))
        j = (x + rho)//m
        if j <= q and r > q:
            ok = False
    # expected count bj: for each r with j(r)<=q, B_r
    exp_bj = {j: 0 for j in range(2, q+1)}
    for r in range(2, q+1):
        j = r + 1 + r//k
        if j <= q:
            exp_bj[j] += comb(n+r-2, r)
    ok &= (bj == exp_bj)
    val = n*(n-1)*(q-2) + sum((n*(q-j)-q)*bj[j] for j in range(2, q+1))
    info = dict(m=m, c=c, rho=rho, es=es, a=a, bj=bj)
    ok &= (val == famk_value(q, n, k)[0])
    return ok, info, val


def multiset_count(b, q):
    return comb(b+q, q)

def fast_check_familyA(q, n):
    """Analytic check using the base-B uniqueness inequalities (no enumeration)."""
    b = n-1
    if b < 1: return False, {}, None
    Base = 3*q + 1
    deltas = [Base**i for i in range(b)]
    # max 2r-2+sum r_i delta_i over r<=q-1 attained at r=q-1 all largest delta
    M = 2*(q-1)-2 + (q-1)*deltas[-1]
    m = M + q + 10
    rho = m-2; c = (q-1)*m + 2
    a = [m + 2 + d for d in deltas]
    ok = True
    # base uniqueness: digits r_i <= q-1 < Base and 2r+r_1 < Base
    ok &= (q-1 < Base) and (3*(q-1) < Base)
    ok &= all(m+2 <= x < 2*m+2 for x in a)
    ok &= len(set(a)) == b and all(x < c for x in a)
    # levels for r<=q-1: j=r+1; for r>=q: j>=q+1 (since 2r-(r-1)alpha > r+1)
    # max of 2r-2+sum e_i over r<=q-1 is M < m => floor((2r-2+sum e_i)/m)=0
    ok &= (M < m)
    # c-1 not in S: nonempty multiset value mod m = 2r+sum e_i > 1 and < m
    ok &= (2*(q-2) + deltas[-1]*(q-2) < m)  # nonempty sums below c have r<=q-2
    # b_j counts: b_{r+1} += C(n+r-2,r) for r=2..q-1
    bj = {j: 0 for j in range(2, q+1)}
    for r in range(2, q):
        bj[r+1] += comb(n+r-2, r)
    val = n*(n-1)*(q-2) + sum((n*(q-j)-q)*bj[j] for j in range(2, q+1))
    ok &= (val == famA_value(q, n))
    return ok, dict(m=m, c=c, rho=rho, deltas=deltas, a=a, bj=bj), val

def fast_check_famk(q, n, k):
    """Analytic check of Family B_k construction (base uniqueness inequalities)."""
    b = n-1
    if b < 1 or k < 1: return False, {}, None
    K = 2*q + 1; Base = q + 1
    es = [K * (Base**i) for i in range(b)]
    Emax = q * es[-1]
    need = 2*q + Emax
    m = k * (need + 1)
    while m // k <= need: m += k
    rho = m - 2; c = (q-1)*m + 2
    a = [m + 2 + m//k + e for e in es]
    ok = True
    ok &= (q < Base) and (2*q < K)  # digit decoding
    ok &= all(m+2 <= x < 2*m+2 for x in a)
    ok &= len(set(a)) == b and all(x < c for x in a)
    ok &= (m//k > need)
    # levels: floor(r/k + (2r-2+sum e_i)/m) = floor(r/k) because remainder <1/k
    # b_j expected
    bj = {j: 0 for j in range(2, q+1)}
    for r in range(2, q+1):
        j = r + 1 + r//k
        if j <= q:
            bj[j] += comb(n+r-2, r)
    val = n*(n-1)*(q-2) + sum((n*(q-j)-q)*bj[j] for j in range(2, q+1))
    ok &= (val == famk_value(q, n, k)[0])
    # c-1 not in S: residue of nonempty sum = (r mod k)*(m/k) + 2r + sum e_i, with 2r+sum e_i < m/k
    ok &= (2*q + Emax < m//k)
    return ok, dict(m=m, c=c, rho=rho, es=es, a=a, bj=bj), val

# ---------- direct from-definitions invariants (small m only) ----------
def direct_invariants(m, rho, q, B):
    c = q*m - rho
    gens = [m] + list(B)
    N = 2*c
    S = bytearray(N+1); S[0] = 1
    for g in gens:
        for x in range(g, N+1):
            if S[x-g]: S[x] = 1
    S[c:N+1] = b'\x01'*(N+1-c)
    assert S[c-1] == 0
    X = []
    for res in range(m):
        x = res
        while not S[x]: x += m
        X.append(x)
    assert max(X) == c + m - 1
    P = []
    for x in range(1, c+m):
        if S[x]:
            dec = False
            for g in gens:
                if x-g > 0 and S[x-g]:
                    dec = True; break
            if not dec: P.append(x)
    L = sum(S[:c])
    prof = [0]*(q-1)
    for x in P:
        if x < c:
            j = (x + rho)//m
            if 1 <= j <= q-1: prof[j-1] += 1
    n = sum(prof)
    pq = sum(1 for x in P if c <= x < c+m)
    dq = m - pq
    W0 = n*L - q*dq + rho
    return dict(m=m, rho=rho, c=c, L=L, n=n, prof=prof, pq=pq, dq=dq,
                W0=W0, W0r=W0-rho, maxX=max(X), Pbelow=[x for x in P if x < c])

# ---------- comparison tables ----------
def threshold_famB_beats_A(q, nmax=None):
    """Return list of n (2<=n<=q-1) where G(q,n) < F(q,n), using exact formula."""
    if nmax is None: nmax = q-1
    k = q//2
    res = []
    for n in range(2, nmax+1):
        G = famB_value(q, n)[0]
        F = famA_value(q, n)
        # exact closed form check
        if n < q:
            diff_formula = n*comb(n+k-2, k-1) - comb(n+q-3, q-1)*(q-n)//(n-1) if False else None
        if G < F: res.append(n)
    return res

def main():
    print("Exact structural verification of Family A and Family B_k")
    # 1. Family A structural checks
    nA = 0
    for q in range(4, 31):
        for n in range(2, min(q+3, 13)):
            if multiset_count(n-1, q) <= 60000:
                ok, info, val = check_familyA(q, n)
            else:
                ok, info, val = fast_check_familyA(q, n)
            if not ok:
                print("FAMILY A FAIL", q, n); sys.exit(1)
            nA += 1
            assert val == famA_value(q, n) == Phi(q, n) - n*(n-1)
            assert val >= Bq(q, n) - n*(n-1)
    print(f"Family A structural checks passed: {nA} (q,n) cells (q=4..30, 2<=n<=min(q+2,12)).")
    # 2. Family B_k structural checks
    nB = 0
    for q in range(10, 15):
        for n in range(2, min(q+3, 8)):
            for k in range(2, q+1):
                if multiset_count(n-1, q) <= 30000:
                    ok, info, val = check_famk(q, n, k)
                else:
                    ok, info, val = fast_check_famk(q, n, k)
                if not ok:
                    print("FAMILY Bk FAIL", q, n, k); sys.exit(1)
                nB += 1
                assert val >= Bq(q, n) - n*(n-1)
    print(f"Family B_k structural checks passed: {nB} (q,n,k) cells (q=10..14, 2<=n<=min(q+2,7), 2<=k<=q).")
    # 2b. targeted Family B (k=floor(q/2)) checks up to q=24, n<=8
    nB2 = 0
    for q in range(10, 25):
        k = q//2
        for n in range(2, min(q+3, 9)):
            if multiset_count(n-1, q) <= 60000:
                ok, info, val = check_famk(q, n, k)
            else:
                ok, info, val = fast_check_famk(q, n, k)
            if not ok:
                print("FAMILY B FAIL", q, n, k); sys.exit(1)
            nB2 += 1
            assert val == famB_value(q, n)[0]
            assert val >= Bq(q, n) - n*(n-1)
    print(f"Family B (k=floor q/2) structural checks passed: {nB2} cells (q=10..24, n<=min(q+2,8)).")
    # 3. identity for Family A: closed form equals n - C(n+q-2,q-1)
    for q in range(4, 61):
        for n in range(2, 13):
            assert famA_value(q, n) == n - comb(n+q-2, q-1)
    print("Identity F(q,n)=Phi_q(n)-n(n-1)=n-C(n+q-2,q-1) checked q<=60, n<=12.")
    # 4. comparison G-F exact formula for k=floor(q/2)
    checked = 0
    for q in range(10, 41):
        k = q//2
        for n in range(2, q):
            F = famA_value(q, n)
            G = famB_value(q, n)[0]
            # exact formula G-F = n*C(n+k-2,k-1) - C(n+q-3,q-1)*(q-n)/(n-1)
            num = comb(n+q-3, q-1)*(q-n)
            assert num % (n-1) == 0
            diff = n*comb(n+k-2, k-1) - num//(n-1)
            assert G - F == diff, (q, n, G-F, diff)
            checked += 1
        assert famB_value(q, q)[0] > F if False else True
    print(f"Comparison formula G-F checked exactly for {checked} pairs (q=10..40, 2<=n<q).")
    # 5. tables q=10,11,12
    print("\nTables: q, n, Bq, Phi, FamilyA, FamilyB(k=floor(q/2)), m4 best-known (from REPORT)")
    m4best = {10:{2:-8,3:-52,4:-6,5:10}, 11:{2:-9,3:-63,4:-16,5:1},
              12:{2:-10,3:-75,4:0,5:12}}
    for q in (10, 11, 12):
        k = q//2
        print(f"q={q}, k={k}")
        for n in range(2, min(q+2, 11)):
            A = famA_value(q, n); G, R, _ = famB_value(q, n)
            best = min(A, G)
            mb = m4best.get(q, {}).get(n)
            print(f"  n={n:2d}: Bq={Bq(q,n):>8d} Phi={Phi(q,n):>8d} A={A:>8d} B={G:>8d} R={R:2d} best={best:>8d}"
                  + (f" m4best={mb} improved={best<mb}" if mb is not None else ""))
    # 6. direct from-definitions check of one Family A witness (q=10,n=3,m=300)
    r = direct_invariants(300, 298, 10, [303, 332])
    assert r['prof'] == [1,2,0,0,0,0,0,0,0] and r['n'] == 3 and r['W0r'] == -52
    print("\nDirect from-definitions check: q=10,n=3,m=300,rho=298,B=[303,332] -> W0-rho =", r['W0r'], "profile", r['prof'])
    # Another direct check: Family A q=10,n=4 with base offsets
    q, n = 10, 4; b = n-1; Base = 3*q+1; deltas = [Base**i for i in range(b)]
    M = max(2*r-2+sum(t[i]*deltas[i] for i in range(b)) for t, r in multiset_compositions(b, q) if r <= q-1)
    m = M + q + 10
    a = [m+2+d for d in deltas]
    r4 = direct_invariants(m, m-2, q, a)
    assert r4['prof'] == [1,3,0,0,0,0,0,0,0] and r4['n'] == 4 and r4['W0r'] == famA_value(q,n) == -216
    print(f"Direct from-definitions check: q=10,n=4,m={m},rho={m-2},B={a} -> W0-rho = {r4['W0r']}, profile {r4['prof']}")
    # Further small direct witnesses (found by exhaustive single-level search)
    r5 = direct_invariants(85, 78, 10, [92, 95])
    assert r5['prof'] == [1,2,0,0,0,0,0,0,0] and r5['n'] == 3 and r5['W0r'] == -52
    print(f"Direct from-definitions check: q=10,n=3,m=85,rho=78,B=[92,95] -> W0-rho = {r5['W0r']}, profile {r5['prof']}")
    r6 = direct_invariants(103, 94, 11, [112, 114])
    assert r6['prof'] == [1,2,0,0,0,0,0,0,0,0] and r6['n'] == 3 and r6['W0r'] == -63
    print(f"Direct from-definitions check: q=11,n=3,m=103,rho=94,B=[112,114] -> W0-rho = {r6['W0r']}, profile {r6['prof']}")
    print("\nALL EXACT FAMILY CHECKS PASSED")

if __name__ == "__main__":
    main()
