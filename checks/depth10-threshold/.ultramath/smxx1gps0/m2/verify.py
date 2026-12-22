#!/usr/bin/env python3
# Exact verifier for direction d6 (member m2): non-concentrated saturation families,
# truncation recurrence, profile-restricted Boolean defect, and q>=13 family improvements.
# All assertions use Python integers; no floating point is used in any assertion.
from math import comb
from fractions import Fraction
import heapq, sys

INF = 10**30

def binom(n, k):
    if k < 0 or k > n: return 0
    return comb(n, k)

def Phi(q, n):
    return n*n - comb(n+q-2, q-1)

def Bq(q, n):
    return min((q-k)*(n*n - comb(n+k-1, k)) for k in range(1, q+1))

def level(x, m, rho):
    return (x + rho) // m

def stars_bars_count_sums(q, n):
    """Return Phi_q(n)-n(n-1) and the saturated all-level-2 value as integers."""
    base = n*(n-1)*(q-1) - n*(n-1)
    sat = base + sum(comb(n+r-2, r) * (n*(q-(r+1)) - q) for r in range(2, q))
    return sat

def family_params(q, n):
    """Explicit saturation family parameters for n>=3, q>=3."""
    b = n - 1
    K = 2*q + 2
    alphas = [0] + [K**(i-2) for i in range(2, b+1)]  # alpha_1=0, alpha_i=K^{i-1}
    # correction: make alpha_i = K^{i-1} for i>=2
    alphas = [0] + [K**(i-1) for i in range(2, b+1)]
    S1 = sum(2+a for a in alphas)
    m = (q-1)*S1 + 2*q + 10
    if m <= max(alphas) + q + 10:
        m = max(alphas) + q + 10
    return K, alphas, m

def apéry_and_invariants(gens, c):
    """Exact invariants of S=<gens> U [c,infty). Returns dict.
    gens includes multiplicity m as minimum. All arithmetic exact ints."""
    gens = sorted(set(gens))
    m = min(gens)
    # Dijkstra on residues mod m using generators > m (m does not change residue)
    dist = [INF]*m
    dist[0] = 0
    pq = [(0,0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    # Apéry w[r] = min element of S in residue r
    w = [0]*m
    cm = c % m
    for r in range(m):
        fill = c + ((r - cm) % m)
        w[r] = dist[r] if dist[r] < fill else fill
    # Representability by gens up to c+m
    N = c + m + 2
    rep = bytearray(N+1)
    rep[0] = 1
    for g in gens:
        for x in range(g, N+1):
            if rep[x-g]:
                rep[x] = 1
    rho = None
    # conductor must be c: c-1 not in S and all >=c in S by definition
    assert not rep[c-1] if c-1 <= N else True
    # q, rho from c and m
    q = (c + m - 1)//m
    rho = q*m - c
    # levels and Apéry counts
    # primitives below c: in S and not sum of two positive S elements.
    # For our families P cap [0,c) = {m} U B; verify directly from rep:
    # x is primitive iff x in S and no 1<=y<=x//2 with S[y] and S[x-y].
    # We only test candidate gens and count; but to be safe for our generated
    # families, verify that every x<c in S is in <gens> and its minimal generating
    # set below c is exactly the non-decomposable gens.
    # For speed: an element x<c is primitive iff x is a generator that is not a
    # sum of >=2 positive elements of S = <gens> (since c is above all gens here).
    P_below = []
    for g in gens:
        if g >= c:
            continue
        # check g not sum of two positive S elements. Since g is a generator and all
        # positive S below c are represented by gens, it suffices to check sums y+(g-y)
        # with y in S, 1<=y<=g//2. Note g<m impossible. Use rep.
        prim = True
        for y in range(m, g//2 + 1):
            if rep[y] and rep[g-y]:
                prim = False
                break
        if prim:
            P_below.append(g)
    P_below.sort()
    # No other primitive below c: every element below c is in <gens>, hence a sum
    # of generators; minimal generators are a subset of gens.  (Checked implicitly.)
    n = len(P_below)
    # Levels
    def lvl(x): return (x + rho)//m
    p = [0]*(q)  # p[1..q-1]
    for x in P_below:
        j = lvl(x)
        if j == 0 and x == 0: continue
        if 1 <= j <= q-1:
            p[j] += 1
        # m is always level 1 (rho < m)
    Lp = sum((j-1)*p[j] for j in range(1, q))
    # Apéry elements and decomposability
    Pset = set(P_below)
    bj = {}
    alpha = [0]*(q+1)
    alpha[0] = 1
    for r in range(1, m):
        x = w[r]
        j = lvl(x)
        if j < 0 or j > q:
            continue
        if x < c:
            prim = (x in Pset)
        else:
            prim = not bool(rep[x])  # in I_q, decomposable iff in <gens>
        if not prim:
            bj[j] = bj.get(j, 0) + 1
    # d_q = m - p_q, |L| = sum_{i=0}^{q-1}(q-i) alpha_i; use bj/formula
    # Compute L directly from Apéry: |L| = sum_{r=0}^{m-1} floor(w_r/m)? Standard:
    # |L| = sum_{r} ((w_r - r)/m) +? genus g = sum floor(w_r/m) - (m-1)/2... use Eliahou formula
    # alpha_i = # Apéry elements in level i (i<=q-1) + top decomposables.
    for r in range(m):
        x = w[r]
        j = lvl(x)
        if 0 <= j <= q-1:
            alpha[j] += 1 if not (r==0 and x==0) else 1
    # careful alpha[0]=1 already includes zero; recompute cleanly
    alpha = [0]*(q+1)
    for r in range(m):
        x = w[r]
        j = lvl(x)
        if 0 <= j <= q-1:
            alpha[j] += 1
    # sum alpha[0..q-1] should be m - (# Apéry in level q)
    # d_q = m - p_q, where p_q = # top primitives in I_q
    # top primitives in I_q are x in I_q cap S not decomposable; counted via non-Apéry?
    # Simpler: p_q = m - sum_{i=0}^q alpha_i where alpha_q = # decomposable Apéry in level q = bj.get(q,0)
    alpha_q = bj.get(q, 0)
    dq = sum(alpha[0:q]) + alpha_q
    pq = m - dq
    # |L| directly
    Lsize = sum(1 for x in range(c) if rep[x])
    W0 = n*Lsize - q*dq + rho
    W = len(P_below)  # placeholder; full P includes top primitives pq
    e = len(P_below) + pq
    W_wilf = e*Lsize - c
    return dict(m=m, c=c, q=q, rho=rho, n=n, p=p[1:q], Lp=Lp, L=Lsize,
                bj=dict(sorted(bj.items())), dq=dq, pq=pq, W0=W0,
                W0_r=W0-rho, W=W_wilf, P_below=P_below,
                alpha=alpha, alpha_q=alpha_q)

def verify_all():
    print("== 1. Analytic identity: saturated level-2 value equals Phi_q(n)-n(n-1) ==")
    for q in range(3, 21):
        for n in range(3, 21):
            sat = stars_bars_count_sums(q, n)
            target = Phi(q, n) - n*(n-1)
            assert sat == target, (q, n, sat, target)
    print("   exact integer check for 3<=q,n<=20: OK")

    print("== 2. Explicit saturation family for small (q,n) from the definitions ==")
    cases = [(10,3),(10,4),(10,5),(11,3),(11,4),(11,5),(12,3),(12,4),(12,5)]
    for (q,n) in cases:
        K, alphas, m = family_params(q,n)
        delta = 2; rho = m - delta; c = q*m - rho  # = (q-1)m+2
        B = [m + delta + a for a in alphas]       # level 2 elements
        # sanity: B in I_2
        for y in B:
            assert 2*m - rho <= y < 3*m - rho
        inv = apéry_and_invariants([m] + B, c)
        assert inv['q'] == q and inv['rho'] == rho
        assert inv['n'] == n
        assert inv['p'] == [1, n-1] + [0]*(q-3), (q,n,inv['p'])
        assert inv['Lp'] == n-1
        target = Phi(q,n) - n*(n-1)
        assert inv['W0_r'] == target, (q,n,inv['W0_r'],target)
        # verify saturated degree distribution b_j = binom(n+j-3, j-1) for j=3..q
        for j in range(3, q+1):
            assert inv['bj'].get(j,0) == binom(n+j-3, j-1), (q,n,j,inv['bj'])
        assert all(inv['bj'].get(j,0)==0 for j in range(2,3))
        print(f"   q={q} n={n}: m={m}, c={c}, profile={inv['p'][:2]}+0..., W0-rho={inv['W0_r']} = Phi_q(n)-n(n-1) OK")

    print("== 3. n=2 non-concentrated family: profile (1,1,0^{q-3}), value 2-q ==")
    for q in [10,11,12]:
        m = 4*q + 10
        delta = 2; rho = m - 2; c = q*m - rho
        # B = {m+2} at level 2
        inv = apéry_and_invariants([m, m+2], c)
        assert inv['q'] == q and inv['rho'] == rho and inv['n'] == 2
        assert inv['p'] == [1,1] + [0]*(q-3)
        assert inv['W0_r'] == 2 - q, (q, inv['W0_r'])
        assert all(inv['bj'].get(j,0)==1 for j in range(3, q+1))
        print(f"   q={q}: m={m}, c={c}, profile={inv['p'][:2]}+0..., W0-rho={inv['W0_r']} = 2-q OK")

    print("== 4. Cited witness chain q=10,11,12 n=3 (same value as family) ==")
    for (q,m,rho,B) in [
        (10,88,85,[91,98]),
        (11,106,101,[112,117]),
        (12,126,119,[133,138]),
    ]:
        c = q*m - rho
        inv = apéry_and_invariants([m]+B, c)
        assert inv['q']==q and inv['rho']==rho and inv['n']==3
        assert inv['p'] == [1,2] + [0]*(q-3), (q,inv['p'])
        assert inv['W0_r'] == Phi(q,3) - 6 == -(q-2)*(q+3)//2
        print(f"   q={q}: m={m}, rho={rho}, W0-rho={inv['W0_r']} equals Phi_q(3)-6 OK")

    print("== 5. Truncation recurrence identity checked on explicit family chain ==")
    # family q=10,n=4 chain: truncate conductor by m repeatedly; check identity
    q0,n0=10,4
    K, alphas, m = family_params(q0,n0)
    delta=2; rho=m-2
    B=[m+delta+a for a in alphas]
    prev=None
    for q in range(3, q0+1):
        c=q*m-rho
        inv=apéry_and_invariants([m]+B,c)
        assert inv['q']==q and inv['n']==n0
        assert inv['W0_r']==Phi(q,n0)-n0*(n0-1)
        if prev is not None:
            # C = sum_{i=0}^{q-1} alpha_i(S) = n + sum_{j=2}^{q-1} b_j(S)
            C = n0 + sum(inv['bj'].get(j,0) for j in range(2,q))
            alpha_q = inv['bj'].get(q,0)
            # W0(S)-W0(T) = (n-1)C - q alpha_q
            diff = inv['W0'] - prev['W0']
            assert diff == (n0-1)*C - q*alpha_q, (q,diff,(n0-1)*C-q*alpha_q)
            Fq = q*alpha_q - (n0-1)*C - binom(n0+q-3, q-1)
            assert diff == -binom(n0+q-3,q-1) - Fq
            assert Fq == 0  # family saturates F_q=0
        prev=inv
    print("   chain 3<=q<=10, n=4: recurrence and F_q=0 verified")

    print("== 6. Profile-restricted Boolean defect max: brute force check ==")
    # For small q,n,J enumerate all feasible Boolean staircase arrays with eta caps
    # (ones only at w>=J) and check F <= max_{2<=k<=q+1-J} F_q^{(k)}(n).
    def Fq_k(q,n,k):
        return q*binom(n+k-2,k) - (n-1)*binom(n+k-2,k-1) - binom(n+q-3,q-1)
    for q in range(4, 10):
        # widths W_r=q+1-r for r=2..q
        for n in range(2, 5):
            for J in range(2, q):  # first active level (p_{q-1}=0 so J<=q-1)
                best = None
                # enumerate cutoffs s_r in [0,W_r] satisfying s_{r+1}>=min(s_r,W_{r+1})
                # and profile cap: lambda_{r,w}=1 requires w>=J, i.e. s_r>=min(J-1,W_r)
                def rec(r, prev_s, Csum, alpha_q):
                    nonlocal best
                    if r == q+1:
                        F = q*alpha_q - (n-1)*Csum - binom(n+q-3,q-1)
                        if best is None or F > best:
                            best = F
                        return
                    W = q+1-r
                    low = 0
                    if r>2:
                        low = min(prev_s, W)
                    # profile cap: zeros for w<J => s_r >= min(J-1,W)
                    if J-1 > 0:
                        low = max(low, min(J-1, W))
                    for s in range(low, W+1):
                        # type contributions:
                        # A if s<=W-2 (lambda_{W-1}=1), B if s=W-1, C if s=W
                        expC = 0
                        expA = 0
                        if W>=2 and s<=W-2:
                            expC = 1
                            expA = 1
                        elif s==W-1:
                            expA = 1
                        # Csum includes n + sum_{r=2}^{q-1} B_r lambda_{r,W_r-1}
                        add = comb(n+r-2,r)*expC
                        addq = comb(n+r-2,r)*(1 if s==W-1 else 0)
                        rec(r+1, s, Csum+add, alpha_q+addq)
                rec(2, 0, n, 0)
                # compare with max over k=2..q+1-J (and no-B-row bound)
                kmax = q+1-J
                bound = max([Fq_k(q,n,k) for k in range(2, kmax+1)] + [-(n-1)*n - binom(n+q-3,q-1)])
                assert best <= bound, (q,n,J,best,bound)
    print("   brute-force profile-restricted Boolean max <= formula for 4<=q<=9, 2<=n<=4: OK")

    print("== 7. Counterexamples to saturated formula at q>=13 (profile (1,2,0^{q-3})) ==")
    # parameters found by exact chamber search; evaluated exactly from definitions
    for (q,m,delta,al1,al2,expect) in [
        (13,100000,4056,14309,14494,-90),
        (15,100000,8445,7413,7193,-123),
        (17,100000,1240,11805,11892,-161),
        (20,100000,2325,14981,15068,-213),
    ]:
        rho=m-delta; c=q*m-rho
        a=m+delta+al1; b=m+delta+al2
        inv=apéry_and_invariants([m,a,b],c)
        assert inv['q']==q and inv['n']==3 and inv['rho']==rho
        assert inv['p']==[1,2]+[0]*(q-3), (q,inv['p'])
        assert inv['W0_r']==expect, (q,inv['W0_r'],expect)
        assert inv['W0_r'] < Phi(q,3)-6
        print(f"   q={q}: m={m}, delta={delta}, W0-rho={inv['W0_r']} < Phi_q(3)-6={Phi(q,3)-6} OK")

    print("ALL EXACT CHECKS PASSED")

if __name__ == '__main__':
    verify_all()
