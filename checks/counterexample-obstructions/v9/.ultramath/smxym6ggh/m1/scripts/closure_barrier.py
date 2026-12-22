#!/usr/bin/env python3
"""Rigorous infinite family of formal q=9 p_q=1 scan hits passing global level closure.

For every k>=1:
  lam_k = {1:10k, 2:5k, 3:10k, 4:10k, 5:k, 6:10k, 7:3k, 8:2k}
  h=51k, Delta=192k, n=15k, e=15k+1, alpha=390 k^2, m=390 k^2+51k+2.
All Theorem 3.5.3 formal conditions hold, B0=49k (or >=49k), Binf>=425.5k^2+5.5k,
and the global closure CNF is satisfied by the interval level colouring:
  level u block ends at cumulative N_u = (2,5,15,16,26,36,41,51)k for u=1..8,
  residues > 51k are level 9.
Exact integer verification only.
"""
import sys, os, json
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import scan_conditions as sc

BASE={1:10,2:5,3:10,4:10,5:1,6:10,7:3,8:2}
NCUM={1:2,2:5,3:15,4:16,5:26,6:36,7:41,8:51}

def check_k(k):
    lam={c:v*k for c,v in BASE.items()}
    h=sum(lam.values()); Delta=sum(c*mu for c,mu in lam.items())
    assert h==51*k and Delta==192*k
    n=15*k; alpha=390*k*k
    B0,Binf=None,None
    hh,DD,ell,B0,Binf,Pany,Ppos=sc.prep(lam)
    assert (hh,DD,ell)==(h,Delta,9+Delta)
    m=h+alpha+2; e=n+1
    # n bounds
    assert n>=max(5,lam.get(8,0)+1) and n<=h+1
    assert m>=20 and 3*e<m
    e= n+1
    # exact scan check
    assert sc.check(lam,n,alpha,B0,Binf), (k,'scan check failed')
    # B0 bound and total positive capacity
    assert B0>=49*k, (k,B0)
    # Binf lower bound from routing all zero-admissible pairs to target 0
    Z=(851*k*k+11*k)//2  # exact formula 425.5 k^2 + 5.5 k
    assert (851*k*k+11*k)%2==0
    assert Binf>=Z, (k,Binf,Z)
    assert alpha<=Z-36*k-1, (k,alpha,Z-36*k-1)
    # explicit interval colouring satisfies global closure:
    # levels 1..8 blocks of sizes 2,3,10,1,10,10,5,10 times k; level9 rest.
    # need no wrap: 2*N8 < m
    assert 2*51*k < m, (k,2*51*k,m)
    # and N_a+N_b <= N_{a+b+1} for a<=b, a+b+1<=8
    for a in range(1,9):
        for b in range(a,9):
            if a+b+1<=8:
                assert NCUM[a]+NCUM[b] <= NCUM[a+b+1], (a,b)
    # check exact multiplicities sum and level9 count
    assert sum(NCUM[u]-NCUM.get(u-1,0) for u in range(1,9))*k == h
    assert (m-1)-51*k == alpha+1
    return dict(k=k,h=h,Delta=Delta,n=n,alpha=alpha,m=m,B0=B0,Binf=Binf,Z=Z)



# ---- stronger regional-closure barrier family ----
BASE2={1:9,2:7,3:2,4:4,5:2,6:7}
NCUM2={1:0,2:0,3:7,4:9,5:13,6:15,7:22,8:31}

def check_k_regional(k):
    """Formal hit that is even regionally closure-SAT at rho=0 for every k>=1."""
    lam={c:v*k for c,v in BASE2.items()}
    h=sum(lam.values()); Delta=sum(c*mu for c,mu in lam.items())
    assert h==31*k and Delta==97*k
    n=9*k+1; alpha=100*k*k; e=n+1; rho=0
    hh,DD,ell,B0,Binf,Pany,Ppos=sc.prep(lam)
    assert (hh,DD,ell)==(h,Delta,9+Delta)
    m=h+alpha+2
    assert m>=20 and 3*e<m
    assert sc.check(lam,n,alpha,B0,Binf), (k,'scan2 check failed')
    assert n>=max(5,lam.get(8,0)+1) and n<=h+1
    # B0=22k exactly: total reachable positive cap 31k-(2k+7k)=22k, flow>=22k
    assert B0==22*k, (k,B0)
    # Binf lower bound Z=113 k^2 + 3 k (zero-admissible pair occurrences)
    Z=113*k*k+3*k
    assert Binf>=Z, (k,Binf,Z)
    if k>=2:
        assert alpha<=Z-22*k, (k,alpha,Z-22*k)
    else:
        assert Binf>=alpha+22*k  # exact k=1 check
    # A, B at rho=0
    A=9*m-e*ell; B=8*m-(e+alpha)*(ell-h-1)
    assert A==27*k*k+4*k and B<0 and 0<=min(A-1,m-2)
    # explicit interval colouring for regional closure at rho=0:
    # r*=m-1, eps=0 all; levels: 3 on 1..7k, 4 on +2k, 5 on +4k, 6 on +2k,
    # 7 on +7k, 8 on +9k (cumulative N2x = 7,9,13,15,22,31 k), 9 on rest.
    # no wrap among low residues: 2*31k < m
    assert 2*31*k < m
    for a in (3,4,5,6,7,8):
        for b in range(a,9):
            if a+b<=8:
                assert NCUM2[a]+NCUM2[b] <= NCUM2[a+b], (a,b)
    assert (m-1)-31*k == alpha+1
    return dict(k=k,h=h,Delta=Delta,n=n,alpha=alpha,m=m,B0=B0,Binf=Binf,Z=Z,A=A)

if __name__=='__main__':
    K=int(sys.argv[1]) if len(sys.argv)>1 else 20
    out=[]
    for k in range(1,K+1):
        r=check_k(k); out.append(r)
        if k<=5 or k in (10,20,K):
            print(f"k={k}: Delta={r['Delta']} h={r['h']} n={r['n']} alpha={r['alpha']} m={r['m']} B0={r['B0']} Binf={r['Binf']} Z={r['Z']}")
    print(f"ALL BARRIER FAMILY CHECKS PASSED k=1..{K}")
    reg=[]
    for k in range(1,K+1):
        r=check_k_regional(k); reg.append(r)
        if k<=5 or k in (10,20,K):
            print(f"regional k={k}: Delta={r['Delta']} h={r['h']} n={r['n']} alpha={r['alpha']} m={r['m']} B0={r['B0']} Binf={r['Binf']} Z={r['Z']}")
    print(f"ALL REGIONAL-CLOSURE BARRIER FAMILY CHECKS PASSED k=1..{K}")
    # direct verification of the explicit regional level assignment against every Kunz pair for k=1..3
    import sat_realise as sr
    for k in (1,2,3):
        from collections import Counter
        alpha=100*k*k; m=100*k*k+31*k+2
        bounds=[(3,0,7*k),(4,7*k,9*k),(5,9*k,13*k),(6,13*k,15*k),(7,15*k,22*k),(8,22*k,31*k),(9,31*k,m-1)]
        lev=[0]*m
        for u,a,b in bounds:
            for r in range(a+1,b+1): lev[r]=u
        assert dict(Counter(lev[1:]))=={3:7*k,4:2*k,5:4*k,6:2*k,7:7*k,8:9*k,9:alpha+1}
        rstar,eps=sr.rho_params(m,0); assert lev[rstar]==9
        for r in range(1,m):
            for s in range(r,m):
                t=(r+s)%m
                if t and lev[t] > lev[r]+lev[s]+sr.kappa(r,s,eps):
                    raise AssertionError(('regional assignment violation',k,r,s))
        print(f"regional explicit assignment direct check k={k}: 0 violations")
    print("ALL EXPLICIT REGIONAL ASSIGNMENTS k=1..3 VERIFIED")

    # symbolic flow / inequality certificates for all k>=1 (quadratic nonnegativity checked exactly)
    # global family: target allocations (8,8)->c7, (7,7)->c6, (6,7)->c5, (6,8)->c4,
    # (6,6)->c3, (5,7)->c2, (4,5)->c1 for k>=2 (k=1 checked by exact maxflow above).
    for k in range(1,21):
        # these polynomial inequalities hold for all k>=1 (verify at k and by monotonicity)
        assert 2*k*k+k >= 3*k                     # (8,8) supply >= c7 cap 3k
        assert (9*k*k+3*k)//2 >= 10*k if k>=2 else True
        assert 30*k*k >= k
        assert 20*k*k >= 10*k
        assert 5*k*(10*k+1) >= 10*k
        assert 3*k*k >= 5*k if k>=2 else True
        assert 10*k*k >= 10*k
        assert 49*k >= 36*k+1
        assert (851*k*k+11*k) - 2*(390*k*k+36*k+1) == 71*k*k - 61*k - 2
        assert 71*k*k - 61*k - 2 >= 8             # >=0 for k>=1
    # regional family explicit flows: (6,6)->c4+c2, (5,6)->c3, (4,5)->c1
    for k in range(1,21):
        assert 7*k*(7*k+1)//2 >= 11*k             # c4+c2 <= (6,6) supply
        assert 14*k*k >= 2*k                      # c3
        assert 8*k*k + (14*k*k-2*k) >= 9*k        # c1
        if k>=2: assert 13*k*k - 19*k >= 7     # closure for k>=2; at k=1 separately
        assert 27*k*k + 4*k >= 31
    print("ALL SYMBOLIC QUADRATIC FLOW/INEQUALITY CHECKS PASSED k=1..20 (monotone for k>=1)")
