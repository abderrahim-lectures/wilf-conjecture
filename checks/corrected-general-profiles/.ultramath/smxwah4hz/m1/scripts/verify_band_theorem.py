#!/usr/bin/env python3
"""Exact checks supporting the general-profile corrected band bound

  Theorem A.  For q>=4, every numerical semigroup S of depth q with
  n=|P cap L| >= 1 satisfies
      W_0(S) >= B_q(n) + rho(S) - n L_p(S),
  where B_q(n)=min_{1<=k<=q} (q-k)(n^2 - C(n+k-1,k)) and
  L_p(S)=sum_{j=1}^{q-1} (j-1) p_j.

All arithmetic is exact integer arithmetic."""
from math import comb
from fractions import Fraction as F
import sys

def Bband(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def Phi(q,n):
    return n*n-comb(n+q-2,q-1)

def Cbound(q,n):
    return n*n-comb(n+q-1,q-1)

def check_algebra(N=40):
    """Exact algebraic identity used in the concentrated/Boolean step."""
    for q in range(4,N+1):
        for n in range(1,N+1):
            for k in range(1,q+1):
                U=comb(n+k-1,k)
                lhs=n*(n-1)*(q-1)+sum(comb(n+r-2,r)*(n*(k-r)-q) for r in range(2,k+1))
                rhs=(q-k)*(n*n-U)
                assert lhs==rhs,(q,n,k,lhs,rhs)
                # hockey-stick sums
                assert sum(comb(n+r-2,r) for r in range(2,k+1))==U-n
                if n>0:
                    assert sum(r*comb(n+r-2,r) for r in range(2,k+1))==(n-1)*(k*U//n-1)
    print("algebra identities checked: q,n <= %d"%N)

def check_B_vs_Phi_C(N=60):
    for q in range(4,N+1):
        for n in range(1,N+1):
            b=Bband(q,n)
            assert b<=Phi(q,n)  # k=q-1 is a term of the min
            assert b>=Cbound(q,n)
    print("B_q(n) <= Phi_q(n) and B_q(n) >= C_q(n) checked: q,n <= %d"%N)

def check_boolean_enum(qmax=11):
    """Enumerate all feasible Boolean staircase arrays via suffix lengths
    t_2>...>t_k>=1 and check the objective lower bound directly."""
    for q in range(4,qmax+1):
        for n in range(1,15):
            Bs={r:comb(n+r-2,r) for r in range(2,q+1)}
            # enumerate all sequences t_2,...,t_q with t_r in [0,W_r],
            # positive initial segment strictly decreasing by >=1
            best=None
            def rec(r, prev, k):
                nonlocal best
                if r==q+1:
                    val=n*(n-1)*(q-1)+sum(Bs[rr]*(n*(t[rr]-1)-q) for rr in range(2,k+1))
                    if best is None or val<best[0]: best=(val,tuple(t.get(rr,0) for rr in range(2,q+1)))
                    return
                W=q+1-r
                # option t_r=0 (then later must all 0)
                t[r]=0
                if r==2:
                    # k stays 1 if all zero; handle via special k=1
                    pass
                # enumerate directly: if in positive prefix, t_r<=prev-1 and >=1
                # We'll just recurse with a flag active
                rec_generic(r, prev, k)
            # simpler: loop over k=1..q and t_2>...>t_k>=1
            best=None
            for k in range(1,q+1):
                # minimal t_r = k+1-r
                def rec2(r, max_t):
                    nonlocal best
                    if r>k:
                        tt={}
                        # rebuild not needed; accumulate
                        return
                # use recursion with tuples
                def gen(r, prev, cur):
                    if r>k:
                        yield cur
                        return
                    W=q+1-r
                    hi=min(W,prev-1) if r>2 else W
                    for tval in range(1,hi+1):
                        yield from gen(r+1,tval,cur+(tval,))
                for ts in gen(2,q+1,()):
                    # check strict decreasing already enforced
                    val=n*(n-1)*(q-1)+sum(Bs[2+i]*(n*(ts[i]-1)-q) for i in range(len(ts)))
                    if best is None or val<best[0]: best=(val,ts,k)
            # compare to B_q(n)-n(n-1)(q-1)
            assert best[0]>=Bband(q,n),(q,n,best,Bband(q,n))
    print("feasible Boolean suffix arrays checked q<=%d,n<=14"%qmax)

def check_actual_identity(qmax=9):
    """On actual semigroups, verify the band identity in the H/λ form used."""
    sys.path.insert(0,'scripts')
    from enum_q9_ground import gen_kunz_maxq_streaming
    from verify_band_identity import analyze
    for q in range(4,qmax+1):
        mhi=5 if q>=7 else 6
        cnt=0
        for m in range(2,mhi+1):
            for x in gen_kunz_maxq_streaming(m,q):
                analyze(x,m,q); cnt+=1
        print(f"actual semigroup identity/hypotheses q={q} m<= {mhi}: {cnt} checked")

if __name__=='__main__':
    check_algebra()
    check_B_vs_Phi_C()
    check_boolean_enum()
