#!/usr/bin/env python3
"""Enumerate PP-feasible (and capacity-surviving) concentrated Boolean band paths
with strong_gap in [lo,hi]. Active rows 2..R, nondecreasing a_r.
PP feasibility: exists u,s with 0<u, u+s<1, k_r <= r u + s < k_r+1 for all active r.
Track exact interval of s via pairwise inequalities."""
from math import comb
from fractions import Fraction
import sys, time

def B(n,r): return comb(n+r-2,r)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def feasible_interval(act):
    """act list of (r,k). Return (lo,lo_open,hi,hi_open) exact Fractions for s in [0,1),
    or None. Constraints: for all r: k<=r u+s<k+1; 0<u<1-s.
    Lower u lines: (k-s)/r; upper: (k+1-s)/r. Need max lower < min upper, and max(0)<min(1-s,...)."""
    # pairwise lower<upper: for all (r,k),(r',k'):
    # (k-s)/r < (k'+1-s)/r'  => r'(k-s) < r(k'+1-s) => (r-r')s < r(k'+1)-r'k
    lo=Fraction(0); lo_open=True; hi=Fraction(1); hi_open=True
    def add_lt(A,B): # A*s < B
        nonlocal lo,lo_open,hi,hi_open
        if A==0:
            if not (0<B): return False
            return True
        val=Fraction(B,A)
        if A>0: # s < val
            if val<hi or (val==hi and hi_open):
                hi=val; hi_open=True
            elif val==hi and not hi_open:
                hi=val; hi_open=True
        else: # s > val
            if val>lo or (val==lo and lo_open):
                lo=val; lo_open=True
            elif val==lo and not lo_open:
                lo=val; lo_open=True
        # check nonempty later
        return True
    entries=list(act)
    for i,(r,k) in enumerate(entries):
        for j,(rp,kp) in enumerate(entries):
            A=r-rp; Bv=r*(kp+1)-rp*k
            if not add_lt(A,Bv): return None
            # also need u>0 < upper: 0 < (k'+1-s)/rp -> k'+1-s>0 -> s<k'+1 (always since k'>=0,s<1 except k'=0 gives s<1)
            # included as r=inf? handle separately:
        # u<1-s: lower (k-s)/r <1-s => k-s < r-rs => (r-1)s < r-k
        if r>1:
            A=r-1; Bv=r-k
            if not add_lt(A,Bv): return None
        else: # r=1 (not occurs r>=2)
            pass
        # 0 < (k+1-s)/r always true for s<1 (k>=0)
        # u>0 lower bound 0 vs upper handled by pairwise? Need max(0,...) < min((k'+1-s)/r'):
        # 0 < (kp+1-s)/rp always for s<1
    # check nonempty
    if lo<hi or (lo==hi and not lo_open and not hi_open):
        return (lo,lo_open,hi,hi_open)
    return None

def path_gap(q,n,path):
    K0=K(q,n); S=K0
    for idx,a in enumerate(path):
        r=idx+2
        if a<=q+1-r:
            j=r+a-1
            S += (n*(q-j)-q)*B(n,r)
    return S

def capacity_ok(q,n,path):
    act={}
    for idx,a in enumerate(path):
        r=idx+2
        if a<=q+1-r: act[r]=r+a-1
    items=list(act.items())
    for i,(r,jr) in enumerate(items):
        for l,(s,js) in enumerate(items):
            t=r+s
            if t in act:
                jt=act[t]
                if jt <= min(q, jr+js-2): return False
    return True

def enum_q(q,n,lo,hi,limit=200000):
    K0=K(q,n)
    # suffix min table for pruning
    from functools import lru_cache
    @lru_cache(None)
    def f(r,ap):
        if r>q: return 0
        mx=min(r,q+1-r)
        if mx<1: return 0
        best=0
        for a in range(max(1,ap),mx+1):
            j=r+a-1; w=(n*(q-j)-q)*B(n,r)
            v=w+f(r+1,a)
            if v<best: best=v
        return best
    out=[]; checked=0
    def dfs(r,ap,val,path,act):
        nonlocal checked
        if len(out)>=limit: return
        if path:
            tot=K0+val
            if lo<=tot<=hi:
                checked+=1
                if capacity_ok(q,n,path):
                    out.append((tot,tuple(path)))
        if r>q: return
        mx=min(r,q+1-r)
        if mx<1: return
        for a in range(max(1,ap),mx+1):
            j=r+a-1; w=(n*(q-j)-q)*B(n,r)
            if K0+val+w+f(r+1,a)>hi: continue
            newact=act+[(r,a-1)]
            if feasible_interval(newact) is None: continue
            dfs(r+1,a,val+w,path+[a],newact)
    # empty path never in negative range if K>0
    mx2=min(2,q-1)
    for a in range(1,mx2+1):
        j=2+a-1; w=(n*(q-j)-q)*B(n,2)
        if K0+w+f(3,a)<=hi:
            dfs(3,a,w,[a],[(2,a-1)])
    return out

if __name__=='__main__':
    qmax=int(sys.argv[1]) if len(sys.argv)>1 else 30
    for n in range(3,6):
        print('=== n',n,flush=True)
        for q in range(20,qmax+1):
            t=time.time()
            ps=enum_q(q,n,-277,-1,limit=5000)
            print(f'q={q} PP+C small-gap paths={len(ps)} time={time.time()-t:.2f}',flush=True)
            for g,p in ps[:5]: print('   ',g,p,flush=True)
