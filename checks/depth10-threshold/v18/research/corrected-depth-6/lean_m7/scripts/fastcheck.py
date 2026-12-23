#!/usr/bin/env python3
"""Metadata-only exact verifier for the dual-certificate format.

Reconstructs the LP model rows implicitly (no sparse row materialization):
each type owns a contiguous variable block [lo,hi] in levels j; the row
families cap / r-sum / H(w,r) act on whole type blocks or level prefixes.
Exact Python int/Fraction arithmetic only.
"""
import json, sys
from math import comb, gcd

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)
def Kfun(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n
def Phi(q,n): return n*n-comb(n+q-2,q-1)
def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def profile_data_types(p,q,lam=None,mu=None,op=None):
    p=tuple(p); n=sum(p); assert len(p)==q-2 and p[0]>=1
    Lp=sum((j-1)*p[j-1] for j in range(1,q-1))
    b={1:p[0]-1}
    for j in range(2,q-1): b[j]=p[j-1]
    b={j:v for j,v in b.items() if v>0}
    supports=sorted(b)
    if lam is None:
        fl_lam=None; fl_mu=None; tmax_add=None
    else:
        fl_lam={c:ffloor(lam*c) for c in range(-2*q,2*q+2)}
        fl_mu={c:ffloor(mu*c) for c in range(-2*q,2*q+2)}
        tmax_add={r:fceil(r-(r-1)*lam)-1 for r in range(2,q+1)}
    types=[]
    for r in range(2,q+1):
        Smax=q+r-1
        def rec(idx,rem,S,cnt):
            if rem==0:
                n1=cnt.get(1,0); c1=n1+1-r
                cap=1
                for u,k in cnt.items(): cap*=comb(b[u]+k-1,k)
                cntt=tuple(sorted(cnt.items()))
                if lam is None:
                    tmin=S+min(0,c1); tmax=S+r-1
                else:
                    tmin=S+(fl_lam[c1] if c1>=0 else fl_mu[c1])
                    tmax=S+tmax_add[r]
                lo=max(r,tmin,2); hi=min(q,tmax)
                if lo<=hi: types.append((r,cntt,cap,S,lo,hi,c1))
                return
            if idx>=len(supports): return
            if S+rem*supports[idx]>Smax: return
            u=supports[idx]; nxt=supports[idx+1] if idx+1<len(supports) else 1
            for k in range(rem+1):
                if k>0: cnt[u]=cnt.get(u,0)+k
                S2=S+u*k
                if S2+(rem-k)*nxt<=Smax: rec(idx+1,rem-k,S2,cnt)
                if k>0:
                    if cnt[u]==k: del cnt[u]
                    else: cnt[u]-=k
        rec(0,r,0,{})
    return n,Lp,types

def row_meta(n,p,q,types):
    """Return list of (kind, payload, ub) in exact verify_certs row order."""
    rows=[]
    # cap rows
    for ti,(r,cntt,cap,S,lo,hi,c1) in enumerate(types):
        rows.append(('cap',(ti,),cap))
    # rsum rows
    present=[]
    for r,cntt,cap,S,lo,hi,c1 in types:
        if not present or present[-1]!=r: present.append(r)
    # types are grouped by r ascending, so present unique sorted
    for r in present:
        rows.append(('rsum',(r,),comb(n+r-2,r)))
    # h rows
    pfull={j:p[j-1] for j in range(1,q-1)}
    def h1(w): return sum(pfull.get(j,0) for j in range(1,min(w,q-1)+1))-1
    # whether any type has r and a var level <= cut
    def nonempty(r,cut):
        for (rr,cntt,cap,S,lo,hi,c1) in types:
            if rr==r and lo<=min(hi,cut): return True
        return False
    for w in range(1,q+1):
        H1=h1(w)
        for r in range(2,q+1):
            if r==2:
                if nonempty(2,w+1):
                    rows.append(('h2',(min(w+1,q),), (H1+1)*H1))
            else:
                cur=nonempty(r,w+r-1); prev=nonempty(r-1,w+r-2)
                if cur or prev:
                    rows.append(('h2',(min(w+r-1,q),min(w+r-2,q),-(H1+r-1),r),0))
                    # placeholder kind hgen with components
    return rows

# Let's make row metadata explicit components list:
def row_meta2(n,p,q,types):
    rows=[]
    T=len(types)
    # precompute, for each r-block, the minimum lower level of any type in it
    minLo={}
    for (r,cntt,cap,S,lo,hi,c1) in types:
        if r not in minLo or lo<minLo[r]: minLo[r]=lo
    # cap rows:
    for ti,t in enumerate(types):
        rows.append((('cap',ti), t[2]))
    # rsum rows:
    prevr=None
    for t in types:
        r=t[0]
        if r!=prevr:
            rows.append((('rsum',r), comb(n+r-2,r)))
            prevr=r
    # h rows:
    pre=[0]*(q+2)
    for j in range(1,q-1): pre[j]=p[j-1]
    for j in range(1,q+2): pre[j]+=pre[j-1]
    def h1(w):
        # sum_{j=1}^{min(w,q-1)} pfull[j] -1
        m=min(w,q-1)
        # pfull[q-1]=0; pre over j<=q-2
        return (pre[min(m,q-2)] if m>=1 else 0)-1
    for w in range(1,q+1):
        H1=h1(w)
        for r in range(2,q+1):
            comps=[]
            if r==2:
                cut=min(w+1,q)
                ne = (minLo.get(2,10**9) <= cut)
                if ne:
                    rows.append((('h',((2,cut,2),)), (H1+1)*H1))
                    continue
            else:
                cut=min(w+r-1,q)
                ne1 = (minLo.get(r,10**9) <= cut)
                if ne1: comps.append((r,cut,r))
                cut2=min(w+r-2,q)
                ne0 = (minLo.get(r-1,10**9) <= cut2)
                if ne0: comps.append((r-1,cut2,-(H1+r-1)))
            if comps:
                rows.append((('h',tuple(comps)),0))
    return rows

def check_record(rec,q):
    p=tuple(rec['p']); n=sum(p); mode=rec['mode']
    assert rec['q']==q and rec['n']==n
    if mode=='free':
        lam=mu=None; op=False
        n2,Lp,types=profile_data_types(p,q)
    else:
        from fractions import Fraction as F
        lam=F(rec['lam']); mu=F(rec['mu']); op=bool(rec['op'])
        n2,Lp,types=profile_data_types(p,q,lam,mu,op)
    assert n2==n
    rows=row_meta2(n,p,q,types)
    # accumulate scaled dual: determine scale
    if mode=='free':
        D=rec['D']; assert isinstance(D,int) and D>0
        weights=[]; seen=set()
        for ri,num in rec['y']:
            assert isinstance(ri,int) and isinstance(num,int)
            assert 0<=ri<len(rows) and ri not in seen
            seen.add(ri); assert num<=0
            weights.append((ri,num))
        L=D; scale=D
        lam_den=1; lp=0
        rhs_extra=0
    else:
        # L = lcm dens
        L=1; ys=[]
        seen=set()
        for ri,num,den in rec['y']:
            assert 0<=ri<len(rows) and ri not in seen and den>0 and num<=0
            seen.add(ri)
            g=gcd(L,den); L=L//g*den
            ys.append((ri,num,den))
        weights=[(ri,num*(L//den)) for (ri,num,den) in ys]
        lp,lq=lam.numerator,lam.denominator
        scale=L*lq; rhs_extra=L*lp
    typeSum=[0]*len(types)
    rSum={}
    hCut={}
    dobj_num=0
    for ri,w in weights:
        spec,ub=rows[ri]
        dobj_num += w*ub
        if spec[0]=='cap':
            typeSum[spec[1]] += w
        elif spec[0]=='rsum':
            r=spec[1]; rSum[r]=rSum.get(r,0)+w
        else:
            for rb,cut,coef in spec[1]:
                d=hCut.setdefault(rb,{})
                d[cut]=d.get(cut,0)+w*coef
    # suffix sums per r over cuts (only need up to q)
    suff={}
    for rb,d in hCut.items():
        arr=[0]*(q+2)
        for j,v in d.items(): arr[j]+=v
        s=0
        for j in range(q,0,-1):
            s+=arr[j]; arr[j]=s
        suff[rb]=arr
    # check all variables
    maxacc=None
    for ti,(r,cntt,cap,S,lo,hi,c1) in enumerate(types):
        base=typeSum[ti]+rSum.get(r,0)
        sa=suff.get(r)
        for j in range(lo,hi+1):
            acc=base+(sa[j] if sa else 0)
            if mode=='free':
                rhs=scale*(n*(q-j)-q)
                lhs=acc
            else:
                rhs=scale*(n*(q-j)-q)+rhs_extra
                lhs=lam.denominator*acc
            assert lhs<=rhs, ('dual infeasible',ti,j,acc,rhs,lhs)
    # LB exact
    if mode=='free':
        const=Kfun(q,n)-n*Lp
        LB_num=const*L+dobj_num + (Phi(q,n)-Bfun(q,n))*L
        LB_den=L
    else:
        const_num=(Kfun(q,n)-n*Lp)*lam.denominator + lp*n + ((lam.denominator if lp==0 else 1) if op else 0)
        # const = const_num/lq; dobj=dobj_num/L; shift int
        LB_num=const_num*L + dobj_num*lam.denominator + (Phi(q,n)-Bfun(q,n))*lam.denominator*L
        LB_den=lam.denominator*L
    # reduce not necessary; compare > -1 and stored lb
    assert LB_num > -LB_den, ('LB <= -1',LB_num,LB_den)
    if 'lb' in rec:
        a,b=rec['lb']; assert a*LB_den==LB_num*b, ('lb mismatch',(a,b),(LB_num,LB_den))
    return LB_num,LB_den,len(rows)

if __name__=='__main__':
    q=int(sys.argv[1]); fn=sys.argv[2]
    t=0; mn=None; maxrows=0
    for i,line in enumerate(open(fn)):
        if not line.strip(): continue
        r=json.loads(line)
        num,den,nr=check_record(r,q); t+=1; maxrows=max(maxrows,nr)
        if mn is None or num*mn[1]<mn[0]*den: mn=(num,den)
    from fractions import Fraction as F
    print('records',t,'minLB',F(*mn),float(F(*mn)),'maxrows',maxrows)
