import sys, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
from functools import lru_cache

Q=9
def ffloor(x): return x.numerator//x.denominator
def fceil(x): return -((-x.numerator)//x.denominator)
def BPs(q=Q): return sorted(set(F(a,b) for b in range(1,q) for a in range(b+1)))
def cell_list(q=Q):
    bps=BPs(q); out=[]
    for i in range(len(bps)-1):
        out.append((bps[i],bps[i],False)); out.append((bps[i],bps[i+1],True))
    return out
def Kfun(n): return n*(n-1)*(Q-1)+comb(n+Q-2,Q-1)-n*n

def compositions(total, parts):
    # all tuples length parts nonneg sum total
    if parts==1:
        yield (total,); return
    for x in range(total+1):
        for rest in compositions(total-x,parts-1):
            yield (x,)+rest

def build_refined_12(b1,b2,lam,mu,is_open,with_order=True):
    # B has b1 elements in level1, b2 in level2; n=1+b1+b2
    n=1+b1+b2
    p=[0]*8
    p[0]=1+b1; p[1]=b2
    p=tuple(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,Q)) # = b2
    # element-level subtypes: counts tuple length b1+b2, levels: first b1 are level1, rest level2
    elem_levels=[1]*b1+[2]*b2
    subtypes=[]  # dict counts,r,n1,n2,S,lo,hi
    for r in range(2,Q+1):
        for ct in compositions(r,b1+b2):
            if sum(ct)!=r: continue
            n1=sum(ct[:b1]); n2=sum(ct[b1:])
            S=n1*1+n2*2
            c1=n1+1-r
            if c1>=0: tmin=S+ffloor(F(c1)*lam)
            else: tmin=S+ffloor(F(c1)*mu)
            tmax=S+fceil(F(r)-F(r-1)*lam)-1
            lo=max(r,tmin,2); hi=min(Q,tmax)
            if lo<=hi:
                subtypes.append(dict(ct=ct,r=r,n1=n1,n2=n2,S=S,lo=lo,hi=hi))
    # vars
    vars_=[]; idx_by_t={}
    for ti,T in enumerate(subtypes):
        idx_by_t[ti]={}
        for j in range(T['lo'],T['hi']+1):
            idx_by_t[ti][j]=len(vars_); vars_.append((ti,j))
    N=len(vars_)
    extra=F(1) if (is_open and lam==0) else (F(1,lam.denominator) if is_open else F(0))
    const=F(Kfun(n))-n*Lp+lam*n+extra
    coeff=[F(n*(Q-j)-Q)+lam for (ti,j) in vars_]
    rows=[]
    def add(d,ub):
        dd={k:F(v) for k,v in d.items() if v!=0}
        if dd: rows.append((dd,F(ub)))
    # per subtype cap1
    for ti,T in enumerate(subtypes):
        if idx_by_t[ti]: add({k:1 for k in idx_by_t[ti].values()},1)
    # degree caps B_r
    byr={}
    for k,(ti,j) in enumerate(vars_): byr.setdefault(subtypes[ti]['r'],[]).append(k)
    for r,idxs in byr.items(): add({k:1 for k in idxs},comb(n+r-2,r))
    # Macaulay bands aggregated over degree r and level j in [r,min(Q,r+w-1)]
    def hdict(r,w):
        return {k:1 for k,(ti,j) in enumerate(vars_) if subtypes[ti]['r']==r and r<=j<=min(Q,r+w-1)}
    pfull={j:p[j-1] for j in range(1,Q)}
    def h1(w): return sum(pfull.get(j,0) for j in range(1,min(w,Q-1)+1))-1
    Hcache={(r,w):hdict(r,w) for w in range(1,Q) for r in range(2,Q+1)}
    for w in range(1,Q):
        H1=h1(w)
        for r in range(2,Q+1):
            cur=Hcache[(r,w)]
            if r==2:
                if cur: add({k:2*v for k,v in cur.items()},(H1+1)*H1)
            else:
                prev=Hcache[(r-1,w)]
                e={}
                for k,v in cur.items(): e[k]=e.get(k,0)+r*v
                for k,v in prev.items(): e[k]=e.get(k,0)-(H1+r-1)*v
                add(e,0)
    # linear aggregate inequalities: need bv[(r,j)] = sum over subtypes with r and level j
    bv={}
    for k,(ti,j) in enumerate(vars_):
        r=subtypes[ti]['r']; bv.setdefault((r,j),[]).append(k)
    b={1:b1,2:b2}; b={k:v for k,v in b.items() if v>0}
    # L1a same stratum k=2, L1b primitive pair
    for r in range(2,Q+1):
        t=2*r
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            d={}
            for k in bv[(r,u)]: d[k]=d.get(k,0)+2
            if t<=Q:
                for l in range(t,min(Q,2*u-2)+1):
                    for k in bv.get((t,l),[]): d[k]=d.get(k,0)+1
            add(d,comb(n+t-2,t)+1)
    B2=comb(n,2)
    for u in sorted(b):
        d={}
        for l in range(2,min(Q,2*u-2)+1):
            for k in bv.get((2,l),[]): d[k]=d.get(k,0)+1
        add(d,B2+1-2*b[u])
    # L2 fixed primitive (weaker Bt and stronger with support? use unconditional Bt)
    for u in sorted(b):
        for s in range(1,Q):
            t=1+s
            if t>Q: continue
            Bt=comb(n+t-2,t)
            if s==1:
                for v in sorted(b):
                    d={}
                    for l in range(t,min(Q,u+v-2)+1):
                        for k in bv.get((t,l),[]): d[k]=d.get(k,0)+1
                    add(d,Bt-b[v])
            else:
                for v in range(s,Q+1):
                    if not bv.get((s,v)): continue
                    d={}
                    for k in bv[(s,v)]: d[k]=d.get(k,0)+1
                    for l in range(t,min(Q,u+v-2)+1):
                        for k in bv.get((t,l),[]): d[k]=d.get(k,0)+1
                    add(d,Bt)
    # SC h=0 and SC-h
    for r in range(2,Q+1):
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            for k in range(1,Q//r+1):
                for h in range(0,Q+1):
                    s=k*r+h
                    if s>Q: break
                    if h==0 and k<2: continue
                    if not any(k*u+h*jj-k-h+1>Q for jj in sorted(b)): continue
                    d={}
                    for kk in bv[(r,u)]: d[kk]=d.get(kk,0)+1
                    for j in range(s,Q+1):
                        for kk in bv.get((s,j),[]): d[kk]=d.get(kk,0)+1
                    add(d,comb(n+s-2,s))
    for u in sorted(b):
        for h in range(1,Q+1):
            s=1+h
            if s>Q: break
            if not any(u+h*jj-h>Q for jj in sorted(b)): continue
            d={}
            for j in range(s,Q+1):
                for kk in bv.get((s,j),[]): d[kk]=d.get(kk,0)+1
            add(d,comb(n+s-2,s)-b[u])
    # selfCk rows
    for r in range(2,Q+1):
        for u in range(r,Q+1):
            for k in range(2,Q//r+1):
                t=k*r
                if t>Q: break
                d={}
                for kk in bv.get((r,u),[]): d[kk]=d.get(kk,0)+k
                for j in range(t,Q+1):
                    if j<=k*u-k or j>=k*u+k:
                        for kk in bv.get((t,j),[]): d[kk]=d.get(kk,0)+1
                if d: add(d,comb(n+t-2,t)+(k-1))
    for u in sorted(b):
        for k in range(2,Q+1):
            d={}
            for j in range(k,Q+1):
                if j<=k*u-k or j>=k*u+k:
                    for kk in bv.get((k,j),[]): d[kk]=d.get(kk,0)+1
            if d: add(d,comb(n+k-2,k)-k*b[u]+(k-1))
    if with_order:
        # cover relations: tau' = tau + one element; valid only if both subtypes exist as variables (or one)
        # map ct tuple -> ti
        ti_of={T['ct']:ti for ti,T in enumerate(subtypes)}
        def cumulative_ge(ti,J):
            return {k:1 for j,k in idx_by_t[ti].items() if j>=J}
        def cumulative_le(ti,J):
            return {k:1 for j,k in idx_by_t[ti].items() if j<=J}
        for ti,T in enumerate(subtypes):
            ct=T['ct']; r=T['r']
            if r>=Q: continue
            for eidx in range(b1+b2):
                ct2=list(ct); ct2[eidx]+=1; ct2=tuple(ct2)
                ti2=ti_of.get(ct2)
                if ti2 is None: continue
                # level(ti2) >= level(ti)+1: for all J, x_ti(>=J)+x_ti2(<=J)<=1
                for J in range(0,13):
                    d={}
                    for k,v in cumulative_ge(ti,J).items(): d[k]=d.get(k,0)+v
                    for k,v in cumulative_le(ti2,J).items(): d[k]=d.get(k,0)+v
                    if d: add(d,1)
        # within-level swaps x_i -> x_j (i<j): level nondecreasing and gap<=1 (same level interval length m)
        groups=[list(range(0,b1)), list(range(b1,b1+b2))]
        for ti,T in enumerate(subtypes):
            ct=T['ct']
            for grp in groups:
                for aidx in range(len(grp)):
                    for bidx in range(aidx+1,len(grp)):
                        i=grp[aidx]; jj=grp[bidx]
                        if ct[i]==0: continue
                        ct2=list(ct); ct2[i]-=1; ct2[jj]+=1; ct2=tuple(ct2)
                        ti2=ti_of.get(ct2)
                        if ti2 is None: continue
                        # ct2 has larger sum (replaced smaller element by larger) -> level(ti2) >= level(ti)
                        for J in range(0,13):
                            d={}
                            # if ti2 level <=J and ti level >=J? monotone: level(ti)<=level(ti2)
                            # forbid level(ti2)<level(ti): x_ti2(>=J)+x_ti(<=J-1)?
                            # level(ti2) >= level(ti): x_ti(>=J)+x_ti2(<=J-1)<=1
                            pass
                        # use: level(ti2)>=level(ti): x_ti(>=J)+x_ti2(<=J-1)<=1
                        for J in range(1,13):
                            d={}
                            for k,v in cumulative_ge(ti,J).items(): d[k]=d.get(k,0)+v
                            for k,v in cumulative_le(ti2,J-1).items(): d[k]=d.get(k,0)+v
                            if d: add(d,1)
                        # gap <=1: level(ti2) <= level(ti)+1: x_ti(<=J)+x_ti2(>=J+2)<=1
                        for J in range(0,13):
                            d={}
                            for k,v in cumulative_le(ti,J).items(): d[k]=d.get(k,0)+v
                            for k,v in cumulative_ge(ti2,J+2).items(): d[k]=d.get(k,0)+v
                            if d: add(d,1)
    return dict(const=const,c=coeff,rows=rows,N=N,vars=vars_,subtypes=subtypes,p=p,lam=lam,mu=mu,is_open=is_open)
