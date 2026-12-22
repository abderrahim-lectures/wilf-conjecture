#!/usr/bin/env python3
"""Branch on violated (C_k^pm) / S1 support disjunctions; exact support partition."""
import sys, time, heapq
import numpy as np
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
from scipy.optimize import linprog
sys.path.insert(0,'.ultramath/smxwah4hz/m8/scripts')
import bb_pair as BP

fl=BP.fl; ce=BP.ce

def violated_cks(T,x,beta,lbs,ubs,kmax=5,minviol=1e-6,limit_top=8):
    n=T.n; strata=[]
    # build active strata: primitives fixed; variable strata with ubs>0.5 and beta>eps
    for u,bv in sorted(T.bdict.items()):
        strata.append((u,1,True,None,0.0))
    for z in T.zlist:
        u,r,bva=T.zinfo[z]
        if ubs[z]>0.5 and beta.get((r,u),0.0)>1e-9:
            strata.append((u,r,False,z,beta[(r,u)]))
    out=[]
    mu_safe=T.mu_safe; lam_safe=T.lam_safe
    for k in range(2,kmax+1):
        if k>len(strata): break
        for ci in combinations_with_replacement(range(len(strata)),k):
            us=[strata[i][0] for i in ci]; rs=[strata[i][1] for i in ci]
            t=sum(rs)
            if t>9: continue
            U=sum(us); Bt=comb(n+t-2,t)
            lo=U-ce(F(k-1)*F(mu_safe))
            hi=U+k-(fl(F(k-1)*F(lam_safe))+1)
            zs=tuple(sorted(set(strata[i][3] for i in ci if strata[i][3] is not None)))
            if zs and all(lbs[z]>0.5 for z in zs): continue
            lhs=0.0
            for i in ci:
                u,r,fx,z,sz=strata[i]
                lhs += (T.bdict[u] if fx else sz)
            lhs -= (k-1)
            for j in range(t,10):
                if j<lo or j>hi: lhs+=beta.get((t,j),0.0)
            viol=lhs-Bt
            if viol>minviol:
                out.append((viol,k,zs,tuple(strata[i] for i in ci),t,U,lhs,Bt))
    out.sort(reverse=True,key=lambda q:q[0])
    return out[:limit_top]

def violated_S1(T,x,beta,lbs,ubs,minviol=1e-6):
    # S1 with variable A_{u,r}; b1>0
    b1=T.bdict.get(1,0)
    if b1<=0: return []
    n=T.n; out=[]
    for z in T.zlist:
        if ubs[z]<0.5: continue
        u,r,bva=T.zinfo[z]
        if beta.get((r,u),0.0)<=1e-9: continue
        # if z fixed1 skip? then inequality active and model rows enforce; but could still be violated if row missing? model has S1 rows; skip if fixed1
        if lbs[z]>0.5: continue
        size=beta[(r,u)]
        for h in range(1,10-r):
            t=r+h; Bt=comb(n+t-2,t)
            lhs=size + h*b1 - h
            for j in range(t,10):
                if not (u+h<=j<=u+2*h): lhs+=beta.get((t,j),0.0)
            viol=lhs-Bt
            if viol>minviol:
                out.append((viol,z,(u,r,h),lhs,Bt))
    out.sort(reverse=True,key=lambda q:q[0])
    return out[:4]

def child_list(zs,lbs,ubs,z1):
    """ordered partition over distinct zs: z1=0; z1=1,z2=0; ...; all=1"""
    zs=list(zs)
    if not zs: return None
    children=[]
    prev_on=[]
    for idx,z in enumerate(zs):
        # prev_on all 1, z=0
        l2=lbs.copy(); u2=ubs.copy()
        for pz in prev_on: l2[pz]=1.0
        u2[z]=0.0
        z1b=tuple(sorted(set(z1+tuple(prev_on))))
        children.append((('zero',tuple(prev_on),z),l2,u2,z1b))
        prev_on.append(z)
    # all 1
    l2=lbs.copy(); u2=ubs.copy()
    for pz in prev_on: l2[pz]=1.0
    z1b=tuple(sorted(set(z1+tuple(prev_on))))
    children.append((('all',tuple(prev_on)),l2,u2,z1b))
    return children

def bb_ck(m, maxnodes=500, target=-1.0, verbose=False, kmax=4, strongtop=5):
    T=BP.TightLP(m); N=T.N; TOT=T.TOT
    lbs=np.zeros(TOT); ubs=T.caps.copy(); z1=tuple()
    v,x=T.solve(lbs,ubs,z1)
    if v is None: return ('INFEAS',0,0,None)
    if v>target+1e-7: return ('OK',0,1,v)
    pq=[]; cnt=0; heapq.heappush(pq,(v,cnt,lbs,ubs,z1,x)); cnt+=1
    nodes=0; leaves=0; bestleaf=None
    while pq:
        lb,_,lbs,ubs,z1,x=heapq.heappop(pq); nodes+=1
        if nodes>maxnodes: return ('MAX',nodes,leaves,bestleaf)
        beta=T.beta(x)
        cands=[]
        vp=violated_cks(T,x,beta,lbs,ubs,kmax=kmax,limit_top=6)
        for (viol,k,zs,combo,t,U,lhs,Bt) in vp[:strongtop]:
            if not zs: continue
            cands.append((viol,'C',zs,combo))
        vs=violated_S1(T,x,beta,lbs,ubs)
        for (viol,z,info,lhs,Bt) in vs[:2]:
            cands.append((viol,'S1',(z,),info))
        conds=[]
        for viol,typ,zs,info in cands:
            children=child_list(zs,lbs,ubs,z1)
            if not children: continue
            vals=[]
            for desc,l2,u2,z1b in children:
                v2,x2=T.solve(l2,u2,z1b)
                vals.append(1e9 if v2 is None else v2)
            score=min(vals)
            conds.append((score,sum(vals),-viol,children,vals,typ,zs,info))
        # add x fractional branching candidates if few/no support cuts or as options
        xfrac=[]
        for k in range(N):
            if ubs[k]-lbs[k]<1e-9: continue
            val=x[k]; flv=np.floor(val); cev=np.ceil(val)
            if val-flv>1e-6 and cev-val>1e-6:
                xfrac.append((min(val-flv,cev-val),k))
        xfrac.sort(reverse=True)
        for frac,k in xfrac[:max(0,strongtop-len(cands)+1)]:
            val=x[k]; flv=int(np.floor(val))
            children=[]
            l2=lbs.copy(); u2=ubs.copy(); u2[k]=min(u2[k],float(flv))
            children.append((('xle',k,flv),l2,u2,z1))
            l2=lbs.copy(); u2=ubs.copy(); l2[k]=max(l2[k],float(flv+1))
            children.append((('xge',k,flv+1),l2,u2,z1))
            vals=[]
            for desc,l2b,u2b,z1b in children:
                v2,x2=T.solve(l2b,u2b,z1b)
                vals.append(1e9 if v2 is None else v2)
            score=min(vals)
            conds.append((score,sum(vals),-frac,children,vals,'x',(k,),None))
        if not conds:
            leaves+=1
            if bestleaf is None or lb<bestleaf: bestleaf=lb
            continue
        conds.sort(reverse=True,key=lambda q:(q[0],q[1]))
        score,_,_,children,vals,typ,zs,info=conds[0]
        for (desc,l2,u2,z1b),v2 in zip(children,vals):
            if v2 is None or v2>=1e8: leaves+=1; continue
            if v2>target+1e-7:
                leaves+=1
                if bestleaf is None or v2<bestleaf: bestleaf=v2
            else:
                v3,x3=T.solve(l2,u2,z1b)
                if v3 is None: leaves+=1; continue
                heapq.heappush(pq,(v3,cnt,l2,u2,z1b,x3)); cnt+=1
        if verbose and nodes%10==0: print('nodes',nodes,'pq',len(pq),'leaves',leaves,'lb',lb,flush=True)
    return ('OK',nodes,leaves,bestleaf)

if __name__=='__main__':
    from fractions import Fraction as F
    sys.path.insert(0,'.ultramath/smxwah4hz/m8/scripts')
    from model_tight import build_tight
    p=tuple(map(int,sys.argv[1].split(','))); lam=F(sys.argv[2]); mu=F(sys.argv[3]); op=bool(int(sys.argv[4])); maxk=int(sys.argv[5]) if len(sys.argv)>5 else 2; mn=int(sys.argv[6]) if len(sys.argv)>6 else 100; km=int(sys.argv[7]) if len(sys.argv)>7 else 4
    m=build_tight(p,lam,mu,op,maxk=maxk)
    t0=time.time(); r=bb_ck(m,maxnodes=mn,verbose=True,kmax=km); print('RESULT',r,'time %.1f'%(time.time()-t0))
