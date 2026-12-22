#!/usr/bin/env python3
"""Branch on violated (C_2^pm) support disjunctions; exact support partition."""
import sys, time, heapq
import numpy as np
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
from scipy.optimize import linprog

def fl(x): return x.numerator//x.denominator
def ce(x): return -((-x.numerator)//x.denominator)

class TightLP:
    def __init__(self,m):
        self.m=m; self.N=m['N']; self.TOT=m['TOT']
        rows=m['rows']; M=len(rows)
        self.A=np.zeros((M,self.TOT)); self.rhs=np.zeros(M)
        for i,(d,ub) in enumerate(rows):
            for k,v in d.items(): self.A[i,k]=float(v)
            self.rhs[i]=float(ub)
        self.c=np.array([float(x) for x in m['c']]); self.const=float(m['const'])
        self.bv={}
        for i,(ti,jj) in enumerate(m['vars']):
            r=m['types'][ti][0]; self.bv.setdefault((r,jj),[]).append(i)
        self.zidx=m['zidx']; self.zlist=sorted(self.zidx.values())
        self.zinfo={}
        for (u,r),z in self.zidx.items():
            self.zinfo[z]=(u,r,self.bv.get((r,u),[]))
        self.caps=np.array([float(m['types'][ti][2]) for ti,j in m['vars']]+[1.0]*(self.TOT-self.N))
        self.n=m['n']; self.bdict=m['b']
        self.mu_safe=m['mu'] if m['is_open'] else m['lam']; self.lam_safe=m['lam']
        # strata: list of (u,r, fixed bool, zvar or None, bv indices)
        self.strata=[]
        for u,bv in sorted(self.bdict.items()):
            self.strata.append((u,1,True,None,[]))
        for (u,r),z in sorted(self.zidx.items(), key=lambda kv:(kv[0][1],kv[0][0])):
            self.strata.append((u,r,False,z,self.bv.get((r,u),[])))
    def solve(self, lbs, ubs, z1rows=()):
        Mz=len(z1rows); B=self.A; bb=self.rhs
        if Mz:
            A=np.zeros((B.shape[0]+Mz,B.shape[1])); A[:B.shape[0]]=B
            b=np.zeros(B.shape[0]+Mz); b[:B.shape[0]]=bb
            for idx,z in enumerate(z1rows):
                for i in self.zinfo[z][2]: A[B.shape[0]+idx,i]=-1.0
                b[B.shape[0]+idx]=-1.0
        else:
            A=B; b=bb
        bounds=[(lbs[k] if lbs[k]>-1e90 else None, ubs[k] if ubs[k]<1e90 else None) for k in range(self.TOT)]
        res=linprog(self.c,A_ub=A,b_ub=b,bounds=bounds,method='highs')
        if not res.success: return None,None
        return self.const+res.fun,res.x
    def beta(self,x):
        beta={}
        for i,(ti,j) in enumerate(self.m['vars']):
            r=self.m['types'][ti][0]; beta[(r,j)]=beta.get((r,j),0.0)+x[i]
        return beta
    def violated_pairs(self,x,beta,lbs,ubs,minviol=1e-6):
        """Return list of (viol, tuple of variable z's in pair, stratum data) for violated C2 active inequalities."""
        n=self.n; out=[]
        L=len(self.strata)
        for ia in range(L):
            u,r,fx,za,bva=self.strata[ia]
            if not fx:
                if ubs[za]<0.5: continue
                if beta.get((r,u),0.0)<=1e-9: continue
            sizea = self.bdict[u] if fx else beta[(r,u)]
            for ib in range(ia,L):
                v,s,fx2,zb,bvb=self.strata[ib]
                if not fx2:
                    if ubs[zb]<0.5: continue
                    if beta.get((s,v),0.0)<=1e-9: continue
                sizeb = self.bdict[v] if fx2 else beta[(s,v)]
                k=2; U=u+v; t=r+s
                if t>9: continue
                Bt=comb(n+t-2,t)
                lo=U-ce((k-1)*F(self.mu_safe))
                hi=U+k-(fl((k-1)*F(self.lam_safe))+1)
                lhs=sizea+sizeb-(k-1)
                for j in range(t,10):
                    if j<lo or j>hi: lhs+=beta.get((t,j),0.0)
                viol=lhs-Bt
                if viol>minviol:
                    # variable z's in pair that are not fixed 1? include all variable strata
                    zs=tuple(sorted(set(z for z in (za,zb) if z is not None)))
                    # skip if all z fixed 1 (then LP must already enforce unless row missing)
                    if all(lbs[z]>=0.5 for z in zs): continue
                    out.append((viol,zs,(u,r,fx,za),(v,s,fx2,zb),t,U,lhs,Bt))
        out.sort(reverse=True,key=lambda q:q[0])
        return out

def choose_branches(T,x,beta,lbs,ubs,z1):
    """Return list of child states (desc, lbs, ubs, z1) partitioning current node, or None."""
    vp=T.violated_pairs(x,beta,lbs,ubs)
    if not vp: return None
    # Try top few violated pairs; strong branch by evaluating children
    best=None
    for viol,zs,sa,sb,t,U,lhs,Bt in vp[:12]:
        # zs unique variable z indices (1 or 2). Order by fractional? branch ordered zs
        if len(zs)==1:
            z=zs[0]
            if ubs[z]<0.5: continue
            # z=0; z=1
            children=[]
            l2=lbs.copy(); u2=ubs.copy(); u2[z]=0.0
            children.append((('z0',z),l2,u2,z1))
            l2=lbs.copy(); u2=ubs.copy(); l2[z]=1.0; z1b=tuple(sorted(set(z1+(z,))))
            children.append((('z1',z),l2,u2,z1b))
        else:
            z1v,z2v=zs[0],zs[1]
            children=[]
            # case a: z1v=0
            l2=lbs.copy(); u2=ubs.copy(); u2[z1v]=0.0
            children.append((('z0',z1v),l2,u2,z1))
            # case b: z1v=1, z2v=0
            l2=lbs.copy(); u2=ubs.copy(); l2[z1v]=1.0; u2[z2v]=0.0; z1b=tuple(sorted(set(z1+(z1v,))))
            children.append((('z1z0',z1v,z2v),l2,u2,z1b))
            # case c: both 1
            l2=lbs.copy(); u2=ubs.copy(); l2[z1v]=1.0; l2[z2v]=1.0; z1b=tuple(sorted(set(z1+(z1v,z2v))))
            children.append((('z1z1',z1v,z2v),l2,u2,z1b))
        vals=[]; ok=True
        for desc,l2,u2,z1b in children:
            v2,x2=T.solve(l2,u2,z1b)
            if v2 is None: vals.append(1e9)
            else: vals.append(v2)
        score=min(vals)
        # prefer lower sum too
        if best is None or score>best[0]+1e-9 or (abs(score-best[0])<1e-9 and sum(vals)>best[1]):
            best=(score,sum(vals),viol,children,vals)
    if best is None: return None
    score,_,viol,children,vals=best
    return children,vals

def bb_pair(m, maxnodes=500, target=-1.0, verbose=False, strongtop=8):
    T=TightLP(m); N=T.N; TOT=T.TOT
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
        res=choose_branches(T,x,beta,lbs,ubs,z1)
        if res is None:
            # no violated pair; maybe branch x integer or accept? for now leaf
            leaves+=1
            if bestleaf is None or lb<bestleaf: bestleaf=lb
            continue
        children,vals=res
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
    p=tuple(map(int,sys.argv[1].split(','))); lam=F(sys.argv[2]); mu=F(sys.argv[3]); op=bool(int(sys.argv[4])); maxk=int(sys.argv[5]) if len(sys.argv)>5 else 2; mn=int(sys.argv[6]) if len(sys.argv)>6 else 100
    m=build_tight(p,lam,mu,op,maxk=maxk)
    t0=time.time(); r=bb_pair(m,maxnodes=mn,verbose=True); print('RESULT',r,'time %.1f'%(time.time()-t0))
