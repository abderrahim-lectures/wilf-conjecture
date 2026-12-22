#!/usr/bin/env python3
import sys, time, heapq
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog

class LPModel:
    def __init__(self,m):
        self.m=m; self.N=m['N']; self.TOT=m['TOT']
        rows=m['rows']; M=len(rows)
        self.A=np.zeros((M,self.TOT)); self.b=np.zeros(M)
        for i,(d,ub) in enumerate(rows):
            for k,v in d.items(): self.A[i,k]=float(v)
            self.b[i]=float(ub)
        self.c=np.array([float(x) for x in m['c']]); self.const=float(m['const'])
        self.bv={}
        for i,(ti,jj) in enumerate(m['vars']):
            r=m['types'][ti][0]; self.bv.setdefault((r,jj),[]).append(i)
        self.z_to_bv={}
        for (u,r),z in m.get('zidx',{}).items():
            self.z_to_bv[z]=self.bv.get((r,u),[])
        self.caps=np.array([float(m['types'][ti][2]) for ti,j in m['vars']]+[1.0]*(self.TOT-self.N))
    def solve(self, lbs, ubs, z1rows=()):
        # z1rows tuple of z indices fixed 1 requiring sum x_i >=1
        if z1rows:
            B=self.A; bb=self.b
            Mz=len(z1rows)
            A=np.zeros((B.shape[0]+Mz,B.shape[1]))
            A[:B.shape[0]]=B
            b=np.zeros(B.shape[0]+Mz); b[:B.shape[0]]=bb
            for idx,z in enumerate(z1rows):
                for i in self.z_to_bv[z]: A[B.shape[0]+idx,i]=-1.0
                b[B.shape[0]+idx]=-1.0
        else:
            A=self.A; b=self.b
        bounds=[(lb if lb>-1e90 else None, ub if ub<1e90 else None) for lb,ub in zip(lbs,ubs)]
        res=linprog(self.c,A_ub=A,b_ub=b,bounds=bounds,method='highs')
        if not res.success: return None,None
        return self.const+res.fun,res.x

def bb(m, maxnodes=1000, target=-1.0, verbose=False, strongtop=12):
    LM=LPModel(m); N=LM.N; TOT=LM.TOT
    lbs=np.zeros(TOT); ubs=LM.caps.copy()
    z1rows=tuple()
    v,x=LM.solve(lbs,ubs,z1rows)
    if v is None: return ('INFEAS',0,0,None)
    if v>target+1e-7: return ('OK',0,1,v)
    pq=[]; cnt=0; heapq.heappush(pq,(v,cnt,lbs,ubs,z1rows,x)); cnt+=1
    nodes=0; leaves=0; bestleaf=None
    while pq:
        lb,_,lbs,ubs,z1,x=heapq.heappop(pq); nodes+=1
        if nodes>maxnodes: return ('MAX',nodes,leaves,bestleaf)
        cands=[]
        for k in range(N,TOT):
            if ubs[k]-lbs[k]<0.5: continue
            val=x[k]; frac=min(val-lbs[k], ubs[k]-val)
            if frac>1e-6: cands.append((frac,k,'z'))
        for k in range(N):
            if ubs[k]-lbs[k]<1e-9: continue
            val=x[k]; fl=np.floor(val); ce=np.ceil(val)
            if val-fl>1e-6 and ce-val>1e-6: cands.append((min(val-fl,ce-val),k,'x'))
        if not cands:
            leaves+=1
            if bestleaf is None or lb<bestleaf: bestleaf=lb
            continue
        cands.sort(reverse=True)
        best=None
        for frac,k,kind in cands[:strongtop]:
            if kind=='z':
                opts=[]
                # z=0
                l2=lbs.copy(); u2=ubs.copy(); u2[k]=0.0
                v0,x0=LM.solve(l2,u2,z1)
                opts.append(('0',v0,l2,u2,z1,x0))
                # z=1 add z1 row
                l2=lbs.copy(); u2=ubs.copy(); l2[k]=1.0
                z1b=tuple(sorted(z1+(k,)))
                v1,x1=LM.solve(l2,u2,z1b)
                opts.append(('1',v1,l2,u2,z1b,x1))
            else:
                val=x[k]; fl=int(np.floor(val)); opts=[]
                l2=lbs.copy(); u2=ubs.copy(); u2[k]=min(u2[k],float(fl))
                v0,x0=LM.solve(l2,u2,z1); opts.append(('<=',v0,l2,u2,z1,x0))
                l2=lbs.copy(); u2=ubs.copy(); l2[k]=max(l2[k],float(fl+1))
                v1,x1=LM.solve(l2,u2,z1); opts.append(('>=',v1,l2,u2,z1,x1))
            vals=[o[1] if o[1] is not None else 1e9 for o in opts]
            score=min(vals)
            if best is None or score>best[0]+1e-9 or (abs(score-best[0])<1e-9 and sum(vals)>best[1]):
                best=(score,sum(vals),k,kind,opts)
        score,_,k,kind,opts=best
        for tag,v2,l2,u2,z1b,x2 in opts:
            if v2 is None or v2>=1e8: leaves+=1; continue
            if v2>target+1e-7:
                leaves+=1
                if bestleaf is None or v2<bestleaf: bestleaf=v2
            else:
                heapq.heappush(pq,(v2,cnt,l2,u2,z1b,x2)); cnt+=1
        if verbose and nodes%10==0: print('nodes',nodes,'pq',len(pq),'leaves',leaves,'lb',lb,flush=True)
    return ('OK',nodes,leaves,bestleaf)

if __name__=='__main__':
    from fractions import Fraction as F
    sys.path.insert(0,'.ultramath/smxwah4hz/m8/scripts')
    from model_tight import build_tight
    p=tuple(map(int,sys.argv[1].split(','))); lam=F(sys.argv[2]); mu=F(sys.argv[3]); op=bool(int(sys.argv[4])); maxk=int(sys.argv[5]) if len(sys.argv)>5 else 2; mn=int(sys.argv[6]) if len(sys.argv)>6 else 100
    m=build_tight(p,lam,mu,op,maxk=maxk)
    t0=time.time(); r=bb(m,maxnodes=mn,verbose=True); print('RESULT',r,'time %.1f'%(time.time()-t0))
