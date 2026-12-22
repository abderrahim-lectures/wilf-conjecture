#!/usr/bin/env python3
"""Branch-and-bound on tight model: z=0 => beta=0, z=1 => beta>=1 (integer)."""
import sys, time, heapq
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
sys.path.insert(0,'.ultramath/smxw5r45s/m8/scripts')

class LPModel:
    def __init__(self,m):
        self.m=m; self.N=m['N']; self.TOT=m['TOT']
        rows=m['rows']; M=len(rows)
        self.A=np.zeros((M,self.TOT)); self.b=np.zeros(M)
        for i,(d,ub) in enumerate(rows):
            for k,v in d.items(): self.A[i,k]=float(v)
            self.b[i]=float(ub)
        self.c=np.array([float(x) for x in m['c']]); self.const=float(m['const'])
        # map z var -> list of x indices in stratum
        self.bv={}
        for i,(ti,jj) in enumerate(m['vars']):
            r=m['types'][ti][0]; self.bv.setdefault((r,jj),[]).append(i)
        # zidx maps (u,r)->var
        self.z_to_bv={}
        for (u,r),z in m.get('zidx',{}).items():
            self.z_to_bv[z]=self.bv.get((r,u),[])
        self.caps=np.array([float(m['types'][ti][2]) for ti,j in m['vars']]+[1.0]*m['P'] if False else [float(m['types'][ti][2]) for ti,j in m['vars']]+[1.0]*(self.TOT-self.N))
    def solve(self, lbs, ubs):
        bounds=[(lb if lb>-1e90 else None, ub if ub<1e90 else None) for lb,ub in zip(lbs,ubs)]
        res=linprog(self.c,A_ub=self.A,b_ub=self.b,bounds=bounds,method='highs')
        if not res.success: return None,None
        return self.const+res.fun,res.x

def bb(m, maxnodes=1000, target=-1.0, verbose=False, strongtop=12):
    LM=LPModel(m); N=LM.N; TOT=LM.TOT
    lbs=np.zeros(TOT); ubs=LM.caps.copy()
    v,x=LM.solve(lbs,ubs)
    if v is None: return ('INFEAS',0,0,None)
    if v>target+1e-7: return ('OK',0,1,v)
    pq=[]; cnt=0; heapq.heappush(pq,(v,cnt,lbs,ubs,x)); cnt+=1
    nodes=0; leaves=0; bestleaf=None
    while pq:
        lb,_,lbs,ubs,x=heapq.heappop(pq); nodes+=1
        if nodes>maxnodes: return ('MAX',nodes,leaves,bestleaf)
        cands=[]
        for k in range(N,TOT):
            if ubs[k]-lbs[k]<0.5: continue
            val=x[k]; frac=min(val-lbs[k], ubs[k]-val)
            if frac>1e-6: cands.append((abs(lbs[k]-0.5)+abs(ubs[k]-0.5),frac,k,'z'))
        if not cands:
            for k in range(N):
                if ubs[k]-lbs[k]<1e-9: continue
                val=x[k]; fl=np.floor(val); ce=np.ceil(val)
                if val-fl>1e-6 and ce-val>1e-6: cands.append((0,min(val-fl,ce-val),k,'x'))
        if not cands:
            leaves+=1
            if bestleaf is None or lb<bestleaf: bestleaf=lb
            continue
        cands.sort(key=lambda z:(z[1]), reverse=True)
        # strong branching
        best=None
        for _,frac,k,kind in cands[:strongtop]:
            if kind=='z':
                options=[]
                # z=0: ubs[k]=0
                l2=lbs.copy(); u2=ubs.copy(); u2[k]=0.0
                v0,x0=LM.solve(l2,u2); options.append(('0',v0,l2,u2,x0))
                # z=1: lbs[k]=1 plus beta>=1 for stratum
                l2=lbs.copy(); u2=ubs.copy(); l2[k]=1.0
                for xi in LM.z_to_bv.get(k,[]): l2[xi]=max(l2[xi],1.0)
                v1,x1=LM.solve(l2,u2); options.append(('1',v1,l2,u2,x1))
            else:
                val=x[k]; fl=int(np.floor(val)); options=[]
                l2=lbs.copy(); u2=ubs.copy(); u2[k]=min(u2[k],float(fl))
                v0,x0=LM.solve(l2,u2); options.append(('<=',v0,l2,u2,x0))
                l2=lbs.copy(); u2=ubs.copy(); l2[k]=max(l2[k],float(fl+1))
                v1,x1=LM.solve(l2,u2); options.append(('>=',v1,l2,u2,x1))
            vals=[o[1] if o[1] is not None else 1e9 for o in options]
            score=min(vals)
            if best is None or score>best[0]+1e-9 or (abs(score-best[0])<1e-9 and sum(vals)>best[1]):
                best=(score,sum(vals),options)
        score,_,options=best
        for tag,v2,l2,u2,x2 in options:
            if v2 is None or v2>=1e8: leaves+=1; continue
            if v2>target+1e-7:
                leaves+=1
                if bestleaf is None or v2<bestleaf: bestleaf=v2
            else:
                heapq.heappush(pq,(v2,cnt,l2,u2,x2)); cnt+=1
        if verbose and nodes%10==0: print('nodes',nodes,'pq',len(pq),'leaves',leaves,'lb',lb,flush=True)
    return ('OK',nodes,leaves,bestleaf)

if __name__=='__main__':
    import sys
    from fractions import Fraction as F
    from model_tight import build_tight
    p=tuple(map(int,sys.argv[1].split(','))); lam=F(sys.argv[2]); mu=F(sys.argv[3]); op=bool(int(sys.argv[4])); maxk=int(sys.argv[5]) if len(sys.argv)>5 else 2; mn=int(sys.argv[6]) if len(sys.argv)>6 else 100
    m=build_tight(p,lam,mu,op,maxk=maxk)
    t0=time.time(); r=bb(m,maxnodes=mn,verbose=True); print('RESULT',r,'time %.1f'%(time.time()-t0))
