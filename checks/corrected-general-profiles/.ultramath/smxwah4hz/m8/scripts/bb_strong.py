import sys, time, heapq
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
sys.path.insert(0,'.ultramath/smxw5r45s/m2')
from q9model import build_model

def arrays(m, rows=None):
    if rows is None: rows=m['rows']
    N=m['TOT']; M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in m['c']]); const=float(m['const'])
    return A,b,c,const

def solve_lp(A,b,c,const,lbs,ubs):
    # lbs,ubs arrays; -inf/inf allowed
    bounds=[(lb if lb>-1e90 else None, ub if ub<1e90 else None) for lb,ub in zip(lbs,ubs)]
    res=linprog(c,A_ub=A,b_ub=b,bounds=bounds,method='highs')
    if not res.success: return None,None
    return const+res.fun, res.x

def bb_strong(m, maxnodes=300, target=-1.0, verbose=False):
    A,b,c,const=arrays(m)
    N=m['N']; TOT=m['TOT']; P=TOT-N
    # initial upper bounds: x cap type capacity, z <=1
    caps=np.array([float(m['types'][ti][2]) for ti,j in m['vars']]+[1.0]*P)
    base_lbs=np.zeros(TOT); base_ubs=caps.copy()
    v,x=solve_lp(A,b,c,const,base_lbs,base_ubs)
    if v is None: return ('INFEAS',0,0,None)
    if v>target+1e-7: return ('OK',0,1,v)
    # priority queue by LP lower bound (best-first) maybe
    pq=[]; cnt=0
    def key(lbs,ubs): return 0
    heapq.heappush(pq,(v,cnt,base_lbs,base_ubs,x)); cnt+=1
    nodes=0; leaves=0; bestleaf=None
    while pq:
        lb,_,lbs,ubs,x=heapq.heappop(pq); nodes+=1
        if nodes>maxnodes: return ('MAX',nodes,leaves,bestleaf)
        # candidate fractional variables: z first, then x
        cands=[]
        for k in range(N,TOT):
            if ubs[k]-lbs[k]<0.5: continue
            val=x[k]; frac=min(val-lbs[k], ubs[k]-val)
            if frac>1e-6: cands.append((frac,k,'z'))
        if not cands:
            for k in range(N):
                if ubs[k]-lbs[k]<1e-9: continue
                val=x[k]; fl=np.floor(val); ce=np.ceil(val)
                if val-fl>1e-6 and ce-val>1e-6: cands.append((min(val-fl,ce-val),k,'x'))
        if not cands:
            leaves+=1
            if bestleaf is None or lb<bestleaf: bestleaf=lb
            continue
        # strong branching among top candidates; evaluate both children
        cands.sort(reverse=True)
        best=None
        # evaluate up to 12 candidates
        for frac,k,kind in cands[:12]:
            if kind=='z':
                brs=[('0',k,0.0),('1',k,1.0)]
            else:
                val=x[k]; fl=int(np.floor(val)); brs=[('<=',k,float(fl)),('>=',k,float(fl+1))]
            vals=[]
            for tag,kk,bound in brs:
                l2=lbs.copy(); u2=ubs.copy()
                if kind=='z':
                    if tag=='0': u2[kk]=0.0
                    else: l2[kk]=1.0
                else:
                    if tag=='<=': u2[kk]=bound
                    else: l2[kk]=bound
                if l2[kk]>u2[kk]+1e-9: vals.append(1e9); continue
                v2,x2=solve_lp(A,b,c,const,l2,u2)
                vals.append(1e9 if v2 is None else v2)
            score=min(vals); # maximize worst child
            # tie break by sum
            if best is None or score>best[0]+1e-9 or (abs(score-best[0])<1e-9 and sum(vals)>best[0]*2):
                best=(score,k,kind,tagvals:=brs,vals)
        score,k,kind,brs,vals=best
        # push children; if a child infeasible prune; if >target leaf
        for (tag,kk,bound),v2 in zip(brs,vals):
            if v2 is None or v2>=1e8: leaves+=1; continue
            l2=lbs.copy(); u2=ubs.copy()
            if kind=='z':
                if tag=='0': u2[kk]=0.0
                else: l2[kk]=1.0
            else:
                if tag=='<=': u2[kk]=bound
                else: l2[kk]=bound
            # re-solve to get x
            v3,x3=solve_lp(A,b,c,const,l2,u2)
            if v3 is None: leaves+=1; continue
            if v3>target+1e-7:
                leaves+=1
                if bestleaf is None or v3<bestleaf: bestleaf=v3
            else:
                heapq.heappush(pq,(v3,cnt,l2,u2,x3)); cnt+=1
        if verbose and nodes%10==0: print('nodes',nodes,'pq',len(pq),'leaves',leaves,'lb',lb,flush=True)
    return ('OK',nodes,leaves,bestleaf)

if __name__=='__main__':
    p=tuple(map(int,sys.argv[1].split(','))) if len(sys.argv)>1 else (2,1,0,0,0,0,0)
    lam=F(sys.argv[2]) if len(sys.argv)>2 else F(0)
    mu=F(sys.argv[3]) if len(sys.argv)>3 else F(1,8)
    op=bool(int(sys.argv[4])) if len(sys.argv)>4 else True
    maxnodes=int(sys.argv[5]) if len(sys.argv)>5 else 100
    m=build_model(p,lam,mu,op,with_C=True)
    t0=time.time(); r=bb_strong(m,maxnodes=maxnodes,verbose=True); print('RESULT',r,'time',time.time()-t0)
