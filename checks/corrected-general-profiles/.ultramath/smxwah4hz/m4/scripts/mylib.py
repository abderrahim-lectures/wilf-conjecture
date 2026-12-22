import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from q9base import build_model
import ineq9 as AI

def print_flush(*a, **k): print(*a, flush=True, **k)

def solve_rows(m, rows):
    N=m['N']
    if N==0:
        return float(m['const']), np.zeros(0)
    M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in m['c']])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None, None
    return float(m['const'])+res.fun, res.x

def ineq_rows(m):
    return AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

if __name__=='__main__':
    import json, time
    from collections import Counter
    bad=json.load(open('../../../smxw5r45s/m1/certs/q9_scan_conflict.json'))['bad']
    t0=time.time(); rem=[]; closed=0
    for bi,b in enumerate(bad):
        p=tuple(b['p']); lam=F(b['lam']); mu=F(b['mu']); op=bool(b['op'])
        m=build_model(p,lam,mu,op,with_C=False)
        rows=list(m['rows'])+ineq_rows(m)
        v,_=solve_rows(m,rows)
        if v is None: v=-1e9
        if v<=-1+1e-9:
            rem.append((p,str(lam),str(mu),int(op),v))
        else: closed+=1
    print('closed',closed,'remaining',len(rem),'time %.1f'%(time.time()-t0))
    c=Counter(x[0] for x in rem)
    for k,v in sorted(c.items(), key=lambda kv:(sum(kv[0]),kv[0])): print(k,v)
    json.dump(rem, open('rem_ineq.json','w'))
