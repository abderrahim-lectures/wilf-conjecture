import json, time, sys
from fractions import Fraction as F
from collections import Counter
from model5 import build5
import numpy as np
from scipy.optimize import linprog

def solve_lp(m):
    N=m['TOT']; M=len(m['rows'])
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(m['rows']):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in m['c']])
    bnds=[(None if lo is None else float(lo), None if hi is None else float(hi)) for lo,hi in m['bounds']]
    res=linprog(c,A_ub=A,b_ub=b,bounds=bnds,method='highs')
    return (float(m['const'])+res.fun if res.success else None), res

if __name__=='__main__':
    bad=json.load(open('../../../smxw5r45s/m1/certs/q9_scan_conflict.json'))['bad']
    t0=time.time(); rem=[]; closed=0
    for bi,b in enumerate(bad):
        p=tuple(b['p']); lam=F(b['lam']); mu=F(b['mu']); op=bool(b['op'])
        m=build5(p,lam,mu,op)
        v,res=solve_lp(m)
        if v is None or v<=-1+1e-9:
            rem.append((p,str(lam),str(mu),int(op),v))
        else: closed+=1
    print('closed',closed,'remaining',len(rem),'time %.1f'%(time.time()-t0))
    c=Counter(x[0] for x in rem)
    for k,v in sorted(c.items(), key=lambda kv:(sum(kv[0]),kv[0])): print(k,v)
    json.dump(rem, open('rem_model5.json','w'))
