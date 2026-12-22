import sys, json, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
sys.path.insert(0,'.ultramath/smxw5r45s/m2')
from q9model import build_model
import add_ineq9 as AI

def solve_float(model, rows=None):
    if rows is None: rows=model['rows']
    c=np.array([float(x) for x in model['c']]); N=len(c); const=float(model['const'])
    if N==0: return const, None
    M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None,None
    return const+res.fun,res.ineqlin.marginals

def ext_rows(m): return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

if __name__=='__main__':
    data=json.load(open('.ultramath/smxw5r45s/m1/certs/q9_scan_conflict.json'))
    bad=data['bad']
    t0=time.time()
    neg=[]
    for bi,b in enumerate(bad):
        p=tuple(b['p']); lam=F(b['lam']); mu=F(b['mu']); op=bool(b['op'])
        m=build_model(p,lam,mu,op,with_C=False)
        rows=ext_rows(m)
        v,y=solve_float(m,rows)
        if v is None or v<=-1+1e-7:
            neg.append((p,b['lam'],b['mu'],b['op'],v,len(rows)))
    print('bad original',len(bad),'still neg with L1-L3',len(neg),'time',time.time()-t0)
    for x in neg[:100]: print(x)
