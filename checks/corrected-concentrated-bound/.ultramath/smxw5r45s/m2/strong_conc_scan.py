import sys, importlib
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool

def get_mods(q):
    if q==8:
        QM=importlib.import_module('q8model'); AI=importlib.import_module('add_ineq')
    elif q==9:
        QM=importlib.import_module('q9model'); AI=importlib.import_module('add_ineq9')
    elif q==10:
        QM=importlib.import_module('q10model'); AI=importlib.import_module('add_ineq10')
    elif q==11:
        QM=importlib.import_module('q11model'); AI=importlib.import_module('add_ineq11')
    return QM,AI

def ext_rows(m,AI):
    return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def strong_model_data(p,lam,mu,op,q):
    QM,AI=get_mods(q)
    m=QM.build_model(p,lam,mu,op,with_C=False)
    rows=ext_rows(m,AI)
    # strong objective: Kfun(n) - n Lp + sum c_j x  (no rho lower bound)
    n=sum(p); Lp=sum((j-1)*p[j-1] for j in range(1,q-1))
    const=F(QM.Kfun(n,q))-n*Lp
    # objective coefficients: base m['c'] has c_j+lam; subtract lam from each x coeff
    coeff=[F(c)-F(lam) for c in m['c']]
    return m,rows,const,coeff

def solve_one(p,lam,mu,op,q):
    m,rows,const,coeff=strong_model_data(p,lam,mu,op,q)
    N=m['N']
    if N==0: return float(const),const
    c=np.array([float(x) for x in coeff]); M=len(rows)
    A=np.zeros((M,N)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None,None
    return float(const)+res.fun, const+sum(coeff[i]*F(res.x[i]) for i in range(N))

if __name__=='__main__':
    q=int(sys.argv[1]); nlo=int(sys.argv[2]); nhi=int(sys.argv[3])
    QM,AI=get_mods(q)
    cells=QM.cell_list()
    for n in range(nlo,nhi+1):
        p=tuple([n]+[0]*(q-2))
        worst=None; bad=[]
        for lam,mu,op in cells:
            lbf,lbx=solve_one(p,lam,mu,op,q)
            rec=(lbf,lam,mu,op,m:=None)
            if lbf is not None and (worst is None or lbf<worst[0]): worst=(lbf,str(lam),str(mu),op)
            if lbf is not None and lbf<=-0.9: bad.append((round(lbf,4),str(lam),str(mu),op))
        print(f"q={q} conc n={n} worst={worst} bad={len(bad)}", bad[:5], flush=True)
