import sys, json
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from q8model import build_model, cell_list, Kfun
import add_ineq as AI

def ext_rows(m): return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def verify(m,rows,yp):
    acc=[F(0)]*m['N']; dualobj=F(0)
    for ri,ys in yp:
        y=F(ys)
        if y>0: return None
        d,ub=rows[int(ri)]; dualobj+=y*F(ub)
        for k,v in d.items(): acc[k]+=F(v)*y
    for k in range(m['N']):
        if acc[k]>m['c_strong'][k]: return None
    return m['const_strong']+dualobj

cases=[]; minlb=None
for n in range(2,9):
    p=(n,0,0,0,0,0)
    for lam,mu,op in cell_list():
        m=build_model(p,lam,mu,op,with_C=False)
        rows=ext_rows(m); N=m['N']
        m['const_strong']=F(Kfun(n))
        m['c_strong']=[F(c)-F(lam) for c in m['c']]
        if N==0:
            lb=m['const_strong']; yp=[]
        else:
            c=np.array([float(x) for x in m['c_strong']]); M=len(rows)
            A=np.zeros((M,N)); bb=np.zeros(M)
            for i,(d,ub) in enumerate(rows):
                for k,v in d.items(): A[i,k]=float(v)
                bb[i]=float(ub)
            res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
            assert res.success
            marg=res.ineqlin.marginals
            yp=[[i,str(F(float(marg[i])).limit_denominator(10**9))] for i in range(M) if marg[i]<-1e-11]
            lb=verify(m,rows,yp)
            if lb is None:
                for den in [10**8,10**6,10**4]:
                    yp=[[i,str(F(float(marg[i])).limit_denominator(den))] for i in range(M) if marg[i]<-1e-11]
                    lb=verify(m,rows,yp)
                    if lb is not None: break
            assert lb is not None, (n,lam,mu,op)
        assert lb>=0, (n,lam,mu,op,lb)
        if minlb is None or lb<minlb[0]: minlb=(lb,n,str(lam),str(mu),op)
        cases.append([n,list(p),f"{lam.numerator}/{lam.denominator}",f"{mu.numerator}/{mu.denominator}",op,yp,str(lb)])
print('exact strong concentrated q8 OK:',len(cases),'cases; min',minlb)
json.dump({'q':8,'cases':cases},open('q8_conc_strong_certs.json','w'))
