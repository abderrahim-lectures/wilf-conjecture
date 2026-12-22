import numpy as np, sympy as sp, json, time
from scipy.optimize import linprog
from fractions import Fraction as F
from sympy.solvers.simplex import lpmin
from q10_core import *

bad_cases = [
 (9,(3,0,2,3,0,1,0,0),'7/9','7/9',0),
 (9,(3,0,2,3,0,1,0,0),'7/9','4/5',1),
 (9,(8,0,0,0,1,0,0,0),'4/9','4/9',0),
 (9,(8,0,0,0,1,0,0,0),'4/9','1/2',1),
 (9,(4,0,3,1,0,0,1,0),'7/9','7/9',0),
 (9,(4,0,3,1,0,0,1,0),'7/9','4/5',1),
]
recs=[]
for (n,p,ls,ms,op) in bad_cases:
    lam=F(ls); mu=F(ms); opb=bool(op)
    model=build_exact(tuple(p),lam,mu,opb,Q)
    rows=model['rows']; N=model['N']; M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in model['cvec']])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    assert res.success
    yf=res.ineqlin.marginals
    supp=[i for i in range(M) if abs(yf[i])>1e-9]
    K=len(supp); z=sp.symbols('z0:'+str(K))
    constr=[zi>=0 for zi in z]
    for k in range(N):
        expr=0
        for idx,i in enumerate(supp):
            v=F(rows[i][0].get(k,0))
            if v!=0: expr += (-v)*z[idx]
        ck=F(model['cvec'][k])
        constr.append(sp.Le(expr, sp.Rational(ck.numerator,ck.denominator)))
    obj=sum(sp.Rational(F(rows[i][1]).numerator,F(rows[i][1]).denominator)*z[idx] for idx,i in enumerate(supp))
    t0=time.time(); val,sol=lpmin(obj,constr)
    y=[F(0)]*M
    for idx,i in enumerate(supp):
        sv=sp.Rational(sol[z[idx]]); zv=F(int(sv.p),int(sv.q))
        y[i]=-zv
    yp=[[i,yi.numerator,yi.denominator] for i,yi in enumerate(y) if yi!=0]
    lb=verify_dual(model,yp,F(-10**18))
    shift=F(Phi(Q,n)-Bfun(Q,n)); lbB=lb+shift
    assert lbB>F(-1), (p,ls,ms,op,lbB)
    rec=dict(n=n,p=list(p),lam=ls,mu=ms,op=int(op),y=yp,lower_num=lb.numerator,lower_den=lb.denominator)
    recs.append(rec)
    print('CASE done',n,p,ls,ms,op,'K',K,'lb',lb,'lbB',lbB,'time',round(time.time()-t0,2),flush=True)
with open('q10_n9_fill.jsonl','w') as f:
    for rec in recs: f.write(json.dumps(rec,separators=(',',':'))+'\n')
print('wrote',len(recs))
