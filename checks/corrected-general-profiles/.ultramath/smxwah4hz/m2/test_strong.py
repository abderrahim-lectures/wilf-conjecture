import sys,time
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
from fractions import Fraction as F
from q9model import build_model
from scipy.optimize import linprog
import numpy as np
from strong_rows import Strata

def solve(m,rows):
    N=m['TOT']; M=len(rows)
    if N==0: return m['const'],None
    A=np.zeros((M,N)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    res=linprog(np.array([float(x) for x in m['c']]),A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    return (m['const']+res.fun if res.success else None),res

hard=[((5,1,0,0,0,0,0),'0','1/8',1),((5,1,0,0,0,0,0),'0','0',0),
((4,1,0,0,0,0,0),'0','1/8',1),((4,2,0,0,0,0,0),'0','1/8',1),((4,1,0,0,0,0,0),'0','0',0),
((3,2,0,0,0,0,0),'0','1/8',1),((3,1,0,0,0,0,0),'0','1/8',1),((3,1,0,0,0,0,0),'0','0',0),
((2,1,0,0,0,0,0),'0','1/8',1),((2,1,0,0,0,0,0),'1/8','1/8',0),((2,1,0,0,0,0,0),'1/8','1/7',1),((2,1,0,0,0,0,0),'1/7','1/7',0),((2,1,0,0,0,0,0),'1/7','1/6',1)]
for p,ls,ms,op in hard:
    p=tuple(p); lam=F(ls); mu=F(ms); op=bool(op)
    t0=time.time()
    m=build_model(p,lam,mu,op,with_C=True)
    rows=list(m['rows']); sr=Strata(m)
    sr.add_C2_rows(rows); sr.add_S1_rows(rows)
    v,res=solve(m,rows)
    print(p,ls,ms,op,'C2+S1',round(v,4) if v is not None else None,'P',m['P'],'rows',len(rows),'time %.2f'%(time.time()-t0),flush=True)
    if v is not None and v>-1: pass
    else:
        sr.add_Ck_rows(rows,k=3,primitive_only=True)
        v2,res2=solve(m,rows)
        print('   +C3prim',round(v2,4) if v2 is not None else None,'rows',len(rows),'time %.2f'%(time.time()-t0),flush=True)
