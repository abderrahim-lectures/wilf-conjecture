import sys
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
from fractions import Fraction as F
from q9model import build_model, cell_list
from scipy.optimize import linprog
import numpy as np

hard=[((5,1,0,0,0,0,0),'0','1/8',1),((5,1,0,0,0,0,0),'0','0',0),
((4,1,0,0,0,0,0),'0','1/8',1),((4,2,0,0,0,0,0),'0','1/8',1),((4,1,0,0,0,0,0),'0','0',0),
((3,2,0,0,0,0,0),'0','1/8',1),((3,1,0,0,0,0,0),'0','1/8',1),((3,1,0,0,0,0,0),'0','0',0),
((2,1,0,0,0,0,0),'0','1/8',1),((2,1,0,0,0,0,0),'1/8','1/8',0),((2,1,0,0,0,0,0),'1/8','1/7',1),((2,1,0,0,0,0,0),'1/7','1/7',0)]
# add also (2,1) 1/7,1/6
hard.append(((2,1,0,0,0,0,0),'1/7','1/6',1))
def solve(m,rows):
    N=m['N']; M=len(rows)
    if N==0: return m['const'],None
    A=np.zeros((M,N)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    res=linprog(np.array([float(x) for x in m['c']]),A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    return (m['const']+res.fun if res.success else None,res)
for p,ls,ms,op in hard:
    p=tuple(p); lam=F(ls); mu=F(ms); op=bool(op)
    m=build_model(p,lam,mu,op,with_C=False)
    v,res=solve(m,m['rows'])
    print(p,ls,ms,op,'base+Mac',v,'N',m['N'],'rows',len(m['rows']))
