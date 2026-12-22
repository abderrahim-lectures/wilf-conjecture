import json, time
from fractions import Fraction as F
from collections import Counter
from q9base import build_model
from mylib import solve_rows, ineq_rows
from ineq2 import add_uncond_rows

cases=[((2,1,0,0,0,0,0),'0','1/8',1),
       ((2,1,0,0,0,0,0),'1/8','1/8',0),
       ((3,1,0,0,0,0,0),'0','1/8',1),
       ((3,1,0,0,0,0,0),'0','0',0),
       ((5,1,0,0,0,0,0),'0','1/8',1),
       ((3,2,0,0,0,0,0),'0','1/8',1),
       ((4,2,0,0,0,0,0),'0','1/8',1),
       ((1,2,0,0,0,0,0),'2/5','3/7',1)]
for p,ls,ms,op in cases:
    lam=F(ls); mu=F(ms)
    m=build_model(p,lam,mu,bool(op),with_C=False)
    base=list(m['rows'])
    r1=ineq_rows(m); r2=add_uncond_rows(m)
    v0,_=solve_rows(m,base)
    v1,_=solve_rows(m,base+r1)
    v2,_=solve_rows(m,base+r1+r2)
    print(p,ls,ms,op,'plain',round(v0,3),'+ineq1',round(v1,3),'+uncond2',round(v2,3),'extra',len(r2),flush=True)
