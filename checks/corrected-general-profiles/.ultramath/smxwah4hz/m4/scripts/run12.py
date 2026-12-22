import json, time
from fractions import Fraction as F
from q9base import build_model
from mylib import ineq_rows
from bb_test2 import bb

cases = [
    ((2,1,0,0,0,0,0), '0','1/8',1),
    ((2,1,0,0,0,0,0), '1/8','1/8',0),
    ((2,1,0,0,0,0,0), '1/8','1/7',1),
    ((2,1,0,0,0,0,0), '1/7','1/7',0),
    ((3,1,0,0,0,0,0), '0','1/8',1),
    ((3,1,0,0,0,0,0), '0','0',0),
    ((4,1,0,0,0,0,0), '0','1/8',1),
    ((4,1,0,0,0,0,0), '0','0',0),
    ((5,1,0,0,0,0,0), '0','1/8',1),
    ((5,1,0,0,0,0,0), '0','0',0),
    ((3,2,0,0,0,0,0), '0','1/8',1),
    ((4,2,0,0,0,0,0), '0','1/8',1),
]
import sys
which = int(sys.argv[1]) if len(sys.argv)>1 else -1
for idx,(p,ls,ms,op) in enumerate(cases):
    if which>=0 and idx!=which: continue
    lam=F(ls); mu=F(ms)
    m=build_model(p,lam,mu,bool(op),with_C=True)
    rows=list(m['rows'])+ineq_rows(m)
    t0=time.time(); r=bb(m,rows,maxnodes=1500); dt=time.time()-t0
    print(idx,p,ls,ms,op,'->',r[0],'nodes',r[1],'leaves',r[2],'best',r[3],'time %.1f'%dt,flush=True)
