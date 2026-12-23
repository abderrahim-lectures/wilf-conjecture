#!/usr/bin/env python3
"""Generate exact cellwise rational duals for support-{1,2}, n=4 profiles,
q in 3..8, over all Farey cells cells(q).  Float LP is oracle only; every
dual is checked exactly by verify_cellwise_n4.py."""
import sys, os, json, time
from fractions import Fraction as F
HERE=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE,'scripts'))
from typewindow import model, cells, profile_cache
from exact_dual_helper import solve_float, try_dual

def prof(q,a,b):
    p=[0]*(q-1); p[0]=a+1; p[1]=b; return tuple(p)

out=[]
for q in range(3,9):
    for a in range(0,4):
        b=3-a
        p=prof(q,a,b)
        cache=profile_cache(p,q)
        for ci,(lam,mu,openf) in enumerate(cells(q)):
            m=model(p,q,lam,mu,openf,cache=cache)
            v,marg=solve_float(m)
            y,lb=try_dual(m,marg)
            if y is None:
                # try target-free repeated? record failure
                print('FAIL',q,a,b,ci,lam,mu,openf,v)
                y=[]; lb=None
            out.append(dict(q=q,n=4,a=a,b=b,p=list(p),cell=[str(lam),str(mu),bool(openf)],
                            N=m['N'],nrows=len(m['rows']),
                            y=y, lb=None if lb is None else [lb.numerator,lb.denominator],
                            float_val=v))
        print('done',q,a,b,'cells',len(cells(q)),flush=True)
json.dump(out,open(os.path.join(HERE,'certs','cellwise_n4_q3_8.json'),'w'),indent=0)
print('records',len(out))
