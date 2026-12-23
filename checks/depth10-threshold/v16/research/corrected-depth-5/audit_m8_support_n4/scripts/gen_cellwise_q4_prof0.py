#!/usr/bin/env python3
"""Exact cell-wise LP dual certificates for q=4, n=4, profile (3,1,0)."""
import sys, os, json
from fractions import Fraction as F
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from typewindow import model, cells, profile_cache
from exact_dual_helper import solve_float, try_dual

q=4; p=(3,1,0)
cache=profile_cache(p,q)
out=[]
for (lam,mu,op) in cells(q):
    m=model(p,q,lam,mu,op,cache=cache)
    v,marg=solve_float(m)
    y,lb=try_dual(m,marg)
    assert y is not None, (lam,mu,op,v)
    print(f'cell ({lam},{mu},open={op}) vars={m["N"]} float={v:.6f} lb={lb} ({float(lb):.6f})')
    out.append(dict(q=q,n=4,a=2,b=1,p=list(p),cell=[str(lam),str(mu),bool(op)],y=y,
                    lb=[lb.numerator,lb.denominator],N=m['N'],nrows=len(m['rows'])))
json.dump(out,open(os.path.join(HERE,'certs','cellwise_q4_prof0.json'),'w'),indent=1)
print('records',len(out))
