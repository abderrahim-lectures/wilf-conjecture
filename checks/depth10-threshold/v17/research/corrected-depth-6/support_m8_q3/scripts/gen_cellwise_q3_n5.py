#!/usr/bin/env python3
import sys, os, json
from fractions import Fraction as F
HERE=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE,'scripts'))
from typewindow import model, cells, profile_cache
from exact_dual_helper import solve_float, try_dual
out=[]
q=3; n=5
for a in range(n):
    b=n-1-a
    p=[0]*(q-1); p[0]=a+1; p[1]=b; p=tuple(p)
    cache=profile_cache(p,q)
    for ci,(lam,mu,op) in enumerate(cells(q)):
        m=model(p,q,lam,mu,op,cache=cache)
        v,marg=solve_float(m)
        y,lb=try_dual(m,marg)
        assert y is not None,(a,b,ci,v)
        out.append(dict(q=q,n=n,a=a,b=b,p=list(p),cell=[str(lam),str(mu),bool(op)],
                        N=m['N'],nrows=len(m['rows']),y=y,
                        lb=[lb.numerator,lb.denominator],float_val=v))
        print('done a,b',a,b,'cell',lam,mu,op,'lb',lb)
json.dump(out,open(os.path.join(HERE,'certs','cellwise_q3_n5.json'),'w'),indent=0)
print('records',len(out))
