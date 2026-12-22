#!/usr/bin/env python3
import gzip, json, glob, sys
from fractions import Fraction as F
from math import comb
def Phi(q,n): return n*n-comb(n+q-2,q-1)
def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
files=sorted(glob.glob('certs/base_n*.jsonl.gz'))
res={}
cnt={}
for fn in files:
    with gzip.open(fn,'rt') as f:
        for line in f:
            r=json.loads(line); n=r['n']; lb=F(r['lb'][0],r['lb'][1])
            lbB=lb+Phi(10,n)-Bfun(10,n)
            cnt[n]=cnt.get(n,0)+1
            if n not in res or lbB<res[n][0]: res[n]=(lbB,lb,r['p'],r['lam'],r['mu'],r['op'])
for n in sorted(res):
    lbB,lb,p,lam,mu,op=res[n]
    print(f'n={n} count={cnt[n]} min_lb_phi={lb} ({float(lb):.4f}) min_lb_B={lbB} ({float(lbB):.4f}) at p={p} cell=({lam},{mu},{op})')
# top-layer propagation check for n<=9
print('TOP-LAYER check B_10 n=3..9:')
marg={}
for n in range(3,10):
    # lower bound margin W0-B is lb_B (rational), use min
    marg[n]=res[n][0] if n in res else None
for n in range(3,10):
    worst=None
    for p in range(1,n):
        nu=n-p; gain=F(p*(3*p+1),2)
        req=F(Bfun(10,n)-Bfun(10,nu)-Phi(10,n)+Phi(10,nu))-gain
        m=F(0) if nu==1 else (F(0)-Bfun(10,2) if nu==2 else (marg.get(nu) or F(-10**9)))
        ok=m>=req
        if worst is None or req-m>worst[0]: worst=(req-m, p,nu,req,m,ok)
    print(' n',n,'worst (req-margin,p,nu,req,margin,ok)',worst)
# n=10 requirements
print('n=10 requirements:')
for p in range(1,10):
    nu=10-p; gain=F(p*(3*p+1),2)
    req=F(Bfun(10,10)-Bfun(10,nu)-Phi(10,10)+Phi(10,nu))-gain
    print(' p9',p,'nu',nu,'req',req,'min margin',marg.get(nu))
