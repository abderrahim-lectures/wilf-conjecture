#!/usr/bin/env python3
import sys,time
from math import comb
sys.path.insert(0,'scripts')
from check_multitrunc import invariants, trunc
sys.path.insert(0,'../../../research/graph-combinatorics')
from explore import gen_depth
for m in [int(a) for a in sys.argv[1:]] or [4,5,6,7]:
    t0=time.time(); xs=gen_depth(m,8)
    mins={}; cnt=0
    for x in xs:
        w=[0]+[i+m*x[i] for i in range(1,m)]
        d=invariants(w,m,8); cnt+=1
        n=d['n']
        if n not in mins or d['G']<mins[n][0]: mins[n]=(d['G'],d['W_strong'],x,d['W0'],d['rho'])
    print('m',m,'count',cnt,'time',round(time.time()-t0,1))
    for n in sorted(mins): print('  n',n,'minG8',mins[n][0],'minStrong',mins[n][1],'rho',mins[n][4],'x',mins[n][2])
