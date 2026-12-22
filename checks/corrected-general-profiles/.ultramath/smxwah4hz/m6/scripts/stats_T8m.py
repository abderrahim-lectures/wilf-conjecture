#!/usr/bin/env python3
import sys,time
from math import comb
sys.path.insert(0,'scripts')
from check_R9 import compute
from check_multitrunc import invariants
from check_T8m import trunc_at
sys.path.insert(0,'../../../research/graph-combinatorics')
from explore import gen_depth
for m in [int(a) for a in sys.argv[1:]] or [8]:
    xs=gen_depth(m,9); t0=time.time()
    mins={}; negprofiles={}
    cnt=0
    for x in xs:
        d9=compute(x,m,9)
        if d9['p'][8]!=0: continue
        w=[0]+[i+m*x[i] for i in range(1,m)]
        wT=trunc_at(w,m,8*m)
        cT=max(wT)-m+1; qT=-(-cT//m)
        dT=invariants(wT,m,qT)
        R=d9['G9']-dT['G']; n=d9['n']
        prof=tuple(d9['p'][1:8])
        cnt+=1
        if n not in mins or R<mins[n][0]: mins[n]=(R,x,dT['n'],dT['rho'],qT,prof,d9['C'],d9['alphaq'])
        key=(n,prof,d9['rho'],m)
        if R<0: negprofiles[key]=R
    print('m',m,'cnt',cnt,'time',round(time.time()-t0,1))
    for n in sorted(mins): print('  n',n,'minRprime',mins[n])
    print('  neg keys',len(negprofiles))
