#!/usr/bin/env python3
import sys,time
from math import comb
sys.path.insert(0,'scripts')
from check_R9 import compute
from check_multitrunc import invariants, trunc
sys.path.insert(0,'../../../research/graph-combinatorics')
from explore import gen_depth
for m in [int(a) for a in sys.argv[1:]] or [6]:
    xs=gen_depth(m,9); t0=time.time()
    mins={}  # key name -> n -> (val,ex)
    cnt=0
    for x in xs:
        d9=compute(x,m,9)
        if d9['p'][8]!=0: continue
        cnt+=1
        w=[0]+[i+m*x[i] for i in range(1,m)]
        ws=[w]
        for q in [9,8,7,6,5]:
            ws.append(trunc(ws[-1],m,q))
        Rs=[]
        for idx,q in enumerate([9,8,7,6,5]):
            dd=invariants(ws[idx],m,q)
            n=dd['n']; C=sum(dd['alpha'][:q]); aq=dd['alpha'][q]
            R=(n-1)*C - q*aq + comb(n+q-3,q-1)
            Rs.append(R)
        Gs=[invariants(ws[i],m,9-i)['G'] for i in range(5)]
        # check G9 = G5 + sum R_6..R_9? ws[4] is depth5; Rs indices 0..4 correspond q=9..5; R at q=5 not needed; sum R9,R8,R7,R6 = Rs[0:4]
        n=d9['n']
        vals={'R9':Rs[0],'R9+R8':Rs[0]+Rs[1],'R9+R8+R7':sum(Rs[:3]),'R9+R8+R7+R6':sum(Rs[:4]),'G9':d9['G9'],'G5':Gs[4]}
        for name,val in vals.items():
            rec=mins.setdefault(name,{})
            if n not in rec or val<rec[n][0]:
                rec[n]=(val,x,d9['p'],tuple(Rs),tuple(Gs))
    print('m',m,'cnt',cnt,'time',round(time.time()-t0,1))
    for name in ['R9','R9+R8','R9+R8+R7','R9+R8+R7+R6','G5','G9']:
        print(' ',name, {n:mins[name][n][0] for n in sorted(mins[name])})
