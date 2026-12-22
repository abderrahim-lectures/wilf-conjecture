import random
from math import comb
from sample_q7 import random_semigroup_q
from explore import analyze_c
rng=random.Random(7)
for q in [6,7,8,9,10]:
    mn=None; cnt=0; bad=0; worst=[]
    for it in range(6000):
        r=random_semigroup_q(50,q,rng)
        if r is None: continue
        cnt+=1
        n=r['n']; b=r['b']
        H=n+sum(b[2:q])
        B=comb(n+q-3,q-1)
        R=(n-1)*H+B - q*b[q]
        if mn is None or R<mn:
            mn=R; worst=[(R,n,tuple(r['pvec']),r['m'],r['c'],r['rho'],b[2:q+1])]
        if R<0:
            bad+=1
            if len(worst)<5: worst.append((R,n,tuple(r['pvec']),r['m'],r['c'],r['rho'],b[2:q+1]))
    print('q',q,'cnt',cnt,'bad',bad,'minR',mn)
    for w in sorted(worst)[:5]: print('   ',w)
