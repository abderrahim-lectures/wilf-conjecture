#!/usr/bin/env python3
"""Check analytic lower bound for p_{q-1}>0:
W0(S)-rho >= B_q(k)-k L_p(U) + s(ell_U+n) - q s(p1+p2),
where s=p_{q-1}, k=n-s, ell_U=1+sum_{j=1}^{q-2}(q-j)p_j.
Compare with B_q(n). Exact integers.
"""
from math import comb
import sys,time
def B(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def LB(q,p):
    n=sum(p); s=p[q-2]; k=n-s
    LpU=sum((j-1)*p[j-1] for j in range(1,q-1))
    elU=1+sum((q-j)*p[j-1] for j in range(1,q-1))
    return B(q,k)-k*LpU + s*(elU+n) - q*s*(p[0]+p[1])
def gen_p9(n,q):
    # p1..p_{q-1} sum n, p1>=1,p_{q-1}>=1; recurse over p2..p_{q-2} (q-3 vars)
    parts=q-3
    def rec(i,rem,prefix):
        if i==parts-1:
            yield tuple(prefix+[rem]); return
        for v in range(rem+1):
            yield from rec(i+1,rem-v,prefix+[v])
    for p1 in range(1,n):
        for s in range(1,n-p1+1):
            rem=n-p1-s
            if parts==0:
                yield (p1,s)
            else:
                for mid in rec(0,rem,[]):
                    yield (p1,)+mid+(s,)

def check(q,nmax):
    t=time.time(); tot=0; bad=0; worst=None
    for n in range(3,nmax+1):
        b=B(q,n)
        for p in gen_p9(n,q):
            tot+=1
            v=LB(q,list(p)); m=v-b
            if m<0: bad+=1
            if worst is None or m<worst[0]: worst=(m,n,p,v,b)
        print(f'q={q} n={n} tot={tot} bad={bad} worst={worst} elapsed={time.time()-t:.1f}',flush=True)
    print(f'DONE q={q} nmax={nmax} tot={tot} bad={bad} worst={worst}')
if __name__=='__main__':
    check(int(sys.argv[1]),int(sys.argv[2]))
