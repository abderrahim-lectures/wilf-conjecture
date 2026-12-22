from math import comb
from fractions import Fraction as F
import random

def B(q,n=3): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def level(a,r,j1,j2,x1,x2,al):
    return a*j1+(r-a)*j2 + (a*x1+(r-a)*x2-(r-1)*al).__floor__()

def phi(q,j1,j2,x1,x2,al,use_distinct=True):
    # negative coefficient sums with r>=2 and level in (2q/3,q]
    Lp=(j1-1)+(j2-1)
    tot=6*(q-1)-3*Lp
    seen=set()
    for r in range(2,q+1):
        for a in range(r+1):
            j=level(a,r,j1,j2,x1,x2,al)
            if 2*q < 3*j <= 3*q:
                if use_distinct:
                    val=a*(j1-x1)+(r-a)*(j2-x2) # not exact scaled due al; use integer-ish rational
                    # actual x/m = a*(j1-al+x1)+(r-a)*(j2-al+x2)
                    key=a*(j1-al+x1)+(r-a)*(j2-al+x2)
                    if key in seen: continue
                    seen.add(key)
                tot += 2*q-3*j
    return tot

def search(q,ngrid=12,trials=3000,seed=0):
    random.seed(seed)
    best=(10**18,None)
    for j1 in range(1,q):
        for j2 in range(j1,q):
            # grid over x1,x2,al
            for i1 in range(ngrid):
                for i2 in range(ngrid):
                    for ia in range(ngrid):
                        x1=F(2*i1+1,2*ngrid); x2=F(2*i2+1,2*ngrid); al=F(2*ia+1,2*ngrid)
                        v=phi(q,j1,j2,x1,x2,al)
                        if v<best[0]: best=(v,(j1,j2,x1,x2,al))
            for _ in range(trials//max(1,q)):
                x1=F(random.randrange(0,1000),1000); x2=F(random.randrange(0,1000),1000); al=F(random.randrange(0,1000),1000)
                v=phi(q,j1,j2,x1,x2,al)
                if v<best[0]: best=(v,(j1,j2,x1,x2,al))
    return best

if __name__=='__main__':
    for q in [7,8,10,12,15,18,20,25]:
        b=search(q,ngrid=8)
        print(q,'B=',B(q),'minphi=',b[0],'diff=',b[0]-B(q),'at',b[1],flush=True)
