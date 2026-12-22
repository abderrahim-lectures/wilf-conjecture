import math, time
from functools import lru_cache
def count_partitions(R, maxp, minpart, nneed):
    # count partitions of R with parts <=maxp, and at least nneed parts >=minpart
    # simple memo recursion (n, maxp) -> counts by number of big parts capped nneed
    from functools import lru_cache
    @lru_cache(None)
    def rec(rem, mx):
        # returns tuple counts by big-count up to nneed
        if rem==0:
            arr=[0]*(nneed+1); arr[0]=1; return tuple(arr)
        if mx>rem: mx=rem
        res=[0]*(nneed+1)
        for first in range(mx,0,-1):
            sub=rec(rem-first, first)
            add = 1 if first>=minpart else 0
            for k,v in enumerate(sub):
                if v:
                    nk=min(nneed,k+add)
                    res[nk]+=v
        return tuple(res)
    return sum(rec(R,maxp)[nneed:])

t=27
tot=0; ap=0
t0=time.time()
for q in range(41,83):
    Amax=(q+1)//2; maxrest=(q-2)//2
    Delta=2*q+t
    for A1 in range(1,(q-5)//4+1):
        for A2 in range(max(2*A1+3,5,(q-t+4)//3),Amax+1):
            # closure fail requires q <= t+3A2-2? lower bound approximate; use exact skip if max closure?
            R=t+A1+A2
            # min n to potentially fail margin: 10(q+t)-n(3q+t)<=0 => n >= ceil(10(q+t)/(3q+t))
            nmin=(10*(q+t)+ (3*q+t)-1)//(3*q+t)
            if nmin* (A2-1) > R: continue
            cnt=count_partitions(R,maxrest,A2-1,nmin)
            if cnt:
                ap+=1; tot+=cnt
print('t',t,'ap',ap,'partitions_to_check',tot,'time',time.time()-t0)
