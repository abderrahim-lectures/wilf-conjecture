from fractions import Fraction as F
from math import comb
import itertools, time, sys

def profiles(n,q):
    # p1..p_{q-2} (p_{q-1}=0), p1>=1, sum=n
    k=q-2
    def rec(i, rem, prefix):
        if i==k:
            yield tuple(prefix+[rem]); return
        for v in range(rem+1):
            yield from rec(i+1, rem-v, prefix+[v])
    for p1 in range(1,n+1):
        yield from rec(1,n-p1,[p1])

def Fq(n,q,k): return (q-k)*(n*n-comb(n+k-1,k))
def Bband(q,n): return min(Fq(n,q,k) for k in range(1,q+1))
def Phi(q,n): return n*n-comb(n+q-2,q-1)
def Rq(q,n): return min((q-k)*(n-comb(n+k-1,k)) for k in range(3,q+1))

def Ifull(p,q):
    n=sum(p)
    # P_w = sum_{j<=w} p_j for w=1..q-1 (p has length q-2, p_{q-1}=0)
    P=[0]*(q) # index 1..q-1
    s=0
    for w in range(1,q):
        if w<=q-2: s+=p[w-1]
        P[w]=s
    # eta_{r,w} for r=2..q, w=1..W_r=q+1-r
    etas={}
    vals={F(0),F(1)}
    for r in range(2,q+1):
        W=q+1-r
        Br=comb(n+r-2,r)
        for w in range(1,W+1):
            num=comb(P[w]+r-2,r)
            e=F(num,Br)
            etas[(r,w)]=e
            vals.add(e)
    sv=sorted(vals) # increasing
    # For theta in (sv[i], sv[i+1]], active rows have eta>=theta -> eta>=sv[i+1]
    # compute m on each interval, plus ensure theta in (0,1]; if smallest sv[0]=0, intervals i=0..len-2
    total=F(0)
    # precompute for each theta cutoff = sv[i+1]
    for i in range(len(sv)-1):
        lo=sv[i]; hi=sv[i+1]
        length=hi-lo
        if length==0: continue
        th=hi
        # T_r = max w with eta_{r,w} >= th
        T=[0]*(q+1)
        for r in range(2,q+1):
            W=q+1-r
            t=0
            for w in range(1,W+1):
                if etas[(r,w)]>=th: t=w
            T[r]=t
        # kmax
        kmax=1
        for k in range(2,q+1):
            ok=True
            for r in range(2,k+1):
                if k-r+1>T[r]: ok=False;break
            if ok: kmax=k
        m=min(Fq(n,q,k) for k in range(1,kmax+1))
        total += length*m
    return total

def main():
    q=int(sys.argv[1]) if len(sys.argv)>1 else 10
    nlo=int(sys.argv[2]) if len(sys.argv)>2 else 3
    nhi=int(sys.argv[3]) if len(sys.argv)>3 else 5
    for n in range(nlo,nhi+1):
        t=time.time(); best=None; cnt=0; minLp=None
        for p in profiles(n,q):
            cnt+=1
            I=Ifull(p,q)
            Lp=sum((j-1)*p[j-1] for j in range(1,q-1))
            # bound on W0-rho = I - n*Lp
            val=I - n*Lp
            if best is None or val<best[0]:
                best=(val,p,I,Lp)
        print(f"q={q} n={n}: profiles={cnt} min_bound={best[0]} at p={best[1]} I={best[2]} Lp={best[3]} | B={Bband(q,n)} R={Rq(q,n)} Phi={Phi(q,n)} time={time.time()-t:.1f}",flush=True)

if __name__=='__main__': main()
