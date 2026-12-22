from fractions import Fraction as F
from math import comb
import sys,time

def profiles(n,q):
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

def eval_breakpoints(p,q,use_rows):
    # use_rows: set of r to include; use_rows={2} for row2-only, else all 2..q
    n=sum(p)
    P=[0]*(q+1); s=0
    for w in range(1,q):
        s+=p[w-1]
        P[w]=s
    # eta values for included r
    etas={}
    vals={F(0),F(1)}
    for r in use_rows:
        if r>q: continue
        W=q+1-r
        Br=comb(n+r-2,r)
        for w in range(1,W+1):
            e=F(comb(P[w]+r-2,r),Br)
            etas[(r,w)]=e; vals.add(e)
    sv=sorted(vals)
    total=F(0)
    for i in range(len(sv)-1):
        lo,hi=sv[i],sv[i+1]
        if hi==lo: continue
        th=hi
        # cap_r = W_r - w_r +1 where w_r=min w with eta>=th, or W_r+1 if none; =0 if none
        cap=[0]*(q+1)
        for r in use_rows:
            if r>q: continue
            W=q+1-r
            wr=W+1
            for w in range(1,W+1):
                if etas[(r,w)]>=th: wr=w;break
            cap[r]=W-wr+1
        # kmax max k with k-r+1 <= cap[r] for r=2..k that are in use_rows?
        # If a row r not included in use_rows, no cap (infinite) for row2-only? In row2-only, only row2 cap constrains k via t2>=k-1 -> k<=cap2+1.
        kmax=1
        for k in range(2,q+1):
            ok=True
            for r in range(2,k+1):
                if r in use_rows:
                    if k-r+1>cap[r]: ok=False;break
            if ok: kmax=k
        m=min(Fq(n,q,k) for k in range(1,kmax+1))
        total+=(hi-lo)*m
    return total

def Ifull(p,q): return eval_breakpoints(p,q,set(range(2,q+1)))
def Irow2(p,q): return eval_breakpoints(p,q,{2})

if __name__=='__main__':
    q=int(sys.argv[1]); nlo=int(sys.argv[2]); nhi=int(sys.argv[3])
    for n in range(nlo,nhi+1):
        t=time.time(); best=None; diff=0; cnt=0
        for p in profiles(n,q):
            cnt+=1
            a=Ifull(p,q); b=Irow2(p,q)
            if a!=b: diff+=1
            Lp=sum((j-1)*p[j-1] for j in range(1,q))
            val=a-n*Lp
            if best is None or val<best[0]: best=(val,p,a,Lp,b)
        print(f"q={q} n={n} cnt={cnt} diffFullVsRow2={diff} min_bound={best[0]} p={best[1]} I={best[2]} Lp={best[3]} Irow2={best[4]} B={Bband(q,n)} R={Rq(q,n)} time={time.time()-t:.1f}",flush=True)
