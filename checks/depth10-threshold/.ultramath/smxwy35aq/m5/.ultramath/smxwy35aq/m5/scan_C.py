from explore_C12 import feas, partitions, stats
from collections import Counter
import sys

def gen_partitions(n, maxpart=None):
    if maxpart is None: maxpart=n
    if n==0:
        yield ()
        return
    for k in range(min(n,maxpart),0,-1):
        for rest in gen_partitions(n-k,k):
            yield (k,)+rest

def all_shapes(C, q):
    """Return candidate partitions lambda of q+C with P_t(lambda)>=11.
    Shape classification (Lemma 2 extended): either lambda_2 >= t/2 (P=3, safe),
    or lambda = (q-1-u,) + mu with u>=0, mu partition of C+1+u
    (u=0: mu|-C+1) and at least 10 parts >= u (for u=0 all parts).
    For u>=1: (k-1)u <= s=C+1."""
    t=q-1; s=C+1
    out=[]
    # u=0: lambda=(t,mu), mu|-s, k=len(mu)>=10
    if s>=10:
        for mu in gen_partitions(s):
            if len(mu)>=10:
                # check lambda_2<t/2? not needed; P=1+k only if all small < t/2
                out.append((0,mu))
    for u in range(1, s//9+1):
        for mu in gen_partitions(s+u):
            k=sum(1 for x in mu if x>=u)
            if k>=10:
                out.append((u,mu))
    return out

def min_margin(C,q,u,mu):
    lam=((q-1-u),)+mu
    h,Ppos,Pzero,Pany=stats(lam,q)
    best=None; bestm=None; bestB=None
    # m from 20 up to saturation+2
    msat=max(20, Pany-Ppos+h+1)
    for m in list(range(20,msat+3)):
        B=min(Pany,Ppos+m-1-h)
        M=m*(q+C)-B*(2*q+C)
        if best is None or M<best:
            best=M; bestm=m; bestB=B
    return best,bestm,bestB,h,Ppos,Pany

if __name__=='__main__':
    for C in range(12,28):
        bads={}
        for q in [26,27,28,30,34,40,50,70,100]:
            for u,mu in all_shapes(C,q):
                lam=((q-1-u),)+mu
                # ensure lambda_2 < t/2 for P=1+k formula; stats computes actual anyway
                M,m,B,h,Ppos,Pany=min_margin(C,q,u,mu)
                if M<=0:
                    key=(u,mu,h,Ppos,Pany)
                    bads.setdefault(key,[]).append((q,m,B,M))
        print("C",C,"distinct bad shapes",len(bads))
        for key,lst in list(bads.items())[:6]:
            print("   ",key,"e.g.",lst[:3])
