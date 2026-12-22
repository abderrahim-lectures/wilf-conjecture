from explore_C12 import feas, partitions, stats
from collections import Counter

def shapes_for(C, q):
    """Yield partitions lambda of q+C with P_t(lambda)>=11 (using case analysis),
    represented as (u, mu) with lambda=(q-1-u,)+mu, plus the lambda_2>=t/2 case."""
    t=q-1
    s=C+1
    out=[]
    # lambda_1 = t (u=0): mu |- s, k>=10 (need s>=10)
    if s>=10:
        for mu in partitions(s):
            if len(mu)>=10:
                out.append((0,mu))
    # lambda_1 = t-u, u>=1: (k-1)u <= s
    umax=s//9
    for u in range(1,umax+1):
        for mu in partitions(s+u):
            # count parts >= u
            k=sum(1 for x in mu if x>=u)
            if k>=10:
                out.append((u,mu))
    return out

def safe_for(C, qmax=100, mmax=40):
    """Check all shapes for all q in [26,qmax], m in [20,mmax]; report bad."""
    bad=[]
    for q in range(26,qmax+1):
        for u,mu in shapes_for(C,q):
            lam=((q-1-u),)+mu
            h,Ppos,Pzero,Pany=stats(lam,q)
            for m in range(20,mmax+1):
                B=min(Pany,Ppos+m-1-h)
                margin=m*(q+C)-B*(2*q+C)
                if margin<=0:
                    bad.append((q,m,u,mu,h,Ppos,Pany,B,margin))
    return bad

if __name__=='__main__':
    import sys
    for C in [12,13,14,15,16]:
        bad=safe_for(C, qmax=60, mmax=30)
        print("C",C,"num bad",len(bad))
        for x in bad[:8]: print("   ",x)
