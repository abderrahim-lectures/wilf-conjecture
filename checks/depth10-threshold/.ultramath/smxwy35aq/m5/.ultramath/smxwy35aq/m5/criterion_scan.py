from explore_C12 import feas, partitions, stats
from collections import Counter
from math import floor

def gen_partitions(n, maxpart=None):
    if maxpart is None: maxpart=n
    if n==0:
        yield (); return
    for k in range(min(n,maxpart),0,-1):
        for rest in gen_partitions(n-k,k):
            yield (k,)+rest

def candidate_shapes(C):
    """All (u,mu) with u>=0, mu partition of C+1+u, #{x>=u}>=10 (u=0: all parts>=0),
    and (k-1)u <= C+1 (for u>=1)."""
    s=C+1
    out=[]
    if s>=10:
        for mu in gen_partitions(s):
            if len(mu)>=10:
                out.append((0,mu))
    for u in range(1, s//9+1):
        for mu in gen_partitions(s+u):
            k=sum(1 for x in mu if x>=u)
            if k>=10:
                out.append((u,mu))
    return out

def analysis(C, q_generic=400):
    """Returns list of bad (u,mu,h,Ppos,Pany,m,B,qmin) with qmin = smallest q>=26 with margin<=0;
    margin(q)=q(m-2B)+C(m-B) using stats at q_generic (valid for q>=Qstab)."""
    res=[]
    for u,mu in candidate_shapes(C):
        lam=((q_generic-1-u),)+mu
        h,Ppos,Pzero,Pany=stats(lam,q_generic)
        for m in range(20, 80):
            B=min(Pany,Ppos+m-1-h)
            # margin(q)=q*(m-2B)+C*(m-B)
            a=m-2*B; b=C*(m-B)
            # need q>=26 with a*q+b<=0
            ok=False; qmin=None
            if a==0:
                if b<=0: ok=True; qmin=26
            elif a>0:
                if a*26+b<=0: ok=True; qmin=26
            else:
                # a<0: decreasing; find smallest q>=26 with a*q+b<=0
                # q >= b/(-a)
                qneed=(b + (-a) -1)//(-a) if b>0 else 26
                qmin=max(26,qneed); ok=True
            if ok:
                res.append((u,mu,h,Ppos,Pany,m,B,qmin))
        # for large m, B=Pany and margin increasing in m, so m up to 79 enough if Ppos-1+h <80 etc
    return res

if __name__=='__main__':
    for C in range(12,26):
        bad=analysis(C)
        # dedupe shapes
        shapes={}
        for u,mu,h,Ppos,Pany,m,B,qmin in bad:
            shapes.setdefault((u,mu,h,Ppos,Pany),[]).append((m,B,qmin))
        # check criterion
        fails=[]
        for (u,mu,h,Ppos,Pany),lst in shapes.items():
            Dmax=max(mu) if mu else 0
            # unique large part: q-1-u > Dmax for all q>=26: 26-1-u > Dmax
            uniq = (25-u > Dmax)
            # doubling criterion q-1 > Dmax+2u+3 for q=26
            dbl = (25 > Dmax+2*u+3)
            # 2Dmax < q-1
            twod = (2*Dmax < 25)
            if not (uniq and dbl and twod):
                fails.append((u,mu,h,Ppos,Pany,lst[:2],(uniq,dbl,twod)))
        print("C",C,"bad shapes",len(shapes),"criterion fails",len(fails))
        for f in fails[:6]: print("    ",f)
