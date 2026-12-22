from explore_C12 import feas, stats
from collections import Counter
from functools import lru_cache
import time, sys

def gen_partitions_bounded(n, maxpart):
    """Generate partitions of n with parts <= maxpart (nonincreasing)."""
    # iterative/recursive generator
    def rec(rem, mx, prefix):
        if rem==0:
            yield tuple(prefix); return
        for k in range(min(rem,mx),0,-1):
            prefix.append(k)
            yield from rec(rem-k,k,prefix)
            prefix.pop()
    yield from rec(n,maxpart,[])

def Pt(lam,t):
    cnt=Counter(lam); vals=sorted(cnt)
    tot=0
    for ai,a in enumerate(vals):
        na=cnt[a]
        if 2*a>=t:
            tot+=na  # self pairs i=i
        if na>=2 and 2*a>=t:
            tot+=na*(na-1)//2
        for b in vals[ai+1:]:
            if a+b>=t:
                tot+=na*cnt[b]
    return tot

def check_shape_criterion(lam,q):
    """Check whether lam has a unique max part L=q-1-u (well, max part L and rest <= Dmax)
    satisfying the residue-doubling/involution criterion.  For arbitrary partition lam of q+C
    with max part L <= q-1, write u=q-1-L; require L unique max and 2*Dmax<q-1 and
    q-1 > Dmax+2u+3."""
    s=sorted(lam,reverse=True)
    L=s[0]; rest=s[1:]
    if rest and rest[0]>=L: return False
    D=max(rest) if rest else 0
    u=q-1-L
    if u<0: return False
    return (2*D < q-1) and (q-1 > D+2*u+3)

def check_q(C,q):
    Delta=q+C; t=q-1
    bad=[]
    n_part=0; n_big=0
    for lam in gen_partitions_bounded(Delta,t):
        n_part+=1
        pt=Pt(lam,t)
        if pt<=10:
            continue
        n_big+=1
        if check_shape_criterion(lam,q):
            continue
        h,Ppos,Pzero,Pany=stats(lam,q)
        # margin for all m>=20: B=min(Pany,Ppos+m-1-h); check exactly
        # min over m>=20 of M(m)=m*(q+C)-min(Pany,Ppos+m-1-h)*(2q+C)
        # for m>=20 with Ppos+m-1-h < Pany: M decreases in m; after saturation increases.
        msat=max(20, Pany-Ppos+h+1)
        ok=True
        for m in set([20, msat-1, msat, msat+1]):
            if m<20: continue
            B=min(Pany,Ppos+m-1-h)
            M=m*(q+C)-B*(2*q+C)
            if M<=0: ok=False
        if not ok:
            bad.append((lam,h,Ppos,Pany))
    return n_part,n_big,bad

if __name__=='__main__':
    Cs=[int(x) for x in sys.argv[1:]] or [12,13,14,15,16]
    for C in Cs:
        t0=time.time(); total_big=0; allbad=[]
        for q in range(26, 2*(C+1)+2):  # q <= 2s+1
            npart,nbig,bad=check_q(C,q)
            total_big+=nbig
            if bad: allbad.extend((q,b) for b in bad)
            print("C",C,"q",q,"parts",npart,"P_t>=11",nbig,"bad",len(bad),"time %.1f"%(time.time()-t0),flush=True)
        print("SUMMARY C",C,"big",total_big,"bad",len(allbad),flush=True)
        for x in allbad[:5]: print("   ",x)
