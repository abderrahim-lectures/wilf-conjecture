"""Type-cap relaxation (no Macaulay) for q=7, p6=0.

For a profile p=(p1..p5), sum n, and alpha in [0,1):
components of B: level1 cap p1-1, level j>=2 cap p_j.
Types: multiset of r elements of levels 1..5, counts n_1..n_5, sum r, S=sum j n_j.
capacity = prod C(cap_j + n_j -1, n_j).
allowed levels j in [tmin, tmax] intersect [1,q], where
  tmin_safe = S + floor((n1-r+1)*alpha)     (dropping n1/m >=0)
  tmax = min(q, S + ceil(r-(r-1)*alpha) - 1)
If tmin<=tmax, type can put up to capacity mass at any allowed level; the
minimum objective contribution is capacity * min_j c_j, c_j=n(q-j)-q,
attained at j=tmax (since c_j decreasing in j).
gap_min = K_q(n) + rho_min - n*Lp + sum_types capacity*c_{tmax} if negative.
We also add rho_min = floor(alpha*(n+D_type))? In pure relaxation D unknown
(bounded by total capacities placed); but for a strict LOWER bound on gap,
rho>=0 suffices; we can test rho=0 first. Later include rho>=alpha(n+D).
"""
from math import comb, floor, ceil
from fractions import Fraction
from itertools import product

def K(n,q):
    return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def multiset_cap(cap, cnt):
    # C(cap+cnt-1, cnt), zero if cnt>0 and cap==0
    if cnt==0: return 1
    if cap==0: return 0
    return comb(cap+cnt-1, cnt)

def profiles(n, k=5):
    # p1+...+p5=n, p1>=1
    def rec(pos, rem, cur):
        if pos==k-1:
            if rem>=1 or (pos>0 and rem>=0):
                cur.append(rem)
                if cur[0]>=1: yield tuple(cur)
                cur.pop()
            return
        for v in range(0 if pos>0 else 1, rem+1):
            cur.append(v)
            yield from rec(pos+1, rem-v, cur)
            cur.pop()
    yield from rec(0,n,[])

def eval_profile(p, alpha, q=7, include_rho=False):
    n=sum(p); caps=[0]+[p[0]-1]+list(p[1:])  # caps[1]=p1-1, caps[2..5]=p2..p5
    Lp=sum((j-1)*p[j-1] for j in range(1,6))
    total=K(n,q)-n*Lp
    Dcap=0
    # enumerate multiset counts n1..n5 with r=sum in 2..q
    # recursive
    def rec(j, rem, cnts):
        nonlocal total, Dcap
        if j==5:
            cnts[4]=rem
            r=sum(cnts)
            if 2<=r<=q:
                cap=1
                for t in range(5):
                    cap*=multiset_cap(caps[t+1], cnts[t])
                    if cap==0: break
                if cap:
                    S=sum((t+1)*cnts[t] for t in range(5))
                    n1=cnts[0]
                    # floor/ceil of rational
                    val = Fraction(S) + Fraction((n1-r+1))*alpha
                    tmin = floor(val)
                    val2 = Fraction(S) + Fraction(r) - Fraction((r-1))*alpha
                    tmax = ceil(val2)-1
                    if tmax>q: tmax=q
                    if tmin<1: tmin=1
                    if tmin<=tmax:
                        cj=n*(q-tmax)-q
                        if cj<0:
                            total += cap*cj
                        Dcap += cap  # loose
            return
        for v in range(rem+1):
            cnts[j-1]=v
            rec(j+1, rem-v, cnts)
    # need sum r variable: loop r? recursion over rem=r
    for r in range(2,q+1):
        cnts=[0]*5
        # enumerate compositions of r into 5 parts
        def rec2(t, rem):
            nonlocal total, Dcap
            if t==4:
                cnts[4]=rem
                rr=r
                cap=1
                for u in range(5):
                    cap*=multiset_cap(caps[u+1], cnts[u])
                    if cap==0: break
                if cap:
                    S=sum((u+1)*cnts[u] for u in range(5))
                    n1=cnts[0]
                    val=Fraction(S)+Fraction((n1-r+1))*alpha
                    tmin=floor(val)
                    val2=Fraction(S+r)-Fraction((r-1))*alpha
                    tmax=ceil(val2)-1
                    if tmax>q: tmax=q
                    if tmin<1: tmin=1
                    if tmin<=tmax:
                        cj=n*(q-tmax)-q
                        if cj<0:
                            total += cap*cj
                        Dcap += cap
                return
            for v in range(rem+1):
                cnts[t]=v
                rec2(t+1, rem-v)
        rec2(0,r)
    return total

if __name__=="__main__":
    # breakpoints alpha = k/d, d<=6
    bps=sorted(set(Fraction(k,d) for d in range(1,7) for k in range(0,d+1)))
    print("bps",[str(x) for x in bps])
    q=7
    for n in range(2,8):
        best=(10**18,None,None)
        alphas=[]
        for i in range(len(bps)-1):
            a=bps[i]; b=bps[i+1]
            alphas.append(a)  # include left endpoints
            alphas.append((a+b)/2)
        alphas.append(Fraction(1)-Fraction(1,1000))
        for p in profiles(n):
            for alpha in alphas:
                val=eval_profile(p,alpha,q)
                if val<best[0]:
                    best=(val,p,alpha)
        print("n",n,"best",best[0],"p",best[1],"alpha",best[2], flush=True)
