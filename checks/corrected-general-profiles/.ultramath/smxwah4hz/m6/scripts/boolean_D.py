#!/usr/bin/env python3
from math import comb
from fractions import Fraction as F
Q=9

def feasible_arrays(q=Q):
    # rows r=2..q; width W_r=q+1-r; lambda row is 0^{s_r} 1^{W_r-s_r}, s_r in 0..W_r
    # constraint s_{r+1} >= min(s_r, W_{r+1})
    W={r:q+1-r for r in range(2,q+1)}
    out=[]
    def rec(r, prev_s, cur):
        if r==q+1:
            out.append(tuple(cur)); return
        wr=W[r]
        lo=0 if r==2 else min(prev_s, W[r])
        for s in range(lo, wr+1):
            rec(r+1, s, cur+[(r,s)])
    rec(2,0,[])
    return out

def beta_from_cutoffs(cut,q=Q):
    # lambda_{r,w}=1 if w> s_r (since 0^{s_r}1^{W_r-s_r})
    # h_r^{(w)}=B_r*lambda? Careful normalized lambda=h/B_r in Lemma1.2; but h_r^{(w)} integer for actual; Boolean λ means h_r^{(w)}=B_r*lambda.
    # Compute beta_{j,r}=h_r^{(j-r+1)}-h_r^{(j-r)}
    n=None
    return cut

def D_bool(cut,n,q=Q):
    # compute h_r^{(w)} = B_r * lambda_{r,w} where B_r=comb(n+r-2,r)
    # then beta_{j,r} = h_r^{(j-r+1)} - h_r^{(j-r)} (with h=0 for w<=0)
    # D = 2(n-1)(n+sum_{j=2}^7 b_j)+(n-9)b_8-9b_9+binom(n+6,8)+binom(n+5,7)
    b={j:0 for j in range(2,10)}
    for r,s in cut:
        W=q+1-r
        Br=comb(n+r-2,r)
        def lam(w):
            if w<=0: return 0
            if w>W: return 1  # h_r^{(W)}? careful w up to? j-r+1 can exceed W? j<=q; j-r+1<=q-r+1=W_r? W_r=q+1-r; yes max W
            return 1 if w>s else 0
        for j in range(r,q+1):
            # beta_{j,r}=h^{(j-r+1)}-h^{(j-r)}
            beta=Br*lam(j-r+1)-Br*lam(j-r)
            b[j]+=beta
    val=2*(n-1)*(n+sum(b[j] for j in range(2,8))) + (n-9)*b[8] -9*b[9] + comb(n+6,8)+comb(n+5,7)
    return val,b

if __name__=='__main__':
    arrs=feasible_arrays()
    print('feasible arrays',len(arrs))
    for n in range(2,12):
        mins=None; arg=None; neg=0
        for cut in arrs:
            v,b=D_bool(cut,n)
            if mins is None or v<mins: mins=v; arg=(cut,b)
            if v<0: neg+=1
        print('n',n,'minD',mins,'neg',neg)
        if mins<0 and n in (3,4,5):
            print('  arg',arg)
