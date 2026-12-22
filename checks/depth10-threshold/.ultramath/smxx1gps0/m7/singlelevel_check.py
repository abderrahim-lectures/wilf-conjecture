#!/usr/bin/env python3
"""Fast exact checker for single-level profiles p=(1,0^{u-2},b,0...).

Parameters: q>=4, u in 2..q-1, m>=2, a=m-rho in 1..m, b>=1,
0<=delta_1<...<delta_b<m (distinct, and none equal? residues distinct).
B elements are b_i = (u-1)*m + a + delta_i = u*m - rho + delta_i.
S = <m, b_1..b_b> U [q*m-rho, inf).
This routine enumerates all multisets of size s<=q-1 of B whose sum x has
level floor((x+rho)/m) in [1,q], checks they are distinct, are Apery
(x-m not in S), and checks conductor c-1 not in S.  If all checks pass,
returns exact W0-rho computed from the identity.

Multiplicity of b can be large; number of multisets C(b+q-1,b).
"""
from math import comb

def evaluate(q,u,m,a,deltas, verbose=False):
    b=len(deltas); rho=m-a; c=q*m-rho
    base=[(u-1)*m + a + d for d in deltas]
    # enumerate multisets of sizes 0..q-1; key = sum x
    # store list of (x, size, counts) for all x with level in [1,q]
    # level of x: floor((x+rho)/m)
    cand=[]  # (x,size,counts)
    # recursive enumeration of counts vector
    counts=[0]*b
    def rec(i,rem,sumd):
        # assign counts[i..b-1] summing to rem
        if i==b-1:
            counts[i]=rem
            sd=sumd+rem*deltas[i]
            s=total_s
            x=s*((u-1)*m+a)+sd
            # level
            j=(x+rho)//m
            if 1<=j<=q-1 or j==q:
                if 1<=j<=q:
                    cand.append((x,s,sd))
                # j>q or j<1 ignore; j could be 0 only s=0
            return
        for k in range(rem+1):
            counts[i]=k
            rec(i+1,rem-k,sumd+k*deltas[i])
        counts[i]=0
    for s in range(0,q):
        total_s=s
        rec(0,s,0)
    # check distinct sums
    xs=[x for x,s,sd in cand]
    if len(set(xs))!=len(xs):
        return None, 'collision'
    # residue map of all candidates with 0 included as residue 0
    byres={0:[0]}
    for x,s,sd in cand:
        byres.setdefault(x % m, []).append(x)
    for r in byres: byres[r].sort()
    # check conductor c-1 is not in S (i.e. no xp <= c-1 same residue)
    rc=(c-1)%m
    if any(xp <= c-1 for xp in byres.get(rc,[])):
        return None, 'c-1_in_S'
    # check Apery: for each candidate x with s>=1, x-m not in S.
    for x,s,sd in cand:
        if s==0: continue
        r=x%m
        if r==0:
            return None, 'residue0'
        for xp in byres.get(r,[]):
            if xp < x:
                return None, ('not_apery', x, xp, x-xp)
    # compute b_j counts for s>=2 by level
    bj={}
    for x,s,sd in cand:
        if s>=2:
            j=(x+rho)//m
            bj[j]=bj.get(j,0)+1
    n=1+b; Lp=(u-1)*b
    W0rho=n*(n-1)*(q-1)-n*Lp
    for j,cnt in bj.items():
        if 2<=j<=q:
            W0rho += (n*(q-j)-q)*cnt
    # count profile primitives p_j (size1 elements)
    pj={}
    for x,s,sd in cand:
        if s==1:
            j=(x+rho)//m
            pj[j]=pj.get(j,0)+1
    # profile expected p_1? m is not in cand. Need p_1=1 from m, plus p_u=b
    # all size1 candidates should be level u
    if any(j!=u for j,cnt in pj.items() for _ in range(cnt)):
        return None,'size1_level'
    # alpha_j counts of all Apery elements in level j (j<=q-1)
    alpha={j:0 for j in range(1,q)}
    for x,s,sd in cand:
        if s>=1:
            j=(x+rho)//m
            if 1<=j<=q-1: alpha[j]+=1
    Lsz=sum((q-i)*alpha[i] for i in range(1,q))+q  # alpha_0=1 contributes q
    # candidates include s=0 (0 at level0); number with s>=1:
    nz=sum(1 for x,s,sd in cand if s>=1)
    pq=m-1-nz
    W0=W0rho+rho
    W=W0+pq*(Lsz-q)
    if verbose:
        print('cand counts by level', {j:sum(1 for x,s,sd in cand if (x+rho)//m==j) for j in range(1,q+1)})
    return (W0rho,bj, len(cand), Lsz, pq, W0, W), 'ok'

if __name__=='__main__':
    # test m=1000 example
    print(evaluate(10,2,1000,19,[12,17,15],verbose=True))
