#!/usr/bin/env python3
"""Fast exact checker for arbitrary-level primitive sets B of size b (small b).

Parameters: q, levels u_i in [1,q-1], m, a=m-rho in [1,m],
deltas delta_i in [0,m) distinct; b_i=(u_i-1)*m+a+delta_i.
Requires b_i>m if u_i==1 (exclude b_i=m).
Checks all multisets of size <=q, distinct Apéry sums, conductor c-1 gap,
and returns exact W0-rho and profile p (if no collisions/extra primitives).
"""
from math import comb

def evaluate_general(q, levels, m, a, deltas, verbose=False):
    b=len(deltas); rho=m-a; c=q*m-rho
    bs=[(levels[i]-1)*m + a + deltas[i] for i in range(b)]
    if any(x<=0 for x in bs): return None,'nonpos'
    if any(levels[i]==1 and bs[i]<=m for i in range(b)): return None,'u1_too_small'
    # Enumerate count vectors via recursion for sizes s=0..q
    cand=[]  # (x,s)
    counts=[0]*b
    def rec(i,rem,sumx,sumsize):
        # not used
        pass
    # iterative recursion over counts for a fixed total size
    def rec2(i,rem,cur):
        if i==b-1:
            cnt=cur+[rem]
            x=sum(cnt[j]*bs[j] for j in range(b))
            j=(x+rho)//m
            if 1<=j<=q:
                cand.append((x,sum(cnt)))
            return
        for k in range(rem+1):
            rec2(i+1,rem-k,cur+[k])
    for s in range(0,q+1):
        rec2(0,s,[])
    xs=[x for x,s in cand]
    if len(set(xs))!=len(xs):
        return None,'collision'
    byres={0:[0]}
    for x,s in cand:
        byres.setdefault(x%m,[]).append(x)
    for r in byres: byres[r].sort()
    rc=(c-1)%m
    if any(xp<=c-1 for xp in byres.get(rc,[])):
        return None,'c-1_in_S'
    for x,s in cand:
        if s==0: continue
        r=x%m
        if r==0: return None,'residue0'
        for xp in byres.get(r,[]):
            if xp<x: return None,('not_apery',x,xp,x-xp)
    # profile: m at level1; size1 candidates
    p=[0]*(q-1)  # p_1..p_{q-1}
    p[0]+=1 # m in I_1
    bj={}
    for x,s in cand:
        j=(x+rho)//m
        if s==1:
            if 1<=j<=q-1: p[j-1]+=1
            else: return None,('size1_bad_level',j)
        elif s>=2:
            if 2<=j<=q: bj[j]=bj.get(j,0)+1
    n=sum(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    W0rho=n*(n-1)*(q-1)-n*Lp
    for j,cnt in bj.items():
        W0rho += (n*(q-j)-q)*cnt
    # alpha_j counts all candidates in level j (j<=q-1)
    alpha={j:0 for j in range(1,q)}
    for x,s in cand:
        if s>=1:
            j=(x+rho)//m
            if 1<=j<=q-1: alpha[j]+=1
    Lsz=sum((q-i)*alpha[i] for i in range(1,q))+q
    nz=sum(1 for x,s in cand if s>=1)
    pq=m-1-nz
    W0=W0rho+rho; W=W0+pq*(Lsz-q)
    return (W0rho, tuple(p), bj, n, Lp, Lsz, pq, W0, W), 'ok'

if __name__=='__main__':
    print(evaluate_general(10,[2,2],1963,49,[33,107]))
