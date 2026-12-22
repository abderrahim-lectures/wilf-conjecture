#!/usr/bin/env python3
"""Search for an actual strong-form counterexample with q=8, profile (1,2)."""
import heapq, math, random, sys
from math import comb

def apery_from_gens(m, gens, c):
    # dijkstra on residues mod m with edges bes gen (cost gen)
    INF=10**30
    dist=[INF]*m; dist[0]=0
    pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for b in gens:
            nr=(r+b)%m; nd=d+b
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    # cap by conductor: I_q element
    W=[0]*m
    for r in range(m):
        # smallest integer >=c congruent r mod m
        cap=c+((r-c)%m)
        W[r]=min(dist[r],cap)
    return W

def stats(m,rho,dx,dy):
    x=2*m-rho+dx; y=2*m-rho+dy
    if not (0<=dx<dy<m): return None
    c=8*m-rho
    if x>=c or y>=c: return None
    W=apery_from_gens(m,[x,y],c)
    if c-1 in set(W): pass
    # check c is conductor: all >=c in S by construction; need c-1 not in S (not in W+k m); equivalently c-1 not in W? c-1<c so in S iff equals W[r] for some r
    if c-1 >= W[(c-1)%m]: return None
    Xpos=[w for w in W if w>0]
    # primitives: m plus Apéry elements not sum of two nonzero S elements
    # for elements < c, decomposable iff sum of two nonzero Apéry? use check w = a+b with a,b in Xpos? For w in X (apery), decomposition x+y with x,y in S\{0}; as before x,y can be reduced to Apéry nonzero if w Apéry. So sums2 of Xpos.
    Xs=set(Xpos)
    sums2={a+b for a in Xpos for b in Xpos}
    P=[m]+[w for w in Xpos if w not in sums2]
    # profile levels
    def lev(w): return (w+rho)//m
    p=[0]*9
    for w in P:
        if w<c:
            j=lev(w)
            if 1<=j<=7: p[j]+=1
            else: return ('badlevel',w,j)
    n=sum(p[1:8])
    # alpha
    alpha=[0]*9
    alpha[0]=1; Pset=set(P)
    for w in Xpos:
        j=lev(w)
        if j<=7: alpha[j]+=1
        elif j==8 and w not in Pset: alpha[8]+=1
        elif j>8: return ('level>8',w,j)
    dq=sum(alpha)
    L=sum((8-i)*alpha[i] for i in range(8))
    W0=n*L-8*dq+rho
    phi=-comb(n,3)-sum(comb(n+r-2,r) for r in range(4,8))
    return dict(m=m,rho=rho,x=x,y=y,c=c,q=8,n=n,p=tuple(p[1:8]),alpha=alpha,
                dq=dq,L=L,W0=W0,phi=phi,gap=W0-rho-phi)

def main():
    found=0; tested=0
    # search small m, rho in [0,m), dx,dy satisfying saturated path bounds and a window
    for m in range(10,120):
        for rho in range(m-1,0,-1):
            # cell check maybe just all
            A=m-rho
            # conditions for path a_r=2 for r=2..7
            lo=(6*A + 6)//7  # ceil(6A/7)
            hi_num=A*7+rho-1  # δy < A+rho/7 -> 7δy <7A+rho -> δy <= floor((7A+rho-1)/7)
            hi=(7*A+rho-1)//7
            if lo>hi or lo>=m: continue
            # test handful combos near boundaries and random
            cand=set()
            for dx in range(max(0,lo-1),min(m,lo+3)):
                for dy in range(max(dx+1,hi-2),min(m,hi+4)):
                    cand.add((dx,dy))
            for dx,dy in cand:
                st=stats(m,rho,dx,dy)
                if st is None: continue
                if isinstance(st,tuple): continue
                tested+=1
                if st['n']==3 and st['p']==(1,2,0,0,0,0,0):
                    if st['gap']<0:
                        print('FOUND STRONG',st); return
                    if tested<5: pass
        if m%10==0: print('m',m,'tested',tested,flush=True)
    print('done tested',tested,'no negative found')

if __name__=='__main__':
    main()
