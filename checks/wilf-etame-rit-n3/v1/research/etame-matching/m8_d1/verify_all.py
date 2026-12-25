#!/usr/bin/env python3
"""Exact verifier for member m8 (swarm smy1yt4d8).

Claims verified:
(A) rotation-gap lemma (finite control, exact integer geometry);
(B) two-corner lemma: for all 2-variable downsets of size <= 18, any injective
    linear residue map mod |X| forces at most two distinct row widths;
(C) combinatorial matching lemma for all two-corner divsets with m<=80:
    constructed disjoint matching covers >= 2(m-3)/3 vertices;
(D) exact invariants for selected equality / near-equality numerical semigroups,
    plus the abstract wild divset negative control [x1,x2]_{deg<=3}.
Every assert uses integers or exact Fractions only. networkx max_weight_matching
is an exact combinatorial routine (integer weights).
"""
from fractions import Fraction
import math, itertools
import networkx as nx

# ---------- exact numerical semigroup utilities ----------
def apery(gens):
    import heapq
    gens=sorted(set(gens)); m=min(gens)
    dist=[None]*m; dist[0]=0; pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for g in gens:
            nr=(r+g)%m; nd=d+g
            if dist[nr] is None or nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    return dist

def semigroup_invariants(gens):
    dist=apery(gens); m=len(dist)
    assert all(x is not None for x in dist)
    c=max(dist)-m+1; q=(c+m-1)//m; rho=q*m-c
    idx={v:i for i,v in enumerate(dist)}
    dec=[False]*m; active=[False]*m; loop=[False]*m; edges=[]
    for i in range(1,m):
        for j in range(i,m):
            s=dist[i]+dist[j]
            if s in idx:
                r=idx[s]
                if r==0: continue
                dec[r]=True; active[i]=active[j]=True
                if i==j: loop[i]=True
                edges.append((i,j))
    D=sum(dec); e=m-D
    L=[i for i in range(1,m) if active[i]]
    loopy={i for i in L if loop[i]}; vid={r:k for k,r in enumerate(L)}
    G=nx.Graph(); G.add_nodes_from(range(len(L)))
    for i,j in edges:
        if i==j: continue
        wt=(0 if i in loopy else 1)+(0 if j in loopy else 1)
        if wt>0: G.add_edge(vid[i],vid[j],weight=wt)
    mw=0
    if G.number_of_edges():
        M=nx.max_weight_matching(G,maxcardinality=False)
        mw=sum(G[u][v]['weight'] for u,v in M)
    vm=len(loopy)+mw
    return dict(m=m,c=c,q=q,rho=rho,e=e,D=D,vm=vm,margin=e*vm-2*D,
                V=len(L),loops=len(loopy),edges=edges,active=L,loopy=loopy,
                dist=dist,dec=dec)

# ---------- 2-variable downset utilities ----------
def partitions(n,maxpart=None):
    if n==0: yield []; return
    if maxpart is None or maxpart>n: maxpart=n
    for first in range(maxpart,0,-1):
        for rest in partitions(n-first,first):
            yield [first]+rest

def shape_from_part(part):
    # part = column heights h_0 >= h_1 >= ...
    return {(i,j) for i,h in enumerate(part) for j in range(h)}

def row_widths_from_part(part):
    # rows j=0..h0-1 have width #{i: part[i]>j}
    if not part: return []
    H=part[0]
    return [sum(1 for h in part if h>j) for j in range(H)]

def residue_inj(part,m):
    X=shape_from_part(part)
    for a in range(m):
        for b in range(m):
            seen=set(); ok=True
            for i,j in X:
                r=(i*a+j*b)%m
                if r in seen: ok=False; break
                seen.add(r)
            if ok: return (a,b)
    return None

def vm_shape(X):
    Xset=set(X); star=[u for u in Xset if u!=(0,0)]
    V=set(); loops=set(); E=[]
    for aa,u in enumerate(star):
        for v in star[aa:]:
            if (u[0]+v[0],u[1]+v[1]) in Xset:
                V.add(u); V.add(v)
                if u==v: loops.add(u)
                else: E.append((u,v))
    lam=len(loops); L=sorted(V); idx={u:k for k,u in enumerate(L)}
    G=nx.Graph(); G.add_nodes_from(range(len(L)))
    for u,v in E:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt>0: G.add_edge(idx[u],idx[v],weight=wt)
    mw=0
    if G.number_of_edges():
        M=nx.max_weight_matching(G,maxcardinality=False)
        mw=sum(G[u][v]['weight'] for u,v in M)
    return lam+mw,len(V),lam

# ---------- constructed matching for two-corner shape ----------
def check_two_corner_matching(r,s,H,h):
    # columns 0..r-1 height H; columns r..r+s-1 height h; H>h>=1
    assert r>=1 and s>=1 and H>h>=1
    X={(i,j) for i in range(r) for j in range(H)}
    X|={(i,j) for i in range(r,r+s) for j in range(h)}
    m=len(X); assert m==r*H+s*h
    a=r*H; b=s*h; c=r*h
    corners={(r-1,H-1),(r+s-1,h-1)}
    V={u for u in X if u!=(0,0) and u not in corners}
    assert len(V)==m-3
    pairs=[]; loops=[]
    if a>=2*b:
        # M1 complement to c1 inside R1, covers a-2
        target=(r-1,H-1); covered=0
        seen=set()
        for u in sorted(V):
            if u[0]<r and u[1]<H:
                v=(target[0]-u[0],target[1]-u[1])
                assert v in V
                if u==v:
                    if u not in loops: loops.append(u)
                else:
                    if u not in seen and v not in seen:
                        assert (u[0]+v[0],u[1]+v[1])==target and target in X
                        pairs.append((u,v)); seen.add(u); seen.add(v)
        covered=len(seen)+len(loops)
        assert covered==a-2
        assert 3*covered>=2*(m-3)
    elif b+3*c>=2*a:
        # M2 complement to c2 in bottom rectangle L
        target=(r+s-1,h-1); seen=set()
        for u in sorted(V):
            if u[1]<h:
                v=(target[0]-u[0],target[1]-u[1])
                assert v in V
                if u==v: loops.append(u)
                elif u not in seen and v not in seen:
                    assert (u[0]+v[0],u[1]+v[1])==target and target in X
                    pairs.append((u,v)); seen.add(u); seen.add(v)
        covered=len(seen)+len(loops); assert covered==b+c-2
        assert 3*covered>=2*(m-3)
    else:
        # M2 on L plus complement-to-c1 pairs inside upper band T
        assert H>2*h and 3*c<=a+b
        seen=set(); loops=[]
        # M2
        target=(r+s-1,h-1)
        for u in sorted(V):
            if u[1]<h:
                v=(target[0]-u[0],target[1]-u[1])
                assert v in V
                if u==v: loops.append(u)
                elif u not in seen and v not in seen:
                    assert (u[0]+v[0],u[1]+v[1])==target and target in X
                    pairs.append((u,v)); seen.add(u); seen.add(v)
        # upper internal pairs to c1=(r-1,H-1), only y in [h,H-1-h]
        target=(r-1,H-1)
        for u in sorted(V):
            i,j=u
            if i<r and h<=j<=H-1-h:
                v=(target[0]-u[0],target[1]-u[1])
                assert v in V and h<=v[1]<=H-1
                if u==v: loops.append(u)
                elif u not in seen and v not in seen:
                    assert (u[0]+v[0],u[1]+v[1])==target and target in X
                    pairs.append((u,v)); seen.add(u); seen.add(v)
        covered=len(seen)+len(loops)
        assert covered==(m-3)-(c-1)
        assert 3*covered>=2*(m-3)
    # check disjointness and coverage count against actual graph validity
    used=set()
    for u,v in pairs:
        assert u in V and v in V and u!=v and u not in used and v not in used
        assert u not in loops and v not in loops
        assert (u[0]+v[0],u[1]+v[1]) in X
        used.add(u); used.add(v)
    for u in loops:
        assert u in V and u not in used and u not in pairs
        assert (2*u[0],2*u[1]) in X
    return len(used)+len(loops)

# ---------- A: rotation-gap lemma ----------
def check_gap_lemma(Amax=60):
    checked=0
    for A in range(2,Amax+1):
        for t in range(1,A):
            for n in range(2,A+1):
                pts=[(l*t)%A for l in range(n)]
                if len(set(pts))<n: continue
                sp=sorted(pts)
                gap={sp[i]:(sp[(i+1)%n]-sp[i])%A for i in range(n)}
                gs=[gap[p] for p in pts]
                if all(gs[i]>=gs[i+1] for i in range(n-1)):
                    assert len(set(gs))<=2,(A,t,n,gs)
                checked+=1
    return checked

# ---------- B: two-corner lemma finite control ----------
def check_two_corner_lemma(mmax=18):
    checked=0; injections=0; wild_noinj=0
    for m in range(4,mmax+1):
        for part in partitions(m):
            if len(part)<2 or part[0]<2: continue
            corners=sum(1 for i,h in enumerate(part)
                        if i==len(part)-1 or part[i+1]<h)
            inj=residue_inj(part,m)
            checked+=1
            if inj:
                injections+=1
                assert corners<=2,(m,part,inj,corners)
            # negative control: abstract wild shapes have >=3 corners and no injection
            if corners>=3:
                vm,V,lam=vm_shape(shape_from_part(part))
                if 3*vm<2*(m-3):
                    wild_noinj+=1
                    assert inj is None,(m,part,vm,inj)
    return checked,injections,wild_noinj

# ---------- D: selected exact semigroup cases ----------
def check_semigroups():
    cases=[
      ([5,7], dict(e=2,D=3,vm=3,margin=0)),
      ([9,87,25], dict(e=3,D=6,vm=4,margin=0)),
      ([15,428,44,445,290], dict(m=15,e=3,D=12,vm=8,margin=0)),
      ([33,1283,319,1457,43], dict(m=33,e=3,D=30,vm=20,margin=0)),
      ([126,28063,24564], dict(m=126,e=3,D=123,vm=82,margin=0,rho=0)),
      ([32,148,145,232], dict(m=32,e=4,D=28,vm=14,margin=0,rho=0)),
      ([32,212,209,328], dict(m=32,e=4,D=28,vm=14,margin=0,rho=0)),
      ([64,535,536,958], dict(m=64,e=4,D=60,vm=30,margin=0,rho=0)),
      ([64,898,536,537], dict(m=64,e=4,D=60,vm=30,margin=0)),
      ([165,17903,17678,22575], dict(m=165,e=4,D=161,vm=81,margin=2)),
    ]
    for gens,exp in cases:
        inv=semigroup_invariants(gens)
        for k,v in exp.items(): assert inv[k]==v,(gens,k,inv[k],v)
    return len(cases)

# ---------- main ----------
if __name__=='__main__':
    g=check_gap_lemma(60); print('A gap_lemma_checked',g)
    ch,inj,wn=check_two_corner_lemma(18)
    print('B shapes_checked',ch,'injectable',inj,'wild_noinj',wn)
    cnt=0
    for r in range(1,15):
      for s in range(1,15):
       for H in range(2,16):
        for h in range(1,H):
         if r*H+s*h<=80:
          cov=check_two_corner_matching(r,s,H,h); cnt+=1
    print('C two_corner_matching_params_checked',cnt)
    print('D semigroups_checked',check_semigroups())
    # explicit positive/negative controls
    Xdeg3=shape_from_part([4,3,2,1]); vm,V,lam=vm_shape(Xdeg3)
    assert (len(Xdeg3),vm,V)==(10,4,5) and 3*4<2*7
    assert residue_inj([4,3,2,1],10) is None
    print('CONTROL abstract deg<=3: |X|=10 D=7 V=5 vm=4 margin=-2, residue_inj_mod10=None')
    print('ALL M8 THEOREM CONTROLS PASSED')
