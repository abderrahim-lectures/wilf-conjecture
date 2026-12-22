#!/usr/bin/env python3
"""Exact sharpness analysis for B_q(n)=min_{1<=k<=q}(q-k)(n^2-C(n+k-1,k)).
Integer/rational arithmetic only."""
import sys, json, time
from math import comb, gcd
from fractions import Fraction as F

def Bband(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def argmin(q,n):
    return min(((q-k)*(n*n-comb(n+k-1,k)),k) for k in range(1,q+1))
def Phi(q,n): return n*n-comb(n+q-2,q-1)

# ---------- 1. exact witness <14,22,23>_56 at (q,n)=(4,3) ----------
def apery_from_gens(gens, m):
    # Bellman-Ford / Dijkstra over residues mod m
    import heapq
    INF=10**9
    dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for g in gens:
            nr=(r+g)%m; nd=d+g
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    return dist

def semigroup_invariants(gens):
    gens=sorted(set(gens))
    m=gens[0]
    w=apery_from_gens(gens,m)
    c=max(w)-m+1
    q=-(-c//m)
    rho=q*m-c
    wset=set(w)
    # decomposable Apéry elements
    D=set()
    for i in range(1,m):
        for j in range(1,m):
            s=w[i]+w[j]
            if s in wset: D.add(s)
    P=[m]+[w[i] for i in range(1,m) if w[i] not in D]
    P=sorted(P)
    n=sum(1 for p in P if p<c)
    pq=sum(1 for p in P if p>=c)
    dq=m-pq
    # |L| directly from S definition: all s<c in S (using Apéry criterion)
    L=0
    for s in range(c):
        if s % m == 0 or s >= w[s % m]:
            L+=1
    W0=n*L-q*dq+rho
    p=[0]*(q-1)
    for pp in P:
        if pp<c:
            j=(pp+rho)//m
            if 1<=j<=q-1: p[j-1]+=1
    return dict(gens=gens,m=m,c=c,q=q,rho=rho,n=n,P=P,Pq=pq,dq=dq,L=L,W0=W0,p=tuple(p),
                Phi=Phi(q,n),B=Bband(q,n),W0_minus_rho=W0-rho)

# ---------- 2. Bacher E0 formula (as in research/wilf-attack/verify_band_bound.py) ----------
def E0(h,a,b,ell):
    def phi(i): return F((-i*a)%b,b)
    def mc(k,i): return 1 if i==0 else comb(k+i-1,i)
    sh=mc(ell-1,h); s=mc(ell,h)
    val=F(-(h-1)*sh,1)+ell*sum(phi(h-i)*mc(ell-1,i) for i in range(h))-phi(h)*s
    assert val.denominator==1
    return int(val)

def prev_frac(a,b,h):
    k0=a//b; rem=a-k0*b
    if rem==0: return k0-1,1
    best=None
    for qq in range(1,h+1):
        p=(rem*qq-1)//b
        if p<0: continue
        fr=F(k0*qq+p,qq)
        if best is None or fr>best[0]: best=(fr,k0*qq+p,qq)
    return best[0].numerator,best[0].denominator

def bacher_scan(H=60):
    rows=[]; eq=[]
    for h in range(2,H+1):
        for q in range(h,min(2*h,H)+1):
            a=q+1; b=h
            if gcd(a,b)!=1: continue
            ap,bp=prev_frac(a,b,h)
            if a*bp-ap*b!=1 or b+bp<=h: continue
            if not (1<F(a+ap,h+bp)<2): continue
            for n in range(3,q):
                E=E0(h,a,b,n)
                B=Bband(q,n)
                assert E>=B
                rows.append(dict(q=q,n=n,h=h,a=a,b=b,E=E,B=B,slack=E-B))
                if E==B: eq.append((q,n,h,a,b))
    return rows, eq

# ---------- 3. shifted family Theorem 5 witnesses ----------
def shifted_family(q,n):
    # Theorem 5: B={0,1,q,...,q^{n-3}} for n>=3 (B={0} for n=2)
    if n==2: Bset=[0]
    else:
        Bset=[0,1]
        p=1
        for _ in range(n-3):
            p*=q; Bset.append(p)
        Bset=sorted(set(Bset))
    assert len(Bset)==n-1
    D=max(Bset)
    K=max((q-2)*D, D+1)+1
    m=(q-1)*(K+D)+1
    rho=m-2*K
    c=(q-1)*m+2*K
    # generators: m and m+K+b, b in Bset
    gens=[m]+[m+K+b for b in Bset]
    # We do not run Dijkstra for huge m; instead verify via Theorem 5 formula and
    # check small cases with semigroup_invariants when m small.
    val=n*(n-1)*(q-1)+sum((n*(q-r-1)-q)*comb(n+r-2,r) for r in range(2,q))
    return dict(q=q,n=n,B=Bset,K=K,m=m,rho=rho,c=c,W0_minus_rho=val,Phi=Phi(q,n))

def main():
    out={}
    w=semigroup_invariants([14,22,23]+list(range(56,70)))
    print("witness <14,22,23>_56:", {k:w[k] for k in ['m','c','q','rho','n','p','W0','Phi','B','W0_minus_rho']})
    assert (w['q'],w['n'],w['W0_minus_rho'],w['Phi'],w['B'])==(4,3,-1,-1,-1)
    out['witness_4_3']=w
    # pattern B vs Phi
    strict=[(q,n) for q in range(4,61) for n in range(1,61) if Bband(q,n)<Phi(q,n)]
    assert all((q>=7 and 2<=n<=q-1) for q,n in strict)
    assert all(Bband(q,n)<Phi(q,n) for q in range(7,61) for n in range(2,q))
    print("B_q(n)=Phi_q(n) characterization checked q,n<=60; strict cases:",len(strict))
    out['strict_count']=len(strict)
    # Bacher scan
    t=time.time(); rows,eq=bacher_scan(60)
    print("Bacher E0 scan: rows",len(rows),"equalities",eq,"time %.1f"%(time.time()-t))
    rows_sorted=sorted(rows,key=lambda r: F(r['slack'],abs(r['B'])) if r['B']!=0 else F(10**9))
    print("closest relative slacks:")
    for r in rows_sorted[:8]:
        rel=F(r['slack'],abs(r['B']))
        print(" ",r,'rel=%.3e'%float(rel))
    out['bacher_closest']=rows_sorted[:20]
    out['bacher_equalities']=eq
    # shifted family checks small
    sh=[]
    for q in range(4,10):
        for n in range(2,7):
            sf=shifted_family(q,n)
            assert sf['W0_minus_rho']==sf['Phi']
            sh.append(sf)
    # verify one small shifted family from definitions: q=4,n=2/3, q=5,n=3
    for q,n in [(4,2),(4,3),(5,2),(5,3)]:
        sf=shifted_family(q,n)
        if sf['m']<=2000:
            gens0=[sf['m']]+[sf['m']+sf['K']+b for b in sf['B']]
            inv=semigroup_invariants(gens0+list(range(sf['c'],sf['c']+sf['m'])))
            print("shifted family defs q,n",q,n,{k:inv[k] for k in ['m','c','q','rho','n','p','L','W0']},'W0-rho',inv['W0']-inv['rho'],'Phi',sf['Phi'])
            assert inv['q']==q and inv['n']==n and inv['W0']-inv['rho']==sf['Phi']
    out['shifted_family_formula_count']=len(sh)
    json.dump(out,open('certs/sharpness_bq.json','w'),indent=0)
    print("ALL SHARPNESS CHECKS PASSED")

if __name__=='__main__': main()
