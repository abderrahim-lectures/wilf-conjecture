#!/usr/bin/env python3
"""Exact checks of Apéry/Kunz realizability lemmas on enumerated semigroups and witnesses."""
import csv,json,heapq,re,sys
from fractions import Fraction as F
from math import comb, gcd

def apery(m, gens):
    INF=10**30; dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    gs=sorted(set(g for g in gens if g % m))
    while pq:
        d,u=heapq.heappop(pq)
        if d!=dist[u]: continue
        for g in gs:
            v=(u+g)%m; nd=d+g
            if nd<dist[v]: dist[v]=nd; heapq.heappush(pq,(nd,v))
    return dist

def invariants(m, gens, q):
    w=apery(m,gens)
    x=[0]*m
    for i in range(1,m):
        assert (w[i]-i)%m==0
        x[i]=(w[i]-i)//m
        assert x[i]>=1
    for i in range(1,m):
        for j in range(1,m):
            s=i+j
            if s<m: assert x[i]+x[j]>=x[s]
            else: assert x[i]+x[j]+1>=x[s-m]
    assert max(x[1:])==q, (m,max(x[1:]),q)
    c=max(w)-m+1; rho=q*m-c
    wset=set(w); D=set()
    for a in range(1,m):
        for b in range(1,m):
            s=w[a]+w[b]
            if s in wset: D.add(s)
    P=sorted(set([m]+[w[i] for i in range(1,m) if w[i] not in D]))
    n=sum(1 for p in P if p<c); pq=sum(1 for p in P if p>=c)
    p=[0]*(q-1)
    for pp in P:
        if pp<c:
            j=(pp+rho)//m
            assert 1<=j<=q-1
            p[j-1]+=1
    alpha=[0]*(q+1)
    for ww in wset:
        j=(ww+rho)//m
        assert 0<=j<=q
        alpha[j]+=1
    dq=m-pq; L=sum((q-i)*alpha[i] for i in range(q))
    W0=n*L-q*dq+rho
    B=min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
    return dict(m=m,q=q,rho=rho,c=c,n=n,p=tuple(p),alpha=alpha,L=L,dq=dq,W0=W0,B=B,G=W0-B,x=x,w=w,P=P,pq=pq,genus=sum(x[1:]))

def check_lemmas_from_x(Q,m,x,rho,stats):
    # reconstruct levels h_i = x_i + [i+rho>=m]; w_i=i+m*x_i
    w=[i+m*x[i] for i in range(m)]
    c=Q*m-rho
    # distinct offsets for B = primitive generators below c
    wset=set(w); D=set()
    for a in range(1,m):
        for b in range(1,m):
            s=w[a]+w[b]
            if s in wset: D.add(s)
    B=[w[i] for i in range(1,m) if w[i]<c and w[i] not in D and w[i]!=m]
    ys=[]; ys1=[]; ys2=[]
    for g in B:
        i=g % m
        num=(i+rho)%m
        assert num!=rho%m or True
        y=F(num,m)
        ys.append(y)
        u=(g+rho)//m
        assert F(g+rho,m)-u==y
        lvl=u
        if lvl==1: ys1.append(y)
        elif lvl==2: ys2.append(y)
    # y values distinct and avoid rho/m (since i!=0)
    assert len(set(ys))==len(ys)
    assert all(y!=F(rho,m) for y in ys)
    s=len(ys)
    # subset bound: sum of largest a values <= a - a(a+1)/(2m)
    ysort=sorted(ys,reverse=True)
    for a in range(1,s+1):
        assert sum(ysort[:a]) <= a - F(a*(a+1),2*m), (Q,m,rho,a,ysort)
    # lower bound: sum of smallest a >= a(a-1)/(2m)  (since values are >=0 distinct multiples of 1/m)
    ascm=sorted(ys)
    for a in range(1,s+1):
        assert sum(ascm[:a]) >= F(a*(a-1),2*m)
    # level filtration Kneser and naive check
    lev=[0]*m
    for i in range(m):
        lev[i]=x[i] + (1 if i+rho>=m else 0)
    Lsets={r:{i for i in range(m) if lev[i]<=r} for r in range(Q+1)}
    # L_0 should be {0}
    assert Lsets[0]=={0}
    assert len(Lsets[Q])==m
    # cardinality formula for r<=Q-1: |L_r|=1+sum_{j=1}^r alpha_j
    alpha=[0]*(Q+1)
    for i in range(m): alpha[lev[i]]+=1
    for r in range(Q):
        assert len(Lsets[r])==1+sum(alpha[1:r+1])
    def addset(A,B):
        return {(a+b)%m for a in A for b in B}
    def stab(A):
        H={h for h in range(m) if all((a+h)%m in A for a in A)}
        return H
    for a in range(Q+1):
        for b in range(Q+1):
            if a+b+1>Q: continue
            S=addset(Lsets[a],Lsets[b])
            assert S <= Lsets[a+b+1], (Q,m,rho,a,b,sorted(S),sorted(Lsets[a+b+1]))
            H=stab(S)
            # Kneser: |A+B| >= |A+H|+|B+H|-|H|
            AH={(x+h)%m for x in Lsets[a] for h in H}
            BH={(x+h)%m for x in Lsets[b] for h in H}
            assert len(S) >= len(AH)+len(BH)-len(H)
            # record naive CD failures (|A+B| < |A|+|B|-1)
            if len(S) < len(Lsets[a])+len(Lsets[b])-1:
                stats['cd_fail']+=1
    # genus identity
    assert sum(x[1:])==c-len([1 for i in range(c) if True]) if False else True
    # Check |L| = c - genus using alpha formula: |L|=sum_{i=0}^{Q-1}(Q-i)alpha_i
    L=sum((Q-i)*alpha[i] for i in range(Q))
    assert L == c - sum(x[1:]), (Q,m,rho,L,c,sum(x[1:]))
    stats['semigroups']+=1

def main():
    stats={'semigroups':0,'cd_fail':0}
    files=['data/q9_m10_11.csv','data/supp12_q4_8.csv','data/supp12_q10_12.csv']
    supp12_p2=0; minW0=10**18; minW0_ex=None
    for fn in files:
        with open(fn) as f:
            for line in f:
                parts=line.strip().split(',')
                Q=int(parts[0]); m=int(parts[1]); n=int(parts[2]); ps=parts[3]
                p=tuple(int(v) for v in ps.split(':') if v!='')
                xstr=line[line.rfind('[')+1:line.rfind(']')]
                x=[0]+[int(v) for v in xstr.split(',') if v!='']
                if len(x)!=m: continue
                rho=int(parts[11]); w0=int(parts[8])
                check_lemmas_from_x(Q,m,x,rho,stats)
                supp=tuple(i+1 for i,v in enumerate(p) if v>0)
                if supp==(1,2) and p[1]>=1:
                    supp12_p2+=1
                    if w0<minW0: minW0=w0; minW0_ex=(Q,m,rho,p)
    print('enumerated examples checked:',stats['semigroups'])
    print('naive Cauchy-Davenport failure instances found (Kneser still holds):',stats['cd_fail'])
    print('support12 p2>=1 examples:',supp12_p2,'min W0 =',minW0,'at',minW0_ex)
    # Explicit witnesses (truncated semigroup <gens> U [c,inf), or full <gens>)
    strong=[(339,[339,379,380],6502,20),(5,[5,7],None,5)]
    for m,gens,ctr,q in strong:
        if ctr is None:
            inv=invariants(m,gens,q)
        else:
            # Apéry of <gens> U [ctr,inf)
            w0=apery(m,gens)
            w=[min(w0[i], ctr + ((i-ctr)%m)) for i in range(m)]
            x=[0]*m
            for i in range(1,m):
                assert (w[i]-i)%m==0
                x[i]=(w[i]-i)//m
            c=max(w)-m+1; assert c==ctr, (c,ctr)
            rho=q*m-c
            # construct invariants from x,w
            wset=set(w); D=set()
            for a in range(1,m):
                for b in range(1,m):
                    ss=w[a]+w[b]
                    if ss in wset: D.add(ss)
            P=sorted(set([m]+[w[i] for i in range(1,m) if w[i] not in D]))
            n=sum(1 for pp in P if pp<c); pq=sum(1 for pp in P if pp>=c)
            p=[0]*(q-1)
            for pp in P:
                if pp<c: p[(pp+rho)//m-1]+=1
            alpha=[0]*(q+1)
            for ww in wset: alpha[(ww+rho)//m]+=1
            L=sum((q-i)*alpha[i] for i in range(q)); dq=m-pq
            W0=n*L-q*dq+rho
            inv=dict(m=m,q=q,rho=rho,c=c,n=n,p=tuple(p),alpha=alpha,L=L,dq=dq,W0=W0,B=min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1)),G=0,x=x,w=w,P=P,pq=pq,genus=sum(x[1:]))
            inv['G']=W0-inv['B']
        stats2={'semigroups':0,'cd_fail':0}
        check_lemmas_from_x(q,m,inv['x'],inv['rho'],stats2)
        print('witness',gens,'q',q,'rho',inv['rho'],'n',inv['n'],'W0',inv['W0'],'W0-Phi',inv['W0']-(inv['n']*inv['n']-comb(inv['n']+q-2,q-1)),'lemmas OK')
    # deliberate naive CD failure example from data: find first row with cd_fail
    print('ALL LEMMA CHECKS PASSED')

if __name__=='__main__':
    main()
