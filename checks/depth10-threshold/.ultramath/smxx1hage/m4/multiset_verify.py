"""Independent from-definitions verifier for S = <G> U [c,inf) with c=qm-rho.
Uses only multiset sums of the finite generators (no Apéry/min-plus code).
Valid when every x in S below c+m is a sum of at most q finite generators
(automatic since each finite generator >= m and c+m <= (q+1)m)."""
from math import comb
from itertools import combinations_with_replacement

def Bq(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def verify_ms(m, c, gens, verbose=True):
    gens=sorted(set([m]+list(gens)))
    assert all(g>0 for g in gens) and gens[0]==m
    # q,rho from c=qm-rho with 0<=rho<m
    q=(c+m-1)//m; rho=q*m-c
    assert 0<=rho<m
    assert all(g<c for g in gens), 'generator >= conductor'
    # enumerate distinct sums of multisets of size <= q, below c+m
    bysize=[set() for _ in range(q+1)]
    bysize[0].add(0)
    for t in range(1,q+1):
        for s in bysize[t-1]:
            for g in gens:
                v=s+g
                if v < c+m:
                    bysize[t].add(v)
    allsums=set().union(*bysize)
    # conductor: c-1 not in S, c in S (c in S because all >=c by definition)
    assert c-1 not in allsums, ('c-1 representable',c-1)
    # every x<c in S is represented; |L|
    Lset=sorted(v for v in allsums if v<c)
    L=len(Lset)
    # primitives below c and in [c,c+m): minimal number of generators
    minlen={0:0}
    for t in range(1,q+1):
        for v in bysize[t]:
            if v not in minlen: minlen[v]=t
    # since gens are all generators, a generator g is primitive iff minlen[g]==1
    for g in gens:
        assert minlen.get(g)==1, ('decomposable generator',g)
    P_below=[g for g in gens if g<c]
    n=len(P_below)
    p=[0]*(q+1)
    for g in P_below:
        j=(g+rho)//m
        assert 1<=j<=q-1, (g,j)
        p[j]+=1
    # top primitives in [c,c+m): every x in [c,c+m) is in S by the tail [c,inf).
    # It is decomposable iff it is a sum of >=2 finite generators (all summands <c).
    dec_top={x for t in range(2,q+1) for x in bysize[t] if c<=x<c+m}
    p_q=m-len(dec_top)
    d_q=len(dec_top)
    assert d_q==m-p_q
    e=n+p_q
    W0=n*L - q*d_q + rho
    W=e*L-c
    assert W==W0+p_q*(L-q)
    assert q*W==L*W0-(L-q)*(n*L-c)
    inv=dict(m=m,c=c,q=q,rho=rho,L=L,n=n,p=p,p_q=p_q,d_q=d_q,e=e,W0=W0,W=W,Bq=Bq(q,n))
    if verbose:
        print(f"m={m} c={c} q={q} rho={rho} n={n} profile={tuple(p[1:q])} |L|={L} d_q={d_q} p_q={p_q} W0={W0} W={W} Bq={inv['Bq']}")
    return inv

def greedy_Bk(k,n):
    # greedy B_k multiset set of size n (all multisets of size k distinct)
    B=[0]
    x=1
    while len(B)<n:
        cand=B+[x]
        seen=set()
        ok=True
        for tup in combinations_with_replacement(cand,k):
            s=sum(tup)
            if s in seen: ok=False; break
            seen.add(s)
        if ok: B=cand
        x+=1
    return B

if __name__=='__main__':
    # m2 q4/q5/q6 witnesses, constructed from formulas in their report
    # q=4
    B=greedy_Bk(3,7); C=max(sum(t) for t in combinations_with_replacement(B,3))+1
    offs=[C+x for x in B]; M=1492
    gens=[3*M+x for x in offs[:6]]+[5*M+offs[6]]
    inv4=verify_ms(2*M,4*(2*M),gens)
    # q=5
    B=greedy_Bk(4,11); C=max(sum(t) for t in combinations_with_replacement(B,4))+1
    offs=[C+x for x in B]; M=100000
    gens=[4*M+x for x in offs[:10]]+[8*M+offs[10]]
    inv5=verify_ms(3*M,5*(3*M),gens)
    # q=6
    B=greedy_Bk(5,5); C=max(sum(t) for t in combinations_with_replacement(B,5))+1
    offs=[C+x for x in B]; M=3300
    gens=[4*M+x for x in offs[:4]]+[8*M+offs[4]]
    inv6=verify_ms(3*M,6*(3*M),gens)
    # m5 q=6 witness
    inv_m5=verify_ms(19,106,[30,31])
    # minimal q=7 witness
    inv7=verify_ms(14,98,[36,37])
    # q=7 family b=2 witness m=26
    inv26=verify_ms(26,182,[66,69])
    print('OK')
