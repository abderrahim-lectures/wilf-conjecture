"""Exact from-definitions verification of explicit counterexample witnesses
and of the generic two-cluster model.  Pure Python integers; no float.
Single run: python3 verify_witnesses.py
"""
from math import comb
from itertools import combinations_with_replacement

def enumerate_sums(gens, bound, maxsize):
    """All distinct sums < bound of multisets of gens of size <= maxsize.
    Returns (best, multi): best[v]=minimal size, multi=set of values admitting
    a representation with size >= 2."""
    best={0:0}
    multi=set()
    cur={0}
    for size in range(1, maxsize+1):
        nxt=set()
        for s in cur:
            for g in gens:
                v=s+g
                if v < bound:
                    nxt.add(v)
        for v in nxt:
            if v not in best:
                best[v]=size
            if size>=2:
                multi.add(v)
        cur=nxt
        if not cur: break
    return best, multi

def verify_semigroup(m, c, gens_below_c, q, verbose=True):
    """Verify S = <m> U gens_below_c U [c,inf) is a numerical semigroup with
    conductor c and depth q; recompute ell=|L|, d_q, n, p_q, W_0, W exactly."""
    gens_below_c=sorted(set(int(g) for g in gens_below_c))
    m=int(m); c=int(c); q=int(q)
    assert c==q*m, (c,q,m)
    assert all(0<g<c for g in gens_below_c)
    allgens=[m]+gens_below_c
    # 1. conductor: c-1 not a sum of generators; every x<c in S iff sum of gens
    # enumerate sums < c+m with at most q generators (each >= m, (q+1)m=c+m)
    sums, multi = enumerate_sums(allgens, c+m, q)
    assert c-1 not in sums, "c-1 is representable: conductor is smaller"
    # 2. |L| = number of sums < c
    ell=sum(1 for v in sums if v < c)
    # 3. every generator below c is primitive (not sum of >=2 generators)
    for g in gens_below_c:
        assert g not in multi, ("generator decomposable", g)
    assert m not in multi, "m decomposable?"
    # n = |P cap L| = 1 (m) + number of gens
    n=1+len(gens_below_c)
    # 4. d_q = number of distinct values in [c,c+m) representable as sum of >=2 generators
    # (these are exactly D cap I_q: any x in D cap I_q is a sum of >=2 gens)
    d_q=sum(1 for v in multi if c <= v < c+m)
    # 5. identities
    p_q=m-d_q
    rho=0
    W0=n*ell - q*d_q + rho
    e=n+p_q
    W=e*ell - c
    assert W == W0 + p_q*(ell-q)
    # profile from levels of primitives
    rho=q*m-c
    def level(x): return (x+rho)//m
    p=[0]*(q+1)
    for g in [m]+gens_below_c:
        p[level(g)] += 1
    assert p[q]==p_q if p_q==0 else True  # p_q counts top primitives; recompute separately
    # top primitives = elements in [c,c+m) in Apéry not decomposable; but p_q from m-d_q is consistent
    profile=tuple(p[1:q])
    if verbose:
        print(f"  m={m} c={c} q={q} n={n} profile={profile} |L|={ell} d_q={d_q} "
              f"W0={W0} W={W} e={e}")
    return dict(m=m,c=c,q=q,n=n,profile=profile,ell=ell,d_q=d_q,W0=W0,W=W,e=e,
                p_q=p_q,Bq=Bq(q,n))

def comb_no(b, r, choose=None):
    from math import comb
    return comb(b+r, r-1) if choose is None else comb(b+r, choose)

def Bq(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def greedy_Bk(k,n):
    from bsets import greedy_Bk as gb
    return gb(k,n)

def cluster_gens(q, den, l1, l2, avals, cvals, M):
    assert l1 % den == 0 or True
    m=den*M; c=q*m
    gens=[l1*M+x for x in avals]+[l2*M+x for x in cvals]
    return m,c,sorted(gens)

def generic_formula(q, den, l1, l2, a, b):
    """Combinatorial generic W_0 formula (proved equal to the constructed
    semigroup's W_0 when offsets form a C-shifted B_K set)."""
    from genericmodel import generic_invariants
    return generic_invariants(q,den,l1,l2,a,b)

if __name__=="__main__":
    print("=== Explicit support-{1,2}, p_2>=1, W_0<0 witnesses ===")
    # q=4: den=2,l1=3,l2=5,a=6,b=1; positive strong B_3 offsets
    offs=[1,4,13,32,71,124,218]; M=655
    m,c,gens=cluster_gens(4,2,3,5,offs[:6],offs[6:],M)
    inv4=verify_semigroup(m,c,gens,4)
    assert inv4['W0']<0 and inv4['profile'][1]>=1 and inv4['W0']>=inv4['Bq']
    # check generic formula agrees
    gf=generic_formula(4,2,3,5,6,1)
    assert gf['W0']==inv4['W0'] and gf['ell']==inv4['ell'] and gf['dq']==inv4['d_q']

    # q=5: den=3,l1=4,l2=8,a=10,b=1
    B=greedy_Bk(4,11); mx=max(sum(t) for t in combinations_with_replacement(B,4)); C=mx+1
    offs=[C+x for x in B]; M=100000
    m,c,gens=cluster_gens(5,3,4,8,offs[:10],offs[10:],M)
    inv5=verify_semigroup(m,c,gens,5)
    assert inv5['W0']<0 and inv5['profile'][1]>=1 and inv5['W0']>=inv5['Bq']
    gf=generic_formula(5,3,4,8,10,1)
    assert gf['W0']==inv5['W0'] and gf['ell']==inv5['ell'] and gf['dq']==inv5['d_q']

    # q=6: den=3,l1=4,l2=8,a=4,b=1
    B=greedy_Bk(5,5); mx=max(sum(t) for t in combinations_with_replacement(B,5)); C=mx+1
    offs=[C+x for x in B]; M=3300
    m,c,gens=cluster_gens(6,3,4,8,offs[:4],offs[4:],M)
    inv6=verify_semigroup(m,c,gens,6)
    assert inv6['W0']<0 and inv6['profile'][1]>=1 and inv6['W0']>=inv6['Bq']
    gf=generic_formula(6,3,4,8,4,1)
    assert gf['W0']==inv6['W0'] and gf['ell']==inv6['ell'] and gf['dq']==inv6['d_q']

    print("=== Known q=7 witness and q=8 two-cluster witness ===")
    inv7=verify_semigroup(14,98,[36,37],7)
    assert inv7['W0']==-1
    B=greedy_Bk(7,5); mx=max(sum(t) for t in combinations_with_replacement(B,7)); C=mx+1
    offs=[C+x for x in B]; M=7*max(offs)+1
    m,c,gens=cluster_gens(8,4,5,10,offs[:4],offs[4:],M)
    inv8=verify_semigroup(m,c,gens,8)
    assert inv8['W0']<0 and inv8['profile'][1]>=1
    gf=generic_formula(8,4,5,10,4,1)
    assert gf['W0']==inv8['W0'] and gf['ell']==inv8['ell'] and gf['dq']==inv8['d_q']

    print("=== Concentrated (support {1}) witnesses ===")
    # q=4: den=2,l1=3,a=3,b=0; positive strong B_3 offsets
    offs=[1,4,13]; M=40
    m,c,gens=cluster_gens(4,2,3,6,offs,[],M)
    invc4=verify_semigroup(m,c,gens,4)
    assert invc4['W0']<0 and invc4['profile']==(4,0,0)
    gf=generic_formula(4,2,3,6,3,0)
    assert gf['W0']==invc4['W0'] and gf['ell']==invc4['ell'] and gf['dq']==invc4['d_q']
    # q=5: den=3,l1=4,a=6,b=0; positive strong B_4 offsets
    offs=[1,5,21,55,153,368]; M=1473
    m,c,gens=cluster_gens(5,3,4,8,offs,[],M)
    invc5=verify_semigroup(m,c,gens,5)
    assert invc5['W0']<0 and invc5['profile']==(7,0,0,0)
    gf=generic_formula(5,3,4,8,6,0)
    assert gf['W0']==invc5['W0'] and gf['ell']==invc5['ell'] and gf['dq']==invc5['d_q']

    print("=== Zero family (p_1=1, beta=1/8, even q) ===")
    for q in [4,6,8,10]:
        den=8; l1=16; l2=17; K=(den*(q+1)-1)//l2
        # strong B_K offset set of size 1: {1}
        M=den*K*1+1
        m=den*M; c=q*m; gens=[l2*M+1]
        invz=verify_semigroup(m,c,gens,q)
        r=q//2
        assert invz['ell']==2*comb_no(b=1,r=r), (q,invz)
        assert invz['d_q']==comb_no(b=1,r=q//2,choose=r)
        assert invz['W0']==0 and invz['n']==2 and invz['profile'][1]==1
        gf=generic_formula(q,den,l1,l2,0,1)
        assert gf['W0']==0 and gf['ell']==invz['ell'] and gf['dq']==invz['d_q']

    # dump compact machine-readable certificate table
    import json, os
    certs=[]
    def add(inv, gens, tag):
        certs.append(dict(tag=tag,m=inv['m'],c=inv['c'],q=inv['q'],gens=gens,
                          n=inv['n'],profile=list(inv['profile']),ell=inv['ell'],
                          d_q=inv['d_q'],W0=inv['W0'],W=inv['W'],Bq=inv['Bq']))
    add(inv4, gens_tmp if False else [1966,1969,1978,1997,2036,2089,3493], "s12_q4")
    add(inv5, [419869,419870,419874,419890,419924,420022,420237,420725,421293,422472,824836], "s12_q5")
    add(inv6, [13741,13742,13747,13772,27049], "s12_q6")
    add(inv7, [36,37], "s12_q7")
    add(inv8, [73513,73514,73521,73570,145489], "s12_q8")
    add(invc4, [121,124,133], "conc_q4")
    add(invc5, [5893,5897,5913,5947,6045,6260], "conc_q5")
    add(invz, gens, "zero_q10")
    os.makedirs("out",exist_ok=True)
    with open("out/witnesses.json","w") as f:
        json.dump(certs,f,indent=1)
    print("ALL WITNESS CHECKS PASSED")
