#!/usr/bin/env python3
"""Exact integer verification of the book family B_r and the e=4 semigroup S_r."""
from lib import (apery_from_gens, invariants_from_gens, divset_invariants,
                 graph_from_divset, vm_exact)

def book(r):
    X={(0,0,0)}
    for i in range(r):
        for k in range(r-i):
            X.add((i,0,k))
    for j in range(r):
        for k in range(r-j):
            X.add((0,j,k))
    return frozenset(X)

def S_gens(r):
    m=r*r
    return [m, m+1, m+r, m+r+1]

def apery_formula(r):
    """Return list w[q] = q + r^2*max(a,b) for q=a+r*b, 0<=a,b<r."""
    m=r*r
    w=[0]*m
    for b in range(r):
        for a in range(r):
            q=a+r*b
            w[q]=q+m*max(a,b)
    return w

def explicit_matching(r):
    """Construct the matching U-L used in the proof. Returns set of unordered edges."""
    h= (r-1)//2          # looped degrees 1..h
    hp= (r-2)//2         # target looped degrees 1..hp
    edges=set()
    # axis L degree b -> axis U degree r-1-b
    for b in range(1,hp+1):
        a=r-1-b
        edges.add(tuple(sorted(( ((0,0,b)), ((0,0,a)) ))))
    # T1 nonaxis and T2 nonaxis
    for b in range(1,hp+1):
        a=r-1-b
        assert a>=b, (r,b,a)
        L1=[(i,0,b-i) for i in range(1,b+1)]
        U1=[(i,0,a-i) for i in range(1,a+1)]
        L2=[(0,i,b-i) for i in range(1,b+1)]
        U2=[(0,i,a-i) for i in range(1,a+1)]
        for u,v in zip(L1,U1[:b]):
            edges.add(tuple(sorted((u,v))))
        for u,v in zip(L2,U2[:b]):
            edges.add(tuple(sorted((u,v))))
    return edges

def verify_r(r, check_matching=True):
    m=r*r
    X=book(r); gens=S_gens(r)
    assert len(X)==m
    # downset
    for u in X:
        for i in range(3):
            if u[i]>0:
                v=list(u); v[i]-=1
                assert tuple(v) in X
    n1=sum(1 for u in X if sum(u)==1)
    assert n1==3
    D=sum(1 for u in X if sum(u)>=2)
    assert D==m-4
    # phi bijection
    phi=(1%m, r%m, (r+1)%m)
    vals=[(u[0]*phi[0]+u[1]*phi[1]+u[2]*phi[2])%m for u in X]
    assert len(set(vals))==m
    # Apéry formula and Dijkstra
    wf=apery_formula(r)
    wg=apery_from_gens(gens)
    assert wf==wg, (r,wf,wg)
    assert max(wg)%m == m-1 and all(wg[q]%m==q for q in range(m))
    # f maps X bijectively to A; f(e_i)=W_i
    W=gens[1:]
    fvals={u[0]*W[0]+u[1]*W[1]+u[2]*W[2] for u in X}
    assert fvals==set(wg)
    assert [sum(W[i]*u[i] for i in range(3)) for u in [(1,0,0),(0,1,0),(0,0,1)]]==W
    # Kunz inequalities for Apéry formula (all pairs)
    for q in range(m):
        a,b=q%r,(q//r)%r
        for s in range(m):
            c,d=s%r,(s//r)%r
            t=(q+s)%m
            u,v=t%r,(t//r)%r
            assert max(u,v) <= max(a,b)+max(c,d) + ((q+s)//m)
    # semigroup invariants: e=4, d=m-4, vm exact formula
    inv=invariants_from_gens(gens)
    assert inv['e']==4 and inv['d']==m-4
    dinv=divset_invariants(X)
    assert dinv['n1']==3 and dinv['D']==m-4
    # graph of B_r: V degrees 1..r-2; L degrees 1..h; U independent; explicit matching
    V=dinv['V']; L=dinv['L']
    h=(r-1)//2
    assert L=={u for u in X if 1<=sum(u)<=h}
    U=V-L
    assert all(sum(u)>=h+1 for u in U)
    # no U-U edges
    for u,v in dinv['E']:
        if u!=v:
            assert not (u in U and v in U), (r,u,v)
    if check_matching:
        M=explicit_matching(r)
        # verify edges and disjointness and weights
        deg={}
        for u,v in M:
            assert u in V and v in V and u!=v
            w=(u[0]+v[0],u[1]+v[1],u[2]+v[2])
            assert w in X, ('not an edge',r,u,v)
            # endpoints: one L one U
            assert (u in L) != (v in L)
            for x in (u,v):
                assert x not in deg, ('not matching',r,x)
                deg[x]=True
        # count matched U vertices equals nu formula
        matchedU=sum(1 for x in deg if x in U)
        nu_expected=(r//2)**2-1 if r%2==0 else ((r-1)//2)**2-1
        assert matchedU==nu_expected, (r,matchedU,nu_expected)
        assert len(M)*2==len(deg)
    # exact vm by networkx / dp
    vm=vm_exact(V,dinv['E'],L)
    if r%2==0:
        vm_formula=r*r//2-2
        margin_formula=0
    else:
        vm_formula=(r*r-3)//2
        margin_formula=2
    assert vm==vm_formula, (r,vm,vm_formula)
    assert 4*vm-2*D==margin_formula
    assert inv['vm']==vm and inv['margin']==margin_formula
    # G(S_r) iso to G(B_r): map index q -> unique point in B_r with phi value q
    invphi={val:u for u,val in zip(X,vals)}
    # check G(S_r) has exactly the edges lifting to G(B_r): every S edge lifts
    # and every X edge maps to an S edge
    for q,s in inv['E']:
        u=invphi[q]; v=invphi[s]
        w=(u[0]+v[0],u[1]+v[1],u[2]+v[2])
        assert w in X, (r,q,s,u,v)
    for u,v in dinv['E']:
        q=(phi[0]*u[0]+phi[1]*u[1]+phi[2]*u[2])%m
        s=(phi[0]*v[0]+phi[1]*v[1]+phi[2]*v[2])%m
        assert (q,s) in inv['E'] or (s,q) in inv['E'], (r,u,v,q,s)
    assert len(inv['E'])==len(dinv['E'])
    return dict(r=r,m=m,D=D,vm=vm,margin=4*vm-2*D,loops=len(L),V=len(V),matchedU=(r//2)**2-1 if r%2==0 else ((r-1)//2)**2-1)

if __name__=='__main__':
    import json, time
    t0=time.time(); rows=[]
    for r in range(2,21):
        row=verify_r(r)
        rows.append(row)
        print(row)
    with open('book_family_results.json','w') as f:
        json.dump(dict(r_min=2,r_max=20,rows=rows),f,indent=1)
    print(f'ALL BOOK FAMILY CHECKS PASSED r=2..20 time={time.time()-t0:.1f}')
