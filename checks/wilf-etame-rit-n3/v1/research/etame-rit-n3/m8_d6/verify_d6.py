#!/usr/bin/env python3
"""Exact verifier for m8 direction d6 (swarm smy25t8b8).

All assertions use integers only.  networkx.max_weight_matching is used as an
exact combinatorial integer-weight oracle for vm(G(X)); no floating point is
used in any certificate or assertion.

Checks:
  1. Triangular book B_q, q=2..8: residue injection (1,q,q+1) mod q^2,
     exact vm formula and RIT margin 0 (q even) / 2 (q odd).
  2. Rectangular book R_{r,c}, 2<=r,c<=6: residue injection
     (1,-1,2r-1) mod c(2r-1), explicit disjoint matching covering
     (2r-2)c-2 vertices, RIT margin >= (4r-6)c > 0.
  3. T-section classification on all 2D downsets of degree <=7:
     exactly h=0 and (when (1,1) in Y) h=min(s,t); lifts of every
     2D residue-injective Y of degree <=7 satisfy RIT (finite check).
  4. Three-page unions (degrees <=7): all 38 wild shapes fail linear
     injection mod |X| exactly.
  5. Positive and negative controls.
"""
import itertools, sys, json, hashlib, time
from collections import Counter
import networkx as nx

# ------------------------- basic divsets / graph -------------------------
def all_divsets_2d(D):
    """All 2D downsets of max total degree <= D (deterministic order)."""
    mons = [t for t in itertools.product(range(D + 1), repeat=2) if sum(t) <= D]
    layers = [[t for t in mons if sum(t) == d] for d in range(D + 1)]
    X = {(0, 0)}
    out = []
    # Explicit recursion
    def rec2(d):
        if d > D:
            out.append(frozenset(X)); return
        cand=[]
        for t in layers[d]:
            ok=True
            for r in range(2):
                if t[r]>0:
                    v=list(t); v[r]-=1; v=tuple(v)
                    if v not in X: ok=False; break
            if ok: cand.append(t)
        for mask in range(1<<len(cand)):
            add=[cand[i] for i in range(len(cand)) if (mask>>i)&1]
            X.update(add)
            rec2(d+1)
            for t in add: X.remove(t)
    rec2(1)
    return out

def is_downset(X,n):
    if tuple([0]*n) not in X: return False
    for u in X:
        for r in range(n):
            if u[r]>0:
                v=list(u); v[r]-=1; v=tuple(v)
                if v not in X: return False
    return True

def n1_count(X,n=3):
    return sum(1 for u in X if sum(u)==1)

def graph_from_divset(X,n=3):
    """Return (V, true_edges, loops) of G(X)."""
    Xset=set(X)
    star=sorted(u for u in Xset if any(u))
    V=set(); loops=set(); edges=set()
    for i,u in enumerate(star):
        for v in star[i:]:
            w=tuple(u[q]+v[q] for q in range(n))
            if w in Xset:
                V.add(u); V.add(v)
                if u==v: loops.add(u)
                else: edges.add((u,v) if u<v else (v,u))
    return V, edges, loops

def vm_exact(X,n=3):
    V,edges,loops=graph_from_divset(X,n)
    loopy=set(loops)
    L=sorted(V); idx={u:i for i,u in enumerate(L)}
    G=nx.Graph(); G.add_nodes_from(range(len(L)))
    for u,v in edges:
        wt=(0 if u in loopy else 1)+(0 if v in loopy else 1)
        if wt:
            G.add_edge(idx[u],idx[v],weight=wt)
    mw=0
    if G.number_of_edges():
        M=nx.max_weight_matching(G,maxcardinality=False)
        mw=sum(G[a][b]['weight'] for a,b in M)
    return len(loopy)+mw, len(V), len(loopy), len(edges)

def residues(X,coef,m):
    a,b,c=coef
    return [ (a*u[0]+b*u[1]+c*u[2]) % m for u in X ]

def is_injective_coef(X,coef,m):
    rs=residues(X,coef,m)
    return len(set(rs))==len(X)==m

# ------------------------- exact 3D injection existence -------------------------
def find_injection_3d(X,m,limit=1):
    """Exact exhaustive search for injective linear phi mod m on X.
    Returns list of triples (up to limit), empty if none."""
    Xl=list(X); n=len(Xl)
    diffs=[]
    for i in range(n):
        xi=Xl[i]
        for j in range(i+1,n):
            xj=Xl[j]
            diffs.append((xi[0]-xj[0],xi[1]-xj[1],xi[2]-xj[2]))
    full=(1<<m)-1
    masks={}
    for dz in set(d[2]%m for d in diffs if d[2]%m):
        arr=[0]*m
        for R in range(m):
            mk=0
            for c in range(m):
                if (R+dz*c)%m==0: mk|=1<<c
            arr[R]=mk
        masks[dz]=arr
    found=[]
    for a in range(m):
        for b in range(m):
            bad=0; ok=True
            for dx,dy,dz in diffs:
                R=(a*dx+b*dy)%m; dz%=m
                if dz==0:
                    if R==0: ok=False; break
                else:
                    bad |= masks[dz][R]
                    if bad==full: ok=False; break
            if ok:
                for c in range(m):
                    if not ((bad>>c)&1):
                        found.append((a,b,c))
                        if len(found)>=limit: return found
    return found

# ------------------------- exact 2D injection existence -------------------------
def find_injection_2d(Y,m):
    Yl=list(Y)
    for a in range(m):
        for b in range(m):
            if len({(a*s+b*t)%m for s,t in Yl})==m:
                return (a,b)
    return None

# ------------------------- T-sections -------------------------
def enumerate_sections(Y):
    """All downset sections h:Y->N of tau(i,j,k)=(i+k,j+k)."""
    if not Y: return []
    maxs=max(s for s,t in Y)
    rows=[]
    for s in range(maxs+1):
        ts=[t for (ss,t) in Y if ss==s]
        rows.append(max(ts)+1 if ts else 0)
    sols=[]; vals={}
    def rec(s,t):
        if s>=len(rows):
            sols.append(dict(vals)); return
        if t>=rows[s]:
            rec(s+1,0); return
        for k in range(min(s,t)+1):
            if s>k:
                if vals.get((s-1,t))!=k: continue
            if t>k:
                if vals.get((s,t-1))!=k: continue
            if k>0:
                if vals.get((s-1,t-1))!=k-1: continue
            vals[(s,t)]=k
            rec(s,t+1)
            del vals[(s,t)]
    rec(0,0)
    return sols

def lift_shape(Y,sec):
    return {(s-k,t-k,k) for (s,t),k in sec.items()}

# ------------------------- construction families -------------------------
def triangular_book(q):
    d=q-1
    return {(i,j,k) for i in range(q) for j in range(q) for k in range(q)
            if i+j+k<=d and (i==0 or j==0)}

def rectangular_book(r1,r2,c):
    X=set()
    for i in range(r1):
        for k in range(c): X.add((i,0,k))
    for j in range(1,r2):
        for k in range(c): X.add((0,j,k))
    return X

def rect_book_matching(r1,r2,c):
    """Construct explicit disjoint matching in R_{r1,r2,c}; return covered set."""
    X=rectangular_book(r1,r2,c)
    m1=(r1-1,0,c-1); m2=(0,r2-1,c-1)
    covered=set(); pairs=[]; loops=[]
    # Page 1: complete complement pairing to m1
    p1=[(i,0,k) for i in range(r1) for k in range(c)]
    for u in p1:
        if u==(0,0,0) or u==m1 or u in covered: continue
        v=(m1[0]-u[0],m1[1]-u[1],m1[2]-u[2])
        assert v in X
        if u==v:
            assert tuple(2*u[q] for q in range(3))==m1
            loops.append(u); covered.add(u)
        else:
            assert u not in covered and v not in covered
            assert tuple(u[q]+v[q] for q in range(3))==m1
            pairs.append((u,v)); covered.add(u); covered.add(v)
    # Page 2: complement to m2, excluding pairs containing an axis point
    p2=[(0,j,k) for j in range(1,r2) for k in range(c)]
    for u in p2:
        if u==m2 or u in covered: continue
        v=(m2[0]-u[0],m2[1]-u[1],m2[2]-u[2])
        assert v in X
        # axis = i=j=0. Exclude pair if either endpoint is on axis.
        if (u[0]==0 and u[1]==0) or (v[0]==0 and v[1]==0):
            continue
        if u==v:
            assert tuple(2*u[q] for q in range(3))==m2
            loops.append(u); covered.add(u)
        else:
            assert u not in covered and v not in covered
            assert tuple(u[q]+v[q] for q in range(3))==m2
            pairs.append((u,v)); covered.add(u); covered.add(v)
    # Verify matching validity directly against G(X) definition
    used=set(); loopset=set(loops)
    for u,v in pairs:
        assert u!=v and u not in used and v not in used
        assert u not in loopset and v not in loopset
        assert tuple(u[q]+v[q] for q in range(3)) in X
        used.add(u); used.add(v)
    for u in loops:
        assert u not in used and tuple(2*u[q] for q in range(3)) in X
    assert len(covered)==(r1+r2-2)*c-2
    assert covered.issubset(X)
    return covered

def three_pages(d1,d2,d3):
    X=set()
    for j in range(d1+1):
        for k in range(d1+1-j): X.add((0,j,k))
    for i in range(d2+1):
        for k in range(d2+1-i): X.add((i,0,k))
    for i in range(d3+1):
        for j in range(d3+1-i): X.add((i,j,0))
    return X

# ------------------------- main checks -------------------------
def main():
    t0=time.time()
    summary={}
    print('[1] Triangular book B_q (q=2..8)')
    book_rows=[]
    for q in range(2,9):
        X=triangular_book(q); m=len(X); assert is_downset(X,3)
        assert m==q*q
        coef=(1,q,q+1)
        assert is_injective_coef(X,coef,m)
        vm,V,L,E=vm_exact(X,3)
        target = q*q//2-2 if q%2==0 else (q*q-3)//2
        assert vm==target
        D=sum(1 for u in X if sum(u)>=2); n1=n1_count(X)
        margin=(n1+1)*vm-2*D
        assert margin==(0 if q%2==0 else 2)
        book_rows.append(dict(q=q,m=m,vm=vm,V=V,loops=L,D=D,margin=margin,coef=coef))
        print(f'  q={q} m={m} V={V} loops={L} D={D} vm={vm} margin={margin}')
    summary['triangular_book']=book_rows

    print('[2] Rectangular books R_{r1,r2,c} (2<=r1,r2<=6, 2<=c<=5)')
    rect_rows=[]
    for r1 in range(2,7):
      for r2 in range(2,7):
        for c in range(2,6):
            X=rectangular_book(r1,r2,c); m=len(X); assert is_downset(X,3)
            assert m==c*(r1+r2-1)
            q=r1+r2-1
            coef=(1,-1,q)
            assert is_injective_coef(X,coef,m)
            covered=rect_book_matching(r1,r2,c)
            C=len(covered)
            D=sum(1 for u in X if sum(u)>=2); n1=n1_count(X)
            assert n1==3 and D==m-4
            assert 4*C-2*D==2*c*(r1+r2-3) and 2*c*(r1+r2-3)>0
            rect_rows.append(dict(r1=r1,r2=r2,c=c,m=m,lower=C,D=D,margin_lower=4*C-2*D))
    print(f'  checked {len(rect_rows)} parameter triples; min margin_lower={min(x["margin_lower"] for x in rect_rows)}; all injections valid')
    summary['rectangular_book']=rect_rows

    print('[3] T-section classification and lifts (2D downsets degree <=7)')
    Ys=all_divsets_2d(7)
    sec_counts=Counter(); injY=0; nontriv=0; margin_hist=Counter(); wild_lifts=[]
    equal_lifts=[]; min_margin=(10**9,None)
    full_lift_checked=0; full_lift_wild=0; full_lift_min=10**9
    for Y in Ys:
        secs=enumerate_sections(Y)
        sec_counts[len(secs)]+=1
        # verify classification
        expected_zero=1
        expected_min=1 if (1,1) in Y else 0
        assert len(secs)==expected_zero+expected_min
        # each section is either all zero or all min on Y
        for sec in secs:
            if (1,1) in Y and all(sec[(s,t)]==min(s,t) for s,t in Y if s>=1 and t>=1):
                assert all(sec[(s,t)]==0 for (s,t) in Y if s==0 or t==0)
            else:
                assert all(v==0 for v in sec.values())
        # Every Y containing (1,1) has a full book lift (even if Y is not injective):
        if (1,1) in Y:
            secmin={(s,t):min(s,t) for s,t in Y}
            Xfull=lift_shape(Y,secmin)
            assert n1_count(Xfull)==3 and is_downset(Xfull,3)
            Dfull=sum(1 for p in Xfull if sum(p)>=2)
            vmfull,Vfull,Lfull,Efull=vm_exact(Xfull,3)
            mfull=4*vmfull-2*Dfull
            full_lift_checked+=1
            if mfull<full_lift_min: full_lift_min=mfull
            if mfull<0: full_lift_wild+=1
        m=len(Y)
        if (1,0) not in Y or (0,1) not in Y: continue
        coef2=find_injection_2d(Y,m)
        if coef2 is None: continue
        injY+=1
        for sec in secs:
            X=lift_shape(Y,sec)
            if n1_count(X)!=3: continue
            nontriv+=1
            # lifted linear injection from 2D coefficient (u,v)
            u,v=coef2
            coef3=(u,v,u+v)
            assert is_injective_coef(X,coef3,m)
            assert is_downset(X,3)
            gdD=sum(1 for p in X if sum(p)>=2)
            vm,V,L,E=vm_exact(X,3)
            marg=4*vm-2*gdD
            margin_hist[marg]+=1
            if marg==0: equal_lifts.append((m,gdD,vm))
            if marg<min_margin[0]: min_margin=(marg,(m,len(X),gdD,vm))
            if marg<0: wild_lifts.append((m,marg,sorted(X)))
    assert not wild_lifts
    assert full_lift_wild==0
    print(f'  Ys={len(Ys)} section-count histogram={dict(sorted(sec_counts.items()))}')
    print(f'  injective 2D Y={injY}; s=3 nontrivial lifts={nontriv}; wild={len(wild_lifts)}')
    print(f'  all full book lifts of non-injective Y too: checked={full_lift_checked}, wild={full_lift_wild}, min margin={full_lift_min}')
    print(f'  lift margin histogram={dict(sorted(margin_hist.items()))}; min={min_margin}')
    summary['sections']=dict(Ys=len(Ys),section_hist=dict(sec_counts),injY=injY,
                             nontriv=nontriv,margin_hist=dict(margin_hist),
                             equal_lifts=equal_lifts,min_margin=min_margin[0],
                             full_lift_checked=full_lift_checked,
                             full_lift_wild=full_lift_wild,
                             full_lift_min_margin=full_lift_min)

    print('[4] Three-page unions (1<=d3<=d2<=d1<=7)')
    wild=[]; total=0
    for d1 in range(1,8):
        for d2 in range(1,d1+1):
            for d3 in range(1,d2+1):
                X=three_pages(d1,d2,d3); m=len(X); total+=1
                assert is_downset(X,3)
                vm,V,L,E=vm_exact(X,3)
                D=sum(1 for p in X if sum(p)>=2)
                marg=4*vm-2*D
                if marg<0:
                    wild.append((d1,d2,d3,m,D,vm,marg))
    assert len(wild)==38
    for d1,d2,d3,m,D,vm,marg in wild:
        X=three_pages(d1,d2,d3)
        assert find_injection_3d(X,m,limit=1)==[]
    print(f'  triples={total}; wild={len(wild)}; all wild fail injection mod |X|; most negative={min(x[6] for x in wild)}')
    summary['three_pages']=dict(total=total,wild=len(wild),min_margin=min(x[6] for x in wild))

    print('[5] Controls')
    # Positive control: cube {0,1}^3
    Xcube={(i,j,k) for i in (0,1) for j in (0,1) for k in (0,1)}
    assert is_injective_coef(Xcube,(1,2,4),8)
    vmc,V,L,E=vm_exact(Xcube,3); Dc=sum(1 for p in Xcube if sum(p)>=2)
    margc=4*vmc-2*Dc; assert margc>0
    # Negative control 1: 2D wild [deg<=3] size 10, margin -2, no injection
    Ywild={(i,j) for i in range(4) for j in range(4) if i+j<=3}
    assert is_downset(Ywild,2)
    assert find_injection_2d(Ywild,10) is None
    # Negative control 2: 3D simplex deg<=3 size 20, margin -8, no injection mod20
    Xsim={(i,j,k) for i in range(4) for j in range(4) for k in range(4) if i+j+k<=3}
    vms,Vs,Ls,Es=vm_exact(Xsim,3); Ds=sum(1 for p in Xsim if sum(p)>=2)
    assert 4*vms-2*Ds==-8
    assert find_injection_3d(Xsim,20,limit=1)==[]
    # Wrong coefficient negative control for book q=4
    Xbook=triangular_book(4)
    assert not is_injective_coef(Xbook,(1,4,4),16)
    print(f'  cube margin={margc}; 2D wild m=10 no injection; 3D simplex m=20 margin=-8 no injection; bad coef rejected')

    elapsed=time.time()-t0
    summary['elapsed_seconds_rounded']=round(elapsed,3)
    print(f'ALL D6 CHECKS PASSED in {elapsed:.2f}s')
    return summary

if __name__=='__main__':
    s=main()
    with open('verify_output.json','w') as f:
        json.dump(s,f,sort_keys=True,indent=2)
