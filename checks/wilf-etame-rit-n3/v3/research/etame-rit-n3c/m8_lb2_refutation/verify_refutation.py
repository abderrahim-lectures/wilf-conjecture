#!/usr/bin/env python3
"""Exact refutation of Conjecture LB2-geo (c=4,5) with a c=5, m=107 counterexample.

All arithmetic is exact integer arithmetic; no floating point is used.
Two independent computations are performed for the counterexample:
  (A) explicit construction of the downset X, its loopy graph G(X), and the
      defining formula for LB2(i,j) from the problem statement;
  (B) exact box inclusion-exclusion formula for LB2(i,j).
The script also verifies a matching certificate proving the counterexample
itself is NOT wild (a matching covers 57 vertices, margin lower bound 22 > 0).
It writes certificate.json and prints a full transcript.
"""
import json

CORNERS = [(0,9,1), (2,1,5), (3,3,2), (3,6,0), (8,1,1)]

def box_points(w):
    for i in range(w[0]+1):
        for j in range(w[1]+1):
            for k in range(w[2]+1):
                yield (i,j,k)

def build_downset(corners):
    X=set()
    for w in corners:
        X.update(box_points(w))
    return X

def is_divset(X):
    if (0,0,0) not in X: return False
    for (i,j,k) in X:
        if i>0 and (i-1,j,k) not in X: return False
        if j>0 and (i,j-1,k) not in X: return False
        if k>0 and (i,j,k-1) not in X: return False
    return True

def maximal_points(X):
    out=[]
    for u in X:
        if ((u[0]+1,u[1],u[2]) not in X and
            (u[0],u[1]+1,u[2]) not in X and
            (u[0],u[1],u[2]+1) not in X):
            out.append(u)
    return sorted(out)

def in_box(u,w):
    return 0<=u[0]<=w[0] and 0<=u[1]<=w[1] and 0<=u[2]<=w[2]

def box_set(w):
    return set(box_points(w))

def graph_data(X):
    """Return (V,L,Etrue) exactly from the definitions."""
    nz=[u for u in X if u!=(0,0,0)]
    Xset=X
    V=set()
    Etrue=set()
    n=len(nz)
    for a in range(n):
        u=nz[a]
        for b in range(a,n):
            v=nz[b]
            s=(u[0]+v[0],u[1]+v[1],u[2]+v[2])
            if s in Xset:
                V.add(u); V.add(v)
                if u!=v:
                    e=(u,v) if u<v else (v,u)
                    Etrue.add(e)
    L={u for u in V if (2*u[0],2*u[1],2*u[2]) in Xset}
    return V,L,Etrue

# ---------------- exact integer box union volume (formula B) ----------------
def int_vol(l,u):
    v=1
    for t in range(3):
        a=max(0,l[t]); b=u[t]
        if b<a: return 0
        v*=b-a+1
    return v

def box_inter(boxes):
    l=[max(b[0][t] for b in boxes) for t in range(3)]
    u=[min(b[1][t] for b in boxes) for t in range(3)]
    if any(l[t]>u[t] for t in range(3)): return None
    return (tuple(l),tuple(u))

def union_vol(boxes):
    bs=[]
    seen=set()
    for l,u in boxes:
        l=tuple(max(0,x) for x in l)
        u=tuple(u)
        if any(l[t]>u[t] for t in range(3)): continue
        key=(l,u)
        if key in seen: continue
        seen.add(key); bs.append(key)
    tot=0; n=len(bs)
    for mask in range(1,1<<n):
        sub=[bs[i] for i in range(n) if (mask>>i)&1]
        it=box_inter(sub)
        if it is None: continue
        v=int_vol(*it)
        tot += v if len(sub)%2==1 else -v
    return tot

def LB2_formula(corners):
    c=len(corners)
    B=lambda w: ((0,0,0),tuple(w))
    m=union_vol([B(w) for w in corners])
    halves=[(w[0]//2,w[1]//2,w[2]//2) for w in corners]
    Lboxes=[B(h) for h in halves]
    Lvol=union_vol(Lboxes)
    vals={}
    for i,w in enumerate(corners):
        bi=B(w)
        ints=[]
        for h in Lboxes:
            it=box_inter([h,bi])
            if it is not None: ints.append(it)
        Lcap=union_vol(ints)
        base=((w[0]+1)*(w[1]+1)*(w[2]+1))-2+Lvol-Lcap
        for j,v in enumerate(corners):
            if i==j: continue
            bv=B(v)
            refl=(tuple(v[t]-w[t] for t in range(3)),tuple(v))
            obs=[bi,refl]+Lboxes
            ints2=[]
            for ob in obs:
                it=box_inter([bv,ob])
                if it is not None: ints2.append(it)
            E=int_vol(*bv)-union_vol(ints2)
            vals[(i,j)]=base+E
    return m,vals

def main():
    print('=== EXACT REFUTATION OF LB2-geo ===')
    X=build_downset(CORNERS)
    m=len(X)
    print('corners:',CORNERS)
    print('|X| =',m)
    assert is_divset(X)
    assert (0,0,0) in X
    corners=maximal_points(X)
    print('maximal points of X:',corners)
    assert corners==sorted(CORNERS), (corners,CORNERS)
    assert len(corners)==5
    X1=sorted(u for u in X if u[0]+u[1]+u[2]==1)
    print('degree-1 elements:',X1)
    assert X1==[(0,0,1),(0,1,0),(1,0,0)]
    assert len(X1)==3

    V,L,Etrue=graph_data(X)
    U=V-L
    print('|V(G(X))| =',len(V),' |L| =',len(L),' |U| =',len(U),' true edges =',len(Etrue))
    assert len(V)==m-1-5  # m minus 0 and 5 corners
    assert len(V)==101 and len(L)==17 and len(U)==84

    # (A) explicit definition of LB2
    Bsets=[box_set(w) for w in CORNERS]
    valsA={}
    for i,w in enumerate(CORNERS):
        for j,v in enumerate(CORNERS):
            if i==j: continue
            E=0
            for u in U:
                if u in Bsets[j] and u not in Bsets[i]:
                    r=(v[0]-u[0],v[1]-u[1],v[2]-u[2])
                    if r not in Bsets[i]:
                        E+=1
            valsA[(i,j)]=len(Bsets[i])-2+len(L-Bsets[i])+E
    # (B) box formula
    mB,valsB=LB2_formula(CORNERS)
    assert mB==m
    assert valsA==valsB, 'explicit vs box formula mismatch'
    maxLB2=max(valsA.values())
    need=(m-4+1)//2  # ceil((m-4)/2), m-4=103 odd
    print('all 20 ordered LB2 values:')
    for i,j in sorted(valsA):
        print('  LB2(%d,%d) = %d'%(i,j,valsA[(i,j)]))
    print('max LB2 =',maxLB2)
    print('m-4 =',m-4,' ceil((m-4)/2) =',need)
    print('2*maxLB2 - (m-4) =',2*maxLB2-(m-4))
    assert maxLB2==51 and need==52
    assert maxLB2<need
    print('CONCLUSION: c=5, |X_1|=3, m=107, max_{i!=j} LB2(i,j)=51 < 52 = ceil((m-4)/2).')
    print('            Conjecture LB2-geo is REFUTED.')

    # Not wild: explicit greedy true matching certificate
    edges=[]
    for u,v in Etrue:
        wt=(1 if u in U else 0)+(1 if v in U else 0)
        edges.append((-wt,u,v))
    edges.sort()
    used=set(); chosen=[]
    for negwt,u,v in edges:
        if u in used or v in used: continue
        used.add(u); used.add(v); chosen.append((u,v))
    loops_used=sorted(L-used)
    # direct certificate verification
    assert all(u in V and v in V and u!=v for u,v in chosen)
    allv=[]
    for u,v in chosen:
        assert u not in allv and v not in allv
        assert (u[0]+v[0],u[1]+v[1],u[2]+v[2]) in X
        allv.extend([u,v])
    assert all(u in L for u in loops_used)
    coverage=len(loops_used)+2*len(chosen)
    # count by formula: each chosen edge covers its vertices; loops cover rest of L
    covered=set(loops_used)
    for u,v in chosen: covered.add(u); covered.add(v)
    assert coverage==len(covered)
    # U-endpoints coverage identity
    cov2=len(L)+sum((1 if u in U else 0)+(1 if v in U else 0) for u,v in chosen)
    assert cov2==coverage
    print('matching certificate: %d true edges, %d loops, covers %d vertices'%(len(chosen),len(loops_used),coverage))
    assert coverage>=need
    margin_lb=4*coverage-2*(m-4)
    print('certified vm >= %d, so RIT margin >= 4*%d - 2*%d = %d > 0 (NOT wild)'%(coverage,coverage,m-4,margin_lb))
    assert margin_lb>0

    cert={
      'corners':[list(w) for w in CORNERS],
      'm':m,'c':5,'n1':3,'V':len(V),'L':len(L),'U':len(U),
      'LB2':{'%d,%d'%k:v for k,v in sorted(valsA.items())},
      'max_LB2':maxLB2,'need_ceil_m_minus_4_over_2':need,
      'deficit_2max_minus_m_minus_4':2*maxLB2-(m-4),
      'matching_edges':[[list(u),list(v)] for u,v in chosen],
      'loops_used':[list(u) for u in loops_used],
      'certified_coverage':coverage,
      'certified_margin_lower_bound':margin_lb,
    }
    with open('certificate.json','w') as f:
        json.dump(cert, f, sort_keys=True, indent=1)
    print('wrote certificate.json')
    print('ALL REFUTATION CHECKS PASSED')

if __name__=='__main__':
    main()
