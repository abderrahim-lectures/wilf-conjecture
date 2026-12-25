#!/usr/bin/env python3
"""Verify the c=3, M=0 equality wall through size N.

The C++ scanner c3_scan enumerates every unordered 3-corner antichain with
|X_1|=3, |X|<=N, even |X|.  It discards a shape only when a box-complement
matching or an explicitly checked greedy matching covers strictly more than
(N-4)/2 vertices.  Remaining shapes are passed here.  For each remaining
shape we prove either:
  * it is a labelled P_d, hence M=0 by the analytic theorem; or
  * we exhibit a concrete disjoint matching covering >= (m-4)/2 + 1 vertices.
Networkx is used only to propose a matching for the latter; every proposed
matching is checked directly with exact integer/set arithmetic.
"""
import sys, itertools, json, hashlib, networkx as nx

def parse(lines):
    out=[]
    for line in lines:
        if not line.startswith('U '): continue
        v=list(map(int,line.split()[1:]))
        m,Lcnt,th,gval=v[:4]
        W=[tuple(v[4:7]),tuple(v[7:10]),tuple(v[10:13])]
        out.append((m,Lcnt,th,W))
    return out

def is_Pd(W):
    d=tuple(min(w[t] for w in W) for t in range(3))
    expected={tuple((2*d[t]+1 if t==i else d[t]) for t in range(3)) for i in range(3)}
    return set(W)==expected

def build_graph(W):
    m=0
    X=set()
    for w in W: X.update(itertools.product(*(range(w[t]+1) for t in range(3))))
    m=len(X)
    Wset=set(W)
    verts=[u for u in X if u!=(0,0,0) and u not in Wset]
    assert len(verts)==m-4
    L={u for u in verts if (2*u[0],2*u[1],2*u[2]) in X}
    G=nx.Graph(); G.add_nodes_from(verts)
    for i,u in enumerate(verts):
        for j in range(i+1,len(verts)):
            v=verts[j]
            if (u[0]+v[0],u[1]+v[1],u[2]+v[2]) in X:
                wt=(0 if u in L else 1)+(0 if v in L else 1)
                if wt: G.add_edge(u,v,weight=wt)
    return X,verts,L,G

def verify_matching_certificate(X, verts, L, edges):
    used=set(); total=len(L)
    # Start with all loops, but if an edge uses a looped vertex, the loop is
    # replaced by the true edge: total counted = |L| + sum_{edges}(unlooped endpoints)
    # only if edges disjoint and we then keep loops at looped vertices not used.
    L_used=set()
    for u,v in edges:
        assert u in verts and v in verts and u!=v
        assert u not in used and v not in used
        assert (u[0]+v[0],u[1]+v[1],u[2]+v[2]) in X
        used.add(u);used.add(v)
        if u in L: L_used.add(u)
        if v in L: L_used.add(v)
    # weighted certificate = all loops except those replaced by edges? Wait if
    # a true edge covers a looped vertex, the loop is not additionally kept;
    # however counting |L| + number of UNLOOPED endpoints of edges is correct
    # regardless of whether looped endpoints are used, because |L| counts each
    # looped vertex once and true edges add only unlooped endpoints.
    unlooped=sum((0 if u in L else 1)+(0 if v in L else 1) for u,v in edges)
    return len(L)+unlooped

def main(path,N):
    shapes=parse(open(path))
    eq=[]; pos=[]
    for (m,Lcnt,th,W) in shapes:
        if is_Pd(W):
            # analytic theorem: are exactly equality shapes
            eq.append((m,W))
            continue
        X,verts,L,G=build_graph(W)
        assert len(X)==m and len(L)==Lcnt
        M=nx.max_weight_matching(G,maxcardinality=False,weight='weight')
        edges=[(u,v) for u,v in M if (u,v) in G.edges or (v,u) in G.edges]
        cov=verify_matching_certificate(X,verts,L,edges)
        assert cov>=th+1,('no strict certificate',m,W,cov,th)
        pos.append((m,W,cov))
    print('unresolved parsed',len(shapes),'P_d equality',len(eq),'strict matching certificates',len(pos))
    from collections import Counter
    print('equality_m_counts',dict(sorted(Counter(m for m,_ in eq).items())))
    # expected all labelled P_d with 4D<=N
    expected=[]
    for p in itertools.product(range(1,N//4+1),repeat=3):
        D=p[0]*p[1]*p[2]
        if D<=N//4:
            for pp in set(itertools.permutations(p)):
                d=tuple(x-1 for x in pp)
                W=tuple(sorted(tuple((2*d[t]+1 if t==i else d[t]) for t in range(3)) for i in range(3)))
                expected.append((4*D,W))
    expected=sorted(set(expected))
    got=sorted((m,tuple(sorted(W))) for m,W in eq)
    assert got==expected,('P_d mismatch',len(got),len(expected))
    print('all equality shapes are labelled P_d:',len(got),'matches',len(expected))
    payload=json.dumps([[m,[list(w) for w in sorted(W)]] for m,W in got],separators=(',',':')).encode()
    h=hashlib.sha256(payload).hexdigest()
    print('c3_equality_payload_sha256',h)
    cert={'N':N,'unresolved_parsed':len(shapes),'equality_Pd_count':len(got),'strict_matching_certificates':len(pos),
          'equality_m_counts':dict(sorted(Counter(m for m,_ in eq).items())),'c3_equality_payload_sha256':h,
          'note':'Every non-P_d unresolved shape has a directly verified disjoint matching covering >= (m-4)/2+1 vertices; every discarded shape has a direct matching certificate in c3_scan.cpp.'}
    (__import__('pathlib').Path(__file__).resolve().parent/'certificate_c3.json').write_text(json.dumps(cert,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    main(sys.argv[1], int(sys.argv[2]))
