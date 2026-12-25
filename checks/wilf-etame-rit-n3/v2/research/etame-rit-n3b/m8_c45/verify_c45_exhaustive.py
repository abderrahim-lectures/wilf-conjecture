#!/usr/bin/env python3
"""Exact exhaustive verification that every 3-variable divset X with |X_1|=3
and c=4 or c=5 maximal monomials of size |X|<=MAXM satisfies injection-free RIT:
    4 vm(G(X)) >= 2(|X|-4)  <=>  2 vm(G(X)) >= m-4.
For each shape we either exhibit and directly verify a vertex-disjoint matching
(loops + true edges) covering >= ceil((m-4)/2) vertices, or compute the exact vm
by integer max-weight matching (networkx) and verify the returned matching too.
All arithmetic is exact integer arithmetic.
"""
import sys, time, hashlib, json
from collections import Counter, defaultdict
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
import networkx as nx

MAXM = int(sys.argv[1]) if len(sys.argv)>1 else 24

def cert_from_greedy(X):
    V, loops, edges = R.graph_data(X)
    E2=[]; E1=[]
    for u,v in edges:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt==2: E2.append((u,v))
        elif wt==1: E1.append((u,v))
    # deterministic sort
    E2.sort(); E1.sort()
    used=set(); chosen=[]
    for u,v in E2:
        if u not in used and v not in used:
            used.add(u); used.add(v); chosen.append((u,v))
    for u,v in E1:
        if u not in used and v not in used:
            used.add(u); used.add(v); chosen.append((u,v))
    loops_used = loops - used
    covered = len(loops) + sum((0 if u in loops else 1)+(0 if v in loops else 1) for u,v in chosen)
    return covered, chosen, loops_used

def cert_from_exact(X):
    V, loops, edges = R.graph_data(X)
    G=nx.Graph(); G.add_nodes_from(V)
    for u,v in edges:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt>0: G.add_edge(u,v,weight=wt)
    M = nx.max_weight_matching(G,maxcardinality=False) if G.number_of_edges() else set()
    chosen=list(M); used=set()
    for u,v in chosen: used.add(u); used.add(v)
    loops_used=loops-used
    covered=len(loops)+sum((0 if u in loops else 1)+(0 if v in loops else 1) for u,v in chosen)
    return covered, chosen, loops_used

def main():
    t0=time.time()
    counts=Counter(); amb=Counter(); mincert=defaultdict(lambda:10**9); worst={}
    minExactMargin=defaultdict(lambda:10**9); exactWorst={}; exact_tight=0
    exact_margin_by_c=Counter()
    for seq in R.gen_3d_downsets_max_size(MAXM):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=tuple(sorted(R.corners_of(X))); c=len(cs)
        if c not in (4,5): continue
        counts[(m,c)]+=1
        V,L,E=R.graph_data(X); nV=len(V)
        assert nV==m-1-c
        need=(m-4+1)//2
        cov,chosen,lu=cert_from_greedy(X)
        assert cov == R.verify_matching_certificate(X, chosen, lu)
        if cov < need:
            amb[c]+=1
            cov,chosen,lu=cert_from_exact(X)
            assert cov == R.verify_matching_certificate(X, chosen, lu)
            # exact vm margin tracked for these; for non-amb greedy already >=need
        # slope 2*cov-(m-4) for certified lower bound
        sl=2*cov-(m-4)
        if sl<mincert[c]:
            mincert[c]=sl; worst[c]=(m,seq,c,nV,len(L),cov,sl)
        # if exact fallback used, margin exact; otherwise only lower bound
        assert cov>=need, (m,seq,c,cov,need)
        # track exact minimum margin only when greedy ambiguous? We'll separately derive exact from near data
    print('ELAPSED %.2fs'%(time.time()-t0))
    print('TOTAL_COUNTS', sum(counts.values()))
    print('AMBIGUOUS_GREEDY', dict(amb))
    for c in (4,5):
        print(f'c={c} count={sum(v for (m,cc),v in counts.items() if cc==c)} min_certified_slack={mincert[c]} worst={worst[c]}')
    print('COUNTS_BY_M_C')
    for (m,c),v in sorted(counts.items()): print(m,c,v)
    # canonical sha256 of counts
    cj=json.dumps([[m,c,counts[(m,c)]] for m,c in sorted(counts)],separators=(',',':'))
    h=hashlib.sha256(cj.encode()).hexdigest()
    print('COUNTS_SHA256',h)
    if MAXM==23:
        assert sum(v for (m,cc),v in counts.items() if cc==4)==154915
        assert sum(v for (m,cc),v in counts.items() if cc==5)==267204
        assert sum(counts.values())==422119
        assert h=='0984ea7ae3e4c8c6c619cb7b8b8d648aa9014eba209d0cab539b413ad22e642f'
        assert mincert[4]>=0 and mincert[5]>=0
    print('VERIFIER_ASSERTIONS_OK')

if __name__=='__main__': main()
