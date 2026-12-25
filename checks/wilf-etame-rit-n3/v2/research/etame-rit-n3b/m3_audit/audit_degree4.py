#!/usr/bin/env python3
"""Independent audit of the degree<=4 census and RIT_m wall.
Enumerates all downsets contained in the degree-<=4 simplex from slice profiles,
classifies wild shapes exactly (greedy matching certificates + exact integer
max-weight matching via networkx, certificate re-verified), reduces wild shapes
to S3 coordinate orbits, and batch-checks with a compiled C exact search that
no wild shape admits a residue injection at any modulus in
[|X|, |X|+ceil(-margin/vm)-1] (which certifies RIT_m for all m>=|X|).
"""
import os, sys, time, subprocess, itertools
from collections import Counter, defaultdict
import networkx as nx
import audit_core as A

HERE = os.path.dirname(os.path.abspath(__file__))

def slices_for(D):
    maxes = [max(0, D - i + 1) for i in range(5)]
    res = []
    def rec(i, prev, cur):
        if i == 5:
            res.append(tuple(cur)); return
        for v in range(min(prev, maxes[i]), -1, -1):
            cur.append(v); rec(i+1, v, cur); cur.pop()
    rec(0, 99, [])
    return res

def enum_deg(Dmax):
    opts = [slices_for(Dmax - k) for k in range(Dmax + 1)]
    def rec(k, prev, seq):
        yield seq
        if k == Dmax: return
        for nxt in opts[k+1]:
            if any(nxt) and all(nxt[i] <= prev[i] for i in range(5)):
                yield from rec(k+1, nxt, seq + [nxt])
    for s0 in opts[0]:
        if any(s0):
            yield from rec(0, s0, [s0])

def shape_of_slices(seq):
    X = set()
    for k, sl in enumerate(seq):
        for i, h in enumerate(sl):
            for j in range(h):
                X.add((i, j, k))
    return frozenset(X)

def vm_networkx_exact(X):
    V, loops, edges = A.graph(X)
    G = nx.Graph(); G.add_nodes_from(V)
    for u,v in edges:
        w = (0 if u in loops else 1) + (0 if v in loops else 1)
        if w:
            G.add_edge(u, v, weight=w)
    mw = 0; matching = []
    if G.number_of_edges():
        M = nx.max_weight_matching(G, maxcardinality=False)
        matching = [tuple(e) for e in M]
        mw = sum(G[a][b]['weight'] for a,b in M)
    # verify certificate
    used=set()
    for u,v in matching:
        used.add(u); used.add(v)
    loops_used=[u for u in loops if u not in used]
    cov=A.matching_covered(V, loops, edges, matching, loops_used)
    assert cov == len(loops)+mw
    return len(loops)+mw, cov

def canon_perm(X):
    reps=[]
    for p in itertools.permutations(range(3)):
        reps.append(tuple(sorted(tuple(u[p[i]] for i in range(3)) for u in X)))
    return min(reps)

def main():
    t0=time.time()
    n1cnt=Counter(); total=0; Dpos=0
    wild=[]; wild_by_n1=Counter(); margins=[]
    corners_min=10**9
    vm_cache_calls=0; greedy_ok=0
    canon_wild=set(); canon_n1={}
    for seq in enum_deg(4):
        total += 1
        X = shape_of_slices(seq)
        assert A.is_downset(X)
        m=len(X); n1=A.n_units(X); n1cnt[n1]+=1
        D=m-1-n1
        if D>0: Dpos+=1
        if D==0:
            continue
        covered, matching, loops_used = A.vm_greedy_certificate(X)
        if (n1+1)*covered >= 2*D:
            greedy_ok += 1
            continue
        vm, cov = vm_networkx_exact(X)
        vm_cache_calls += 1
        assert cov == vm >= covered
        margin = (n1+1)*vm - 2*D
        V,loops,edges = A.graph(X)
        if margin < 0:
            wild.append((X,m,n1,D,vm,margin,seq))
            wild_by_n1[n1]+=1
            if n1==3:
                margins.append(margin)
                corners_min=min(corners_min,len(A.corners(X)))
            cp=canon_perm(X)
            canon_wild.add(cp); canon_n1[cp]=n1
    assert total == 161421, total
    assert Dpos == 161413, Dpos
    assert dict(n1cnt) == {0:1,1:12,2:366,3:161042}, dict(n1cnt)
    assert len(wild) == 12521, len(wild)
    assert wild_by_n1 == {2:27, 3:12494}, wild_by_n1
    assert len(canon_wild) == 2241, len(canon_wild)
    canon_by_n1 = Counter(canon_n1.values())
    assert canon_by_n1 == {2:6, 3:2235}, canon_by_n1
    mh = Counter(margins)
    assert dict(mh) == {-2:7130,-4:3387,-6:1400,-8:456,-10:105,-12:15,-14:1}, dict(mh)
    assert corners_min == 6
    print('DEGREE<=4 counts: total',total,'D>0',Dpos,'n1',dict(n1cnt))
    print('wild',len(wild),'by n1',dict(wild_by_n1),'canonical orbits',len(canon_wild),dict(canon_by_n1),'min corners n1=3',corners_min)
    print('greedy-certified tame',greedy_ok,'exact-vm calls',vm_cache_calls,'elapsed %.2fs'%(time.time()-t0))
    # batch C injection check for every wild shape across RIT_m range
    inp = os.path.join(HERE,'deg4_wild_batch.in')
    with open(inp,'w') as f:
        f.write(f"{len(wild)}\n")
        for X,m,n1,D,vm,margin,seq in wild:
            req = (-margin + vm - 1)//vm
            f.write(f"{m} {len(X)} {m} {m+req-1}\n")
            for u in sorted(X):
                f.write(f"{u[0]} {u[1]} {u[2]}\n")
    exe = os.path.join(HERE,'audit_inj_batch')
    res = subprocess.run([exe], stdin=open(inp), capture_output=True, text=True)
    print('C injection batch:', res.stdout.strip(), 'stderr:', res.stderr.strip(), 'exit', res.returncode)
    assert res.returncode == 0, 'INJECTIVE WILD SHAPE FOUND'
    assert 'any_injective=0' in res.stdout
    print('ALL DEGREE<=4 AUDIT CHECKS PASSED elapsed %.2fs' % (time.time()-t0))

if __name__ == '__main__':
    main()
