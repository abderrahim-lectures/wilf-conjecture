#!/usr/bin/env python3
"""Verify the saved exact near-boundary data for c=4,5 shapes of size <=22.

Data file near_c45.json was produced by collect_near_c45.py: it contains every
c=4,5 shape of size <=22 for which a deterministic greedy matching certificate
gives slack 2*cover-(V+c-3) <= 1 (and also some with exact slack 2), together
with the exact vm computed by networkx integer max-weight matching.  Any shape
not in the file has greedy slack >= 2, hence exact slack >= 2 (hence is
strictly tamer than the boundary).  Therefore the file is complete for the
minimum-margin and equality records asserted below.
"""
import sys, json, hashlib, itertools, time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
import networkx as nx

NEAR_SHA='a8441ae3bd0a6c28e08bd51884d8c083dd1cd69aada827aa190b4a78d41b3591'
TIGHT_SHA='0f061d5c535843125d8fe46706d989f3c6dd6c5f62ced7909907a0512664749e'

def exact_vm_with_cert(X):
    V, loops, edges = R.graph_data(X)
    G=nx.Graph(); G.add_nodes_from(V)
    for u,v in edges:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt>0: G.add_edge(u,v,weight=wt)
    M=nx.max_weight_matching(G,maxcardinality=False) if G.number_of_edges() else set()
    chosen=list(M); used=set()
    for u,v in chosen: used.add(u); used.add(v)
    loops_used=loops-used
    cov=R.verify_matching_certificate(X, chosen, loops_used)
    val=len(loops)+sum((0 if u in loops else 1)+(0 if v in loops else 1) for u,v in chosen)
    assert cov==val
    return val

def main():
    t0=time.time()
    raw=open('near_c45.json','rb').read()
    assert hashlib.sha256(raw).hexdigest()==NEAR_SHA
    d=json.loads(raw)
    assert len(d)==1705
    # canonical orbits
    orb={}
    for r in d:
        X=frozenset(tuple(u) for u in R.shape_from_seq([tuple(p) for p in r['seq']]))
        assert len(X)==r['m'] and R.n1_of(X)==3
        cs=tuple(sorted(R.corners_of(X))); c=len(cs)
        assert c==r['c'] and tuple(map(tuple,r['corners']))==cs
        V,L,E=R.graph_data(X)
        assert len(V)==r['V'] and len(L)==r['loops']
        key=R.canonical_perm(X)
        rec=(r['c'],r['m'],r['V'],r['loops'],r['vm'],r['slack'])
        if key in orb:
            assert orb[key][0]==rec, (orb[key][0],rec)
        else:
            orb[key]=(rec,X)
    # verify exact vm on one representative per orbit
    seen=Vvars={}
    for key,(rec,X) in orb.items():
        c,m,nV,nL,vm,slack=rec
        ex=exact_vm_with_cert(X)
        assert ex==vm, (m,c,vm,ex)
        # coordinator hardening: exact subset-DP confirmation (all V<=17 here)
        assert nV<=17 and R.vm_subset_dp(X)==vm, ('DP mismatch',m,c,nV,vm)
        assert 2*vm-(nV+c-3)==slack
    print('verified exact matching numbers on %d canonical orbits / %d records'%(len(orb),len(d)))
    for c in (4,5):
        recs=[r for r in d if r['c']==c]
        min_slack=min(r['slack'] for r in recs)
        min2=min(2*r['vm']-r['V'] for r in recs)
        print('c=%d records=%d min_exact_slack=%d min(2vm-V)=%d'%(c,len(recs),min_slack,min2))
        assert min_slack==(1 if c==4 else 0)
        assert min2==2
        # tight records: 2vm=V+2
        tight=[r for r in recs if 2*r['vm']-r['V']==2]
        canons=set()
        for r in tight:
            cs=r['corners']
            canons.add(min(tuple(sorted(tuple(w[p[i]] for i in range(3)) for w in cs)) for p in itertools.permutations(range(3))))
        print('  tight_2vm=V+2 records=%d canonical_corner_types=%d'%(len(tight),len(canons)))
        assert len(tight)==(159 if c==4 else 78)
        assert len(canons)==(30 if c==4 else 13)
    raw2=open('tight_c45_canon.json','rb').read()
    assert hashlib.sha256(raw2).hexdigest()==TIGHT_SHA
    print('near and tight data hashes verified; elapsed %.2fs'%(time.time()-t0))
if __name__=='__main__': main()
