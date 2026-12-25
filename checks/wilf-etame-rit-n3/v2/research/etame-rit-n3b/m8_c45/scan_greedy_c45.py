#!/usr/bin/env python3
"""Exhaustive scan of c=4,5 shapes up to maxm with direct box-complement greedy certificate.
Exact integer arithmetic only."""
import sys,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
from collections import Counter,defaultdict

def box_greedy_cert(X, corners):
    """Greedy weighted matching on all true edges of G(X); returns (coverage formula, verified matching coverage)."""
    V, loops, edges = R.graph_data(X)
    E2=[]; E1=[]
    for u,v in sorted(edges):
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt==2: E2.append((u,v))
        elif wt==1: E1.append((u,v))
    used=set(); extra=0; chosen=[]
    for u,v in E2:
        if u not in used and v not in used:
            used.add(u); used.add(v); extra+=2; chosen.append((u,v))
    for u,v in E1:
        if u not in used and v not in used:
            used.add(u); used.add(v); extra+=1; chosen.append((u,v))
    covered = len(loops)+extra
    for u in loops:
        assert (2*u[0],2*u[1],2*u[2]) in X
    loops_used = loops - used
    cov = R.verify_matching_certificate(X, chosen, loops_used)
    return covered, cov

def main(maxm):
    t0=time.time()
    stats=Counter(); minslack=defaultdict(lambda:10**9); worst={}; hist=defaultdict(Counter)
    for seq in R.gen_3d_downsets_max_size(maxm):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=tuple(sorted(R.corners_of(X))); c=len(cs)
        if c not in (4,5): continue
        stats[(m,c)]+=1
        V,L,E=R.graph_data(X); nV=len(V)
        assert nV==m-1-c
        covered,cov = box_greedy_cert(X,cs)
        assert covered==cov
        # RIT threshold: 4*covered >= 2*(m-4) <=> 2*covered >= m-4
        slack = 2*covered - (m-4)
        hist[c][slack]+=1
        if slack<minslack[c]:
            minslack[c]=slack; worst[c]=(m,seq,c,nV,len(L),covered,slack)
    print('elapsed %.2fs'%(time.time()-t0))
    for c in (4,5):
        print('c=%d total=%d min 2*certified-(m-4)=%d worst=%s'%(c,sum(v for (m,cc),v in stats.items() if cc==c),minslack[c],worst[c]))
        print('  slack histogram low:',sorted(hist[c].items())[:10])
    print('counts by m,c:')
    for key in sorted(stats): print('  m=%d c=%d %d'%(key[0],key[1],stats[key]))
if __name__=='__main__': main(int(sys.argv[1]) if len(sys.argv)>1 else 22)
