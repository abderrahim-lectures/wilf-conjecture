#!/usr/bin/env python3
"""Load Delta=43 hits and residual (idx,rho) calls; basic counts."""
import sys, os, json, pickle, time
from collections import Counter, defaultdict
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
M2=REPO+'/.ultramath/smxym6ggh/m2'
sys.path.insert(0, M2)
import scan_pq1_hits as sph

def load_all(delta=43):
    cnt,hits=sph.partition_hits(9,delta)
    alive=pickle.load(open(M2+f'/work/delta{delta}_afterAK.pkl','rb'))
    return cnt,hits,alive

if __name__=='__main__':
    t0=time.time()
    cnt,hits,alive=load_all()
    print('partitions',cnt,'hits',len(hits),'alive calls',len(alive),'scan time',round(time.time()-t0,2))
    byhit=Counter(i for i,r in alive)
    print('alive hits',len(byhit),'calls/hit min,max',min(byhit.values()),max(byhit.values()))
    print('calls per m top',Counter(hits[i]['m'] for i in byhit).most_common(10))
    # verify alive calls are subset of B/K/A survivors by recomputing B/K/A from cache quickly? later
    pickle.dump((cnt,hits,alive),open('work/delta43_hits_alive.pkl','wb'))
