#!/usr/bin/env python3
"""Deterministic cheap-first processing-order files within each idx%N shard.
Shard membership remains canonical case index mod N. Only processing order changes.
Heuristic priority (exact integer tuple, empirical cheap-first from accepted K12 data):
  dmax bucket: 0-3 -> 0, 4-6 -> 1, 7-9 -> 2, >=10 -> 3
  nallow prio: >20 -> 0, 11-20 -> 1, 6-10 -> 2, <=1 -> 3, 3-5 -> 4, ==2 -> 5
  then (tau, nallow, canonical_idx) ascending.
"""
import argparse,hashlib,os,sys
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.abspath(os.path.join(HERE,'..'))
K=13
def prio(na,dmax):
    if dmax<=3: db=0
    elif dmax<=6: db=1
    elif dmax<=9: db=2
    else: db=3
    if na>20: np=0
    elif na>=11: np=1
    elif na>=6: np=2
    elif na<=1: np=3
    elif na>=3: np=4
    else: np=5
    return (db,np)
def main():
    ap=argparse.ArgumentParser(); ap.add_argument('kind',choices=['forced','nonforced'])
    ap.add_argument('--num-shards',type=int,default=64); args=ap.parse_args()
    kind=args.kind; N=args.num_shards
    outdir=os.path.join(PKG,'work',f'proc_{kind}_{N}'); os.makedirs(outdir,exist_ok=True)
    buckets=[[] for _ in range(N)]
    cf=os.path.join(PKG,'data',f'k13_{kind}_cases_search.txt')
    for idx,ln in enumerate(open(cf)):
        p=ln.split()
        if not p: continue
        a2,a3,a4,de,rho,p4,dmax,na=map(int,p[1:])
        m=K+1+a2+a3+a4+p4; tau=m-rho
        db,np=prio(na,dmax)
        buckets[idx%N].append(((db,np,tau,na,idx),ln.rstrip('\n')))
    for s in range(N):
        rows=sorted(buckets[s])
        fn=os.path.join(outdir,f'proc_{s:02d}_of_{N}.txt')
        with open(fn,'w') as f:
            for _,ln in rows: f.write(ln+'\n')
    print('PROC_OK',kind,'N',N,'counts',[len(b) for b in buckets[:4]])
if __name__=='__main__': sys.exit(main())
