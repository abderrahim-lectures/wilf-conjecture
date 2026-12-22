#!/usr/bin/env python3
import sys,json,time,argparse
from multiprocessing import Pool
sys.path.insert(0,'.')
from scan_bad_cells import one

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('q',type=int); ap.add_argument('inp'); ap.add_argument('--procs',type=int,default=4)
    a=ap.parse_args()
    profs=[tuple(p) for p in json.load(open(a.inp))]
    t0=time.time(); allbad=0; mn=(1e99,None)
    with Pool(a.procs) as pool:
        for p,v,arg,bad in pool.imap_unordered(one,[(a.q,p) for p in profs],chunksize=1):
            allbad+=len(bad)
            if v is not None and v<mn[0]: mn=(v,p,arg)
            if bad: print('CELLBAD',p,bad[:5],flush=True)
    print('q',a.q,'profiles',len(profs),'cellbad',allbad,'min',mn,'time %.1f'%(time.time()-t0))
if __name__=='__main__': main()
