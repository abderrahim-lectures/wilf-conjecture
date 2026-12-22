#!/usr/bin/env python3
import sys,json,time,argparse
from multiprocessing import Pool
sys.path.insert(0,'.')
from capscan import profiles_p0, capsums, one

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('q',type=int); ap.add_argument('nlo',type=int); ap.add_argument('nhi',type=int)
    ap.add_argument('--procs',type=int,default=4); ap.add_argument('--out',required=True)
    a=ap.parse_args()
    tasks=[]
    for n in range(a.nlo,a.nhi+1):
        for p in profiles_p0(n,a.q): tasks.append((a.q,n,p))
    t0=time.time(); neg=[]; cnt=0
    with Pool(a.procs) as pool:
        for D,p,cq,cqm1 in pool.imap_unordered(one,tasks,chunksize=128):
            cnt+=1
            if D<0: neg.append([D,list(p),cq,cqm1])
    with open(a.out,'w') as f: json.dump(neg,f)
    print('q',a.q,'n',a.nlo,a.nhi,'total',cnt,'Dneg',len(neg),'time %.1f'%(time.time()-t0))
if __name__=='__main__': main()
