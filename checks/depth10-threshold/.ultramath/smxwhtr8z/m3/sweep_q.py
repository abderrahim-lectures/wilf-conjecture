import sys, time
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0, REPO+'/research/wilf-completion/m8')
sys.path.insert(0, REPO+'/.ultramath/smxwagqtv/m5')
import verify_tables as vt
import verify_theorem as vth
from collections import Counter

def sweep(q, Dlist, mmin=20, verbose=True):
    failures=[]
    for D in Dlist:
        t=time.time()
        stats=vth.part_stats(q,D)
        P0=max((Pany for h,Ppos,Pany,p in stats), default=0)
        mcrit=max(3,(P0*(q+D)+D-1)//D)
        for m in range(mmin, mcrit):
            floor=(m*D)//(q+D)
            cand=[]
            for h,Ppos,Pany,p in stats:
                if h>m-2: continue
                if min(Pany,Ppos+m-1-h)<=floor: continue
                v=vth.match_bound_partition(p,q,m)
                if v>floor:
                    cand.append((v,p))
            if cand:
                cand.sort(reverse=True)
                failures.append((D,m,floor,cand))
                print('FAIL q=%d D=%d m=%d floor=%d nfail=%d top=%s'%(q,D,m,floor,len(cand),cand[0]),flush=True)
        if verbose:
            print('done q=%d D=%d #parts=%d P0=%d mcrit=%d t=%.1f'%(q,D,len(stats),P0,mcrit,time.time()-t),flush=True)
    return failures

if __name__=='__main__':
    q=int(sys.argv[1]); Dmax=int(sys.argv[2]) if len(sys.argv)>2 else 2*q-1
    mmin=int(sys.argv[3]) if len(sys.argv)>3 else 20
    sweep(q,range(1,Dmax+1),mmin)
