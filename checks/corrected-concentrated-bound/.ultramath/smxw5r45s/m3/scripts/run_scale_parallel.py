import sys, time, multiprocessing as mp
sys.path.insert(0,'scripts')
from lp_q8_general import *

def work(args):
    n,p=args
    out=[]
    for lam,mu,op in cell_list(8):
        m=build_model(8,n,p,lam,mu,op,use_scale=True)
        res=solve(m)
        if not res.success:
            out.append(('FAIL',p,str(lam),str(mu),op,res.message)); continue
        val=m['const']+res.fun
        if val < -1e-6:
            out.append((val,p,str(lam),str(mu),op))
    return out

if __name__=='__main__':
    n=int(sys.argv[1])
    profs=list(profiles(n,8,pq_zero=True))
    t0=time.time()
    neg=[]
    with mp.Pool(4) as pool:
        for i,res in enumerate(pool.imap_unordered(work, [(n,p) for p in profs], chunksize=4)):
            neg.extend(res)
            if (i+1)%50==0:
                print('progress',i+1,'/',len(profs),'neg',len(neg),'time',round(time.time()-t0,1),flush=True)
    neg.sort(key=lambda x: x[0] if isinstance(x[0],float) else 0)
    print(f'n={n} profiles={len(profs)} neg={len(neg)} time={time.time()-t0:.1f}')
    for x in neg[:30]: print('NEG',x)
