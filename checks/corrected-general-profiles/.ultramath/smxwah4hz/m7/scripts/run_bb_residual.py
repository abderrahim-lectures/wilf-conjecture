import sys, json, time
sys.path.insert(0,'scripts')
import bb_test, bb_best
from fractions import Fraction as F
from multiprocessing import Pool

def work(case):
    p,ls,ms,op=case
    p=tuple(p); lam=F(ls); mu=F(ms); op=bool(op)
    t0=time.time()
    try:
        m=bb_test.make(p,lam,mu,op)
        r=bb_best.bb_best(m,maxnodes=3000)
    except Exception as e:
        r=('ERR',repr(e))
    return (p,ls,ms,op,r,time.time()-t0)

if __name__=='__main__':
    data=json.load(open('certs/residual_strong.json'))
    # data is list of [val,p,lam,mu,op,N]
    cases=[]
    seen=set()
    for rec in data:
        val,p,ls,ms,op,N=rec
        key=(tuple(p),ls,ms,bool(op))
        if key not in seen:
            seen.add(key); cases.append((p,ls,ms,op))
    print('cases',len(cases),flush=True)
    with Pool(4) as pool:
        for res in pool.imap_unordered(work,cases):
            print(res,flush=True)
