import sys, json, time
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0,'.ultramath/smxwah4hz/m8/scripts')
from model_tight import build_tight
import bb_tight as BT

def work(b):
    p=tuple(b['p']); lam=F(b['lam']); mu=F(b['mu']); op=bool(b['op'])
    m=build_tight(p,lam,mu,op,maxk=2)
    t0=time.time()
    r=BT.bb(m,maxnodes=1000,verbose=False,strongtop=8)
    return (p,b['lam'],b['mu'],b['op'],r,time.time()-t0)

if __name__=='__main__':
    data=json.load(open('.ultramath/smxw5r45s/m1/certs/q9_scan_conflict.json'))['bad']
    t0=time.time()
    with Pool(4) as pool:
        res=pool.map(work,data,chunksize=1)
    ok=sum(1 for z in res if z[4][0]=='OK')
    print('TOTAL',len(res),'OK',ok,'time',time.time()-t0,flush=True)
    mx=max((z[4][1],z[:4]) for z in res if z[4][0]=='OK')
    print('maxnodes',mx)
    fails=[z for z in res if z[4][0]!='OK']
    print('FAILS',len(fails))
    for z in fails: print('FAIL',z)
    mn=min((z[4][3] if z[4][3] is not None else 999,z[:4]) for z in res if z[4][0]=='OK')
    print('min leaf bound',mn)
    json.dump([dict(p=list(z[0]),lam=z[1],mu=z[2],op=int(z[3]),kind=z[4][0],nodes=z[4][1],leaves=z[4][2],lb=str(z[4][3]),time=z[5]) for z in res], open('.ultramath/smxwah4hz/m8/certs/test_all_bad.json','w'))
