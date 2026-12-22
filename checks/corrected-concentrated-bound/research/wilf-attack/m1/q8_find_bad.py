from q8_conc_lp import build_model, solve, cell_list, branch_solve
from multiprocessing import Pool
import time,sys,json

def profiles(n):
    def rec(pos,rem,cur):
        if pos==7:
            if rem==0: yield tuple(cur)
            return
        lo=1 if pos==0 else 0
        for v in range(lo,rem+1):
            yield from rec(pos+1,rem-v,cur+[v])
    yield from rec(0,n,[])
CELLS=cell_list()
def work(args):
    n,p=args
    bad=[]; hard=[]
    for lam,mu,op in CELLS:
        m0=build_model(p,lam,mu,op,False)
        lb0,res=solve(m0)
        if lb0 is not None and lb0>=-1:
            lb=lb0; kind='lp'
        else:
            m1=build_model(p,lam,mu,op,True)
            lb,nodes,best=branch_solve(m1,target=-1.0,maxnodes=5000)
            kind='C'
            hard.append((p,str(lam),str(mu),op,lb0,lb,nodes))
            if lb is None: lb=-1e9
        if lb < -1+1e-9:
            bad.append((n,p,str(lam),str(mu),op,lb0,lb,kind))
    return bad,hard

if __name__=='__main__':
    ns=[int(x) for x in sys.argv[1:]] or [3,4,5]
    tasks=[(n,p) for n in ns for p in profiles(n)]
    t0=time.time(); allbad=[]; allhard=[]
    with Pool(4) as pool:
        for k,(b,h) in enumerate(pool.imap_unordered(work,tasks,chunksize=2)):
            allbad+=b; allhard+=h
    print("cases scanned",len(tasks)*36,"bad",len(allbad),"hard",len(allhard),"time",time.time()-t0)
    for x in sorted(allbad,key=lambda z:z[6])[:100]: print("BAD",x)
    json.dump(allbad,open('q8_bad_%s.json'%('_'.join(map(str,ns))),'w'),default=str)
