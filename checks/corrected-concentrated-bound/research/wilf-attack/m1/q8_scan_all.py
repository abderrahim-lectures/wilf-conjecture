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
    hard=[]; fails=[]; worst=(1e9,None); ncases=0
    for lam,mu,op in CELLS:
        ncases+=1
        m0=build_model(p,lam,mu,op,False)
        lb0,res=solve(m0)
        if lb0 is not None and lb0>=-1:
            val=lb0; kind='lp'
        else:
            m1=build_model(p,lam,mu,op,True)
            lb,nodes,best=branch_solve(m1,target=-1.0,maxnodes=3000)
            kind='C'
            if lb is None:
                fails.append((n,p,str(lam),str(mu),op,lb0,nodes))
                val=-1e9
            else:
                val=lb
                hard.append((n,p,str(lam),str(mu),op,lb0,lb,nodes))
        if val<worst[0]: worst=(val,(n,p,str(lam),str(mu),op,lb0,kind))
    return ncases,worst,hard,fails

if __name__=='__main__':
    ns=[int(x) for x in sys.argv[1:]] or [3,4,5,6,7,8]
    tasks=[]
    for n in ns:
        for p in profiles(n): tasks.append((n,p))
    print("tasks",len(tasks),flush=True)
    t0=time.time(); tot=0; allhard=[]; allfails=[]; worst=(1e9,None)
    with Pool(4) as pool:
        for k,res in enumerate(pool.imap_unordered(work,tasks,chunksize=4)):
            ncases,w,h,f=res; tot+=ncases; allhard+=h; allfails+=f
            if w[0]<worst[0]: worst=w; print("new worst",worst,flush=True)
            if k%200==0: print("done",k,"/",len(tasks),"time",round(time.time()-t0,1),"hard",len(allhard),"fails",len(allfails),flush=True)
    print("FINAL cases",tot,"worst",worst,"hard",len(allhard),"fails",len(allfails),"time",time.time()-t0,flush=True)
    json.dump({'worst':str(worst[0]),'hard':[(a,b,str(c),str(d),e,f,str(g),h) for a,b,c,d,e,f,g,h in allhard],'fails':[(a,b,str(c),str(d),e,f,g) for a,b,c,d,e,f,g in allfails]},open('q8_scan_result.json','w'))
