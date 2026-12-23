import sys,os,json,time
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-5/depth27_full')
import verify_certs as V

def work(args):
    q, rec = args
    p=tuple(rec['p']); n=sum(p)
    out=[]
    if rec['mode']=='free':
        model=V.build_free_independent(p,q); N=model['N']; c=model['c']
        touched={k:0 for k,_ in rec['y']} if False else None
        touched=set(ri for ri,num in rec['y']) if False else None
        # touched vars from y rows
        tset=set()
        for ri,num in rec['y']:
            d,ub=model['rows'][ri]
            for k in d: tset.add(k)
        badc=[k for k in range(N) if c[k]<0 and k not in tset]
        return (rec['mode'],tuple(p),rec.get('lam'),rec.get('mu'),rec.get('op'),len(badc), badc[:3], [c[k] for k in badc[:3]])
    else:
        lam=F(rec['lam']); mu=F(rec['mu']); op=bool(rec['op'])
        model=V.build_cell_independent(p,lam,mu,op,q); N=model['N']; c=model['c']
        tset=set()
        for ri,num,den in rec['y']:
            d,ub=model['rows'][ri]
            for k in d: tset.add(k)
        badc=[k for k in range(N) if c[k]<0 and k not in tset]
        return (rec['mode'],tuple(p),rec.get('lam'),rec.get('mu'),rec.get('op'),len(badc), badc[:3], [str(c[k]) for k in badc[:3]])

if __name__=='__main__':
    q=27; recs=[json.loads(l) for l in open('/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-5/depth27_full/certs/q27_residual.jsonl')]
    t=time.time(); bad=[]; tot=0; totbad=0
    with Pool(4) as pool:
        for res in pool.imap_unordered(work, [(q,r) for r in recs], chunksize=8):
            tot+=1
            if res[5]>0:
                bad.append(res); totbad+=res[5]
    print('records',tot,'records with untouched neg-c vars',len(bad),'total such vars',totbad,'time',time.time()-t)
    for x in bad[:10]: print(' BAD',x)
