import json,sys,time,hashlib,os
sys.path.insert(0,'.')
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/scripts')
import auglp as au, exact_certs2 as ec, typewindow as tw
from fractions import Fraction as F
base='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/'
rem=json.load(open(base+'certs/remaining_open_after_m8.json'))
cf=json.load(open('aug_cellfree_results.json'))
cs={ (x['q'],x['n'],tuple(x['p'])):x for x in [json.loads(l) for l in open('cellscan_results.jsonl')]}
css={ (x['q'],x['n'],tuple(x['p'])):x for x in [json.loads(l) for l in open('cellscan_shadow_results.jsonl')]}
# determine source per profile
jobs=[]
for r in rem:
    k=(r['q'],r['n'],tuple(r['p']))
    cfv=[x for x in cf if (x['q'],x['n'],tuple(x['p']))==k]
    cfok=cfv[0]['ok'] if cfv else False
    if cfok:
        jobs.append((r,'cellfree',False,cfv[0]['val']))
    elif cs.get(k,{}).get('ok',False):
        jobs.append((r,'cellwise',False,cs[k]['best']))
    elif css.get(k,{}).get('ok',False):
        jobs.append((r,'cellwise',True,css[k]['best']))
print('jobs',len(jobs))
outdir='../certs'
manifest=[]
for idx,(r,mode,shadow,floatval) in enumerate(jobs):
    q=r['q']; p=r['p']; H=r['H']; n=r['n']
    tag=f"q{q}_n{n}_"+'_'.join(map(str,p))
    fn=os.path.join(outdir,f'{tag}.json')
    if os.path.exists(fn):
        manifest.append((tag,fn)); continue
    t0=time.time()
    recs=[]; worst=None
    if mode=='cellfree':
        rec,lb=ec.make_cert(r,cellfree=True,shadow=shadow,moment=True)
        assert lb>H-1,(tag,lb)
        recs.append(rec); worst=lb
    else:
        cells=tw.cells(q)
        for lam,mu,opf in cells:
            rec,lb=ec.make_cert(r,cellfree=False,lam=lam,mu=mu,is_open=opf,shadow=shadow,moment=True)
            assert lb>H-1,(tag,str(lam),str(mu),opf,lb,H)
            recs.append(rec)
            if worst is None or lb<worst: worst=lb
    out=dict(q=q,n=n,p=p,H=H,mode=mode,shadow=shadow,cells=len(recs),
             worst_lb=[worst.numerator,worst.denominator],certs=recs)
    json.dump(out,open(fn,'w'))
    sha=hashlib.sha256(open(fn,'rb').read()).hexdigest()
    print(idx,tag,mode,'shadow',shadow,'cells',len(recs),'worst',worst,'>H-1',worst>H-1,'sha',sha[:16],'t',round(time.time()-t0,1),flush=True)
    manifest.append((tag,fn))
json.dump([{'tag':t,'file':f} for t,f in manifest],open(os.path.join(outdir,'manifest_closed.json'),'w'),indent=1)
print('done',len(manifest))
