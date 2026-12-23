import json,sys,time,hashlib,os
sys.path.insert(0,'.')
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/scripts')
import exact_indz as ei, typewindow as tw
from fractions import Fraction as F
base='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/'
rem=json.load(open(base+'certs/remaining_open_after_m8.json'))
remmap={(r['q'],r['n'],tuple(r['p'])):r for r in rem}
jobs=[
 (7,4,(2,2,0,0,0,0),'cellfree'),
 (7,5,(2,3,0,0,0,0),'cellfree'),
 (10,4,(1,2,1,0,0,0,0,0,0),'cellfree'),
 (10,4,(2,1,1,0,0,0,0,0,0),'cellfree'),
 (10,5,(1,3,1,0,0,0,0,0,0),'cellfree'),
 (10,5,(2,2,1,0,0,0,0,0,0),'cellfree'),
 (8,4,(3,1,0,0,0,0,0),'cellwise'),
 (8,5,(3,2,0,0,0,0,0),'cellwise'),
 (8,5,(4,1,0,0,0,0,0),'cellwise'),
]
outdir='../certs_extra'; manifest=[]
for q,n,p,mode in jobs:
    r=remmap[(q,n,p)]; H=r['H']
    tag=f"indz_q{q}_n{n}_"+'_'.join(map(str,p))
    fn=os.path.join(outdir,tag+'.json')
    if os.path.exists(fn):
        manifest.append({'tag':tag,'file':os.path.basename(fn)}); continue
    t0=time.time(); recs=[]; worst=None
    if mode=='cellfree':
        rec,lb=ei.make_cert_indz(r,cellfree=True)
        if not lb>H-1: raise RuntimeError(('cf not pass',tag,lb,H))
        recs.append(rec); worst=lb
    else:
        for lam,mu,opf in tw.cells(q):
            rec,lb=ei.make_cert_indz(r,cellfree=False,lam=lam,mu=mu,is_open=opf)
            if not lb>H-1: raise RuntimeError(('cell fail',tag,str(lam),str(mu),opf,lb,H))
            recs.append(rec)
            if worst is None or lb<worst: worst=lb
    out=dict(q=q,n=n,p=p,H=H,model='indz',mode=mode,shadow=None,cells=len(recs),
             worst_lb=[worst.numerator,worst.denominator],certs=recs)
    json.dump(out,open(fn,'w'))
    sha=hashlib.sha256(open(fn,'rb').read()).hexdigest()
    print(tag,mode,'cells',len(recs),'worst',worst,'>H-1',worst>H-1,'t',round(time.time()-t0,1),'sha',sha[:12],flush=True)
    manifest.append({'tag':tag,'file':os.path.basename(fn)})
json.dump(manifest,open(os.path.join(outdir,'manifest_extra.json'),'w'),indent=1)
print('done',len(manifest))
