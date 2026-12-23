import json,sys,time,os,hashlib
sys.path.insert(0,'.')
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/scripts')
import auglp as au, exact_certs2 as ec, bnb_exact as bx, typewindow as tw
from fractions import Fraction as F
base='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/'
rem=json.load(open(base+'certs/remaining_open_after_m8.json'))
remmap={(r['q'],r['n'],tuple(r['p'])):r for r in rem}
jobs=[(7,4,(1,3,0,0,0,0)),(7,5,(1,4,0,0,0,0)),(7,6,(1,5,0,0,0,0))]
outdir='../certs_extra'
for q,n,p in jobs:
    r=remmap[(q,n,p)]; H=r['H']
    tag=f"bnb_q{q}_n{n}_"+'_'.join(map(str,p))
    fn=os.path.join(outdir,tag+'.json')
    if os.path.exists(fn):
        print('exists',tag); continue
    t0=time.time()
    cells=tw.cells(q)
    cellrecs=[]; worst=None; stats_tot=dict(nodes=0,leaves=0,infeas=0,farkas=0)
    ok=True
    for ci,(lam,mu,opf) in enumerate(cells):
        base=au.build_aug(p,q,lam=lam,mu=mu,is_open=opf,cellfree=False,moment=True,shadow='coarse')
        nm=ec.to_nonneg_model(base)
        tree,stats=bx.bnb_cert(nm,H,maxnodes=800)
        if tree is None:
            print('FAIL cell',tag,ci,str(lam),str(mu),opf,stats); ok=False; break
        cnt=bx.verify_tree(nm,tree,H)
        cellrecs.append(dict(lam=[lam.numerator,lam.denominator],mu=[mu.numerator,mu.denominator],is_open=opf,tree=tree,stats=stats))
        for k in ('nodes','leaves'): stats_tot[k]+=stats.get(k,0)
        stats_tot['infeas']+=stats.get('infeas',0)
        print(tag,'cell',ci,'/',len(cells),'nodes',stats['nodes'],'t',round(time.time()-t0,1),flush=True)
    if ok:
        out=dict(q=q,n=n,p=list(p),H=H,model='aug_bnb',cells=len(cellrecs),cellrecs=cellrecs,totals=stats_tot)
        json.dump(out,open(fn,'w'))
        sha=hashlib.sha256(open(fn,'rb').read()).hexdigest()
        print('DONE',tag,'cells',len(cellrecs),'totals',stats_tot,'time',round(time.time()-t0,1),'sha',sha[:12],flush=True)
