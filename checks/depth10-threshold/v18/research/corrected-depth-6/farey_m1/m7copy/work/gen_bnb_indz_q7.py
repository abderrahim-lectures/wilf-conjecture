import json,sys,time,os,hashlib
sys.path.insert(0,'.')
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/scripts')
import indz_lp as iz, exact_indz as ei, bnb_exact as bx, typewindow as tw
from fractions import Fraction as F
base='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/'
rem=json.load(open(base+'certs/remaining_open_after_m8.json'))
remmap={(r['q'],r['n'],tuple(r['p'])):r for r in rem}
jobs=[(7,4,(1,3,0,0,0,0)),(7,5,(1,4,0,0,0,0))]
outdir='../certs_extra'
for q,n,p in jobs:
    r=remmap[(q,n,p)]; H=r['H']
    tag=f"bnb_indz_q{q}_n{n}_"+'_'.join(map(str,p))
    fn=os.path.join(outdir,tag+'.json')
    if os.path.exists(fn): print('exists',tag); continue
    t0=time.time(); cells=tw.cells(q); cellrecs=[]; ok=True
    for ci,(lam,mu,opf) in enumerate(cells):
        base=iz.build_indz(p,q,lam=lam,mu=mu,cellfree=False)
        nm=ei.to_nonneg_indz(base)
        tree,stats=bx.bnb_cert(nm,H,maxnodes=800,int_names=('z','b'))
        if tree is None:
            print('FAIL',tag,ci,stats); ok=False; break
        cnt=bx.verify_tree(nm,tree,H,int_names=('z','b'))
        cellrecs.append(dict(lam=[lam.numerator,lam.denominator],mu=[mu.numerator,mu.denominator],is_open=opf,tree=tree,stats=stats))
        print(tag,'cell',ci,'/',len(cells),'nodes',stats['nodes'],'t',round(time.time()-t0,1),flush=True)
    if ok:
        out=dict(q=q,n=n,p=list(p),H=H,model='indz_bnb',cells=len(cellrecs),cellrecs=cellrecs)
        json.dump(out,open(fn,'w'))
        print('DONE',tag,'time',round(time.time()-t0,1),'sha',hashlib.sha256(open(fn,'rb').read()).hexdigest()[:12],flush=True)
