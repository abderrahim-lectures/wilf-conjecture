import json, sys, time, os
from fractions import Fraction as F
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0,os.path.join(HERE,'..','m7copy','work'))
sys.path.insert(0,os.path.join(REPO,'research/corrected-depth-4/audit_m8_support_farey/scripts'))
import typewindow as tw, indz_lp as iz, comb_lp as cl, auglp as au
summ=json.load(open(os.path.join(HERE,'verified_m7_summary.json')))
rem=summ['remaining']
# exclude q7 (1,4) we just closed
rem=[r for r in rem if not (r['q']==7 and r['p']==[1,4,0,0,0,0])]
cw={ (x['q'],x['n'],tuple(x['p'])):x for x in json.load(open(os.path.join(REPO,'.ultramath/smxyigmus/m8/work/cellwise_148.json'))) }
models=sys.argv[1:] or ['indz','comb']
lim=int(os.environ.get('LIM','999'))
out=[]
t_all=time.time()
for idx,r in enumerate(rem):
    if len(out)>=lim: break
    q=r['q']; n=r['n']; p=r['p']; H=r['H']
    bc=cw[(q,n,tuple(p))]['bestcell']
    lam=F(bc[0]); mu=F(bc[1]); opf=bool(bc[2])
    rec=dict(q=q,n=n,p=p,H=H,bestcell=bc)
    for mod in models:
        t0=time.time()
        try:
            if mod=='indz':
                m=iz.build_indz(p,q,lam=lam,mu=mu,cellfree=False)
                v,_,_=iz.solve_float(m)
            elif mod=='comb':
                m=cl.build_comb(p,q,lam=lam,mu=mu,cellfree=False)
                v,_,_=cl.solve_float(m)
            elif mod=='aug':
                m=au.build_aug(p,q,lam=lam,mu=mu,is_open=opf,cellfree=False,moment=True,shadow='coarse')
                v,_=au.solve_float(m)
            rec[mod]=None if v is None else round(v,4)
            rec[mod+'_ok']= (v is not None and v>H-1)
        except Exception as e:
            rec[mod]='ERR:'+str(e)[:80]; rec[mod+'_ok']=False
        rec[mod+'_t']=round(time.time()-t0,1)
        print(idx,q,n,p[:5],mod,rec.get(mod),'OK' if rec[mod+'_ok'] else '','t',rec[mod+'_t'],flush=True)
    out.append(rec)
json.dump(out,open(os.path.join(HERE,'screen_'+'_'.join(models)+'.json'),'w'),indent=1)
print('done',len(out),'total t',round(time.time()-t_all,1))
