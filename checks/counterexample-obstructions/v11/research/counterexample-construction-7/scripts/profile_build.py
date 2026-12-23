import os,sys,json,resource
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); BASE=os.path.dirname(HERE); ROOT=os.path.dirname(os.path.dirname(BASE))
CC6=os.path.join(ROOT,'research','counterexample-construction-6')
sys.path.insert(0,os.path.join(CC6,'lib')); sys.path.insert(0,os.path.join(ROOT,'.ultramath','smxym6ggh','m2'))
import scan_pq1_hits as sph, engine as eng_pt, engine_opt as eo
def cpu():
 r=resource.getrusage(resource.RUSAGE_SELF); return r.ru_utime+r.ru_stime
cnt,hits=sph.partition_hits(9,44)
recs=[json.loads(l) for l in open(os.path.join(BASE,'work','sub44_0.jsonl')) if l.strip()][:8]
tb=tr=tg=0.0
for rec in recs:
 idx,rho=rec['idx'],rec['rho']; h=hits[idx]; m=h['m']
 lm=Counter({9-d:mult for d,mult in h['lam'].items()}); lm[9]+=m-1-h['h']
 allocs=[{1:0,2:a[0],3:a[1],4:a[2],5:a[3],6:a[4],7:a[5],8:a[6],9:a[7]} for a in rec['allocs']]
 t0=cpu(); built=eng_pt.build_cnf_pt(m,9,rho,lm,h['n'],pq=1); t1=cpu(); tb+=t1-t0
 if built is None: continue
 cnf,X,dom,rstar,eps=built; clauses=list(cnf.clauses); nv=cnf.nv
 # reflection like sweep
 seen=set(); t2=cpu()
 for r in range(1,m):
  if r==rstar: continue
  rp=(rstar-r)%m
  if rp==0: continue
  key=(min(r,rp),max(r,rp))
  if key in seen: continue
  seen.add(key); need=9 if (r<=rstar and rp<=rstar) else 10
  for u in dom[r]:
   xu=-X[(r,u)]
   for v in dom[rp]:
    if u+v<need: clauses.append([xu,-X[(rp,v)]] if rp!=r else [xu])
 t3=cpu(); tr+=t3-t2
 sels,nv=eo.add_shared_alloc_gates(clauses,X,lm,rstar,m,allocs,nv); t4=cpu(); tg+=t4-t3
 print(idx,rho,m,'allocs',len(allocs),round(t1-t0,4),round(t3-t2,4),round(t4-t3,4),'clauses',len(clauses))
print('totals pt',round(tb,4),'refl',round(tr,4),'gates',round(tg,4))
