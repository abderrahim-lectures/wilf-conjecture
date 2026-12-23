import os,sys,json,resource
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); BASE=os.path.dirname(HERE); ROOT=os.path.dirname(os.path.dirname(BASE))
CC6=os.path.join(ROOT,'research','counterexample-construction-6')
sys.path.insert(0,os.path.join(CC6,'lib')); sys.path.insert(0,os.path.join(ROOT,'.ultramath','smxym6ggh','m2')); sys.path.insert(0,HERE)
import scan_pq1_hits as sph, engine as eng_pt, engine_opt as eo
from sweep_correct import add_reflection_correct
from pysat.solvers import Solver
def cpu():
    r=resource.getrusage(resource.RUSAGE_SELF); return r.ru_utime+r.ru_stime
cnt,hits=sph.partition_hits(9,44)
recs=[json.loads(l) for l in open(os.path.join(BASE,'work','corr244_0.jsonl')) if l.strip()][:10]
clall=[]
for rec in recs:
    idx,rho=rec['idx'],rec['rho']; h=hits[idx]; m=h['m']
    lm=Counter({9-d:mult for d,mult in h['lam'].items()}); lm[9]+=m-1-h['h']
    allocs=[{1:0,2:a[0],3:a[1],4:a[2],5:a[3],6:a[4],7:a[5],8:a[6],9:a[7]} for a in rec['allocs']]
    built=eng_pt.build_cnf_pt(m,9,rho,lm,h['n'],pq=1)
    if built is None: continue
    cnf,X,dom,rstar,eps=built; clauses=list(cnf.clauses); nv=cnf.nv
    add_reflection_correct(clauses,X,dom,rstar,m,9)
    sels,nv=eo.add_shared_alloc_gates(clauses,X,lm,rstar,m,allocs,nv)
    clall.append((idx,rho,m,clauses))
print('calls',len(clall),'clauses', [len(c[3]) for c in clall], flush=True)
for solver in ('glucose42','cadical195','kissat404'):
    t=0.0; nU=0
    for idx,rho,m,clauses in clall:
        t0=cpu()
        with Solver(name=solver,bootstrap_with=clauses) as s: sat=s.solve()
        t+=cpu()-t0
        if not sat: nU+=1
    print(f'{solver} U={nU} solve_cpu={t:.4f} per={t/len(clall):.4f}', flush=True)
