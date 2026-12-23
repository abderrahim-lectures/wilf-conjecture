#!/usr/bin/env python3
import sys,os,json,time,random,subprocess,tempfile
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0,HERE); sys.path.insert(0,REPO+'/.ultramath/smxym6ggh/m2'); sys.path.insert(0,REPO+'/.ultramath/smxym6ggh/m1/scripts')
import load_residual as lr, closure_lib as cl, closure_fast as cf
cnt,hits,alive=lr.load_all(); surv=[json.loads(l) for l in open('work/arith_surv.jsonl')]
random.seed(202); sample=random.sample(surv,30)
def to_dimacs(cnf):
    lines=[f"p cnf {cnf.nv} {len(cnf.clauses)}"]
    for cl in cnf.clauses:
        lines.append(' '.join(map(str,cl))+' 0')
    return '\n'.join(lines)+'\n'
tpy=tsub=0; uns=0
for r in sample:
    i,rho=r['idx'],r['rho']; h=hits[i]; lm=cl.hit_lm(h)
    t0=time.time(); c=cf.build_regional_reflect_lean(h['m'],rho,lm,q=9); tpy+=time.time()-t0
    dim=to_dimacs(c)
    t0=time.time()
    p=subprocess.run(['/opt/lean.4.35.0-56a005855ea1/bin/cadical','-q'],input=dim.encode(),stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    tsub+=time.time()-t0
    assert p.returncode in (10,20), p.returncode
    if p.returncode==20: uns+=1
print('sample30 build py',round(tpy,2),'cadical_cli total incl overhead',round(tsub,2),'per',round(tsub/30,4),'unsat',uns)
