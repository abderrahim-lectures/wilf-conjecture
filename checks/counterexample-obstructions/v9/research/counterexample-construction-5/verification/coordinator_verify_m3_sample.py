#!/usr/bin/env python3
import os,sys,json,hashlib,random,importlib.util,time
from collections import Counter,defaultdict
ROOT=os.path.abspath('.')
M3=os.path.join(ROOT,'.ultramath/smxym6ggh/m3')
sys.path.insert(0, M3)
from sat_kunz_resid import build_cnf
from pysat.solvers import Cadical195, Kissat404

def load_mod(t):
    spec=importlib.util.spec_from_file_location(f'verify_t{t}', os.path.join(M3,f'verify_t{t}.py'))
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

rng=random.Random(2026)
for t in range(30,35):
    t0=time.time()
    mod=load_mod(t)
    jobs=None
    if t>=31:
        counts,stats,jobs=mod.compute_all()
        assert dict(counts)==mod.EXPECTED_COUNTS, (t,dict(counts))
        assert stats==mod.EXPECTED_A1, (t,stats)
        assert len(jobs)==mod.EXPECTED_JOBS, (t,len(jobs))
        print(f't={t}: compute_all OK counts={dict(counts)} stats={stats} jobs={len(jobs)} ({time.time()-t0:.1f}s)', flush=True)
    else:
        print(f't={t}: classification covered by verify_t30.py full run (running separately)', flush=True)
    man_path=os.path.join(M3,'certs',f't{t}_manifest.jsonl')
    recs=[json.loads(l) for l in open(man_path) if l.strip()]
    exp_tasks=mod.EXPECTED_TASKS if hasattr(mod,'EXPECTED_TASKS') else 432
    assert len(recs)==exp_tasks, (t,len(recs))
    seen=Counter(); key_to_recs=defaultdict(list)
    certdir=os.path.join(M3,'certs',f't{t}')
    for rec in recs:
        q=rec['q']; m=rec['m']; rho=rec['rho']; kind=rec['kind']
        A=tuple(rec['A']); mu=tuple(rec['mu'])
        assert rec['t']==t and rec['Delta']==2*q+t
        K=(m*(2*q+t)+rho)//(q+Delta) if False else (m*(2*q+t)+rho)//(q+(2*q+t))+1
        assert rec['K']==K, (t,rec,K)
        key=(kind,q,t,m,A,mu); seen[key]+=1; key_to_recs[key].append(rec)
        fn=os.path.join(certdir,rec['file'])
        assert os.path.exists(fn), fn
    # coverage jobs x (m-1) rho exactly 0..m-2
    if jobs is not None:
        for job in jobs:
            key=(job[0],job[1],job[2],job[3],tuple(job[4]),tuple(job[5]))
            rs=key_to_recs.get(key)
            assert rs is not None, (t,'missing job',key)
            rhos=sorted(r['rho'] for r in rs)
            assert rhos==list(range(key[3]-1)), (t,key,len(rhos))
            assert len(rs)==key[3]-1
        assert len(key_to_recs)==len(jobs), (t,len(key_to_recs),len(jobs))
    else:
        for key,rs in key_to_recs.items():
            rhos=sorted(r['rho'] for r in rs)
            assert rhos==list(range(key[3]-1)), (t,key,len(rhos))
        assert len(key_to_recs)==20 and len(recs)==432, (len(key_to_recs),len(recs))
    print(f't={t}: manifest coverage OK records={len(recs)} jobs={len(key_to_recs)}', flush=True)
    # sample rebuild and solve with both solvers (stratified deterministic)
    sample=rng.sample(recs, min(40,len(recs)))
    for i,rec in enumerate(sample):
        q=rec['q']; m=rec['m']; rho=rec['rho']; A=tuple(rec['A']); mu=tuple(rec['mu'])
        cl,nid=build_cnf(q,t,m,rho,A,mu,rec['K'])
        assert nid==rec['nvars'] and len(cl)==rec['nclauses'], (t,rec['file'],nid,rec['nvars'],len(cl),rec['nclauses'])
        txt=f"p cnf {nid} {len(cl)}\n"+''.join(' '.join(map(str,c))+' 0\n' for c in cl)
        fn=os.path.join(certdir,rec['file'])
        saved=open(fn).read()
        assert saved==txt, (t,rec['file'],'text mismatch')
        assert hashlib.sha256(txt.encode()).hexdigest()==rec['sha256']
        with Cadical195(bootstrap_with=cl) as s:
            assert not s.solve(), (t,rec['file'],'cadical SAT')
        with Kissat404(bootstrap_with=cl) as s:
            assert not s.solve(), (t,rec['file'],'kissat SAT')
    print(f't={t}: sample {len(sample)} CNFs rebuilt/text/SHA matched and UNSAT under cadical+kissat', flush=True)
print('M3 COORDINATOR VERIFICATION PASSED')
