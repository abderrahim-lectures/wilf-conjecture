import sys, time, json, hashlib, os
sys.path.insert(0,'.'); sys.path.insert(0,'baseline')
from collect_sat import sat_needed_cases
from sat_kunz import build_cnf
from pysat.solvers import Solver

def cnf_lines(nv,cls):
    lines=[f"p cnf {nv} {len(cls)}\n"]
    for c in cls: lines.append(' '.join(map(str,c))+' 0\n')
    return ''.join(lines)

if __name__=='__main__':
    t0=time.time()
    recs=[]
    total_bytes=0
    for t in [27,28,29,30]:
        cases=sat_needed_cases(t)
        for (origin,q,A,mu,m,Db) in cases:
            lam=[q-a for a in A]+list(mu)
            for rho in range(m-1):
                ok,nv,cls=build_cnf(q,lam,m,rho)
                assert ok,(t,origin,q,A,mu,m,rho)
                text=cnf_lines(nv,cls)
                total_bytes+=len(text)
                sha=hashlib.sha256(text.encode()).hexdigest()
                with Solver(name='cadical195', bootstrap_with=cls) as s:
                    sat=s.solve()
                assert not sat,(t,origin,q,A,mu,m,rho)
                recs.append(dict(t=t,origin=origin,q=q,A=list(A),mu=list(mu),m=m,rho=rho,
                                 nvars=nv,nclauses=len(cls),cnf_sha256=sha,status='UNSAT',solver='cadical195'))
        print(f"t={t} done recs={len(recs)} elapsed={round(time.time()-t0,1)}s",flush=True)
    os.makedirs('certs',exist_ok=True)
    with open('certs/sat_certificates.jsonl','w') as fh:
        for r in recs: fh.write(json.dumps(r,sort_keys=True)+'\n')
    summary=dict(total_solves=len(recs), unique_shape_m=len(set((r['t'],r['origin'],r['q'],tuple(r['A']),tuple(r['mu']),r['m']) for r in recs)),
                 total_cnf_bytes=total_bytes, elapsed_sec=round(time.time()-t0,1),
                 all_status_unsat=True)
    json.dump(summary,open('certs/sat_summary.json','w'),indent=1)
    print(summary)
