#!/usr/bin/env python3
"""Sweep global level-closure feasibility over all formal q=9 p_q=1 hits at a layer Delta.

For each hit (lam, alpha_q, m) the level multiplicities are lm[u]=mult(9-u) for u=1..8,
lm[9]=alpha_q+1.  Global closure relaxation (necessary condition): there exists a
colouring l_r in allowed levels with exact multiplicities and l_t <= l_r+l_s+1 for all
r,s>=1, t=(r+s) mod m != 0.  Exact CNF SAT; results saved with CNF SHA256.
"""
import os, sys, json, hashlib, time, argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

HERE=os.path.dirname(os.path.abspath(__file__))
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0, REPO+'/.ultramath/smxy17dm3/m2')
sys.path.insert(0, HERE)
import scan_pq1_hits as sph
import closure_lib as cl

def canonical_cnf_text(cnf):
    lines=[f"p cnf {cnf.nv} {len(cnf.clauses)}"]
    for cl in cnf.clauses:
        lines.append(' '.join(str(x) for x in cl)+' 0')
    return '\n'.join(lines)+'\n'

def work_one(args):
    idx, hit = args
    m=hit['m']; lm=cl.hit_lm(hit)
    t0=time.time()
    cnf=cl.build_global(m,lm)
    if cnf is None:
        return dict(idx=idx, m=m, Delta=hit['Delta'], lam={str(k):v for k,v in hit['lam'].items()},
                    n=hit['n'], alpha_q=hit['alpha_q'], status='E', nv=0, nc=0,
                    cnf_sha256=None, elapsed=time.time()-t0)
    text=canonical_cnf_text(cnf)
    sha=hashlib.sha256(text.encode()).hexdigest()
    from pysat.solvers import Solver
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        sat=s.solve()
    return dict(idx=idx, m=m, Delta=hit['Delta'], lam={str(k):v for k,v in hit['lam'].items()},
                n=hit['n'], alpha_q=hit['alpha_q'], status=('S' if sat else 'U'),
                nv=cnf.nv, nc=len(cnf.clauses), cnf_sha256=sha,
                elapsed=time.time()-t0)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--delta', type=int, default=41)
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--out', default=None)
    args=ap.parse_args()
    D=args.delta
    cnt,hits=sph.partition_hits(9,D)
    out=args.out or os.path.join(HERE, f'../certs/global_closure_delta{D}.jsonl')
    out=os.path.abspath(out)
    done={}
    if os.path.exists(out):
        for line in open(out):
            if line.strip():
                r=json.loads(line); done[r['idx']]=r
    todo=[(i,h) for i,h in enumerate(hits) if i not in done]
    print(f'Delta={D} partitions={cnt} hits={len(hits)} already={len(done)} todo={len(todo)}', flush=True)
    t0=time.time()
    with open(out,'a') as fout:
        with ProcessPoolExecutor(max_workers=args.workers) as ex:
            for k,r in enumerate(ex.map(work_one, todo, chunksize=16)):
                fout.write(json.dumps(r,sort_keys=True)+'\n'); fout.flush()
                if (k+1)%500==0:
                    print(f'  {k+1}/{len(todo)} elapsed={time.time()-t0:.1f}s', flush=True)
    print(f'done in {time.time()-t0:.1f}s', flush=True)

if __name__=='__main__':
    main()
