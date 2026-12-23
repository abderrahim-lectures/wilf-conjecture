#!/usr/bin/env python3
"""CPU-time benchmark of glucose42 / kissat404 / cadical195 on a fixed sample
of unsolved Delta=44 calls. Uses exact process CPU time (resource.getrusage)."""
import os, sys, json, time
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.dirname(HERE)
ROOT = os.path.dirname(os.path.dirname(BASE))
CC6 = os.path.join(ROOT, 'research', 'counterexample-construction-6')
sys.path.insert(0, os.path.join(CC6, 'lib'))
sys.path.insert(0, os.path.join(ROOT, '.ultramath', 'smxym6ggh', 'm2'))
import scan_pq1_hits as sph, pairbound as pb, sat_realise as sr
import engine_fast as ef, engine_opt as eo, engine as eng_pt
from pysat.solvers import Solver

def cpu():
    r = __import__('resource').getrusage(__import__('resource').RUSAGE_SELF)
    return r.ru_utime + r.ru_stime

def add_reflection(clauses, X, dom, rstar, m, q=9):
    seen = set()
    for r in range(1, m):
        if r == rstar: continue
        rp = (rstar - r) % m
        if rp == 0: continue
        key = (min(r, rp), max(r, rp))
        if key in seen: continue
        seen.add(key)
        need = q if (r <= rstar and rp <= rstar) else q + 1
        for u in dom[r]:
            xu = -X[(r, u)]
            for v in dom[rp]:
                if u + v < need:
                    clauses.append([xu, -X[(rp, v)]] if rp != r else [xu])

def main():
    cnt, hits = sph.partition_hits(9, 44)
    cache = {}
    for line in open(os.path.join(ROOT, '.ultramath', 'smxz9scs6', 'm2', 'certs', 'bounds_cache_delta44.jsonl')):
        if line.strip():
            r = json.loads(line); cache[(tuple(r['n']), r['m'])] = r['bounds']
    recs = [json.loads(l) for l in open(os.path.join(BASE, 'work', 'rem44_0.jsonl')) if l.strip()]
    # pick 30 deterministic records spanning different allocation counts
    sel = recs[::max(1, len(recs)//30)][:30]
    for solver in ('glucose42', 'kissat404', 'cadical195'):
        tbuild = tsolve = 0.0; nU = nS = nE = 0
        for rec in sel:
            idx, rho = rec['idx'], rec['rho']
            h = hits[idx]; m = h['m']; aq = h['alpha_q']
            lm = Counter({9-d: mult for d, mult in h['lam'].items()}); lm[9] += m - 1 - h['h']
            allocs = [{1:0,2:a[0],3:a[1],4:a[2],5:a[3],6:a[4],7:a[5],8:a[6],9:a[7]} for a in rec['allocs']]
            t0 = cpu()
            built = eng_pt.build_cnf_pt(m, 9, rho, lm, h['n'], pq=1)
            if built is None:
                nE += 1; tbuild += cpu() - t0; continue
            cnf, X, dom, rstar, eps = built
            clauses = list(cnf.clauses); nv = cnf.nv
            add_reflection(clauses, X, dom, rstar, m, q=9)
            sels, nv = eo.add_shared_alloc_gates(clauses, X, lm, rstar, m, allocs, nv)
            tb = cpu() - t0
            t1 = cpu()
            with Solver(name=solver, bootstrap_with=clauses) as s:
                sat = s.solve()
            ts = cpu() - t1
            tbuild += tb; tsolve += ts
            if sat: nS += 1
            else: nU += 1
        print(f'solver={solver} n={len(sel)} U={nU} S={nS} E={nE} build_cpu={tbuild:.4f} solve_cpu={tsolve:.4f} total={tbuild+tsolve:.4f}', flush=True)

if __name__ == '__main__':
    main()
