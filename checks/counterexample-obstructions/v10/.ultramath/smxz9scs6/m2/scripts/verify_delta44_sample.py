#!/usr/bin/env python3
"""Exact verifier for the Delta=44 residual timing/feasibility sample.

Checks certificate records against deterministic selection rule, all fields,
all-zero SAT, exact summary recomputation, and re-solves a deterministic
subsample (default 6; --full 30) from scratch with both the strengthened
allocation-refined cadical195 encoding and the plain unstrengthened
sat_exist+kissat404 encoding, checking CNF SHA-256 and UNSAT.
All arithmetic exact integers; durations are integer nanoseconds.
"""
import os, sys, json, argparse, time, hashlib
from collections import Counter

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'lib'))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
import pairbound as pb
import regionbound as rb
import sat_alloc as sa
import sat_exist as se
import delta44_residual_sample as ds
from pysat.solvers import Solver


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--full', action='store_true')
    args = ap.parse_args()
    recs_in = [json.loads(l) for l in open(os.path.join(HERE, 'certs/delta44_presat.jsonl')) if l.strip()]
    by_idx = {r['idx']: r for r in recs_in}
    picks = ds.select_calls(recs_in)
    saved = [json.loads(l) for l in open(os.path.join(HERE, 'certs/delta44_residual_sample.jsonl')) if l.strip()]
    assert len(saved) == len(picks) == 30
    assert [(r['idx'], r['rho']) for r in saved] == picks
    for r in saved:
        pr = by_idx[r['idx']]
        rho = r['rho']
        assert r['m'] == pr['m'] and r['n'] == pr['n'] and r['alpha_q'] == pr['alpha_q']
        slack = pr['bound'][rho] - pr['alpha_q']
        assert r['slack'] == slack and slack >= 0
        assert r['allocations'] > 0
        assert r['result'] == 'unsat' and r['plain_result'] == 'unsat'
        assert r['sat_model'] is None
        for key in ('alloc_cpu_ns', 'build_cpu_ns', 'solve_cpu_ns',
                    'plain_cpu_ns', 'total_cpu_ns'):
            assert isinstance(r[key], int) and r[key] >= 0
        assert r['total_cpu_ns'] >= (r['alloc_cpu_ns'] + r['build_cpu_ns']
                                     + r['solve_cpu_ns'] + r['plain_cpu_ns'])
    summ = json.load(open(os.path.join(HERE, 'certs/delta44_residual_sample_summary.json')))
    eng = sum(r['alloc_cpu_ns'] + r['build_cpu_ns'] + r['solve_cpu_ns'] for r in saved)
    plain = sum(r['plain_cpu_ns'] for r in saved)
    tot = sum(r['total_cpu_ns'] for r in saved)
    assert summ['total_cpu_ns'] == tot and summ['engine_cpu_ns'] == eng
    assert summ['plain_cpu_ns'] == plain
    assert summ['counts'] == {'unsat': 30, 'plain_unsat': 30}
    assert summ['residual_calls'] == 223530
    print(f'PASS S1: 30 deterministic residual records structurally verified; '
          f'0 SAT; engine_cpu_ns={eng} plain_cpu_ns={plain}', flush=True)
    # Resolve subsample from scratch
    if args.full:
        idxs = list(range(len(saved)))
    else:
        idxs = [j * (len(saved) - 1) // 5 for j in range(6)]
    t0 = time.time()
    for j in idxs:
        r = saved[j]
        pr = by_idx[r['idx']]
        idx = r['idx']; rho = r['rho']
        m = pr['m']; q = 9; n = pr['n']; aq = pr['alpha_q']
        lm = Counter({q - int(d): mu for d, mu in pr['lam'].items()})
        lm[q] += m - 1 - pr['h']
        nd = pb.level_counts({int(d): mu for d, mu in pr['lam'].items()}, aq)
        n_dict = {u: nd[u] for u in range(1, 10)}
        caps = rb.region_caps_split(m, rho)
        allocs = sa.get_allocations(n_dict, m, rho, aq, caps=caps)
        assert len(allocs) == r['allocations']
        clauses, nv, built, _ = ds.build_single(m, q, rho, lm, n, 1, r['slack'], allocs)
        assert clauses is not None
        sha = hashlib.sha256(ds.canonical(nv, clauses).encode()).hexdigest()
        assert nv == r['nv'] and len(clauses) == r['nc'] and sha == r['cnf_sha256']
        with Solver(name='cadical195', bootstrap_with=clauses) as s:
            assert not s.solve(), ('strengthened sample SAT', idx, rho)
        plain_built = se.build_cnf_exist(m, q, rho, lm, n, pq=1)
        assert plain_built is not None
        pclauses = list(plain_built[0].clauses)
        psha = hashlib.sha256(ds.canonical(plain_built[0].nv, pclauses).encode()).hexdigest()
        assert psha == r['plain_sha256'] and len(pclauses) == r['plain_nc']
        with Solver(name='kissat404', bootstrap_with=pclauses) as s:
            assert not s.solve(), ('plain sample SAT', idx, rho)
    print(f'PASS S2: {len(idxs)} sample records rebuilt (CNF SHA matched) and '
          f're-solved UNSAT by cadical195+kissat404 ({time.time()-t0:.1f}s)', flush=True)
    print('ALL DELTA=44 SAMPLE VERIFIER CHECKS PASSED', flush=True)


if __name__ == '__main__':
    main()
