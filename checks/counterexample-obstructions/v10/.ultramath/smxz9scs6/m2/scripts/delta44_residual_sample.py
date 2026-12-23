#!/usr/bin/env python3
"""Deterministic exact timing/feasibility sample of the Delta=44 residual calls.

Selection (reproducible, exact integers):
  * flatten all R calls (idx,rho) in certificate order and in (slack,idx,rho)
    order;
  * take 15 evenly spaced positions in each list (index i*(N-1)//14 for
    i=0..14), union, sort -> at most 30 unique calls.
For each selected call:
  1. recompute admissible allocations h (sat_alloc.get_allocations);
  2. build the single-selector allocation-refined exact CNF with the same
     clauses as sat_alloc.solve_call_single (slackk if slack<=4 else exist);
  3. solve with cadical195; decode any SAT model and exact-check semigroup
     (must be zero SAT);
  4. independently rebuild the *unstrengthened plain* exact CNF sat_exist and
     solve with kissat404 (must be None/empty or UNSAT);
  5. record canonical CNF SHA-256, clause/var counts, and exact integer
     process_time_ns durations (no floating point anywhere).
"""
import os, sys, json, time, hashlib, itertools
from collections import Counter

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'lib'))
import scan_pq1_hits as sph
import pairbound as pb
import regionbound as rb
import sat_alloc as sa
import sat_exist as se
import sat_slackk as sk
import sat_realise as sr
from pysat.solvers import Solver


def canonical(nv, clauses):
    lines = [f"p cnf {nv} {len(clauses)}"]
    for cl in clauses:
        lines.append(' '.join(str(x) for x in cl) + ' 0')
    return '\n'.join(lines) + '\n'


def build_single(m, q, rho, lm, n, pq, slack, allocs, slack_max=4):
    """Exact clause list identical to sat_alloc.solve_call_single."""
    if slack <= slack_max:
        built = sk.build_cnf_slackk(m, q, rho, lm, n, pq=pq, slack=slack)
    else:
        built = se.build_cnf_exist(m, q, rho, lm, n, pq=pq)
    if built is None:
        return None, None, None, None
    cnf, X = built[0], built[1]
    clauses = list(cnf.clauses)
    nv = cnf.nv
    rstar = m - 1 - rho
    sels = []
    for hd in allocs:
        sel = nv + 1
        nv += 1
        sels.append(sel)
        for v in sorted(lm):
            lits = [X[(r, v)] for r in range(rstar + 1, m) if (r, v) in X]
            nv = sa._add_exactly_gated(clauses, lits, hd.get(v, 0), sel, nv)
    clauses.append(list(sels))
    return clauses, nv, built, allocs


def select_calls(recs, k_each=15):
    calls = []
    for r in recs:
        for j, ch in enumerate(r['status']):
            if ch == 'R':
                calls.append((r['idx'], r['rho_lo'] + j, r['bound'][r['rho_lo'] + j] - r['alpha_q']))
    N = len(calls)
    assert N == 223530
    picks = set()
    for i in range(k_each):
        pos = i * (N - 1) // (k_each - 1)
        picks.add((calls[pos][0], calls[pos][1]))
    calls_slack = sorted(calls, key=lambda t: (t[2], t[0], t[1]))
    for i in range(k_each):
        pos = i * (N - 1) // (k_each - 1)
        picks.add((calls_slack[pos][0], calls_slack[pos][1]))
    return sorted(picks)


def main():
    recs = [json.loads(l) for l in open(os.path.join(HERE, 'certs/delta44_presat.jsonl')) if l.strip()]
    by_idx = {r['idx']: r for r in recs}
    picks = select_calls(recs)
    print('sample picks', len(picks), picks, flush=True)
    out_path = os.path.join(HERE, 'certs/delta44_residual_sample.jsonl')
    summary = dict(Delta=44, residual_calls=223530, sample_selection='double-15-even',
                   sample_count=len(picks))
    records = []
    tot_cpu = 0
    counts = Counter()
    for n_done, (idx, rho) in enumerate(picks, 1):
        r = by_idx[idx]
        h = r
        m = r['m']; q = 9; n = r['n']; aq = r['alpha_q']
        lm = Counter({q - int(d): mu for d, mu in r['lam'].items()})
        lm[q] += m - 1 - r['h']
        b = r['bound']
        assert b[rho] >= aq
        slack = b[rho] - aq
        nd = pb.level_counts({int(d): mu for d, mu in r['lam'].items()}, aq)
        n_dict = {u: nd[u] for u in range(1, 10)}
        caps = rb.region_caps_split(m, rho)
        t_alloc0 = time.process_time_ns()
        allocs = sa.get_allocations(n_dict, m, rho, aq, caps=caps)
        t_alloc1 = time.process_time_ns()
        assert allocs, ('R call no alloc', idx, rho)
        t_build0 = time.process_time_ns()
        clauses, nv, built, _ = build_single(m, q, rho, lm, n, 1, slack, allocs)
        t_build1 = time.process_time_ns()
        sat_model_info = None
        if clauses is None:
            res = 'empty'
            model = None
            cnf_sha = None
            nc = 0
            nv_out = 0
            sat_model_info = None
        else:
            nc = len(clauses); nv_out = nv
            cnf_sha = hashlib.sha256(canonical(nv, clauses).encode()).hexdigest()
            t_solve0 = time.process_time_ns()
            with Solver(name='cadical195', bootstrap_with=clauses) as s:
                sat = s.solve()
                model = s.get_model() if sat else None
            t_solve1 = time.process_time_ns()
            if sat:
                res = 'sat'
                lev = sr.decode(model, built[1], built[2], m)
                chk = sr.check_semigroup(m, q, rho, lev)
                prim = chk['prim_by_level']
                e = sum(prim.values()) + 1
                ell = q + sum(q - lev[x] for x in range(1, m))
                W = e * ell - (q * m - rho)
                sat_model_info = dict(lev=[lev[x] for x in range(m)],
                                      prim={str(k): v for k, v in prim.items()},
                                      e=e, ell=ell, W=W)
            else:
                res = 'unsat'
                t_solve1 = time.process_time_ns()
        if clauses is None:
            t_solve1 = t_build1
        # Independent plain encoding + kissat404
        t_plain0 = time.process_time_ns()
        plain = se.build_cnf_exist(m, q, rho, lm, n, pq=1)
        if plain is None:
            plain_res = 'empty'
            plain_sha = None
            plain_nc = 0
            plain_nv = 0
        else:
            pclauses = list(plain[0].clauses)
            plain_nc = len(pclauses); plain_nv = plain[0].nv
            plain_sha = hashlib.sha256(canonical(plain[0].nv, pclauses).encode()).hexdigest()
            with Solver(name='kissat404', bootstrap_with=pclauses) as s2:
                psat = s2.solve()
            plain_res = 'sat' if psat else 'unsat'
            if psat:
                pmodel = s2.get_model()
                plev = sr.decode(pmodel, plain[1], plain[2], m)
                pchk = sr.check_semigroup(m, q, rho, plev)
                assert False, ('SAT in plain sample!', idx, rho, pchk)
        t_plain1 = time.process_time_ns()
        total_cpu = t_plain1 - t_alloc0
        rec = dict(idx=idx, rho=rho, m=m, n=n, alpha_q=aq, slack=slack,
                   allocations=len(allocs), result=res,
                   nv=nv_out, nc=nc, cnf_sha256=cnf_sha,
                   alloc_cpu_ns=t_alloc1 - t_alloc0,
                   build_cpu_ns=t_build1 - t_build0,
                   solve_cpu_ns=t_solve1 - t_build1,
                   plain_result=plain_res, plain_nv=plain_nv,
                   plain_nc=plain_nc, plain_sha256=plain_sha,
                   plain_cpu_ns=t_plain1 - t_plain0,
                   total_cpu_ns=total_cpu,
                   sat_model=sat_model_info)
        records.append(rec)
        counts[res] += 1
        counts['plain_' + plain_res] += 1
        tot_cpu += total_cpu
        with open(out_path, 'a') as f:
            f.write(json.dumps(rec, sort_keys=True) + '\n')
        print(f'  {n_done}/{len(picks)} idx={idx} rho={rho} m={m} slack={slack} '
              f'alloc={len(allocs)} res={res} plain={plain_res} '
              f'cpu_ms={total_cpu//1000000}', flush=True)
    engine_ns = sum(r['alloc_cpu_ns'] + r['build_cpu_ns'] + r['solve_cpu_ns']
                    for r in records)
    plain_ns = sum(r['plain_cpu_ns'] for r in records)
    summary.update(counts=dict(counts), total_cpu_ns=tot_cpu,
                   engine_cpu_ns=engine_ns, plain_cpu_ns=plain_ns,
                   sample_count=len(picks),
                   engine_cpu_ns_per_call_floor=engine_ns // len(picks),
                   residual_cpu_ns_lower_estimate=tot_cpu * 223530 // len(picks),
                   residual_engine_cpu_ns_extrapolated=engine_ns * 223530 // len(picks))
    with open(os.path.join(HERE, 'certs/delta44_residual_sample_summary.json'), 'w') as f:
        json.dump(summary, f, indent=1, sort_keys=True)
    print('SUMMARY', json.dumps(summary, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
