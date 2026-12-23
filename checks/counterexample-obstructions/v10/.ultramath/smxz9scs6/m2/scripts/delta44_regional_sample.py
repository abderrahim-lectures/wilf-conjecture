#!/usr/bin/env python3
"""Deterministic exact sample of regional level-closure + reflection filters on
the Delta=44 residual calls remaining after global closure (220,814 calls).

Selection: flatten residual R calls (idx not global-closure-U, status R) in
certificate order and in (slack,idx,rho) order; take 50 evenly spaced positions
in each list, union, sort.  For each selected call build and solve exact
regional closure CNF with cadical195; if SAT, additionally build/solve the
reflection-strengthened regional CNF.  Any UNSAT is cross-checked with
kissat404.  All durations are exact integer nanoseconds; no floating point.
"""
import os, sys, json, time, hashlib, itertools
from collections import Counter

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'lib'))
import pairbound as pb
import closure_regional as cr
from pysat.solvers import Solver


def select_calls(cert, Uset, k_each=50):
    calls = []
    for idx in sorted(cert):
        if idx in Uset:
            continue
        r = cert[idx]
        for j, ch in enumerate(r['status']):
            if ch == 'R':
                rho = r['rho_lo'] + j
                calls.append((idx, rho, r['bound'][rho] - r['alpha_q']))
    N = len(calls)
    assert N == 220814, N
    picks = set()
    for i in range(k_each):
        pos = i * (N - 1) // (k_each - 1)
        picks.add((calls[pos][0], calls[pos][1]))
    calls_slack = sorted(calls, key=lambda t: (t[2], t[0], t[1]))
    for i in range(k_each):
        pos = i * (N - 1) // (k_each - 1)
        picks.add((calls_slack[pos][0], calls_slack[pos][1]))
    return sorted(picks)


def solve_cnf(cnf, solver, need_sha):
    from collections import Counter as C
    if cnf is None:
        return 'empty', None
    t0 = time.process_time_ns()
    with Solver(name=solver, bootstrap_with=cnf.clauses) as s:
        sat = s.solve()
    dt = time.process_time_ns() - t0
    sha = None
    if need_sha and not sat:
        sha = hashlib.sha256(cr.canonical_cnf_text(cnf).encode()).hexdigest()
    return ('S' if sat else 'U'), dict(cpu_ns=dt, sha=sha, nv=cnf.nv,
                                       nc=len(cnf.clauses))


def main():
    cert = {json.loads(l)['idx']: json.loads(l)
            for l in open(os.path.join(HERE, 'certs/delta44_presat.jsonl')) if l.strip()}
    clo = {json.loads(l)['idx']: json.loads(l)
           for l in open(os.path.join(HERE, 'certs/delta44_global_closure.jsonl')) if l.strip()}
    Uset = {i for i, r in clo.items() if r['status'] == 'U'}
    picks = select_calls(cert, Uset)
    print('selected residual calls', len(picks), flush=True)
    out_path = os.path.join(HERE, 'certs/delta44_regional_sample.jsonl')
    if os.path.exists(out_path):
        os.remove(out_path)
    counts = Counter()
    tot_cpu = 0
    summary_sample = []
    for n_done, (idx, rho) in enumerate(picks, 1):
        r = cert[idx]
        m = r['m']; q = 9
        lm = Counter({q - int(d): mu for d, mu in r['lam'].items()})
        lm[q] += m - 1 - r['h']
        t_all0 = time.process_time_ns()
        cnf = cr.build_regional(m, rho, lm)
        t_b0 = time.process_time_ns()
        st, info = solve_cnf(cnf, 'cadical195', True)
        t_s1 = time.process_time_ns()
        rec = dict(idx=idx, rho=rho, m=m, slack=r['bound'][rho] - r['alpha_q'],
                   regional_status=st,
                   regional_nv=(info['nv'] if info else 0),
                   regional_nc=(info['nc'] if info else 0),
                   regional_sha256=(info['sha'] if info else None),
                   regional_build_ns=t_b0 - t_all0,
                   regional_solve_ns=(info['cpu_ns'] if info else 0),
                   reflect_status=None, reflect_nv=0, reflect_nc=0,
                   reflect_sha256=None, reflect_build_ns=0, reflect_solve_ns=0,
                   kissat_cross=None)
        if cnf is not None and st == 'U':
            with Solver(name='kissat404', bootstrap_with=cnf.clauses) as s:
                assert not s.solve(), ('kissat disagrees on regional U', idx, rho)
            rec['kissat_cross'] = 'U'
        if st == 'S':
            rc = cr.build_regional_reflect(m, rho, lm)
            t_r0 = time.process_time_ns()
            rst, rinfo = solve_cnf(rc, 'cadical195', True)
            t_r1 = time.process_time_ns()
            rec.update(reflect_status=rst,
                       reflect_nv=(rinfo['nv'] if rinfo else 0),
                       reflect_nc=(rinfo['nc'] if rinfo else 0),
                       reflect_sha256=(rinfo['sha'] if rinfo else None),
                       reflect_build_ns=t_r0 - t_s1,
                       reflect_solve_ns=(rinfo['cpu_ns'] if rinfo else 0))
            if rc is not None and rst == 'U':
                with Solver(name='kissat404', bootstrap_with=rc.clauses) as s:
                    assert not s.solve(), ('kissat disagrees on reflect U', idx, rho)
                rec['kissat_cross'] = 'U_reflect'
        elif st == 'U':
            rec['reflect_status'] = 'U'  # superset CNF is also UNSAT
        rec['total_cpu_ns'] = time.process_time_ns() - t_all0
        with open(out_path, 'a') as f:
            f.write(json.dumps(rec, sort_keys=True) + '\n')
        counts['regional_' + st] += 1
        counts['final_after_reflect_' + (rec['reflect_status'] or st)] += 1
        tot_cpu += rec['total_cpu_ns']
        if (st == 'U') or (rec['reflect_status'] == 'U' and st != 'U'):
            pass
        if n_done % 10 == 0:
            print(f'  {n_done}/{len(picks)} regional_U={counts["regional_U"]} '
                  f'regional_S={counts["regional_S"]} '
                  f'after_reflect_U={counts["final_after_reflect_U"]} '
                  f'cpu_ms={tot_cpu//1000000}', flush=True)
    summary = dict(Delta=44,
                   residual_calls_after_global_closure=220814,
                   selection='double-50-even',
                   sample_count=len(picks),
                   regional_U=counts['regional_U'],
                   regional_S=counts['regional_S'],
                   regional_empty=counts['regional_empty'],
                   reflect_added_U=sum(1 for l in open(out_path)
                                       if json.loads(l)['regional_status'] == 'S'
                                       and json.loads(l)['reflect_status'] == 'U'),
                   final_U_after_reflect=counts['final_after_reflect_U'],
                   final_S_after_reflect=counts['final_after_reflect_S'],
                   total_cpu_ns=tot_cpu)
    with open(os.path.join(HERE, 'certs/delta44_regional_sample_summary.json'), 'w') as f:
        json.dump(summary, f, indent=1, sort_keys=True)
    print('SUMMARY', json.dumps(summary, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
