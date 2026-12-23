#!/usr/bin/env python3
"""Exact verifier for Delta=44 extension filters:
  (1) cumulative Kneser arithmetic filter exact counts over all hits;
  (2) global level-closure sweep over all 11164 B/K/A-surviving hits:
      coverage, exact summary counts, rebuild+dual-solve every U record
      (cadical195 + kissat404), rebuild+solve deterministic S sample;
  (3) direct soundness checks of both necessary conditions on all actual
      q=9 level vectors m=4..6 enumerated by verify_filters.
All arithmetic exact Python integers; no floating point.
"""
import os, sys, json, time, hashlib

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'lib'))
import closure_global as cg
import verify_filters
from pysat.solvers import Solver


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def kneser_witness(m, n_by_level):
    N = [0] * 10
    for k in range(1, 10):
        N[k] = N[k - 1] + n_by_level.get(k, 0)
    for a in range(1, 10):
        if N[a] == 0:
            continue
        for b in range(a, 10):
            if N[b] == 0:
                continue
            if a + b + 1 > 9:
                break
            lb = min([m] + [d * (((N[a] + d - 1) // d) + ((N[b] + d - 1) // d) - 1)
                            for d in divisors(m)])
            if lb > N[a + b + 1] + 1:
                return (a, b, lb, N[a + b + 1])
    return None


def actual_soundness():
    vecs = verify_filters.enumerate_actual_m6()
    npq1 = 0
    for (m, rho, lv) in vecs:
        L = [0] + list(lv)
        for r in range(1, m):
            for s in range(r, m):
                t = (r + s) % m
                if t == 0:
                    continue
                assert L[t] <= L[r] + L[s] + 1, ('global closure violated', m, rho, r, s)
        levels = {}
        for v in lv:
            levels[v] = levels.get(v, 0) + 1
        assert kneser_witness(m, levels) is None, ('kneser violated', m, rho)
        prim = verify_filters.prim_by_level(m, 9, rho, lv)
        if prim.get(9, 0) == 1:
            npq1 += 1
    print(f'PASS S: direct global-closure and cumulative-Kneser checks on all '
          f'{len(vecs)} actual q=9 vectors m<=6 ({npq1} p_q=1)', flush=True)


def check_kneser(hits):
    cert = [json.loads(l) for l in open(os.path.join(HERE, 'certs/delta44_presat.jsonl')) if l.strip()]
    bad = []
    R_in_bad = 0
    for r in cert:
        lm = [0] * 10
        for d, mu in r['lam'].items():
            lm[9 - int(d)] += mu
        lm[9] = r['alpha_q'] + 1
        w = kneser_witness(r['m'], {u: lm[u] for u in range(1, 10)})
        if w:
            bad.append((r['idx'], r['m'], w))
            R_in_bad += r['status'].count('R')
    calls_bad = sum(cert[i]['calls'] for i, _, _ in bad)
    assert len(bad) == 876 and calls_bad == 27004 and R_in_bad == 0
    print(f'PASS N: cumulative Kneser refutes {len(bad)} hits = {calls_bad} calls, '
          f'0 residual R calls', flush=True)


def check_closure():
    cert = {json.loads(l)['idx']: json.loads(l)
            for l in open(os.path.join(HERE, 'certs/delta44_presat.jsonl')) if l.strip()}
    clo = {json.loads(l)['idx']: json.loads(l)
           for l in open(os.path.join(HERE, 'certs/delta44_global_closure.jsonl')) if l.strip()}
    surv = {i for i, r in cert.items() if 'R' in r['status']}
    assert set(clo) == surv and len(surv) == 11164
    U = sorted(i for i, r in clo.items() if r['status'] == 'U')
    S = sorted(i for i, r in clo.items() if r['status'] == 'S')
    E = [i for i, r in clo.items() if r['status'] == 'E']
    assert len(U) == 141 and len(S) == 11023 and len(E) == 0
    R_kill = sum(cert[i]['status'].count('R') for i in U)
    R_tot = sum(cert[i]['status'].count('R') for i in surv)
    assert R_kill == 2716 and R_tot == 223530
    assert R_tot - R_kill == 220814
    # verify all U records: rebuild CNF exact, check SHA, dual-solve UNSAT
    t0 = time.time()
    for i in U:
        r = clo[i]
        pr = cert[i]
        h = dict(m=pr['m'], lam={int(k): v for k, v in pr['lam'].items()},
                 h=pr['h'], alpha_q=pr['alpha_q'])
        cnf = cg.build_global(pr['m'], cg.hit_lm(h))
        assert cnf is not None
        assert cnf.nv == r['nv'] and len(cnf.clauses) == r['nc']
        sha = hashlib.sha256(cg.canonical_cnf_text(cnf).encode()).hexdigest()
        assert sha == r['cnf_sha256'], ('U sha mismatch', i)
        for solver in ('cadical195', 'kissat404'):
            with Solver(name=solver, bootstrap_with=cnf.clauses) as s:
                assert not s.solve(), ('U record SAT under ' + solver, i)
    print(f'PASS C1: all {len(U)} global-closure U records rebuilt (SHA matched) '
          f'and dual-solved UNSAT by cadical195+kissat404 ({time.time()-t0:.1f}s); '
          f'R killed={R_kill}, remaining={R_tot-R_kill}', flush=True)
    # deterministic sample of S records rebuilt and dual-solved SAT
    picks = [S[j * (len(S) - 1) // 63] for j in range(64)]
    t0 = time.time()
    for i in picks:
        r = clo[i]
        pr = cert[i]
        h = dict(m=pr['m'], lam={int(k): v for k, v in pr['lam'].items()},
                 h=pr['h'], alpha_q=pr['alpha_q'])
        cnf = cg.build_global(pr['m'], cg.hit_lm(h))
        assert cnf is not None and cnf.nv == r['nv'] and len(cnf.clauses) == r['nc']
        if r.get('cnf_sha256'):
            assert hashlib.sha256(cg.canonical_cnf_text(cnf).encode()).hexdigest() == r['cnf_sha256']
        for solver in ('cadical195', 'kissat404'):
            with Solver(name=solver, bootstrap_with=cnf.clauses) as s:
                assert s.solve(), ('S sample UNSAT under ' + solver, i)
    print(f'PASS C2: {len(picks)} deterministic S records rebuilt and dual-solved '
          f'SAT ({time.time()-t0:.1f}s)', flush=True)
    # summary file consistency
    summ = json.load(open(os.path.join(HERE, 'certs/delta44_global_closure_summary.json')))
    assert summ['tested_R_surviving_hits'] == 11164
    assert summ['global_closure_U_hits'] == 141
    assert summ['global_closure_S_hits'] == 11023
    assert summ['R_calls_in_tested_hits'] == 223530
    assert summ['R_calls_killed_by_global_closure'] == 2716
    assert summ['R_calls_remaining_after_global_closure'] == 220814
    print('PASS C3: global closure summary exact counts consistent', flush=True)


def main():
    t0 = time.time()
    actual_soundness()
    # scan hits only to validate p partitions count quickly
    import scan_pq1_hits as sph
    cnt, hits = sph.partition_hits(9, 44)
    assert cnt == 15761 and len(hits) == 33947
    check_kneser(hits)
    check_closure()
    print(f'ALL DELTA=44 EXTENSION VERIFIER CHECKS PASSED ({time.time()-t0:.1f}s)')


if __name__ == '__main__':
    main()
