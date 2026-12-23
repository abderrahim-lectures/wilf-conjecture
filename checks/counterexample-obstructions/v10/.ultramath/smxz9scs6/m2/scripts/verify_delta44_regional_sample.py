#!/usr/bin/env python3
"""Exact verifier for the Delta=44 regional-closure + reflection sample.

Rebuilds every sampled regional CNF (and reflection CNF where regional SAT),
checks nv/nc/SHA-256, re-solves with cadical195 (and kissat404 for every U),
checks selection rule and summary counts, and directly verifies regional Kunz
closure + reflection duality on all actual q=9 level vectors m<=6.
All arithmetic exact Python integers; no floating point.
"""
import os, sys, json, time, hashlib
from collections import Counter

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'lib'))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
import closure_regional as cr
import verify_filters
import delta44_regional_sample as drs
from pysat.solvers import Solver


def actual_regional_soundness():
    vecs = verify_filters.enumerate_actual_m6()
    npq1 = 0
    for (m, rho, lv) in vecs:
        q = 9
        rstar, eps = __import__('sat_realise').rho_params(m, rho)
        L = [0] + list(lv)
        assert L[rstar] == q
        for r in range(1, m):
            assert L[r] >= 1 + eps[r] and L[r] <= q
        for r in range(1, m):
            for s in range(r, m):
                t = (r + s) % m
                if t == 0:
                    continue
                import sat_realise as sr
                assert L[t] <= L[r] + L[s] + sr.kappa(r, s, eps)
        for r in range(1, m):
            if r == rstar:
                continue
            rp = (rstar - r) % m
            if rp == 0:
                continue
            need = q if (r <= rstar and rp <= rstar) else q + 1
            assert L[r] + L[rp] >= need, ('reflection violated', m, rho, r)
        prim = verify_filters.prim_by_level(m, 9, rho, lv)
        if prim.get(9, 0) == 1:
            npq1 += 1
    print(f'PASS R0: regional Kunz closure + reflection duality hold on all '
          f'{len(vecs)} actual q=9 vectors m<=6 ({npq1} p_q=1)', flush=True)


def main():
    t0 = time.time()
    actual_regional_soundness()
    cert = {json.loads(l)['idx']: json.loads(l)
            for l in open(os.path.join(HERE, 'certs/delta44_presat.jsonl')) if l.strip()}
    clo = {json.loads(l)['idx']: json.loads(l)
           for l in open(os.path.join(HERE, 'certs/delta44_global_closure.jsonl')) if l.strip()}
    Uset = {i for i, r in clo.items() if r['status'] == 'U'}
    picks = drs.select_calls(cert, Uset)
    recs = [json.loads(l) for l in open(os.path.join(HERE, 'certs/delta44_regional_sample.jsonl')) if l.strip()]
    assert len(recs) == len(picks) == 100
    assert [(r['idx'], r['rho']) for r in recs] == picks
    nU = nS = nE = 0
    for rec in recs:
        idx = rec['idx']; rho = rec['rho']
        pr = cert[idx]
        assert idx not in Uset
        assert pr['status'][rho - pr['rho_lo']] == 'R'
        m = pr['m']; q = 9
        assert rec['m'] == m and rec['slack'] == pr['bound'][rho] - pr['alpha_q']
        lm = Counter({q - int(d): mu for d, mu in pr['lam'].items()})
        lm[q] += m - 1 - pr['h']
        cnf = cr.build_regional(m, rho, lm)
        if cnf is None:
            assert rec['regional_status'] == 'empty'
            nE += 1
            continue
        assert rec['regional_status'] in ('U', 'S')
        assert rec['regional_nv'] == cnf.nv and rec['regional_nc'] == len(cnf.clauses)
        with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
            sat = s.solve()
        st = 'S' if sat else 'U'
        assert st == rec['regional_status'], ('regional status mismatch', idx, rho)
        if st == 'U':
            nU += 1
            sha = hashlib.sha256(cr.canonical_cnf_text(cnf).encode()).hexdigest()
            assert sha == rec['regional_sha256']
            with Solver(name='kissat404', bootstrap_with=cnf.clauses) as s:
                assert not s.solve()
            assert rec['reflect_status'] == 'U'
        else:
            nS += 1
            rc = cr.build_regional_reflect(m, rho, lm)
            assert rc is not None
            assert rec['reflect_nv'] == rc.nv and rec['reflect_nc'] == len(rc.clauses)
            with Solver(name='cadical195', bootstrap_with=rc.clauses) as s:
                sat2 = s.solve()
            rst = 'S' if sat2 else 'U'
            assert rst == rec['reflect_status'], ('reflect status mismatch', idx, rho)
            if rst == 'U':
                sha = hashlib.sha256(cr.canonical_cnf_text(rc).encode()).hexdigest()
                assert sha == rec['reflect_sha256']
                with Solver(name='kissat404', bootstrap_with=rc.clauses) as s:
                    assert not s.solve()
    summary = json.load(open(os.path.join(HERE, 'certs/delta44_regional_sample_summary.json')))
    assert summary['sample_count'] == 100
    assert summary['regional_U'] == nU and summary['regional_S'] == nS
    assert summary['regional_empty'] == nE
    refU = sum(1 for r in recs if r['regional_status'] == 'S' and r['reflect_status'] == 'U')
    assert summary['reflect_added_U'] == refU
    assert summary['final_U_after_reflect'] == nU + refU
    assert summary['final_S_after_reflect'] == nS - refU
    assert summary['residual_calls_after_global_closure'] == 220814
    print(f'PASS R1: 100 regional sample calls rebuilt/re-solved: regional_U={nU} '
          f'regional_S={nS} reflect_added_U={refU} final_U={nU+refU}', flush=True)
    print(f'ALL DELTA=44 REGIONAL SAMPLE CHECKS PASSED ({time.time()-t0:.1f}s)', flush=True)


if __name__ == '__main__':
    main()
