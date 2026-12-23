#!/usr/bin/env python3
"""Settle all small-q B4-negative survivors for sparse layer t=35, q>=41.

Exact integer arithmetic only.  Produces certs/t35_jobs.json with the exact
classification counts and the unique SAT jobs; every residual bad m becomes
a Kunz-CNF job.  Run: python3 settle_t35.py
"""
import os, sys, json, hashlib, time
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'inherited')); sys.dont_write_bytecode = True
from m8_verify_helpers import parse_sq, pair_counts_full, bad_m_exact, b_match, parity_kill
from scan_k2dh import _parts_le_tuple

T = 35
EXPECTED_SQ_SHA = 'e200ca54594798b05e32e06d298eaaa56c774bf174f0132bd8b541cc33ba815b'
EXPECTED_SUMMARY = dict(k3_cases=586705570, k3_mp=75, k3_maxpa=39,
                        k3dh=6324912, k3dh_surv=915,
                        k4=22554746, k4_maxpa=14,
                        k4dh=916852, k4dh_surv=1184,
                        k5=27623, k5_maxpa=15)
EXPECTED_NSURV = 1658 + 915 + 1184 + 4

def build_jobs():
    t = T
    fn = os.path.join(HERE, 'logs', 'sq_t35.out')
    data = open(fn, 'rb').read()
    sha = hashlib.sha256(data).hexdigest()
    assert sha == EXPECTED_SQ_SHA, (sha, EXPECTED_SQ_SHA)
    summaries, surv = parse_sq(fn)
    E = EXPECTED_SUMMARY
    assert int(summaries['K3_SUMMARY']['cases']) == E['k3_cases']
    assert int(summaries['K3_SUMMARY']['maxp']) == E['k3_mp']
    assert int(summaries['K3_SUMMARY']['maxpa']) == E['k3_maxpa']
    assert int(summaries['K3DH_SUMMARY']['cases_with_Teq2plus']) == E['k3dh']
    assert int(summaries['K3DH_SUMMARY']['surv']) == E['k3dh_surv']
    assert int(summaries['K4_SUMMARY']['cases']) == E['k4']
    assert int(summaries['K4_SUMMARY']['maxpa']) == E['k4_maxpa']
    assert int(summaries['K4DH_SUMMARY']['cases']) == E['k4dh']
    assert int(summaries['K4DH_SUMMARY']['surv']) == E['k4dh_surv']
    assert int(summaries['K5_SUMMARY']['cases']) == E['k5']
    assert int(summaries['K5_SUMMARY']['maxpa']) == E['k5_maxpa']
    assert len(surv) == EXPECTED_NSURV, len(surv)
    counts = Counter(); jobs = set(); kinds = Counter(r['kind'] for r in surv)
    for r in surv:
        q, A, mu, h = r['q'], r['A'], r['mu'], r['h']
        lam = [q - a for a in A] + list(mu)
        h2, pa2, pp2, pm2, zp2 = pair_counts_full(lam, q)
        assert (h2, pa2, pp2, pm2, zp2) == (h, r['pa'], r['pp'], r['pm'], r['zp']), (r, (h2, pa2, pp2, pm2, zp2))
        bm = bad_m_exact(q, t, h, pa2, pp2, pm2, zp2); Delta = 2 * q + t
        if r['kind'] == 'K5_SURV':
            assert bm == [21], (r, bm)
            assert 21 * Delta - 14 * (q + Delta) == 7 * t > 0
            counts['K5'] += 1; continue
        if r['kind'] == 'K3_SURV':
            As = sorted(A); A1, A2 = As[0], As[1]
            Mrest = max([q - a for a in As[2:]] + list(mu)) if (len(As) > 2 or mu) else 0
            assert (q - A1 - A2 - 1 > Mrest) and (q - 2 * A1 - 1 > Mrest)
            bad3 = [m for m in bm if m % 3 == 0]
            if not bad3:
                counts['K3_closure'] += 1
            else:
                for m in bad3:
                    maxD0 = m * Delta // (q + Delta)
                    bmv = b_match(q, lam, h, m)
                    if bmv <= maxD0:
                        counts['K3_Bmatch'] += 1; continue
                    counts['K3_SAT_jobs'] += 1
                    jobs.add(('K3', q, t, m, A, mu))
            continue
        # K3DH / K4DH
        for m in bm:
            maxD0 = m * Delta // (q + Delta)
            bmv = b_match(q, lam, h, m)
            if bmv <= maxD0:
                counts['DH_Bmatch'] += 1; continue
            pk = parity_kill(q, A, mu, h, m)
            if pk:
                counts['DH_parity'] += 1; continue
            counts['DH_SAT_jobs'] += 1
            jobs.add(('DH', q, t, m, A, mu))
    # A1=1, k=3 dominance-failing branch (omitted by K3 enumeration)
    ncases = nb4 = nimp = nclos = 0
    for q in range(41, 2 * t + 12):
        maxrest = (q - 2) // 2
        for A2 in range(1, 5):
            for A3 in range(A2, (q + 1) // 2 + 1):
                R = t + 1 + A2 + A3 - q
                if R < 0: continue
                for mu in _parts_le_tuple(R, maxrest):
                    lam = [q - 1, q - A2, q - A3] + list(mu)
                    h, pa, pp, pm, zp = pair_counts_full(lam, q)
                    bm = bad_m_exact(q, t, h, pa, pp, pm, zp)
                    ncases += 1
                    if not bm:
                        nb4 += 1; continue
                    Mmu = mu[0] if mu else 0; M0 = max(q - A3, Mmu); A1 = 1
                    assert (q - A1 - A2 - 1 > M0) and (q - 2 * A1 - 1 > M0)
                    if A2 == 2 and Mmu < q - A3 - 2:
                        nimp += 1; continue
                    bad3 = [m for m in bm if m % 3 == 0]
                    if not bad3:
                        nclos += 1; continue
                    Delta = 2 * q + t
                    for m in bad3:
                        maxD0 = m * Delta // (q + Delta)
                        bmv = b_match(q, lam, h, m)
                        if bmv <= maxD0:
                            counts['A1_Bmatch'] += 1; continue
                        counts['A1_SAT_jobs'] += 1
                        jobs.add(('A1', q, t, m, (1, A2, A3), mu))
    stats = dict(cases=ncases, b4_killed=nb4, impossible=nimp, closure_killed=nclos)
    return counts, stats, sorted(jobs), dict(kinds)

def main():
    t0 = time.time()
    counts, stats, jobs, kinds = build_jobs()
    print('survivor kinds', kinds)
    print('kill counts', dict(counts))
    print('A1 stats', stats)
    print('unique jobs', len(jobs), Counter(j[0] for j in jobs))
    tasks = sum(m - 1 for (kind, q, t, m, A, mu) in jobs)
    print('total CNF tasks', tasks)
    print('elapsed %.1fs' % (time.time() - t0))
    os.makedirs(os.path.join(HERE, 'certs'), exist_ok=True)
    with open(os.path.join(HERE, 'certs', 't35_jobs.json'), 'w') as f:
        json.dump(dict(counts=dict(counts), stats=stats, kinds=kinds,
                       jobs=[list(j) for j in jobs]), f, sort_keys=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())
