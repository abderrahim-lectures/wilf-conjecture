#!/usr/bin/env python3
"""Exact verifier for sparse layer t=30 (q >= 41, |L| <= 3q+30 => W >= 0).

Combines:
  * Theorem 2 (uniform large-q analytic theorem, q >= Q(30)=126);
  * exact k=2 dominance-failing scan (m8/m3 scan_k2df replication, 0 survivors);
  * exact k=2 dominance-holding scan (0 survivors);
  * exact small-q enumeration logs/sq_t30.out (hash-pinned) and settlement of
    all 129 B4-negative survivors by order-3 closure, exact B_match flow,
    involution parity, the Z/21Z five-subset lemma, and 432 saved exact
    Kunz-CNF certificates re-solved UNSAT by cadical195 and kissat404;
  * exact A1=1 k=3 dominance-failing branch enumeration and obstruction lemma.
All arithmetic exact Python int / Fraction / exact CNF SAT. No floats.
Run: python3 verify_t30.py [--fast]   (--fast skips the 87s k2df rescan,
                                       checking the saved scan output instead).
"""
import os, sys, json, hashlib, re, subprocess, time
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
from scan_k2df import (admissible, admissible_raw, audit_admissibility,
                       pair_counts as pair_counts_simple, A1kill_of, check_k1,
                       scan_k2df)
from scan_k2dh import scan_k2dh
from sat_kunz_resid import build_cnf
from m8_verify_helpers import (pair_counts_full, bad_m_exact, b_match,
                               parity_kill, parse_sq, check_five_subset_lemma,
                               check_involution_parity_finite, verify_k3df_A1)
from pysat.solvers import Cadical195, Kissat404

EXPECTED_SQ_SHA = 'c0a09853120bef2f66b9d43041fcd8cb35ad317c51645ebdb77e063da8fc9d13'
EXPECTED_SUMMARY = dict(k3_cases=99384958, k3_mp=60, k3_maxpa=29,
                        k3dh=1257625, k3dh_surv=17,
                        k4=4418511, k4_maxpa=14,
                        k4dh=185992, k4dh_surv=50,
                        k5=3555, k5_maxpa=15)
EXPECTED_K3DF_A1 = dict(cases=10921, b4_killed=10833, impossible=82,
                        closure_killed=6)

def main():
    fast = '--fast' in sys.argv
    t0 = time.time()
    # 0. basic exact audits
    cnt = audit_admissibility()
    print(f"OK [0] admissibility criterion audited on {cnt} triples")
    assert check_involution_parity_finite()
    print("OK [0] involution parity finite audit (even m<=12)")
    check_five_subset_lemma()
    print("OK [0] five-subset sum lemma in Z/21Z: 15504 subsets, 0 perfect-sum")

    # 1. small-q exact enumeration output
    fn = os.path.join(HERE, 'logs', 'sq_t30.out')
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
    assert len(surv) == 129
    print(f"OK [1] sq_t30.out hash and summaries; {len(surv)} B4-negative small-q survivors")

    # 2. classify every small-q survivor exactly and collect residual SAT jobs
    counts = Counter()
    sat_jobs = []
    manifest_expected = {}
    for r in surv:
        q, t, A, mu, h = r['q'], 30, r['A'], r['mu'], r['h']
        lam = [q - a for a in A] + list(mu)
        h2, pa2, pp2, pm2, zp2 = pair_counts_full(lam, q)
        assert (h2, pa2, pp2, pm2, zp2) == (h, r['pa'], r['pp'], r['pm'], r['zp'])
        bm = bad_m_exact(q, t, h, pa2, pp2, pm2, zp2)
        Delta = 2 * q + t
        if r['kind'] == 'K5_SURV':
            assert bm == [21], (r, bm)
            assert 21 * Delta - 14 * (q + Delta) == 7 * t > 0
            counts['K5 killed by 5-subset lemma, D<=14'] += 1
            continue
        if r['kind'] == 'K3_SURV':
            As = sorted(A); A1, A2 = As[0], As[1]
            Mrest = max([q - a for a in As[2:]] + list(mu)) if (len(As) > 2 or mu) else 0
            assert (q - A1 - A2 - 1 > Mrest) and (q - 2 * A1 - 1 > Mrest), r
            bad3 = [m for m in bm if m % 3 == 0]
            if not bad3:
                counts['K3 killed by closure (no bad m divisible by 3)'] += 1
            else:
                counts['K3 residual SAT jobs (m entries)'] += len(bad3)
                for m in bad3:
                    sat_jobs.append(('K3', q, t, m, A, mu))
            continue
        # K3DH / K4DH
        for m in bm:
            maxD0 = m * Delta // (q + Delta)
            bmv = b_match(q, lam, h, m)
            if bmv <= maxD0:
                counts['DH killed by exact B_match flow'] += 1
                continue
            pk = parity_kill(q, A, mu, h, m)
            if pk:
                counts['DH killed by involution parity'] += 1
                continue
            counts['DH residual SAT jobs (m entries)'] += 1
            sat_jobs.append(('DH', q, t, m, A, mu))
    # remove exact duplicate jobs (the K4DH list above generated each once)
    sat_jobs_unique = sorted(set(sat_jobs), key=lambda x:(x[0],x[1],x[3],x[4],x[5]))
    print("OK [2] small-q settlement:", dict(counts))
    print(f"       residual SAT jobs: {len(sat_jobs_unique)} unique jobs")
    assert len(sat_jobs_unique) == 20, len(sat_jobs_unique)
    counts_jobs = Counter((j[0],j[1],j[3],j[4],j[5]) for j in sat_jobs_unique)
    assert len(counts_jobs) == 20
    # 15 K3 jobs + 5 DH jobs expected
    assert sum(1 for j in sat_jobs_unique if j[0]=='K3') == 15
    assert sum(1 for j in sat_jobs_unique if j[0]=='DH') == 5

    # 3. verify all saved Kunz-CNF certificates
    certdir = os.path.join(HERE, 'certs', 't30')
    man_path = os.path.join(HERE, 'certs', 't30_manifest.jsonl')
    recs = [json.loads(line) for line in open(man_path)]
    seen = Counter()
    for rec in recs:
        kind = 'K3' if rec['kind'].startswith('K3') else 'DH'
        q, t, m, rho = rec['q'], rec['t'], rec['m'], rec['rho']
        A = tuple(rec['A']); mu = tuple(rec['mu'])
        Delta = 2 * q + t
        assert rec['Delta'] == Delta
        K = (m * Delta + rho) // (q + Delta) + 1
        assert rec['K'] == K
        cl, nid = build_cnf(q, t, m, rho, A, mu, K)
        assert nid == rec['nvars'] and len(cl) == rec['nclauses'], rec
        path = os.path.join(certdir, rec['file'])
        txt = open(path).read()
        sha = hashlib.sha256(txt.encode()).hexdigest()
        assert sha == rec['sha256']
        exp_txt = f"p cnf {nid} {len(cl)}\n" + ''.join(' '.join(map(str,c)) + ' 0\n' for c in cl)
        assert txt == exp_txt, (path, 'CNF text mismatch')
        with Cadical195(bootstrap_with=cl) as s:
            assert not s.solve(), (path, 'cadical SAT!')
        with Kissat404(bootstrap_with=cl) as s:
            assert not s.solve(), (path, 'kissat SAT!')
        seen[(kind, q, t, m, A, mu)] += 1
    assert len(recs) == 432
    for (kind, q, t, m, A, mu) in sat_jobs_unique:
        key = (kind, q, t, m, A, mu)
        assert seen[key] == m - 1, (key, seen[key], m - 1)
    print(f"OK [3] {len(recs)} saved CNF certificates: sha/text match, all UNSAT under cadical195 and kissat404; all 20 jobs x (m-1) rho covered")

    # 4. A1=1 k=3 dominance-failing branch (omitted by old K3 enumeration)
    ex = verify_k3df_A1(30)
    assert ex == EXPECTED_K3DF_A1, ex
    print(f"OK [4] A1=1 k3-df branch: {ex}")

    # 5. k=2 dominance-holding scan
    st2 = scan_k2dh(30, verbose=False)
    assert st2['survivors'] == [] and st2['closure_failing_checked'] == 0, st2
    # independent k2dh_scan output check (our own scan)
    k2dh_out = open(os.path.join(HERE, 'logs', 'k2dh_scan_t30.out')).read()
    assert 'B4-negative survivors=0' in k2dh_out
    print(f"OK [5] k=2 dh: {st2['partitions']} |T|>=4 partitions all closure-holding; independent margin scan 0 survivors")

    # 6. k=2 dominance-failing branch
    if fast and os.path.exists(os.path.join(HERE, 'logs', 'm8_scan_k2df_t30.out')):
        txt = open(os.path.join(HERE, 'logs', 'm8_scan_k2df_t30.out')).read()
        assert 'survivors=0' in txt and 'checked=1106199' in txt
        print("OK [6] k=2 df: saved exact scan t=30 checked=1106199 survivors=0 (--fast)")
    else:
        check_k1(30)
        st = scan_k2df(30, verbose=False)
        assert st['survivors'] == [] and st['checked'] == 1106199, st
        print(f"OK [6] k=2 df: checked={st['checked']} B4_killed={st['killed']} survivors=0 min_B4={st['minf']}; q>=126 closed analytically (Theorem B)")

    # 7. Theorem B large-q uniform branch at t=30: Q(30)=126
    Kval = (2 * (30 + 5)) // 5 + 2
    Q = max(41, 4 * 30 + 2, 30 + 6 * Kval)
    assert Kval == 16 and Q == 126
    print(f"OK [7] Theorem B: Q(30)={Q}, all q>=126 closed analytically")
    print(f"ALL SPARSE LAYER t=30 CHECKS PASSED (elapsed {time.time()-t0:.1f}s)")
    return 0

if __name__ == '__main__':
    sys.exit(main())
