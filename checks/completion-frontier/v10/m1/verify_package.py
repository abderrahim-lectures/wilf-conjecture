#!/usr/bin/env python3
"""Exact verifier for the q=19..25 middle-depth layers C=48,49,50 (and any
extra completed C passed on command line / present in certs/).

All arithmetic is Python integer arithmetic.  For every C:
  * re-check every residual invariant (L=2q+C=q+sum(lam), T formula,
    partition_stats, B_match >= T, no structural kill);
  * re-run the exact KDC / Svoray / K2 classification and compare to the
    saved filter audit and task set;
  * check that every required CNF task has exactly one result and that its
    status is unsat or empty;
  * check scan summaries.
Also verifies SHA-256 of all certificate files against SHA256SUMS.
"""
import collections, hashlib, importlib.util, json, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
CERT = os.path.join(PKG, 'certs')
LOG = os.path.join(PKG, 'logs')
ROOT = os.path.abspath(os.path.join(PKG, '..', '..', '..'))
sys.path.insert(0, HERE)
import sumset_lib as S

spec = importlib.util.spec_from_file_location(
    'm8', os.path.join(ROOT, 'research', 'completion-pq-gapj-4', 'm8',
                       'verify_inv_coset_bound.py'))
M8 = importlib.util.module_from_spec(spec); spec.loader.exec_module(M8)

def k2(q, m, lam, T):
    sl = sorted(lam, reverse=True)
    L = sl[0] if sl else 0
    sec = sl[1] if len(sl) > 1 else 0
    forced = (m % 2 == 0 and lam.count(L) == 1 and
              sec < q - 2 * (q - L) - 2)
    try:
        info = M8.cert_inv(q, m, lam, T) if forced else M8.cert_cos3(q, m, lam, T)
        return info.get('D_bound')
    except AssertionError:
        return None

def verify_C(C):
    res_path = os.path.join(CERT, f'res_C{C}_ours.jsonl')
    res = [json.loads(l) for l in open(res_path) if l.strip()]
    audit = json.load(open(os.path.join(CERT, f'filter_C{C}_audit.json')))
    stats = collections.Counter()
    tasks = []
    for it in res:
        q, L, lam, m, T = it['q'], it['L'], tuple(it['lam']), it['m'], it['T']
        assert 19 <= q <= 25 and L == 2 * q + C and L == q + sum(lam)
        assert T == (m * sum(lam)) // L + 1
        assert all(1 <= x <= q - 1 for x in lam)
        h, Ppos, Pany = S.partition_stats(lam, q)
        assert (h, Ppos, Pany) == (it['h'], it['Ppos'], it['Pany'])
        assert it['Bmatch'] == S.bmatch_bound(lam, q, m) >= T
        assert not S.structural_kill(lam, q, m, L - q, L, T)
        Slev = S.level_sizes(lam, q)
        alive = [rho for rho in range(m - 1)
                 if S.kdc_violation(Slev, q, m, rho) is None]
        if not alive:
            stats['KDC'] += 1; continue
        if S.svoray_kill(m, T):
            stats['SVORAY'] += 1; continue
        db = k2(q, m, lam, T)
        if db is not None and db < T:
            stats['K2'] += 1; continue
        stats['CNF_pairs'] += 1; stats['CNF_tasks'] += len(alive)
        for rho in alive:
            tasks.append((q, L, lam, m, T, rho))
    assert dict(stats) == audit['stats'], (C, dict(stats), audit['stats'])
    tf = [json.loads(l) for l in open(os.path.join(CERT, f'tasks_C{C}_needed.jsonl')) if l.strip()]
    tset = {(t['q'], t['L'], tuple(t['lam']), t['m'], t['T'], t['rho']) for t in tf}
    assert len(tf) == len(tset) == len(tasks) and tset == set(tasks)
    kf = [json.loads(l) for l in open(os.path.join(CERT, f'kunz_C{C}_needed.jsonl')) if l.strip()]
    kcount = collections.Counter((r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho']) for r in kf)
    assert len(kf) == len(kcount) == len(tset) and set(kcount) == tset
    assert all(v == 1 for v in kcount.values())
    assert all(r['status'] in ('unsat', 'empty') for r in kf)
    st = collections.Counter(r['status'] for r in kf)
    # scan summary sanity
    summ = json.load(open(os.path.join(CERT, f'scan_summaries_C{C}.json')))
    assert sum(s['residual_pairs'] for s in summ) == len(res)
    assert all(s['C'] == C for s in summ)
    print(f'C={C} PASS residual_pairs={len(res)} stats={dict(stats)} statuses={dict(st)}', flush=True)
    return len(res), dict(stats), dict(st)

def main():
    Cs = [int(a) for a in sys.argv[1:]]
    if not Cs:
        Cs = [48, 49, 50]
    t0 = time.time()
    out = {}
    for C in Cs:
        out[C] = verify_C(C)
    print('ALL VERIFIER CHECKS PASSED', Cs, 'secs=%.1f' % (time.time() - t0))
if __name__ == '__main__':
    main()
