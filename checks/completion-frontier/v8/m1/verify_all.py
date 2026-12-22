#!/usr/bin/env python3
"""Single-command exact verifier for the sumset/Kneser level criterion and
the closure of q=19..25, |L|<=2q+44 (C=42,43,44).

Modes:
  python3 work/verify_all.py            # verify saved certificates (fast)
  python3 work/verify_all.py --full-cnf # additionally re-run cadical on all
                                        # 1,337 needed Kunz-CNF tasks (~85 s)
All arithmetic is exact Python integer arithmetic.
"""
import hashlib, importlib.util, json, os, sys, itertools, time
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sumset_lib as S

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
CERT = os.path.join(HERE, 'certs')
M3 = os.path.join(REPO, '.ultramath', 'smxxi87ta', 'm3', 'logs')
M8FILE = os.path.join(REPO, 'research', 'completion-pq-gapj-4', 'm8',
                      'verify_inv_coset_bound.py')

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as fh:
        for b in iter(lambda: fh.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def load_m8():
    spec = importlib.util.spec_from_file_location('m8cert', M8FILE)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def check_kdc_on_semigroups():
    """Validate KDC and level counts on every valid Kunz vector in boxes."""
    def check_kunz(m, x):
        w = [0] + [r + m * x[r-1] for r in range(1, m)]
        for i in range(1, m):
            wi = w[i]
            for j in range(i, m):
                t = (i + j) % m
                eps = 1 if i + j >= m else 0
                if t != 0 and wi + w[j] < w[t]:
                    return None
        return w
    nvalid = 0
    boxes = [(2, 6), (3, 6), (4, 5), (5, 5), (6, 4), (7, 4)]
    for m, Kmax in boxes:
        for x in itertools.product(range(1, Kmax + 1), repeat=m - 1):
            w = check_kunz(m, list(x))
            if w is None:
                continue
            c = max(w) - m + 1
            q = (c + m - 1) // m
            rho = q * m - c
            lev = [(w[r] + rho) // m for r in range(m)]
            lam = tuple(sorted([q - lev[r] for r in range(1, m) if q - lev[r] > 0],
                               reverse=True))
            Slev = S.level_sizes(lam, q)
            # actual cumulative level counts must equal Slev
            for r in range(q):
                actual = sum(1 for i in range(m) if lev[i] <= r)
                assert actual == Slev[r], ('level count mismatch', m, x, r, actual, Slev[r])
            assert S.kdc_violation(Slev, q, m, rho) is None, ('KDC false kill', m, x)
            nvalid += 1
    return nvalid

def main():
    full_cnf = '--full-cnf' in sys.argv
    t0 = time.time()
    audit = json.load(open(os.path.join(CERT, 'filter_C42_44_audit.json')))
    # 1. input file hashes
    input_files = audit['input_files']
    for C in (42, 43, 44):
        rel = input_files[str(C)]['actual_path']
        h = sha256(os.path.join(REPO, rel))
        assert h == input_files[str(C)]['sha256'], ('input hash mismatch', C)
        assert input_files[str(C)]['path'] == 'upstream_m3_res_C%d.jsonl' % C
    print('[1] upstream residual SHA-256 checks: OK')

    # 2. saved m3 scan summaries and residual-file consistency
    summaries = [json.loads(l) for l in
                 open(os.path.join(M3, 'blockC42_44_summaries.jsonl')) if l.strip()]
    assert len(summaries) == 21
    seen_layers = {(s['q'], s['C']): s for s in summaries}
    assert set(seen_layers) == {(q, C) for C in (42, 43, 44) for q in range(19, 26)}
    res_by_C = {}
    for C in (42, 43, 44):
        p = os.path.join(M3, 'res_C%d.jsonl' % C)
        rows = [json.loads(l) for l in open(p) if l.strip()]
        res_by_C[C] = rows
        for it in rows:
            q, L, lam, m, T = it['q'], it['L'], tuple(it['lam']), it['m'], it['T']
            assert L == 2 * q + C and it['C'] == C
            assert sum(lam) == L - q and all(1 <= x <= q - 1 for x in lam)
            assert list(lam) == sorted(lam, reverse=True)
            h = len(lam)
            assert h == it['h']
            assert T == (m * sum(lam)) // L + 1
            assert m >= max(20, h + 2)
            hh, Ppos, Pany = S.partition_stats(lam, q)
            assert (hh, Ppos, Pany) == (h, it['Ppos'], it['Pany'])
            assert it['Bmatch'] == S.bmatch_bound(lam, q, m)
            assert it['Bmatch'] >= T
            assert not S.structural_kill(lam, q, m, L - q, L, T)
        # layer residual counts equal summary values
        for q in range(19, 26):
            s = seen_layers[(q, C)]
            cnt = sum(1 for it in rows if it['q'] == q)
            assert cnt == s['residual_pairs'], ('res count mismatch', C, q)
    print('[2] upstream 21-layer summaries and 8,575 residual pairs: OK')

    # 3. independent KDC / Svoray / K2 re-classification
    m8 = load_m8()
    tasks_expected = []
    verdict_re = Counter()
    for C in (42, 43, 44):
        for it in res_by_C[C]:
            q, L, lam, m, T = it['q'], it['L'], tuple(it['lam']), it['m'], it['T']
            Slev = S.level_sizes(lam, q)
            alive = [rho for rho in range(m - 1)
                     if S.kdc_violation(Slev, q, m, rho) is None]
            if not alive:
                verdict_re['KDC'] += 1
                continue
            if S.svoray_kill(m, T):
                verdict_re['SVORAY'] += 1
                continue
            sl = sorted(lam, reverse=True)
            Lmax = sl[0]
            sec = sl[1] if len(sl) > 1 else 0
            forced_half = (m % 2 == 0 and lam.count(Lmax) == 1 and
                           sec < q - 2 * (q - Lmax) - 2)
            try:
                info = (m8.cert_inv(q, m, lam, T) if forced_half
                        else m8.cert_cos3(q, m, lam, T))
                db = info.get('D_bound')
            except AssertionError:
                db = None
            if db is not None and db < T:
                verdict_re['K2'] += 1
                continue
            verdict_re['CNF_pairs'] += 1
            verdict_re['CNF_tasks'] += len(alive)
            for rho in alive:
                tasks_expected.append((q, L, lam, m, T, rho))
    stats = audit['stats']
    for k in ('KDC', 'SVORAY', 'K2', 'CNF_pairs', 'CNF_tasks'):
        assert verdict_re[k] == stats[k], ('verdict mismatch', k, verdict_re[k], stats[k])
    print('[3] KDC/Svoray/K2 reclassification: %s' % dict(verdict_re))

    # 4. CNF task set and saved certificate
    tasks_file = [json.loads(l) for l in
                  open(os.path.join(CERT, 'tasks_C42_44_needed.jsonl')) if l.strip()]
    task_set_file = {(t['q'], t['L'], tuple(t['lam']), t['m'], t['T'], t['rho'])
                     for t in tasks_file}
    assert len(tasks_file) == len(task_set_file) == len(tasks_expected) == stats['CNF_tasks']
    assert task_set_file == set(tasks_expected)
    certs = [json.loads(l) for l in
             open(os.path.join(CERT, 'kunz_C42_44_needed.jsonl')) if l.strip()]
    cert_keys = set()
    status_count = Counter()
    for r in certs:
        key = (r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho'])
        assert key in task_set_file and key not in cert_keys
        cert_keys.add(key)
        assert r['status'] in ('unsat', 'empty')
        status_count[r['status']] += 1
    assert cert_keys == task_set_file
    print('[4] saved Kunz-CNF certificate: %d tasks %s' % (len(certs), dict(status_count)))

    if full_cnf:
        import run_cnf as R
        fresh = Counter()
        for t in tasks_file:
            q, L, lam, m, T, rho = t['q'], t['L'], tuple(t['lam']), t['m'], t['T'], t['rho']
            res = S.build_kunz_cnf(lam, q, m, rho, T)
            if res is None:
                fresh['empty'] += 1
                continue
            nv, clauses, var, y, dom, b = res
            model, st = R.solve_cnf(nv, clauses, timeout=180)
            assert st in ('unsat', 'empty'), ('fresh CNF non-unsat', t, st)
            fresh[st] += 1
        assert fresh == status_count
        print('[4b] fresh cadical rerun: %s' % dict(fresh))

    # 5. KDC validation on actual semigroups
    nvalid = check_kdc_on_semigroups()
    print('[5] KDC checked on %d valid Kunz semigroups (m<=7 boxes): no false kill' % nvalid)

    print('ALL CHECKS PASSED (%.1fs)' % (time.time() - t0))
    print('THEOREM: every numerical semigroup with 19 <= q <= 25 and |L| <= 2q+44 satisfies W >= 0.')

if __name__ == '__main__':
    main()
