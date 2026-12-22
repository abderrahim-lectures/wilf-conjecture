#!/usr/bin/env python3
"""Coordinator exact verifier for the KDC/Svoray/K2/Cnf C=45,46,47 extension.
Re-checks every residual invariant, re-classifies all pairs, checks exact task
sets and CNF statuses, and compares the saved 2-core scan regenerations.
Exact Python integers only."""
import os, sys, json, collections, importlib.util, time
HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, '..'))
ROOT = os.path.abspath(os.path.join(PKG, '..', '..', '..'))
sys.path.insert(0, HERE)
import sumset_lib as S
spec = importlib.util.spec_from_file_location(
    'm8', os.path.join(ROOT, 'research', 'completion-pq-gapj-4', 'm8',
                       'verify_inv_coset_bound.py'))
M8 = importlib.util.module_from_spec(spec); spec.loader.exec_module(M8)
CERT = os.path.join(PKG, 'certs')

def k2(q, m, lam, T):
    sl = sorted(lam, reverse=True); L = sl[0]; sec = sl[1] if len(sl) > 1 else 0
    forced = (m % 2 == 0 and lam.count(L) == 1 and sec < q - 2 * (q - L) - 2)
    try:
        info = M8.cert_inv(q, m, lam, T) if forced else M8.cert_cos3(q, m, lam, T)
        return info.get('D_bound')
    except AssertionError:
        return None

def main():
    t0 = time.time()
    for C in [45, 46, 47]:
        res = [json.loads(l) for l in open(f'{CERT}/res_C{C}_ours.jsonl') if l.strip()]
        audit = json.load(open(f'{CERT}/filter_C{C}_audit.json'))
        stats = collections.Counter(); tasks = []
        for it in res:
            q, L, lam, m, T = it['q'], it['L'], tuple(it['lam']), it['m'], it['T']
            assert L == 2 * q + C and L == q + sum(lam)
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
        tf = [json.loads(l) for l in open(f'{CERT}/tasks_C{C}_needed.jsonl') if l.strip()]
        tset = {(t['q'], t['L'], tuple(t['lam']), t['m'], t['T'], t['rho']) for t in tf}
        assert len(tf) == len(tset) == len(tasks) and tset == set(tasks)
        kf = [json.loads(l) for l in open(f'{CERT}/kunz_C{C}_needed.jsonl') if l.strip()]
        kcount = collections.Counter((r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho']) for r in kf)
        assert len(kf) == len(kcount) == len(tset) and set(kcount) == tset
        assert all(v == 1 for v in kcount.values())
        assert all(r['status'] in ('unsat', 'empty') for r in kf)
        st = collections.Counter(r['status'] for r in kf)
        print('C=%d PASS pairs=%d stats=%s statuses=%s secs=%.1f' % (
            C, len(res), dict(stats), dict(st), time.time() - t0), flush=True)
    # optional regeneration comparison if logs were copied in
    for C in [45, 46, 47]:
        rp = os.path.join(PKG, 'logs', f'regen_C{C}_residuals.jsonl')
        sp = os.path.join(PKG, 'logs', f'regen_C{C}_summaries.jsonl')
        if os.path.exists(rp) and os.path.exists(sp):
            def load_res(path):
                c = collections.Counter()
                for l in open(path):
                    if l.strip():
                        r = json.loads(l)
                        c[(r['q'], r['L'], r['C'], r['m'], r['T'], r['h'],
                           r['Ppos'], r['Pany'], r['Bmatch'], tuple(r['lam']))] += 1
                return c
            a = load_res(f'{CERT}/res_C{C}_ours.jsonl')
            b = load_res(rp)
            # res_C45_ours has C field = 45 etc.
            assert a == b, f'regen residual mismatch C={C}'
            print(f'PASS regen residual match C={C}: {sum(b.values())} lines')
    print('ALL C45/C46/C47 VERIFIER CHECKS PASSED')

if __name__ == '__main__':
    main()
