#!/usr/bin/env python3
"""Generic filter for residual lists of arbitrary selected C values.
Usage: python3 filter_generic.py 45 46 ...  (reads certs/res_C{C}_ours.jsonl)
"""
import hashlib, importlib.util, json, os, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sumset_lib as S

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
CERT = os.path.join(os.path.dirname(HERE), 'certs')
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

def k2_cert(m8, q, m, lam, T):
    sl = sorted(lam, reverse=True)
    L = sl[0]
    sec = sl[1] if len(sl) > 1 else 0
    forced_half = (m % 2 == 0 and lam.count(L) == 1 and
                   sec < q - 2 * (q - L) - 2)
    try:
        info = m8.cert_inv(q, m, lam, T) if forced_half else m8.cert_cos3(q, m, lam, T)
        return info
    except AssertionError as e:
        return {'case': 'K2_hyp_fail', 'error': str(e), 'D_bound': None, 'T': T}

def main():
    Cs = [int(a) for a in sys.argv[1:]] or [45]
    m8 = load_m8()
    input_files = {}
    pairs = []
    for C in Cs:
        p = os.path.join(CERT, 'res_C%d_ours.jsonl' % C)
        input_files[str(C)] = {'path': os.path.relpath(p, REPO),
                               'sha256': sha256(p)}
        with open(p) as fh:
            for line in fh:
                if line.strip():
                    pairs.append(json.loads(line))
    tasks = []
    records = []
    stats = Counter()
    for it in pairs:
        q, L, lam, m, T = it['q'], it['L'], tuple(it['lam']), it['m'], it['T']
        C = L - 2 * q
        assert C in Cs and 19 <= q <= 25
        assert L == q + sum(lam)
        assert T == (m * sum(lam)) // L + 1
        Slev = S.level_sizes(lam, q)
        alive = [rho for rho in range(m - 1)
                 if S.kdc_violation(Slev, q, m, rho) is None]
        rec = {'C': C, 'q': q, 'L': L, 'lam': list(lam), 'm': m,
               'T': T, 'h': len(lam), 'alive_rhos_after_kdc': alive}
        if not alive:
            rec['verdict'] = 'KDC'; stats['KDC'] += 1; records.append(rec); continue
        if S.svoray_kill(m, T):
            rec['verdict'] = 'SVORAY'; stats['SVORAY'] += 1; records.append(rec); continue
        info = k2_cert(m8, q, m, lam, T)
        rec['k2'] = {k: v for k, v in info.items() if k != 'placements'}
        if info.get('D_bound') is not None and info['D_bound'] < T:
            rec['verdict'] = 'K2'; stats['K2'] += 1; records.append(rec); continue
        rec['verdict'] = 'CNF'
        stats['CNF_pairs'] += 1
        stats['CNF_tasks'] += len(alive)
        records.append(rec)
        for rho in alive:
            tasks.append({'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T, 'rho': rho})
    pref = '_'.join(map(str, Cs))
    with open(os.path.join(CERT, 'filter_C%s_audit.json' % pref), 'w') as fh:
        json.dump({'input_files': input_files, 'stats': dict(stats),
                   'records': records}, fh, indent=1, sort_keys=True)
    with open(os.path.join(CERT, 'tasks_C%s_needed.jsonl' % pref), 'w') as fh:
        for t in tasks:
            fh.write(json.dumps(t) + '\n')
    print('Cs=%s pairs=%d stats=%s tasks=%d' % (Cs, len(pairs), dict(stats), len(tasks)))

if __name__ == '__main__':
    main()
