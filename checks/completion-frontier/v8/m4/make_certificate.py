#!/usr/bin/env python3
"""Build results/certificate.json and proposed axiom-path nodes from exact certs."""
import hashlib, json, os, sys
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_all as V

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CERTS = os.path.join(ROOT, 'certs')

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

def main():
    rows = {(r['q'], r['L']): r for r in json.load(open(os.path.join(CERTS, 'scan_summary.json')))}
    rec_status = defaultdict(Counter)
    rec_count = 0
    for line in open(os.path.join(CERTS, 'kunz_records.jsonl')):
        if not line.strip():
            continue
        r = json.loads(line)
        rec_status[(r['q'], r['L'])][r['status']] += 1
        rec_count += 1
    claimed = []
    for q, L in V.CLAIMED:
        s = rows[(q, L)]
        cs = rec_status[(q, L)]
        claimed.append({
            'q': q, 'L': L, 'partitions': s['partitions'],
            'crude_negative_pairs': s['crude_negative_pairs'],
            'bmatch_kills': s['bmatch_kills'],
            'structural_kills': s['structural_kills'],
            'structural_counts': s['structural_counts'],
            'residual_pairs': s['residual_pairs'],
            'rho_tasks': s['rho_tasks'],
            'records': sum(cs.values()),
            'unsat': cs.get('unsat', 0), 'empty': cs.get('empty', 0),
            'sat': cs.get('sat', 0),
        })
    openl = []
    for q, L in V.OPEN_LAYERS:
        s = rows[(q, L)]
        openl.append({k: s[k] for k in ('q','L','partitions','crude_negative_pairs',
                     'bmatch_kills','structural_kills','residual_pairs','rho_tasks')})
    # frontier table
    frontier = {}
    for q in range(6, 19):
        ls = sorted(L for (qq, L) in V.CLAIMED if qq == q)
        base = V.BASE_LMAX[q]
        frontier[str(q)] = {
            'prev_Lmax_completion5': base + 1,
            'new_Lmax_proved': max(ls),
            'claimed_layers': ls,
            'counterexample_min_L': max(ls) + 1,
        }
    cert = {
        'member': 'm4', 'swarm': 'smxy17dm3', 'direction': 'd10',
        'title': 'Small-depth completion/Wilf frontier extended for q=6..18',
        'arithmetic': 'exact Python ints + exact CNF cadical; no floating point in any assertion',
        'claimed_layers_count': len(claimed),
        'claimed_totals': {
            k: sum(c[k] for c in claimed) for k in
            ('partitions','crude_negative_pairs','bmatch_kills','structural_kills',
             'residual_pairs','rho_tasks','records','unsat','empty','sat')
        },
        'record_total': rec_count,
        'claimed_layers': claimed,
        'open_layers': openl,
        'frontier': frontier,
        'hashes': {
            'certs/scan_summary.json': sha256(os.path.join(CERTS,'scan_summary.json')),
            'certs/residuals_all.jsonl': sha256(os.path.join(CERTS,'residuals_all.jsonl')),
            'certs/kunz_records.jsonl': sha256(os.path.join(CERTS,'kunz_records.jsonl')),
        },
    }
    os.makedirs(os.path.join(ROOT, 'results'), exist_ok=True)
    with open(os.path.join(ROOT, 'results', 'certificate.json'), 'w') as fh:
        json.dump(cert, fh, indent=1, sort_keys=True)
    print("wrote results/certificate.json claimed_layers=%d records=%d" % (len(claimed), rec_count))
    print("claimed totals:", json.dumps(cert['claimed_totals'], sort_keys=True))

if __name__ == '__main__':
    main()
