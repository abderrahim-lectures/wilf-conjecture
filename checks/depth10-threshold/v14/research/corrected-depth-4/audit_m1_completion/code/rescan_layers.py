#!/usr/bin/env python3
"""Regenerate residuals for a list of (q,L) layers with the accepted exact
scanner (scan_layer.py on middle_lib) and compare to a saved residual list.
Exact integers only."""
import sys, os, json, time
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import scan_layer

def work(layer):
    q, L = layer
    s = scan_layer.scan(q, L)
    res = [{'q': s['q'], 'L': s['L'], 'lam': r['lam'], 'm': r['m'], 'T': r['T'],
            'h': r['h'], 'Ppos': r['Ppos'], 'Pany': r['Pany'], 'Bmatch': r['Bmatch']}
           for r in s['residuals']]
    return (q, L, s['partitions'], s['crude_negative_pairs'], s['bmatch_kills'],
            s['structural_unique_kills'], s['residual_pairs'], res)

if __name__ == '__main__':
    layers = [tuple(map(int, a.split(','))) for a in sys.argv[1:]]
    t0 = time.time()
    out = {}
    with Pool(min(4, len(layers))) as pool:
        for q, L, np_, cr, bm, st, nr, res in pool.imap_unordered(work, layers):
            print(f"q={q} L={L} parts={np_} crude={cr} bmatch_kills={bm} struct={st} residuals={nr}", flush=True)
            out[(q, L)] = res
    json.dump({f"{q},{L}": v for (q, L), v in out.items()},
              open(os.path.join(HERE, '..', 'certs', 'rescan_' + '_'.join(f'{q}-{L}' for q, L in layers) + '.json'), 'w'))
    print('elapsed', round(time.time() - t0, 1))
