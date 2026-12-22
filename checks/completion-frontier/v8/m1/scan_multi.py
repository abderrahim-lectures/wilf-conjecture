#!/usr/bin/env python3
"""Parallel exact residual scanner for selected C layers q=19..25.
Usage: python3 scan_multi.py 45 [46 ...] [--procs=4]"""
import json, os, sys, time
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sumset_lib as S

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(os.path.dirname(HERE), 'certs')

def scan_layer(args):
    C, q = args
    L = 2 * q + C
    Delta = L - q
    t0 = time.time()
    n_parts = 0
    crude = []
    for lam in S.partitions_iter(Delta, q - 1):
        n_parts += 1
        h, Ppos, Pany = S.partition_stats(lam, q)
        ms = S.negative_m_interval(Ppos, Pany, h, q, L)
        if not ms:
            continue
        for m in ms:
            B3 = min(Pany, Ppos + m - 1 - h)
            assert m * Delta < B3 * L
            crude.append((lam, m, h, Ppos, Pany, B3))
    bm_kill = 0
    struct_counts = Counter()
    residual = []
    for lam, m, h, Ppos, Pany, B3 in crude:
        T = (m * Delta) // L + 1
        assert B3 >= T
        Bm = S.bmatch_bound(lam, q, m)
        assert Bm <= B3
        if Bm < T:
            bm_kill += 1
            continue
        rs = S.structural_kill(lam, q, m, Delta, L, T)
        if rs:
            for r in rs:
                struct_counts[r] += 1
            continue
        residual.append({'q': q, 'L': L, 'C': C, 'lam': list(lam),
                         'm': m, 'T': T, 'h': h, 'Ppos': Ppos,
                         'Pany': Pany, 'Bmatch': Bm})
    summary = {'q': q, 'L': L, 'C': C, 'Delta': Delta,
               'partitions': n_parts, 'crude_negative_pairs': len(crude),
               'bmatch_kills': bm_kill,
               'structural_unique_kills': sum(struct_counts.values()),
               'structural_counts': dict(struct_counts),
               'residual_pairs': len(residual),
               'secs': round(time.time() - t0, 2)}
    return summary, residual

def main():
    procs = 4
    Cs = []
    for a in sys.argv[1:]:
        if a.startswith('--procs='):
            procs = int(a.split('=', 1)[1])
        else:
            Cs.append(int(a))
    if not Cs:
        Cs = [45]
    tasks = [(C, q) for C in Cs for q in range(19, 26)]
    t0 = time.time()
    with Pool(procs) as pool:
        results = pool.map(scan_layer, tasks)
    summaries = [s for s, _ in results]
    for C in Cs:
        rows = []
        for s, res in results:
            if s['C'] == C:
                rows.extend(res)
        rows.sort(key=lambda r: (r['q'], r['m'], tuple(r['lam']), r['T']))
        with open(os.path.join(CERT, 'res_C%d_ours.jsonl' % C), 'w') as fh:
            for r in rows:
                fh.write(json.dumps(r) + '\n')
        print('C=%d residual_pairs=%d' % (C, len(rows)), flush=True)
    with open(os.path.join(CERT, 'scan_summaries_C%s.json' %
                           '_'.join(map(str, Cs))), 'w') as fh:
        json.dump(summaries, fh, indent=1, sort_keys=True)
    for s in summaries:
        print('DONE C=%d q=%d L=%d parts=%d crude=%d bm=%d struct=%d res=%d %.1fs' % (
            s['C'], s['q'], s['L'], s['partitions'], s['crude_negative_pairs'],
            s['bmatch_kills'], s['structural_unique_kills'], s['residual_pairs'],
            s['secs']), flush=True)
    print('ALL_DONE elapsed=%.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
