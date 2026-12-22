#!/usr/bin/env python3
"""Exact scanner for one middle-depth layer (q,L).  Prints JSON summary and
writes residuals (if any) to stdout as JSON lines prefixed RESIDUAL."""
import sys, json, time
from collections import Counter
import middle_lib as M

def scan(q, L, verbose=True):
    t0 = time.time()
    Delta = L - q
    C = L - 2 * q
    assert Delta > 0 and q >= 2
    n_parts = 0
    crude_pairs = []
    # Stream partitions to keep memory small; compute stats and negative-m range
    for lam in M.partitions_iter(Delta, q - 1):
        n_parts += 1
        h, Ppos, Pany = M.partition_stats(lam, q)
        ms = M.negative_m_interval(Ppos, Pany, h, q, L)
        if not ms:
            continue
        for m in ms:
            B3 = min(Pany, Ppos + m - 1 - h)
            assert m * Delta < B3 * L, ("bad negative interval", q, L, lam, m, B3)
            crude_pairs.append((lam, m, h, Ppos, Pany, B3))
    bmatch_kills = 0
    struct_counts = Counter()
    residual = []
    for lam, m, h, Ppos, Pany, B3 in crude_pairs:
        T = (m * Delta) // L + 1
        assert B3 >= T
        Bm = M.bmatch_bound(lam, q, m)
        assert Bm <= B3
        if Bm < T:
            bmatch_kills += 1
            continue
        rs = M.structural_kill(lam, q, m, Delta, L, T)
        if rs:
            for r in rs:
                struct_counts[r] += 1
            continue
        residual.append((lam, m, T, h, Ppos, Pany, Bm))
    summary = {
        'q': q, 'L': L, 'C': C, 'Delta': Delta,
        'partitions': n_parts,
        'crude_negative_pairs': len(crude_pairs),
        'bmatch_kills': bmatch_kills,
        'structural_unique_kills': sum(struct_counts.values()),
        'structural_counts': dict(struct_counts),
        'residual_pairs': len(residual),
        'residuals': [{'lam': list(lam), 'm': m, 'T': T, 'h': h,
                       'Ppos': Ppos, 'Pany': Pany, 'Bmatch': Bm}
                      for lam, m, T, h, Ppos, Pany, Bm in residual],
        'secs': round(time.time() - t0, 2),
    }
    return summary

if __name__ == '__main__':
    layers = []
    for a in sys.argv[1:]:
        q, L = map(int, a.split(','))
        layers.append((q, L))
    for q, L in layers:
        s = scan(q, L)
        out = {k: v for k, v in s.items() if k != 'residuals'}
        print("SUMMARY " + json.dumps(out), flush=True)
        for r in s['residuals']:
            print("RESIDUAL " + json.dumps(r), flush=True)
