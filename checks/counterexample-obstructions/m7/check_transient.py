#!/usr/bin/env python3
"""Check fast_scan2 transient output against eventual classifier output and stabilized pairs."""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
from run_dp_cpp import parse_classifier, stabilized_pairs
from parse_fast_scan import parse_scan

def main():
    ts = [int(x) for x in sys.argv[1:]] or list(range(19, 27))
    for t in ts:
        S = parse_classifier(os.path.join(HERE, f'ce_t{t}.out'))
        t0 = time.time()
        rows = parse_scan(os.path.join(HERE, f'fast_scan_t{t}.out'))
        shapes = set(r[1] for r in rows)
        extra = shapes - set(S)
        # pair counts agree with classification
        badpc = 0
        for (q, key, h, pa, pp, a3) in rows:
            h0, pa0, pp0 = S[key][:3]
            if (h, pa, pp) != (h0, pa0, pp0):
                badpc += 1
        pairs = set((key, m) for (q, key, h, pa, pp, a3) in rows for m in a3)
        stab = stabilized_pairs(S, t)
        qs = sorted(set(r[0] for r in rows))
        print(f"t={t}: rows={len(rows)} active_shapes={len(shapes)} eventual={len(S)} extra={len(extra)} "
              f"paircount_mismatch={badpc} transient_pairs={len(pairs)} stabilized={len(stab)} "
              f"pair_extra={len(pairs-stab)} q={qs[0]}..{qs[-1]} time={time.time()-t0:.1f}s")
        assert not extra, sorted(extra)[:5]
        assert badpc == 0
        assert pairs <= stab, sorted(pairs - stab)[:5]

if __name__ == '__main__':
    main()
