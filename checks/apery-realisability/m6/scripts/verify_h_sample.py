#!/usr/bin/env python3
"""Independent exact (Fraction) spot check of stored H(q,n) values for
q in the argument list (default 101 115 130 145 150), n<=12."""
import sys, os, json
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_h_farey import breakpoints, H_indep
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def main():
    qs = [int(x) for x in sys.argv[1:]] or [101, 115, 130, 145, 150]
    stored = {}
    for fn in ['H_ext_61_100.json', 'H_ext_101_150.json']:
        p = os.path.join(HERE, 'certs', fn)
        if os.path.exists(p):
            d = json.load(open(p))
            for q, row in d.items():
                stored[int(q)] = {int(n): v for n, v in row.items()}
    cnt = 0
    for q in qs:
        pts = breakpoints(q)
        for n in sorted(stored[q]):
            H, bi = H_indep(q, n, pts)
            assert H == stored[q][n]['H'], (q, n, H, stored[q][n]['H'])
            cnt += 1
    print(f"VERIFIED {cnt} sampled cells at q={qs} exactly")
    print("H SAMPLE VERIFICATION PASSED")
if __name__ == '__main__':
    main()
