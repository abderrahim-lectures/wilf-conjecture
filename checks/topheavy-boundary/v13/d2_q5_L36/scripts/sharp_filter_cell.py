#!/usr/bin/env python3
"""Apply the m3 sharpened-window Hilbert/Macaulay LP to an arbitrary
signature-row file, saving exact Farkas certificates for infeasible rows and
the list of feasible rows.  Generator uses HiGHS (floating point) only to
propose rational duals; every saved dual is exact-checked by
ultramath/smxxgjycj/m3/work/verify_sharp.py before use.

Usage: python3 sharp_filter_cell.py <q> <infile> <prefix>
"""
import gzip, json, os, sys, time
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
MYDIR = os.path.abspath(os.path.join(HERE, '..'))
M3 = HERE  # frozen copies of analytic_core.py and sharp_lp.py live here
sys.path.insert(0, M3)
from analytic_core import build_model, parse_row, exact_check_cert
from sharp_lp import feasible, propose_dual, label_to_json
import verify_sharp

def main():
    q = int(sys.argv[1]); infile = sys.argv[2]; prefix = sys.argv[3]
    rows = []
    for ln in open(infile):
        t = list(map(int, ln.split()))
        if len(t) < 2*q + 6: continue
        rows.append(t)
    data = os.path.dirname(os.path.abspath(infile))
    os.makedirs(data, exist_ok=True)
    feas_path = os.path.join(data, prefix + '_sharp_feasible.txt')
    cert_path = os.path.join(data, prefix + '_sharp_farkas.jsonl.gz')
    t0 = time.time(); nf = nc = failed = 0
    with open(feas_path, 'w') as ff, gzip.open(cert_path, 'wt') as fc:
        for idx, t in enumerate(rows):
            row = parse_row(t, q)
            model = build_model(q, row['alpha'], row['p'], row['aq'],
                                row['m'], row['rho'], sharpen=True)
            if feasible(model):
                nf += 1
                ff.write(' '.join(map(str, t)) + '\n')
                continue
            cert = propose_dual(model)
            if cert is None:
                failed += 1
                print('CERT FAIL row', idx, t, flush=True)
                continue
            y, z = cert
            rec = {
                'q': q, 'L': row['L'], 'alpha': list(row['alpha']),
                'p': list(row['p']), 'aq': row['aq'], 'm': row['m'],
                'rho': row['rho'],
                'y': [[v.numerator, v.denominator] for v in y],
                'zlabel': [[label_to_json(model['row_labels'][ri]),
                            v.numerator, v.denominator]
                           for ri, v in sorted(z.items())],
            }
            fc.write(json.dumps(rec, separators=(',', ':')) + '\n')
            nc += 1
            if (idx + 1) % 500 == 0:
                print(f'progress {idx+1}/{len(rows)} feas={nf} cert={nc} fail={failed} time={time.time()-t0:.1f}s', flush=True)
    print(f'DONE q={q} rows={len(rows)} feasible={nf} certified={nc} failed={failed} time={time.time()-t0:.1f}s', flush=True)

if __name__ == '__main__':
    main()
