#!/usr/bin/env python3
import gzip, json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from analytic_core import build_model, exact_check_cert, parse_row
import width_lp_q4 as W
from fractions import Fraction as F

def label_to_json(x):
    if isinstance(x, (tuple, list)):
        return [label_to_json(y) for y in x]
    return x

def main():
    q = int(sys.argv[1]); infile = sys.argv[2]; prefix = sys.argv[3]
    rows = [list(map(int, ln.split())) for ln in open(infile) if ln.strip() and len(ln.split()) >= 2*q+6]
    data = os.path.join(HERE, '..', 'data')
    out_f = os.path.join(data, prefix + '_width_feasible.txt')
    out_c = os.path.join(data, prefix + '_width_farkas.jsonl.gz')
    out_x = os.path.join(data, prefix + '_width_fail.txt')
    nf = nc = nx = 0; fails = []
    t0 = time.time()
    with open(out_f, 'w') as ff, gzip.open(out_c, 'wt') as fc:
        for idx, t in enumerate(rows):
            row = parse_row(t, q)
            model = build_model(q, row['alpha'], row['p'], row['aq'], row['m'], row['rho'], sharpen=True, use_width=True)
            if W.feasible(model):
                nf += 1; ff.write(' '.join(map(str, t)) + '\n'); continue
            cert = W.propose_dual(model)
            if cert is None:
                nx += 1; fails.append(t); continue
            y, z = cert
            rec = {'q': q, 'L': row['L'], 'alpha': list(row['alpha']), 'p': list(row['p']),
                   'aq': row['aq'], 'm': row['m'], 'rho': row['rho'],
                   'y': [[v.numerator, v.denominator] for v in y],
                   'zlabel': [[label_to_json(model['row_labels'][ri]), v.numerator, v.denominator]
                              for ri, v in sorted(z.items())]}
            fc.write(json.dumps(rec, separators=(',', ':')) + '\n')
            nc += 1
            if (idx + 1) % 500 == 0:
                print(f'progress {idx+1}/{len(rows)} feas={nf} cert={nc} fail={nx} time={time.time()-t0:.1f}s', flush=True)
    with open(out_x, 'w') as fx:
        for t in fails:
            fx.write(' '.join(map(str, t)) + '\n')
    print(f'DONE q={q} rows={len(rows)} feasible={nf} certified={nc} failed={nx} time={time.time()-t0:.1f}s', flush=True)
    return 0
if __name__ == '__main__':
    sys.exit(main())
