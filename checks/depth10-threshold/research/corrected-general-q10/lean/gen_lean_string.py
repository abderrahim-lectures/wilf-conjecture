#!/usr/bin/env python3
"""Generate a Lean file checking one dual certificate record via compact string encoding."""
import sys, os, gzip, json, argparse
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '../../..'))
sys.path.insert(0, os.path.join(REPO, 'research/depth9-all-profiles'))
sys.path.insert(0, os.path.join(REPO, '.ultramath/smxwhupda/m1'))
import models
import q10_base

def ratstr(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"

def build_model(kind, rec):
    p = tuple(rec['p']); lam = F(rec['lam']); mu = F(rec['mu']); op = bool(rec['op'])
    if kind == 'q10base':
        return q10_base.base_model(p, lam, mu, op)
    if kind == 'modelA':
        return models.build_linear_model(p, lam, mu, op)
    if kind == 'moment':
        return models.build_moment_model(p, lam, mu, op)
    if kind == 'activity':
        return models.build_activity_model(p[0]-1, p[1], lam, mu, op)
    if kind == 'base':
        return models.base_model(p, lam, mu, op, with_C=False)
    raise ValueError(kind)

def encode(kind, rec):
    m = build_model(kind, rec)
    rows = m['rows']; ubs = [ub for d, ub in rows]; c = m['c']
    free = sorted(m.get('free', ())); const = m['const']
    y = [(ri, F(num, den)) for ri, num, den in rec['y']]
    rows_s = ';'.join(','.join(f"{k}:{ratstr(v)}" for k, v in sorted(d.items()) if v != 0)
                      for d, ub in rows)
    ubs_s = ','.join(ratstr(u) for u in ubs)
    c_s = ','.join(ratstr(v) for v in c)
    free_s = ','.join(str(k) for k in free)
    y_s = ','.join(f"{ri}:{ratstr(v)}" for ri, v in y)
    target = F(-1)
    if kind == 'q10base':
        n = rec['n']
        target = F(-1) - (q10_base.Phi(10, n) - q10_base.Bfun(10, n))
    s = '|'.join([str(m['N']), rows_s, ubs_s, c_s, free_s, ratstr(const), y_s, ratstr(target)])
    return s, m

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--kind', required=True, choices=['q10base','base','modelA','moment','activity'])
    ap.add_argument('--file', required=True)
    ap.add_argument('--index', type=int, default=0)
    ap.add_argument('--name', default='Cert')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    with gzip.open(a.file, 'rt') as f:
        for i, line in enumerate(f):
            if i == a.index:
                rec = json.loads(line); break
        else:
            raise SystemExit('index out of range')
    s, m = encode(a.kind, rec)
    # Lean string literal escape (no backslash/quote expected, but escape)
    lit = s.replace('\\', '\\\\').replace('"', '\\"')
    text = []
    text.append("import DualCertificateString\n")
    text.append("set_option maxHeartbeats 4000000\n")
    text.append("open DualCertificateString\n\n")
    text.append(f"namespace {a.name}\n\n")
    text.append(f"def encoded : String := \"{lit}\"\n\n")
    text.append("theorem cert_ok : checkString encoded = true := by\n")
    text.append("  native_decide\n\n")
    text.append("end " + a.name + "\n")
    open(a.out, 'w').write(''.join(text))
    print('wrote', a.out, 'encoded chars', len(s), 'N', m['N'], 'M', len(m['rows']), 'ysup', len(rec['y']))

if __name__ == '__main__':
    main()
