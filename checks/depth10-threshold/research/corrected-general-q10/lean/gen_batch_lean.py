#!/usr/bin/env python3
"""Emit a Lean file batch-checking selected q=10 base dual certificates."""
import sys, os, gzip, json
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '../../..'))
sys.path.insert(0, os.path.join(REPO, '.ultramath/smxwhupda/m1'))
import q10_base

def ratstr(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"

def encode_rec(rec):
    p = tuple(rec['p']); lam = F(rec['lam']); mu = F(rec['mu']); op = bool(rec['op'])
    m = q10_base.base_model(p, lam, mu, op)
    rows = m['rows']; ubs = [ub for d, ub in rows]; c = m['c']
    free = sorted(m.get('free', ())); const = m['const']
    y = [(ri, F(num, den)) for ri, num, den in rec['y']]
    rows_s = ';'.join(','.join(f"{k}:{ratstr(v)}" for k, v in sorted(d.items()) if v != 0)
                      for d, ub in rows)
    ubs_s = ','.join(ratstr(u) for u in ubs)
    c_s = ','.join(ratstr(v) for v in c)
    free_s = ','.join(str(k) for k in free)
    y_s = ','.join(f"{ri}:{ratstr(v)}" for ri, v in y)
    n = rec['n']
    shift = q10_base.Phi(10, n) - q10_base.Bfun(10, n)
    target = F(-1) - shift
    s = '|'.join([str(m['N']), rows_s, ubs_s, c_s, free_s, ratstr(const), y_s, ratstr(target)])
    return s, m

# (file, key) targets
targets = [
    ('.ultramath/smxwhupda/m1/certs/base_n5_6.jsonl.gz', dict(n=5, p=[1,0,0,0,1,0,1,2], lam='0', mu='0', op=0)),
    ('.ultramath/smxwhupda/m1/certs/base_n5_6.jsonl.gz', dict(n=5, p=[4,1,0,0,0,0,0,0], lam='0', mu='1/9', op=1)),
    ('.ultramath/smxwhupda/m1/certs/base_n5_6.jsonl.gz', dict(n=6, p=[5,1,0,0,0,0,0,0], lam='0', mu='1/9', op=1)),
    ('.ultramath/smxwhupda/m1/certs/base_n5_6.jsonl.gz', dict(n=5, p=[1,0,1,1,1,1,0,0], lam='2/3', mu='5/7', op=1)),
    ('.ultramath/smxwhupda/m1/certs/base_n5_6.jsonl.gz', dict(n=6, p=[2,1,1,1,1,0,0,0], lam='5/6', mu='5/6', op=0)),
    ('.ultramath/smxwhupda/m1/certs/base_n7.jsonl.gz', dict(n=7, p=[6,1,0,0,0,0,0,0], lam='0', mu='1/9', op=1)),
    ('.ultramath/smxwhupda/m1/certs/base_n7.jsonl.gz', dict(n=7, p=[2,1,1,1,1,1,0,0], lam='4/5', mu='5/6', op=1)),
    ('.ultramath/smxwhupda/m1/certs/base_n8.jsonl.gz', dict(n=8, p=[1,7,0,0,0,0,0,0], lam='1/2', mu='5/9', op=1)),
    ('.ultramath/smxwhupda/m1/certs/base_n3_4.jsonl.gz', dict(n=3, p=[1,2,0,0,0,0,0,0], lam='1/2', mu='5/9', op=1)),
    ('.ultramath/smxwhupda/m1/certs/base_n3_4.jsonl.gz', dict(n=4, p=[3,1,0,0,0,0,0,0], lam='0', mu='1/9', op=1)),
    ('.ultramath/smxwhupda/m1/certs/base_n8.jsonl.gz', dict(n=8, p=[7,1,0,0,0,0,0,0], lam='0', mu='1/9', op=1)),
    ('.ultramath/smxwhupda/m1/certs/base_n9_p0.jsonl.gz', dict(n=9, p=[7,2,0,0,0,0,0,0], lam='0', mu='1/9', op=1)),
]
found = {}
byfile = {}
for ti, (rel, key) in enumerate(targets):
    byfile.setdefault(rel, []).append((ti, key))
for rel, items in byfile.items():
    path = os.path.join(REPO, rel)
    todo = list(items)
    try:
        with gzip.open(path, 'rt') as f:
            for line in f:
                if not todo:
                    break
                try:
                    r = json.loads(line)
                except Exception:
                    continue
                for it in list(todo):
                    ti, key = it
                    if all(r.get(k) == v for k, v in key.items()):
                        found[ti] = r
                        todo.remove(it)
    except Exception as e:
        print('read error', rel, e)
    for ti, key in todo:
        print('MISSING', rel, key)

lines = []
lines.append("import DualCertificateString\n")
lines.append("set_option maxHeartbeats 4000000\n")
lines.append("open DualCertificateString\n")
lines.append("open DualCertificate\n\n")
lines.append("namespace CertQ10Batch\n\n")
lines.append("def encodedList : List String := [\n")
meta = []
for i, (rel, key) in enumerate(targets):
    rec = found.get(i)
    if rec is None:
        continue
    s, m = encode_rec(rec)
    lit = s.replace('\\', '\\\\').replace('"', '\\"')
    lines.append(f"  -- {i}: n={rec['n']} p={rec['p']} lam={rec['lam']} mu={rec['mu']} op={rec['op']} N={m['N']} M={len(m['rows'])} ysup={len(rec['y'])}\n")
    lines.append(f"  \"{lit}\",\n")
    meta.append((i, rel, key, len(s), m['N'], len(m['rows']), len(rec['y']), rec.get('lb')))
lines.append("]\n\n")
lines.append("theorem batch_ok : encodedList.all checkString = true := by\n  native_decide\n\n")
lines.append("theorem batch_sound (h : encodedList.all checkString = true) :\n")
lines.append("    ∀ s ∈ encodedList, ∃ d : ModelData, parseData s = some d ∧\n")
lines.append("      ∀ x : ℕ → ℚ,\n")
lines.append("        (∀ k < d.N, k ∉ d.free → 0 ≤ x k) →\n")
lines.append("        (∀ ri < d.rows.length,\n")
lines.append("          rowEvalList x (d.rows.getD ri []) ≤ d.ubs.getD ri 0) →\n")
lines.append("        d.target < d.const + objEval d.N d.c x := by\n")
lines.append("  intro s hs\n")
lines.append("  exact checkString_sound (List.all_eq_true.mp h s hs)\n\n")
lines.append("end CertQ10Batch\n")
open(os.path.join(HERE, 'CertQ10Batch.lean'), 'w').write(''.join(lines))
print('wrote CertQ10Batch.lean with', len(meta), 'cases')
for m in meta: print(m)
