#!/usr/bin/env python3
"""Build the margin-propagation tables and the reduced residual profile lists.

Outputs
  out/margin_table.json      : aggregate per (q,n,Jmax) margin_J values (exact fractions)
  out/residual_after_margin_q23_26.jsonl : the profiles NOT covered by the cap
        certificate nor by the margin propagation at q=23..26 (with exact margins)
"""
import sys, json, hashlib, time
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from chain_cap import Jmin, Slack, CH_closed
from margin import margin_J, margin_profile, count_Jmax, residual_profiles

QMAX = 34

def main():
    t0 = time.time()
    tab = {}
    agg = {}
    for q in range(23, QMAX + 1):
        old = 0; new = 0; nJ = 0
        for n in range(3, q - 1):
            Jm = Jmin(q, n)
            row = {}
            for Jp in range(2, q - 1):
                cnt = count_Jmax(n, Jp)
                if cnt == 0:
                    continue
                m = margin_J(q, n, Jp)
                row[Jp] = [m.numerator, m.denominator]
                old_cov = (Jm is not None and Jp >= Jm)
                new_cov = old_cov or (m >= 0)
                if not old_cov: old += cnt
                if not new_cov: new += cnt
                nJ += 1
            tab.setdefault(str(q), {})[str(n)] = row
        agg[q] = (old, new, nJ)
        print('q=%2d  old_resid=%6d  after_margin=%6d  (Jmax cells=%d)  %.1fs'
              % (q, old, new, nJ, time.time() - t0), flush=True)
    json.dump(tab, open('out/margin_table.json', 'w'))
    json.dump({str(k): v for k, v in agg.items()}, open('out/margin_agg.json', 'w'))

    # explicit reduced residual lists q=23..26 (both criteria)
    recs = []
    for q in (23, 24, 25, 26):
        for n in range(3, q - 1):
            Jm = Jmin(q, n)
            if Jm is None or Jm <= 2:
                continue
            for p in residual_profiles(q, n, Jm):
                Jp = max(j for j in range(1, len(p) + 1) if p[j - 1] > 0)
                m1 = margin_J(q, n, Jp)
                if m1 >= 0:
                    continue
                m2 = margin_profile(q, p)
                if m2 >= 0:
                    continue
                recs.append({'q': q, 'n': n, 'p': list(p), 'Jmax': Jp,
                             'margin_J': [m1.numerator, m1.denominator],
                             'margin_profile': [m2.numerator, m2.denominator]})
    fn = 'out/residual_after_margin_q23_26.jsonl'
    with open(fn, 'w') as f:
        for r in recs:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    per = {}
    for r in recs:
        per[r['q']] = per.get(r['q'], 0) + 1
    print('reduced residual list:', len(recs), per)
    print('SHA256', hashlib.sha256(open(fn, 'rb').read()).hexdigest(), fn)
    print('SHA256', hashlib.sha256(open('out/margin_table.json', 'rb').read()).hexdigest(), 'out/margin_table.json')

if __name__ == '__main__':
    main()
