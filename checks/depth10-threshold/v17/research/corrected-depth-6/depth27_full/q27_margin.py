#!/usr/bin/env python3
"""Exact margin-propagation reduction for the q=27 residual universe.

Imports the accepted exact chain-cap / margin formulas from
research/corrected-depth-4/audit_m6_chain_margin/scripts (read-only).
Outputs q27_residual_after_margin.jsonl with exact margins and SHA256.
"""
import os, sys, json, hashlib, time
from fractions import Fraction as F
from math import comb

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..', '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'research/corrected-depth-4/audit_m6_chain_margin/scripts'))
from chain_cap import Jmin, Slack, CH_closed, CH_layer
from margin import margin_J, margin_profile, residual_profiles

Q = 27
t0 = time.time()
out = []
summary = {}
for n in range(3, Q - 1):
    Jm = Jmin(Q, n)
    if Jm is None or Jm <= 2:
        continue
    # exact Jmin agrees with the extended cap table record (when present)
    tot = 0; kept = 0; covJ = 0; covP = 0
    for p in residual_profiles(Q, n, Jm):
        tot += 1
        Jp = max(j for j in range(1, len(p) + 1) if p[j - 1] > 0)
        m1 = margin_J(Q, n, Jp)
        if m1 >= 0:
            covJ += 1
            continue
        m2 = margin_profile(Q, p)
        if m2 >= 0:
            covP += 1
            continue
        kept += 1
        out.append({'q': Q, 'n': n, 'p': list(p), 'Jmax': Jp,
                    'Jmin': Jm,
                    'margin_J': [m1.numerator, m1.denominator],
                    'margin_profile': [m2.numerator, m2.denominator]})
    summary[n] = dict(Jmin=Jm, total=tot, covJ=covJ, covP=covP, kept=kept)
    print('n=%2d Jmin=%2d total=%4d covJ=%4d covP=%4d kept=%4d  %.1fs' %
          (n, Jm, tot, covJ, covP, kept, time.time() - t0), flush=True)

print('TOTAL kept', len(out), 'elapsed %.1f' % (time.time() - t0))
fn = 'q27_residual_after_margin.jsonl'
with open(fn, 'w') as f:
    for r in out:
        f.write(json.dumps(r, sort_keys=True) + '\n')
print('SHA256', hashlib.sha256(open(fn, 'rb').read()).hexdigest(), fn)
json.dump({'q': Q, 'summary': summary, 'kept_total': len(out),
           'sha256': hashlib.sha256(open(fn, 'rb').read()).hexdigest()},
          open('q27_margin_summary.json', 'w'), indent=1, sort_keys=True)
