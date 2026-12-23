#!/usr/bin/env python3
"""Audit of the numerical/observational claims in the m6 chain-margin report
against out/cap_table_ext_17_200.jsonl (exact ints/Fractions via audit_cap).

Also records one discrepancy found by the audit: the report's observed
formula J_min(q,3)=ceil((2q+8)/3) fails for q == 1 (mod 3), 37 <= q <= 199.
"""
import os, json
from math import comb
import importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('audit_cap', os.path.join(HERE, 'audit_cap.py'))
ac = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ac)

def ceil3(x):
    return -((-x) // 3)

def main():
    ext_path = os.path.join(ac.PKG, 'audit_m6_chain_margin', 'out', 'cap_table_ext_17_200.jsonl')
    ext = [json.loads(l) for l in open(ext_path) if l.strip()]
    byqn = {(r['q'], r['n']): r for r in ext}
    # non-Boolean cells at q=200
    nb = sorted(r['n'] for r in ext if r['q'] == 200 and r['J'] > 2)
    exp = [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,23,25,29,34,40,50,67,100]
    assert nb == exp, (nb, exp)
    print('M6 CLAIM PASS: non-Boolean cells at q=200:', nb)
    # residual totals
    for q, e in [(27, 4048), (30, 5281), (33, 9839), (40, 24289), (60, 172803), (100, 3435264)]:
        tot = sum(r['resid'] for r in ext if r['q'] == q)
        assert tot == e, (q, tot, e)
    print('M6 CLAIM PASS: residual totals q=27,30,33,40,60,100 reproduced')
    # J=2 exactly on the Boolean interval
    badint = 0
    for r in ext:
        q, n, J = r['q'], r['n'], r['J']
        lo = -((-(q + 2)) // 2)
        if lo <= n <= q - 2 and J != 2:
            badint += 1
    assert badint == 0
    print('M6 CLAIM PASS: J_min=2 on all ceil((q+2)/2)<=n<=q-2, 17<=q<=200')
    # J_min(q,3) formula claim
    mism = []
    for q in range(17, 201):
        J = byqn[(q, 3)]['J']
        pred = ceil3(2 * q + 8)
        if J != pred:
            mism.append((q, J, pred))
    assert all(q % 3 == 1 and q >= 37 and J == pred - 1 for q, J, pred in mism)
    assert len(mism) == 55
    # exact witness at q=37
    q, n = 37, 3
    sl = ac.Slack(q, n)
    assert sl == 279
    ch26 = ac.CH_layer(q, n, 26); ch27 = ac.CH_layer(q, n, 27); ch28 = ac.CH_layer(q, n, 28)
    assert ch26 > sl and ch27 <= sl and ch28 <= sl
    print(f'M6 CLAIM DISCREPANCY: J_min(q,3)=ceil((2q+8)/3) fails at {len(mism)} values '
          f'(q=37..199, q%3==1); actual J_min(q,3)=ceil((2q+8)/3)-1.')
    print(f'  witness q=37: Slack={sl}, CH(26)={ch26} > Slack, CH(27)={ch27} <= Slack, '
          f'CH(28)={ch28} <= Slack; table J={byqn[(q,3)]["J"]}.')
    # also verify residual count formula consistency for q=37 n=3
    print(f'  table record q=37 n=3: J={byqn[(q,3)]["J"]}, resid={byqn[(q,3)]["resid"]}, '
          f'comb(n+J-3,J-2)-1={comb(n+byqn[(q,3)]["J"]-3, byqn[(q,3)]["J"]-2)-1}')
    json.dump({'jmin_q3_mismatches': [list(x) for x in mism],
               'witness_q37': {'slack': sl, 'ch26': str(ch26), 'ch27': str(ch27),
                               'ch28': str(ch28), 'table_J': byqn[(q, n)]['J']}},
              open(os.path.join(HERE, 'out_m6_claims.json'), 'w'), indent=1)
    print('AUDIT_M6_CLAIMS DONE (1 observational discrepancy recorded)')

if __name__ == '__main__':
    main()
