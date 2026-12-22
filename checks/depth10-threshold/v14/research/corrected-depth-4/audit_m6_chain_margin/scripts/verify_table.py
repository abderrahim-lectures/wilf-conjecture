#!/usr/bin/env python3
"""Exact verifier for out/cap_table_ext_*.jsonl.

Re-derives every record from the definitions (independent implementation:
CH_layer, the layer-cake integration over the diagonal chain built from
(7.2)); checks
  * coverage: every (q,n) with qlo<=q<=qhi and 3<=n<=q-2 appears exactly once;
  * bound:  CH_layer(q,n,J) == stored ch  and  ch <= Slack(q,n);
  * minimality: J>=3 => CH_layer(q,n,J-1) > Slack(q,n);
  * residual profile count: resid == C(n+J-3,J-2)-1 ;
  * optional --captable: agreement of J with the previously audited
    cap_table.json (q=17..26);
  * optional --residtotals: agreement of the residual totals with the
    numbers recorded in tasks/CORRECTED-DEPTH-4.md for q=23..26.
Exact integer / Fraction arithmetic only.
"""
import sys, json, argparse, hashlib
from fractions import Fraction as F
from math import comb
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from chain_cap import CH_layer, Slack, residual_count

KNOWN_RESID = {23: 2204, 24: 2642, 25: 3608, 26: 2916}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('file')
    ap.add_argument('--captable', default=None)
    ap.add_argument('--qlo', type=int, required=True)
    ap.add_argument('--qhi', type=int, required=True)
    a = ap.parse_args()
    recs = [json.loads(l) for l in open(a.file) if l.strip()]
    seen = {}
    bad = 0
    maxch_gap = None
    for r in recs:
        q, n, J = r['q'], r['n'], r['J']
        assert (q, n) not in seen, ('duplicate', q, n)
        seen[(q, n)] = r
        sl = Slack(q, n)
        ch = CH_layer(q, n, J)
        assert ch == F(r['ch'][0], r['ch'][1]), ('ch mismatch', q, n, J)
        assert ch <= sl, ('bound fails', q, n, J)
        assert r['slack'] == sl, ('slack mismatch', q, n)
        assert r['resid'] == residual_count(q, n, J), ('resid mismatch', q, n)
        if J >= 3:
            assert r['ch_prev'] is not None
            chp = CH_layer(q, n, J - 1)
            assert chp == F(r['ch_prev'][0], r['ch_prev'][1])
            assert chp > sl, ('not minimal', q, n, J)
        else:
            assert r['ch_prev'] is None
        gap = sl - ch
        if maxch_gap is None or gap < maxch_gap[0]:
            maxch_gap = (gap, q, n, J)
    expected = [(q, n) for q in range(a.qlo, a.qhi + 1) for n in range(3, q - 1)]
    missing = [x for x in expected if x not in seen]
    extra = [x for x in seen if x not in set(expected)]
    assert not missing and not extra, (missing[:5], extra[:5])
    print('records verified: %d  (q=%d..%d, 3<=n<=q-2)  exact' % (len(recs), a.qlo, a.qhi))
    print('min (Slack - CH) over records = %s at (q,n,J)=%s' % (maxch_gap[0], maxch_gap[1:]))
    # residual totals for the depths recorded in the task file
    for q in sorted(KNOWN_RESID):
        tot = sum(r['resid'] for r in recs if r['q'] == q)
        bnd = 2 * q - 3
        ok = (tot == KNOWN_RESID[q])
        print('  q=%d residual profiles=%d (task file: %d) %s ; boundary support-{1,2} profiles=%d'
              % (q, tot, KNOWN_RESID[q], 'MATCH' if ok else 'MISMATCH', bnd))
        assert ok
    if a.captable:
        T = json.load(open(a.captable))
        ncmp = 0
        for r in recs:
            q, n = r['q'], r['n']
            if str(q) in T and str(n) in T[str(q)]:
                assert T[str(q)][str(n)]['Jmin'] == r['J'], ('J differs from cap_table', q, n)
                ncmp += 1
        print('agreement with audited cap_table.json: %d records' % ncmp)
    print('SHA256', hashlib.sha256(open(a.file, 'rb').read()).hexdigest(), a.file)
    print('EXACT VERIFICATION PASSED')

if __name__ == '__main__':
    main()
