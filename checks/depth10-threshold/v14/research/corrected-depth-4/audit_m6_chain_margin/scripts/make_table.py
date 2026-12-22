#!/usr/bin/env python3
"""Generate the exact cap-table certificate file for depths qlo..qhi.

For every q in [qlo,qhi] and every 3 <= n <= q-2 the record holds
  J      : least J in [2,q-1] with CH(q,n,J) <= Slack(q,n)
  ch     : [num,den] reduced fraction  CH(q,n,J)
  slack  : Slack(q,n)   (integer)
  resid  : number of residual profiles at (q,n) = C(n+J-3,J-2)-1
  ch_prev: [num,den] CH(q,n,J-1) when J >= 3 (certifies minimality), else null
"""
import sys, json, time, hashlib
from fractions import Fraction as F
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from chain_cap import CH_closed, CH_layer, Slack, Jmin, residual_count

def main():
    qlo, qhi, outpath = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    t0 = time.time()
    recs = []
    for q in range(qlo, qhi + 1):
        for n in range(3, q - 1):
            sl = Slack(q, n)
            J = Jmin(q, n, CH_closed)
            assert J is not None, (q, n)
            ch = CH_closed(q, n, J)
            assert ch == CH_layer(q, n, J)
            assert ch <= sl
            ch_prev = CH_closed(q, n, J - 1) if J >= 3 else None
            if ch_prev is not None:
                assert ch_prev > sl
            recs.append({'q': q, 'n': n, 'J': J,
                         'ch': [ch.numerator, ch.denominator],
                         'slack': sl,
                         'resid': residual_count(q, n, J),
                         'ch_prev': None if ch_prev is None else [ch_prev.numerator, ch_prev.denominator]})
        if q % 10 == 0 or q == qlo:
            print('q=%d  records=%d  %.1fs' % (q, len(recs), time.time() - t0), flush=True)
    with open(outpath, 'w') as f:
        for r in recs:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    h = hashlib.sha256(open(outpath, 'rb').read()).hexdigest()
    print('wrote %s  records=%d  sha256=%s' % (outpath, len(recs), h))

if __name__ == '__main__':
    main()
