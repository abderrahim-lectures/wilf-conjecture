#!/usr/bin/env python3
"""Exact cap table: for each q in [17,Q] and 3<=n<=q-2 find the least J with CH(q,n,J) <= Slack(q,n)."""
import sys, json, time
from fractions import Fraction as F
from math import comb
from capformula import CH, Slack

def Jmin_exact(q, n):
    sl = Slack(q, n)
    for J in range(2, q):
        if CH(q, n, J) <= sl:
            return J
    return None

if __name__ == '__main__':
    qlo, qhi = int(sys.argv[1]), int(sys.argv[2])
    out = {}
    t0 = time.time()
    for q in range(qlo, qhi + 1):
        row = {}
        for n in range(3, q - 1):
            J = Jmin_exact(q, n)
            row[n] = J
        out[q] = row
        print('q=%d done [%.1fs]' % (q, time.time() - t0), flush=True)
    json.dump({str(q): {str(n): v for n, v in row.items()} for q, row in out.items()},
              open('capJ_%d_%d.json' % (qlo, qhi), 'w'))
