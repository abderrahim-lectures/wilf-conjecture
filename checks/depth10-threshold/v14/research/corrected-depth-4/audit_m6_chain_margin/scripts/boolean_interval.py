#!/usr/bin/env python3
"""Exact integer check of the Boolean truncation-defect inequality

   max( max_{2<=k<=q} F_q^{(k)}(n), M^{noB}_q(n) ) <= Slack_q(n)

(Proposition 4.3 values, results/general-profiles.md) on the interval
   ceil((q+2)/2) <= n <= q-2
for 17 <= q <= QMAX, and census of the failing n below the interval.
Exact Python integers only.
"""
import sys
from math import comb
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from chain_cap import Slack

def Fk(q, n, k):
    return q * comb(n + k - 2, k) - (n - 1) * comb(n + k - 2, k - 1) - comb(n + q - 3, q - 1)

def MnoB(q, n):
    return -(n - 1) * n - comb(n + q - 3, q - 1)

def bool_max(q, n):
    return max([MnoB(q, n)] + [Fk(q, n, k) for k in range(2, q + 1)])

def main():
    Q = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    fails = 0; cells = 0; below_fail = []
    for q in range(17, Q + 1):
        lo = -((-(q + 2)) // 2)          # ceil((q+2)/2)
        for n in range(lo, q - 1):
            cells += 1
            if bool_max(q, n) > Slack(q, n):
                fails += 1
                if fails < 10:
                    print('FAIL in interval', q, n)
        for n in range(3, lo):
            if bool_max(q, n) > Slack(q, n):
                below_fail.append((q, n))
    print('interval cells checked: %d  (17<=q<=%d, ceil((q+2)/2)<=n<=q-2), failures: %d'
          % (cells, Q, fails))
    print('failing n below the interval: %d cells' % len(below_fail))
    assert fails == 0
    print('BOOLEAN INTERVAL CHECK PASSED')

if __name__ == '__main__':
    main()
