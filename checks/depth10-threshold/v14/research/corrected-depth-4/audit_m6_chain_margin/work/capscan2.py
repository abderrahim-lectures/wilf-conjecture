#!/usr/bin/env python3
import sys, time
from caplp import Slack, solve_cap

def Jmin_of(q, n):
    sl = Slack(q, n)
    # check J=2 first (polytope with P_w=n everywhere, w>=2 ... note w=1 is uncapped anyway)
    r = solve_cap(q, n, 2)
    if r is not None and r[0] <= sl:
        return 2
    # monotone: maxF nonincreasing in J.  binary search on J in [2, q-1]
    lo, hi = 2, q - 1   # lo fails, find first J with success
    rhi = solve_cap(q, n, hi)
    if rhi is None or rhi[0] > sl:
        return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        rm = solve_cap(q, n, mid)
        if rm is not None and rm[0] <= sl:
            hi = mid
        else:
            lo = mid
    return hi

if __name__ == '__main__':
    qlo, qhi = int(sys.argv[1]), int(sys.argv[2])
    for q in range(qlo, qhi + 1):
        t0 = time.time()
        out = []
        for n in range(3, q - 1):
            J = Jmin_of(q, n)
            out.append((n, J))
        print('q=%d' % q, ' '.join('%d:%s' % (n, J) for n, J in out), ' [%.1fs]' % (time.time() - t0), flush=True)
