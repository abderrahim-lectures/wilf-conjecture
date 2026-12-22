#!/usr/bin/env python3
import sys, time, json
from math import comb
from caplp import Slack, solve_cap

def Fk(q,n,k): return q*comb(n+k-2,k)-(n-1)*comb(n+k-2,k-1)-comb(n+q-3,q-1)
def MnoB(q,n): return -(n-1)*n-comb(n+q-3,q-1)
def bool_max(q,n): return max([MnoB(q,n)]+[Fk(q,n,k) for k in range(2,q+1)])

def Jmin_of(q, n):
    sl = Slack(q, n)
    if bool_max(q, n) <= sl:
        return 2
    tol = abs(sl) * 1e-9 + 1e-6
    def ok(J):
        r = solve_cap(q, n, J)
        return r is not None and r[0] <= sl + tol
    if ok(3):
        return 3
    lo, hi = 3, q - 1
    if not ok(hi):
        return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid): hi = mid
        else: lo = mid
    return hi

if __name__ == '__main__':
    qlo, qhi = int(sys.argv[1]), int(sys.argv[2])
    T = json.load(open('../../../smxxp7k8a/m6/out/cap_table.json'))
    res = {}
    for q in range(qlo, qhi + 1):
        t0 = time.time()
        out = []
        for n in range(3, q - 1):
            J = Jmin_of(q, n)
            out.append((n, J))
        res[q] = out
        s = ' '.join('%d:%s' % (n, J) for n, J in out)
        chk = ''
        if str(q) in T:
            exp = [T[str(q)][str(n)]['Jmin'] for n in range(3, q - 1) if str(n) in T[str(q)]]
            got = [J for n, J in out if str(n) in T[str(q)]]
            chk = ' MATCH' if exp == got else ' MISMATCH exp=%s got=%s' % (exp, got)
        print('q=%d' % q, s, ' [%.1fs]' % (time.time() - t0) + chk, flush=True)
    json.dump(res, open('capscan_%d_%d.json' % (qlo, qhi), 'w'))
