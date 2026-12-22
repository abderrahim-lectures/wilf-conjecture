"""Exhaustive concentrated search: gens x_i = m + t_i, 0<t_1<...<t_{n-1}<m; all rho, q."""
import itertools, heapq
from math import comb
from search_n import wvec, valid, W0, Phi

def run(n, MMAX, QMAX):
    ngen = n-1
    res = {}
    neg = []
    for m in range(5, MMAX+1):
        for ts in itertools.combinations(range(1, m), ngen):
            gens = [m+t for t in ts]
            # need gens primitive & distinct: check via valid() later
            # compute wvec of all gens once? validity depends on rho, q only through conductor
            for q in range(4, QMAX+1):
                for rho in range(0, m):
                    c = q*m - rho
                    if c <= gens[-1]+1: continue
                    if not valid(m, gens, rho, q): continue
                    w = W0(m, gens, rho, q, n)
                    key = (n,q)
                    if key not in res or w < res[key][0]:
                        res[key] = (w, m, gens, rho, q, Phi(n,q))
                    if w < 0: neg.append((w,m,gens,rho,q))
    print("n=%d negative cases: %d" % (n, len(neg)))
    for k in sorted(res): print(" ", k, res[k])
    print("  most negative:", sorted(neg)[:6])

if __name__ == '__main__':
    run(3, 26, 10)
