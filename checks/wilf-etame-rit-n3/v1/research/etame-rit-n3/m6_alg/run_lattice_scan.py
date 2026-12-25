#!/usr/bin/env python3
"""Exact scan of degree-lex initial-monomial downsets of cyclic lattice ideals.
For each m=1..M, for every surjective slope a in (Z/m)^3, compute the
degree-lex minimal monomial in each residue class; the resulting downset X_a
has size m and phi_a=a.u mod m is a bijection X_a -> Z/m by construction.
We compute the exact RIT check: a greedy matching gives a lower bound on vm;
only if the greedy margin is <0 do we compute exact vm (subset DP / networkx).
"""
import sys, itertools, math, time, os, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lattice_standard import standard_downset
from exact_lib import graph_from_divset, vm_dp, vm_networkx

HERE = os.path.dirname(os.path.abspath(__file__))

def analyze(X):
    m = len(X)
    n1 = sum(1 for u in X if sum(u) == 1)
    D = m - 1 - n1
    if D == 0:
        return dict(m=m, n1=n1, D=D, c=1, greedy=0, exact=None, margin=None)
    cs = [u for u in X if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(3))]
    gd = graph_from_divset(X, 3)
    L = set(gd['loops']); E = gd['edges']; V = gd['V']
    el = []
    for u, v in E:
        if u == v: continue
        wt = (0 if u in L else 1) + (0 if v in L else 1)
        if wt > 0: el.append((wt, u, v))
    el.sort(reverse=True)
    used = set(); g = 0
    for wt, u, v in el:
        if u in used or v in used: continue
        used.add(u); used.add(v); g += wt
    greedy = len(L) + g
    exact = None; margin = None
    if (n1 + 1) * greedy < 2 * D:
        if len(V) <= 22: exact = vm_dp(V, E, L)
        else: exact = vm_networkx(V, E, L)
        margin = (n1 + 1) * exact - 2 * D
    return dict(m=m, n1=n1, D=D, c=len(cs), greedy=greedy, exact=exact, margin=margin)

def run(M, outname):
    t = time.time(); out = []
    total = 0; cand = 0; bad = []; min_exact = None
    for m in range(1, M + 1):
        shapes = set()
        for a in itertools.product(range(m), repeat=3):
            if math.gcd(math.gcd(a[0], a[1]), math.gcd(a[2], m)) != 1: continue
            X = standard_downset(a, m)
            if X is not None: shapes.add(X)
        total += len(shapes)
        qbad = 0; qcand = 0; qmin = None
        for X in shapes:
            st = analyze(X)
            if st['exact'] is not None:
                qcand += 1; cand += 1
                if qmin is None or st['margin'] < qmin: qmin = st['margin']
                if min_exact is None or st['margin'] < min_exact: min_exact = st['margin']
                if st['margin'] < 0:
                    qbad += 1; bad.append((m, sorted(X)))
        out.append((m, len(shapes), qcand, qmin, qbad))
        print('m', m, 'shapes', len(shapes), 'cand', qcand, 'min_exact', qmin, flush=True)
    path = os.path.join(HERE, 'data', outname)
    with open(path, 'w') as f:
        f.write('# exact scan of degree-lex initial monomial downsets of cyclic lattice ideals\n')
        f.write('# columns: m, unique_shapes, exact_checked_candidates, min_exact_margin, bad\n')
        for row in out:
            f.write(' '.join(str(x) for x in row) + '\n')
        f.write('# SUMMARY total=%d candidates=%d bad=%d min_exact_margin=%s time=%.2f\n' %
                (total, cand, len(bad), str(min_exact), time.time()-t))
    h = hashlib.sha256(open(path, 'rb').read()).hexdigest()
    print('TOTAL', total, 'CAND', cand, 'BAD', len(bad), 'MIN_EXACT', min_exact)
    print('wrote', path, 'sha256', h)

if __name__ == '__main__':
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 52
    outname = sys.argv[2] if len(sys.argv) > 2 else 'lattice_scan_m1_52.txt'
    run(M, outname)
