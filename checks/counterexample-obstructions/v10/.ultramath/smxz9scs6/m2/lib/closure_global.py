#!/usr/bin/env python3
"""Self-contained exact global level-closure CNF (copy of the accepted m1
construction, using the local lib/sat_realise.py).  All clauses are exact
integer CNF encodings of the necessary global relaxation
  l_t <= l_r + l_s + 1  for all 1<=r,s<=m-1, t=(r+s) mod m != 0,
with exact level multiplicities and domains 1..q.
"""
from collections import Counter
import sat_realise as sr


def hit_lm(h, q=9):
    m = h['m']
    lm = Counter({q - d: mu for d, mu in h['lam'].items()})
    lm[q] += m - 1 - h['h']
    return lm


def build_global_ref(m, lm, q=9):
    """Reference (unoptimized) implementation retained for clause-order audit."""
    cnf = sr.CNF()
    X = {}
    dom = {}
    levels = sorted(lm)
    for r in range(1, m):
        dom[r] = [v for v in levels if 1 <= v <= q]
        if not dom[r]:
            return None
        for v in dom[r]:
            X[(r, v)] = cnf.newvar()
        cnf.at_least([X[(r, v)] for v in dom[r]], 1)
        cnf.at_most([X[(r, v)] for v in dom[r]], 1)
    for v in levels:
        lits = [X[(r, v)] for r in range(1, m) if (r, v) in X]
        if len(lits) < lm[v]:
            return None
        cnf.exactly(lits, lm[v])
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0:
                continue
            for u in dom[r]:
                for v in dom[s]:
                    if r == s and u != v:
                        continue
                    for w in dom[t]:
                        if w > u + v + 1:
                            lits = [-X[(r, u)]]
                            if s != r:
                                lits.append(-X[(s, v)])
                            lits.append(-X[(t, w)])
                            cnf.add(lits)
    return cnf


def build_global(m, lm, q=9):
    """Clause-order-identical optimized implementation of build_global_ref."""
    cnf = sr.CNF()
    levels = sorted(lm)
    dom = [v for v in levels if 1 <= v <= q]
    if not dom:
        return None
    X = [None] * m
    for r in range(1, m):
        xr = {}
        for v in dom:
            xr[v] = cnf.newvar()
        X[r] = xr
        lits = [xr[v] for v in dom]
        cnf.at_least(lits, 1)
        cnf.at_most(lits, 1)
    for v in levels:
        lits = [X[r][v] for r in range(1, m) if v in X[r]]
        if len(lits) < lm[v]:
            return None
        cnf.exactly(lits, lm[v])
    bad = {}
    for u in dom:
        for v in dom:
            bad[(u, v)] = [w for w in dom if w > u + v + 1]
    for r in range(1, m):
        xr = X[r]
        for s in range(r, m):
            t = (r + s) % m
            if t == 0:
                continue
            xs = X[s]
            xt = X[t]
            same = (r == s)
            for u in dom:
                xu = xr[u]
                for v in dom:
                    if same and u != v:
                        continue
                    bw = bad[(u, v)]
                    if not bw:
                        continue
                    xv = xs[v]
                    for w in bw:
                        if same:
                            cnf.add([-xu, -xt[w]])
                        else:
                            cnf.add([-xu, -xv, -xt[w]])
    return cnf


def canonical_cnf_text(cnf):
    lines = [f"p cnf {cnf.nv} {len(cnf.clauses)}"]
    for cl in cnf.clauses:
        lines.append(' '.join(str(x) for x in cl) + ' 0')
    return '\n'.join(lines) + '\n'
