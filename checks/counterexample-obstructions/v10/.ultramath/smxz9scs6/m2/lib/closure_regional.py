#!/usr/bin/env python3
"""Self-contained exact regional level-closure CNFs (with optional reflection
duality), copied from the accepted m1 closure_lib construction but using the
local lib/sat_realise.py.  All constraints are exact integer CNF encodings:
  domains 1+eps_r .. q, l_{r*}=q, exact level multiplicities,
  l_t <= l_r + l_s + kappa(r,s) for all 1<=r,s<=m-1, t=(r+s) mod m != 0,
and optionally reflection duality lower bounds l_r+l_{r'} >= q (or q+1).
"""
import sat_realise as sr


def build_regional(m, rho, lm, q=9):
    rstar, eps = sr.rho_params(m, rho)
    cnf = sr.CNF(); X = {}; dom = {}
    levels = sorted(lm)
    for r in range(1, m):
        dom[r] = [v for v in levels if 1 + eps[r] <= v <= q]
        if r == rstar:
            dom[r] = [v for v in dom[r] if v == q]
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
            kap = sr.kappa(r, s, eps)
            for u in dom[r]:
                for v in dom[s]:
                    if r == s and u != v:
                        continue
                    for w in dom[t]:
                        if w > u + v + kap:
                            lits = [-X[(r, u)]]
                            if s != r:
                                lits.append(-X[(s, v)])
                            lits.append(-X[(t, w)])
                            cnf.add(lits)
    return cnf


def build_regional_reflect(m, rho, lm, q=9):
    rstar, eps = sr.rho_params(m, rho)
    cnf = sr.CNF(); X = {}; dom = {}
    levels = sorted(lm)
    for r in range(1, m):
        dom[r] = [v for v in levels if 1 + eps[r] <= v <= q]
        if r == rstar:
            dom[r] = [v for v in dom[r] if v == q]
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
            kap = sr.kappa(r, s, eps)
            for u in dom[r]:
                for v in dom[s]:
                    if r == s and u != v:
                        continue
                    for w in dom[t]:
                        if w > u + v + kap:
                            lits = [-X[(r, u)]]
                            if s != r:
                                lits.append(-X[(s, v)])
                            lits.append(-X[(t, w)])
                            cnf.add(lits)
    seen = set()
    for r in range(1, m):
        if r == rstar:
            continue
        rp = (rstar - r) % m
        if rp == 0:
            continue
        key = (min(r, rp), max(r, rp))
        if key in seen:
            continue
        seen.add(key)
        need = q if (r <= rstar and rp <= rstar) else q + 1
        for u in dom[r]:
            for v in dom[rp]:
                if u + v < need:
                    lits = [-X[(r, u)]]
                    if rp != r:
                        lits.append(-X[(rp, v)])
                    cnf.add(lits)
    return cnf


def canonical_cnf_text(cnf):
    lines = [f"p cnf {cnf.nv} {len(cnf.clauses)}"]
    for cl in cnf.clauses:
        lines.append(' '.join(str(x) for x in cl) + ' 0')
    return '\n'.join(lines) + '\n'
