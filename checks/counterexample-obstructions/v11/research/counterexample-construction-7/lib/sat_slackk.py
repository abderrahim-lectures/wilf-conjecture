#!/usr/bin/env python3
"""Exact carry-form CNF strengthened with slack-s waste-budget constraints.

Let N = arc-aware pair bound N(rho) and s = N - alpha_q >= 0 (slack).
For any realisable level vector:
  * every decomposable level-9 Apery residue is a distinct target in Z9 of a
    potential pair Pot[r,s] <-> (l_r + l_s + kappa(r,s) = q);
  * the number D of distinct targets in Z9 equals alpha_q exactly (all level-9
    residues except the unique primitive are decomposable);
  * hence P - D <= N - alpha_q = s, where P = #potential pairs (t != 0).

Equivalently there is a set S of at most s potential pairs such that all
other potential pairs target Z_q (l_t = q) and have pairwise distinct
targets.  Introduce W[p] ("pair p is wasted"), sum W <= s, and clauses:
  Pot[p] & -W[p] -> X[t,q]
  Pot[p] & Pot[p'] & -W[p] & -W[p'] -> false   (same target t, p != p').
These constraints are necessary (sound for UNSAT).  Base encoding is the
exact existential-primitive carry-form CNF of sat_exist.py.
"""
from collections import Counter
import sat_realise as sr
import sat_exist as se


def build_cnf_slackk(m, q, rho, lm, n, pq=1, slack=0):
    built = se.build_cnf_exist(m, q, rho, lm, n, pq=pq)
    if built is None:
        return None
    cnf, X, dom, rstar, eps = built
    Pot = {}
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0:
                continue
            kap = sr.kappa(r, s, eps)
            valid = []
            for u in dom[r]:
                v = q - kap - u
                if r == s:
                    if v == u and u in dom[s]:
                        valid.append((u, u))
                else:
                    if v in dom[s]:
                        valid.append((u, v))
            if not valid:
                continue
            p = cnf.newvar()
            Pot[(r, s)] = p
            valid_set = set(valid)
            for u in dom[r]:
                v = q - kap - u
                if (u, v) in valid_set:
                    cl = [-X[(r, u)]] + ([] if s == r else [-X[(s, v)]]) + [p]
                    cnf.add(cl)
                    cnf.add([-p, -X[(r, u)], X[(s, v)]])
                    if s != r:
                        cnf.add([-p, -X[(s, v)], X[(r, u)]])
                else:
                    cnf.add([-p, -X[(r, u)]])
            if s != r:
                for v in dom[s]:
                    u = q - kap - v
                    if (u, v) not in valid_set:
                        cnf.add([-p, -X[(s, v)]])
    by_t = {}
    for (r, s), p in Pot.items():
        t = (r + s) % m
        by_t.setdefault(t, []).append(p)
    if slack == 0:
        for t, ps in by_t.items():
            if q in dom[t]:
                xt = X[(t, q)]
                for p in ps:
                    cnf.add([-p, xt])
            else:
                for p in ps:
                    cnf.add([-p])
            if len(ps) > 1:
                cnf.at_most(ps, 1)
    else:
        W = {}
        for (r, s), p in Pot.items():
            w = cnf.newvar()
            W[p] = w
            t = (r + s) % m
            if q in dom[t]:
                cnf.add([-p, w, X[(t, q)]])
            else:
                cnf.add([-p, w])
        # collision clauses
        for t, ps in by_t.items():
            Lt = len(ps)
            for i in range(Lt):
                pi = ps[i]
                for j in range(i + 1, Lt):
                    pj = ps[j]
                    cnf.add([-pi, W[pi], -pj, W[pj]])
        cnf.at_most(list(W.values()), slack)
    return cnf, X, dom, rstar, eps, Pot
