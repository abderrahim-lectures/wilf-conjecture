#!/usr/bin/env python3
"""Carry-form CNF with slack-waste and target-region cardinality cuts.

Extends sat_slackk.py by returning W and adding the sound redundant
cardinality constraints
  (# non-wasted potential pairs targeting L) + (# non-level9 residues in L)
      <= |L| = r*,
  (# non-wasted potential pairs targeting H) + (# non-level9 residues in H)
      <= |H| = rho.
Reason: a non-wasted Pot pair (Pot & -W) targets a level-9 residue in its
region (clause Pot & -W -> X[t,q]); collision clauses ensure two
non-wasted pairs have distinct target residues.  Hence they inject into
the level-9 residues of that region, whose number is |region| minus the
number of non-level9 residues in the region (literal -X[r,q]).
Also adds the global cardinality consequence if useful.
"""
import sat_realise as sr
import sat_exist as se


def build_cnf_region(m, q, rho, lm, n, pq=1, slack=0, add_region=True,
                     add_global=True):
    built = se.build_cnf_exist(m, q, rho, lm, n, pq=pq)
    if built is None:
        return None
    cnf, X, dom, rstar, eps = built
    levels = sorted(lm)
    if slack == 0:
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
        W = {}
        by_t = {}
        for (r, s), p in Pot.items():
            by_t.setdefault((r + s) % m, []).append(p)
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
        # A_p = Pot_p (slack0: no waste)
        AL = []
        AH = []
        for (r, s), p in Pot.items():
            t = (r + s) % m
            if t <= rstar:
                AL.append(p)
            else:
                AH.append(p)
        if add_region:
            if AL:
                cnf.at_most(AL + [-X[(r, q)] for r in range(1, rstar + 1) if (r, q) in X], rstar)
            if AH:
                cnf.at_most(AH + [-X[(r, q)] for r in range(rstar + 1, m) if (r, q) in X], rho)
        if add_global:
            Aall = AL + AH
            if Aall:
                cnf.at_most(Aall + [-X[(r, q)] for r in range(1, m) if (r, q) in X], m - 1)
        return cnf, X, dom, rstar, eps, Pot, W
    # slack > 0: build waste budget like sat_slackk but return W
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
    W = {}
    by_t = {}
    for (r, s), p in Pot.items():
        w = cnf.newvar(); W[p] = w
        t = (r + s) % m
        by_t.setdefault(t, []).append(p)
        if q in dom[t]:
            cnf.add([-p, w, X[(t, q)]])
        else:
            cnf.add([-p, w])
    for t, ps in by_t.items():
        Lt = len(ps)
        for i in range(Lt):
            pi = ps[i]
            for j in range(i + 1, Lt):
                pj = ps[j]
                cnf.add([-pi, W[pi], -pj, W[pj]])
    if slack >= 0:
        cnf.at_most(list(W.values()), slack)
    # A_p <-> Pot_p & -W_p (only needed for region cuts)
    if add_region or add_global:
        A = {}
        for (r, s), p in Pot.items():
            a = cnf.newvar(); A[p] = a
            w = W[p]
            cnf.add([-a, p]); cnf.add([-a, -w]); cnf.add([a, -p, w])
        AL = []; AH = []
        for (r, s), p in Pot.items():
            a = A[p]
            t = (r + s) % m
            if t <= rstar:
                AL.append(a)
            else:
                AH.append(a)
        if add_region:
            if AL:
                cnf.at_most(AL + [-X[(r, q)] for r in range(1, rstar + 1) if (r, q) in X], rstar)
            if AH:
                cnf.at_most(AH + [-X[(r, q)] for r in range(rstar + 1, m) if (r, q) in X], rho)
        if add_global:
            Aall = AL + AH
            if Aall:
                cnf.at_most(Aall + [-X[(r, q)] for r in range(1, m) if (r, q) in X], m - 1)
    return cnf, X, dom, rstar, eps, Pot, W
