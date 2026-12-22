#!/usr/bin/env python3
"""One-way primitive-relaxation carry-form CNF.

Variables X[r,v] (level one-hot), P[t] (claim: residue t is primitive),
Z[t,v] <-> X[t,v] & P[t].  Constraints:
  * exact level multiplicities and carry-form Kunz inequalities (exact);
  * for every pair r<=s and levels u,v with w=u+v+kappa in dom[t],
    t=(r+s) mod m != 0:  P[t] -> not (l_t=w & l_r=u & l_s=v),
    encoded by one 4-literal clause (no Tseitin variables);
  * level-1 residues are primitive: X[t,1] -> P[t];
  * exactly rem primitives at levels 2..8 and exactly pq at level 9.
Every actual realising semigroup assignment satisfies this CNF with P[t]
equal to its true primitivity status (QED: if P[t] true, t is primitive,
so no equality representation exists).  Hence UNSAT of this CNF is a
sound certificate of non-realisability.  If SAT, the model is decoded
and checked by check_semigroup; a spurious model is rejected and the
exact encoding sat_exist.py must be used.
"""
from collections import Counter
import sat_realise as sr
import sat_exist as se


def build_cnf_primrelax(m, q, rho, lm, n, pq=1):
    built = se.build_cnf_exist(m, q, rho, lm, n, pq=pq, enforce_prim=False)
    if built is None:
        return None
    cnf, X, dom, rstar, eps = built
    levels = sorted(lm)
    # P[t] for all nonzero residues
    P = {t: cnf.newvar() for t in range(1, m)}
    # level-1 residues forced primitive
    for t in range(1, m):
        if 1 in dom[t]:
            cnf.add([-X[(t, 1)], P[t]])
    # Primitive -> no equality representation
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0:
                continue
            kap = sr.kappa(r, s, eps)
            pt = P[t]
            for u in dom[r]:
                for v in dom[s]:
                    if r == s and u != v:
                        continue
                    w = u + v + kap
                    if w not in dom[t]:
                        continue
                    cl = [-pt, -X[(t, w)], -X[(r, u)]]
                    if s != r:
                        cl.append(-X[(s, v)])
                    # dedup literals
                    cnf.add(cl)
            # Also if t==r or t==s, the conjunction may collapse; cnf.add dedups.
    # Z[t,v] <-> X[t,v] & P[t]
    Z = {}
    for t in range(1, m):
        for v in dom[t]:
            z = cnf.newvar(); Z[(t, v)] = z
            x = X[(t, v)]; p = P[t]
            cnf.add([-z, x]); cnf.add([-z, p]); cnf.add([z, -x, -p])
    p1ap = lm.get(1, 0)
    rem = n - (p1ap + 1)
    midlits = [Z[(t, v)] for t in range(1, m) for v in dom[t] if 2 <= v <= q - 1]
    qlits = [Z[(t, v)] for t in range(1, m) for v in dom[t] if v == q]
    if rem < 0 or rem > len(midlits):
        return None
    if pq < 0 or pq > len(qlits):
        return None
    cnf.exactly(midlits, rem)
    cnf.exactly(qlits, pq)
    return cnf, X, dom, rstar, eps, P, Z
