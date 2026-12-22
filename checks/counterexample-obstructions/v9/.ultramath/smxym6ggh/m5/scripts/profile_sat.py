#!/usr/bin/env python3
"""Exact fixed-profile sparse-layer SAT / constructive counterexample hunter.

Given q, t, A, mu, m, rho, checks whether there exists a valid Kunz vector
for a numerical semigroup with that deficit multiset, depth q, residue rho,
Delta = sum deficits = 2q+t, and W < 0.

Exact integer CNF via pysat/cadical195.  A SAT model is decoded and
independently verified from the raw Apéry set.
"""
import sys, time, json
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

class CNF:
    def __init__(self):
        self.nv = 0; self.clauses = []
    def newvar(self):
        self.nv += 1; return self.nv
    def add(self, cl):
        s=set(cl)
        for x in list(s):
            if -x in s: return
        self.clauses.append(sorted(s, key=abs))
    def at_most(self, lits, k):
        if k < 0: self.add([]); return
        if k >= len(lits): return
        enc = CardEnc.atmost(lits=lits, bound=k, top_id=self.nv, encoding=EncType.seqcounter)
        self.nv = max(self.nv, enc.nv); self.clauses.extend(enc.clauses)
    def at_least(self, lits, k):
        if k <= 0: return
        if k > len(lits): self.add([]); return
        enc = CardEnc.atleast(lits=lits, bound=k, top_id=self.nv, encoding=EncType.seqcounter)
        self.nv = max(self.nv, enc.nv); self.clauses.extend(enc.clauses)
    def exactly(self, lits, k):
        self.at_most(lits, k); self.at_least(lits, k)

def rho_params(m, rho):
    rstar = m - 1 - rho
    eps = [0]*m
    for r in range(1, m):
        eps[r] = 1 if r > rstar else 0
    return rstar, eps

def kappa(r, s, eps):
    m = len(eps); t = (r + s) % m
    delta = 1 if r + s >= m else 0
    return eps[t] + delta - eps[r] - eps[s]

def build_profile_cnf(m, q, rho, lam, enforce_W_neg=True, min_D=None):
    """Fix exact deficit multiset lam and search valid Kunz vectors."""
    Delta = sum(lam)
    h = len(lam)
    zeros = m - 1 - h
    if zeros < 0: return None, 'zeros'
    rstar, eps = rho_params(m, rho)
    lm = Counter()
    for d in lam:
        if d <= 0 or d > q: return None, 'baddef'
        lm[q - d] += 1
    if zeros:
        lm[q] += zeros
    if sum(lm.values()) != m - 1: return None, 'count'
    levels = sorted(lm)
    cnf = CNF()
    X = {}; dom = {}
    for r in range(1, m):
        minlev = 1 + eps[r]
        dvals = [v for v in levels if minlev <= v <= q]
        if r == rstar:
            dvals = [v for v in dvals if v == q]
        if not dvals: return None, 'domain'
        dom[r] = dvals
        for v in dvals:
            X[(r,v)] = cnf.newvar()
        lits = [X[(r,v)] for v in dvals]
        cnf.at_least(lits, 1); cnf.at_most(lits, 1)
    for v in levels:
        lits = [X[(r,v)] for r in range(1, m) if v in dom[r]]
        need = lm[v]
        if need > len(lits): return None, 'mult'
        cnf.exactly(lits, need)
    # carry-form Kunz inequalities
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0: continue
            kap = kappa(r, s, eps)
            for u in dom[r]:
                for v in dom[s]:
                    if r == s and u > v: continue
                    w = u + v + kap
                    for W in dom[t]:
                        if W > w:
                            lits = [-X[(r,u)]]
                            if s != r or u != v: lits.append(-X[(s,v)])
                            lits.append(-X[(t,W)])
                            cnf.add(lits)
    # decomposition indicators
    Dec = {t: cnf.newvar() for t in range(1, m)}
    terms_for = {t: [] for t in range(1, m)}
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0: continue
            kap = kappa(r, s, eps)
            for u in dom[r]:
                for v in dom[s]:
                    if r == s and u > v: continue
                    w = u + v + kap
                    if w not in dom[t]: continue
                    lits = [X[(r,u)]]
                    if s != r or u != v: lits.append(X[(s,v)])
                    if t != r and t != s: lits.append(X[(t,w)])
                    elif t == r and t == s and w != u: pass
                    seen=set(); conj=[]
                    for lit in lits:
                        if lit not in seen: seen.add(lit); conj.append(lit)
                    T = cnf.newvar(); terms_for[t].append(T)
                    for lit in conj: cnf.add([-T, lit])
                    cnf.add([-lit for lit in conj]+[T])
                    cnf.add([-T, Dec[t]])
    for t in range(1, m):
        cnf.add([-Dec[t]]+terms_for[t])
    if enforce_W_neg:
        # W = m*Delta + rho - D*(q+Delta) < 0  <=>  D > (m*Delta+rho)/(q+Delta)
        thresh = (m*Delta + rho) // (q + Delta) + 1  # need D >= thresh
        if min_D is None or thresh > min_D: min_D = thresh
    if min_D is not None:
        if min_D > m - 1: return None, 'threshold'
        cnf.at_least([Dec[t] for t in range(1, m)], min_D)
    return (cnf, X, dom, rstar, eps), None

def decode_levels(model, X, dom, m):
    pos = set(x for x in model if x > 0)
    lev = [0]*m
    for r in range(1, m):
        hits = [v for v in dom[r] if X[(r,v)] in pos]
        assert len(hits) == 1, (r,hits)
        lev[r] = hits[0]
    return lev

def raw_verify(q, t, A, mu, m, rho, lev):
    Delta = 2*q + t
    assert sum(q - lev[r] for r in range(1, m)) == Delta
    assert sorted(q - lev[r] for r in range(1, m) if q - lev[r] > 0) == sorted([q-a for a in A] + list(mu))
    rstar, eps = rho_params(m, rho)
    assert lev[rstar] == q
    k = [0]*m
    for r in range(1, m):
        assert 1 + eps[r] <= lev[r] <= q
        k[r] = lev[r] - eps[r]
        assert k[r] >= 1
    for r in range(1, m):
        for s in range(r, m):
            tt = (r+s) % m
            if tt == 0: continue
            delta = 1 if r+s >= m else 0
            assert k[tt] <= k[r] + k[s] + delta, (r,s,tt)
    w = [0] + [r + m*k[r] for r in range(1, m)]
    c = max(w[r]-m for r in range(1,m)) + 1
    assert c == q*m - rho, (c, q*m-rho)
    g = sum(k[1:]); ell = c - g
    assert ell == q + Delta, (ell, q+Delta)
    prim = []
    for tt in range(1, m):
        dec = any(w[r] + w[s] == w[tt] for r in range(1,m) for s in range(r,m) if (r+s)%m == tt)
        if not dec: prim.append(tt)
    e = 1 + len(prim); D = m - e
    W = e*ell - c
    assert W == m*Delta + rho - D*(q+Delta)
    return dict(m=m, rho=rho, c=c, g=g, ell=ell, e=e, D=D, W=W,
                lev=lev[1:], prim=prim)

def solve_profile(q, t, A, mu, m, rho, timeout=None):
    lam = [q-a for a in A] + list(mu)
    built, why = build_profile_cnf(m, q, rho, lam)
    if built is None: return ('empty', why, None, None)
    cnf, X, dom, rstar, eps = built
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        sat = s.solve(); model = s.get_model() if sat else None
    if sat:
        lev = decode_levels(model, X, dom, m)
        res = raw_verify(q, t, A, mu, m, rho, lev)
        return ('SAT', res, cnf.nv, len(cnf.clauses))
    return ('UNSAT', None, cnf.nv, len(cnf.clauses))

if __name__ == '__main__':
    # args: q t A_csv mu_csv m rho
    q=int(sys.argv[1]); t=int(sys.argv[2]); A=tuple(int(x) for x in sys.argv[3].split(','))
    mu=tuple(int(x) for x in sys.argv[4].split(',')) if sys.argv[4] and sys.argv[4]!='-' else ()
    m=int(sys.argv[5]); rho=int(sys.argv[6])
    st,res,nv,nc=solve_profile(q,t,A,mu,m,rho)
    print(st, res if st=='SAT' else '', 'nv',nv,'nc',nc)
