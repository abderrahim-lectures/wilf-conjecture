#!/usr/bin/env python3
"""Exact carry-form Kunz SAT realisability for the sharp p_q=1 formal signatures.

Uses level coordinates l_r = k_r + eps_r = q - d_r (r=1..m-1), l_0=0, with
eps_r = 1 iff r > r* = m-1-rho.  The carry-form Kunz inequality is
  l_t <= l_r + l_s + kappa(r,s),  t=(r+s)%m,
kappa = eps_t + delta_{r+s>=m} - eps_r - eps_s.
All arithmetic is integer; SAT via pysat/cadical.
"""
from collections import Counter
from itertools import combinations
import sys
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def signatures(family, q):
    """Return dict with m, level multiplicities, Apéry primitive counts, rho_max."""
    if family == 'lambda':
        # lambda_q = (q-1,q-2,2,2,1^5), q>=13, m=21, p_q=1, alpha_q=10, rho range from A
        assert q >= 13
        parts = [q-1, q-2, 2, 2] + [1]*5
        m = 21
        pq = 1
        alpha_q = 10
        A = 3*q - 36
        B = 43 - 27*q
        rho_lo = max(0, B)
        rho_hi = min(A-1, m-2)
        # level multiplicities among nonzero residues: level = q - deficit
        lm = Counter(q - d for d in parts)  # positive deficits
        # zero deficits count m-1-h
        h = len(parts)
        lm[q] += (m - 1 - h)
        # primitive counts among Apéry residues by level
        # p_1=2 => 1 Apéry primitive at level1 (alpha1=1); p_2=0;
        # p_{q-2}=2; p_{q-1}=1; p_q=1
        prim = Counter({1: 1, 2: 0, q-2: 2, q-1: 1, q: pq})
        # ensure all levels present in prim map
        for v in lm:
            prim.setdefault(v, 0)
        meta = dict(m=m,q=q,pq=pq,alpha_q=alpha_q,A=A,B=B,rho_lo=rho_lo,rho_hi=rho_hi,
                    parts=parts,h=h,L=q+sum(parts))
        return lm, prim, meta
    elif family == 'mu':
        # mu_q=(q-2,4^3,3^4,2^4,1^4), q>=30, m=22, pq=1, alpha_q=4
        assert q >= 30
        parts = [q-2] + [4]*3 + [3]*4 + [2]*4 + [1]*4
        m = 22
        pq = 1
        alpha_q = 4
        A = 8*q - 238
        B = -209
        rho_lo = max(0, B)
        rho_hi = min(A-1, m-2)
        lm = Counter(q - d for d in parts)
        h = len(parts)
        lm[q] += (m - 1 - h)
        # profile p1=1,p2=1,p_{q-4}=3,p_{q-3}=1, others 0; pq=1
        prim = Counter({1: 0, 2: 1, q-4: 3, q-3: 1, q-2: 0, q-1: 0, q: pq})
        for v in lm:
            prim.setdefault(v, 0)
        meta = dict(m=m,q=q,pq=pq,alpha_q=alpha_q,A=A,B=B,rho_lo=rho_lo,rho_hi=rho_hi,
                    parts=parts,h=h,L=q+sum(parts))
        return lm, prim, meta
    elif family == 'q9':
        assert q == 9
        parts = [6,4,4,4,4]
        m = 21
        pq = 1
        alpha_q = 14
        A = 3
        B = -332
        rho_lo = max(0, B)
        rho_hi = min(A-1, m-2)
        lm = Counter(q - d for d in parts)
        h = len(parts)
        lm[q] += (m - 1 - h)
        # p1=1 (Apéry prim 0), p3=1, p5=3, others 0, pq=1
        prim = Counter({1: 0, 3: 1, 5: 3, q: pq})
        for v in lm:
            prim.setdefault(v, 0)
        meta = dict(m=m,q=q,pq=pq,alpha_q=alpha_q,A=A,B=B,rho_lo=rho_lo,rho_hi=rho_hi,
                    parts=parts,h=h,L=q+sum(parts))
        return lm, prim, meta
    else:
        raise ValueError(family)

class CNF:
    def __init__(self):
        self.nv = 0
        self.clauses = []
    def newvar(self):
        self.nv += 1
        return self.nv
    def add(self, cl):
        # dedup, remove tautologies
        s = set(cl)
        for x in list(s):
            if -x in s:
                return
        self.clauses.append(sorted(s, key=abs))
    def at_most(self, lits, k):
        if k < 0:
            self.add([]); return
        if k >= len(lits):
            return
        enc = CardEnc.atmost(lits=lits, bound=k, top_id=self.nv, encoding=EncType.seqcounter)
        self.nv = max(self.nv, enc.nv)
        self.clauses.extend(enc.clauses)
    def at_least(self, lits, k):
        if k <= 0:
            return
        if k > len(lits):
            self.add([]); return
        enc = CardEnc.atleast(lits=lits, bound=k, top_id=self.nv, encoding=EncType.seqcounter)
        self.nv = max(self.nv, enc.nv)
        self.clauses.extend(enc.clauses)
    def exactly(self, lits, k):
        self.at_most(lits, k)
        self.at_least(lits, k)

def rho_params(m, rho):
    rstar = m - 1 - rho
    eps = [0]*m
    for r in range(1, m):
        eps[r] = 1 if r + rho >= m else 0
    return rstar, eps

def kappa(r, s, eps):
    m = len(eps)
    t = (r + s) % m
    delta = 1 if r + s >= m else 0
    return eps[t] + delta - eps[r] - eps[s]

def build_cnf(m, q, rho, lm, prim, enforce_prim=True):
    """lm: Counter level -> count among r=1..m-1; prim: Counter level -> required Apéry primitive count."""
    rstar, eps = rho_params(m, rho)
    levels = sorted(lm)
    if sum(lm.values()) != m-1:
        raise ValueError('level counts sum')
    cnf = CNF()
    X = {}
    dom = {}
    for r in range(1, m):
        minlev = 1 + eps[r]
        dom[r] = [v for v in levels if v >= minlev and v <= q]
        # r* must have level q
        if r == rstar:
            dom[r] = [v for v in dom[r] if v == q]
        if not dom[r]:
            return None
        for v in dom[r]:
            X[(r, v)] = cnf.newvar()
        # at least one / at most one
        lits = [X[(r, v)] for v in dom[r]]
        cnf.at_least(lits, 1)
        cnf.at_most(lits, 1)
    # exact multiplicities per level
    for v in levels:
        lits = [X[(r, v)] for r in range(1, m) if (r, v) in X]
        if len(lits) < lm[v]:
            return None
        cnf.exactly(lits, lm[v])
    # Carry-form Kunz inequalities
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0:
                continue
            kap = kappa(r, s, eps)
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
                            # if t==r or t==s, duplicate handled by add
                            cnf.add(lits)
    # Primitive counts
    if enforce_prim:
        # Dec[t] true iff exists nonzero r,s with r+s=t mod m and l_t = l_r + l_s + kappa
        Dec = {t: cnf.newvar() for t in range(1, m)}
        terms_for = {t: [] for t in range(1, m)}
        for r in range(1, m):
            for s in range(r, m):
                t = (r + s) % m
                if t == 0:
                    continue
                kap = kappa(r, s, eps)
                for u in dom[r]:
                    for v in dom[s]:
                        if r == s and u != v:
                            continue
                        w = u + v + kap
                        if w not in dom[t]:
                            continue
                        # conjunction of X(r,u), X(s,v), X(t,w)
                        lits = [X[(r, u)]]
                        if s != r:
                            lits.append(X[(s, v)])
                        if t != r and t != s:
                            lits.append(X[(t, w)])
                        # dedup preserving sign
                        seen = set()
                        conj = []
                        for lit in lits:
                            if lit not in seen:
                                seen.add(lit); conj.append(lit)
                        T = cnf.newvar()
                        terms_for[t].append(T)
                        # T -> each conj literal
                        for lit in conj:
                            cnf.add([-T, lit])
                        # conj -> T
                        cnf.add([-lit for lit in conj] + [T])
                        # T -> Dec[t]
                        cnf.add([-T, Dec[t]])
        for t in range(1, m):
            # Dec[t] -> OR T
            cnf.add([-Dec[t]] + terms_for[t])
        # exact primitive counts per level: Z[t,v] <-> X[t,v] & -Dec[t]
        Z = {}
        for r in range(1, m):
            for v in dom[r]:
                z = cnf.newvar()
                Z[(r, v)] = z
                x = X[(r, v)]
                cnf.add([-z, x])
                cnf.add([-z, -Dec[r]])
                cnf.add([z, -x, Dec[r]])
        for v in levels:
            lits = [Z[(r, v)] for r in range(1, m) if (r, v) in Z]
            need = prim.get(v, 0)
            if need > len(lits):
                return None
            cnf.exactly(lits, need)
    return cnf, X, dom, rstar, eps

def solve_cnf(cnf, solver_name='cadical195'):
    with Solver(name=solver_name, bootstrap_with=cnf.clauses) as s:
        sat = s.solve()
        model = s.get_model() if sat else None
    return sat, model

def decode(model, X, dom, m):
    pos = set(x for x in model if x > 0) if model else set()
    lev = {}
    for r in range(1, m):
        hits = [v for v in dom[r] if X[(r, v)] in pos]
        assert len(hits) == 1, (r, hits)
        lev[r] = hits[0]
    lev[0] = 0
    return lev

def check_semigroup(m, q, rho, lev):
    """Raw verification from level function (carry criterion + primitive counts)."""
    rstar, eps = rho_params(m, rho)
    assert lev[0] == 0 and lev[rstar] == q
    for r in range(1, m):
        assert 1 + eps[r] <= lev[r] <= q
    # Kunz inequalities in x coordinates
    x = [0]*m
    for r in range(1, m):
        x[r] = lev[r] - eps[r]
        assert x[r] >= 1
    for r in range(1, m):
        for s in range(1, m):
            t = (r+s) % m
            if t == 0:
                continue
            delta = 1 if r+s >= m else 0
            assert x[t] <= x[r] + x[s] + delta, (r,s,t,x,delta)
    # primitive statuses via carry equality
    prim_by_level = Counter()
    for t in range(1, m):
        dec = False
        for r in range(1, m):
            for s in range(r, m):
                if (r+s) % m != t:
                    continue
                kap = kappa(r, s, eps)
                if lev[t] == lev[r] + lev[s] + kap:
                    dec = True
                    break
            if dec: break
        if not dec:
            prim_by_level[lev[t]] += 1
    return dict(x=x, prim_by_level=prim_by_level, lev=lev)

def run(family, q, rho_list=None, enforce_prim=True, verbose=True):
    lm, prim, meta = signatures(family, q)
    m = meta['m']
    rhos = rho_list if rho_list is not None else list(range(meta['rho_lo'], meta['rho_hi']+1))
    results = []
    for rho in rhos:
        built = build_cnf(m, q, rho, lm, prim, enforce_prim=enforce_prim)
        if built is None:
            results.append((rho, 'empty', None))
            if verbose: print(f"{family} q={q} m={m} rho={rho}: EMPTY")
            continue
        cnf, X, dom, rstar, eps = built
        sat, model = solve_cnf(cnf)
        if sat:
            lev = decode(model, X, dom, m)
            chk = check_semigroup(m, q, rho, lev)
            status = 'sat'
            results.append((rho, status, lev))
            if verbose:
                print(f"{family} q={q} m={m} rho={rho}: SAT nv={cnf.nv} nc={len(cnf.clauses)} lev={[lev[r] for r in range(m)]} prim={dict(chk['prim_by_level'])}")
        else:
            results.append((rho, 'unsat', None))
            if verbose:
                print(f"{family} q={q} m={m} rho={rho}: UNSAT nv={cnf.nv} nc={len(cnf.clauses)}")
    return meta, results

if __name__ == '__main__':
    family = sys.argv[1]
    q = int(sys.argv[2])
    enforce = True
    if len(sys.argv) > 3:
        # optional rho or 'all'/'noprim'
        if sys.argv[3] == 'noprim':
            enforce = False
        else:
            _, res = run(family, q, [int(sys.argv[3])], enforce_prim=enforce)
            sys.exit(0)
    run(family, q, enforce_prim=enforce)
