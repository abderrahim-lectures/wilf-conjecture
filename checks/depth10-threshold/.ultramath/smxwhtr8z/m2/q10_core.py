#!/usr/bin/env python3
"""Exact-rational verifier and model builder for the depth-10 corrected bound
W_0(S) >= B_10(n) for p_9=0, 3<=n<=9, all profiles and all rho/m cells.
Generalizes research/closest-key-lemmas/audit_q9.py from Q=9 to Q=10."""
import sys, os, json, gzip, time
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

Q = 10

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)

def all_profiles(n, q=Q):
    def rec(level, rem):
        if level == q - 2:
            yield (rem,); return
        for v in range(rem + 1):
            for tail in rec(level + 1, rem - v):
                yield (v,) + tail
    for p1 in range(1, n + 1):
        for rest in rec(2, n - p1):
            yield (p1,) + rest

def BPs(q=Q):
    return sorted(set(F(a, b) for b in range(1, q) for a in range(b + 1)))

def cell_list(q=Q):
    bps = BPs(q); out = []
    for i in range(len(bps) - 1):
        a, b = bps[i], bps[i + 1]
        out.append((a, a, False)); out.append((a, b, True))
    return out

def Phi(q, n): return n*n - comb(n+q-2, q-1)
def Bfun(q, n): return min((q-k)*(n*n - comb(n+k-1, k)) for k in range(1, q+1))
def Kfun(q, n): return n*(n-1)*(q-1) + comb(n+q-2, q-1) - n*n

def build_exact(p, lam, mu, is_open, q=Q):
    p = tuple(p); n = sum(p)
    Lp = sum((j-1)*p[j-1] for j in range(1, q-1))
    b = {1: p[0]-1}
    for j in range(2, q-1): b[j] = p[j-1]
    b = {j: v for j, v in b.items() if v > 0}
    supports = sorted(b)
    types = []
    for r in range(2, q+1):
        for cu in combinations_with_replacement(supports, r):
            cnt = {}
            for u in cu: cnt[u] = cnt.get(u, 0) + 1
            cap = 1
            for u, k in cnt.items(): cap *= comb(b[u]+k-1, k)
            n1 = cnt.get(1, 0); S = sum(cu); c1 = n1 - r + 1
            if c1 >= 0: tmin = S + ffloor(F(c1)*lam)
            else: tmin = S + ffloor(F(c1)*mu)
            tmax = S + fceil(F(r) - F(r-1)*lam) - 1
            lo = max(r, tmin, 2); hi = min(q, tmax)
            if lo <= hi:
                types.append((r, tuple(sorted(cnt.items())), cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5]+1): vars_.append((ti, j))
    N = len(vars_)
    if is_open:
        extra = F(1) if lam == 0 else F(1, lam.denominator)
    else: extra = F(0)
    const = F(Kfun(q, n) - n*Lp) + lam*n + extra
    cvec = [F(n*(q-j)-q) + lam for (ti, j) in vars_]
    rows = []
    def add(d, ub):
        dd = {i: int(v) for i, v in d.items() if v != 0}
        if dd: rows.append((dd, int(ub)))
    bytype = {}
    for i, (ti, j) in enumerate(vars_): bytype.setdefault(ti, []).append(i)
    for ti, T in enumerate(types):
        if ti in bytype: add({i: 1 for i in bytype[ti]}, T[2])
    byr = {}
    for i, (ti, j) in enumerate(vars_): byr.setdefault(types[ti][0], []).append(i)
    for r in range(2, q+1):
        if r in byr: add({i: 1 for i in byr[r]}, comb(n+r-2, r))
    def hdict(r, w):
        return {i: 1 for i, (ti, j) in enumerate(vars_)
                if types[ti][0] == r and r <= j <= min(q, r+w-1)}
    pfull = {j: p[j-1] for j in range(1, q-1)}
    def h1(w): return sum(pfull.get(j, 0) for j in range(1, min(w, q-1)+1)) - 1
    Hcache = {(r, w): hdict(r, w) for w in range(1, q+1) for r in range(2, q+1)}
    for w in range(1, q+1):
        H1 = h1(w)
        for r in range(2, q+1):
            cur = Hcache[(r, w)]
            if r == 2:
                if cur: add({i: 2*v for i, v in cur.items()}, (H1+1)*H1)
            else:
                prev = Hcache[(r-1, w)]
                e = {}
                for i, v in cur.items(): e[i] = e.get(i, 0) + r*v
                for i, v in prev.items(): e[i] = e.get(i, 0) - (H1+r-1)*v
                add(e, 0)
    return dict(p=p, n=n, lam=lam, mu=mu, is_open=is_open, N=N, rows=rows,
                cvec=cvec, const=const, Lp=Lp, types=types, vars=vars_)

def verify_dual(model, y_pairs, target=F(-1)):
    N = model['N']; rows = model['rows']; M = len(rows)
    acc = [F(0)] * N; dual = F(0); seen = set()
    for i, num, den in y_pairs:
        if not (0 <= i < M): raise AssertionError(('row index', i, M))
        if i in seen: raise AssertionError(('duplicate row', i))
        seen.add(i); yi = F(num, den)
        if yi > 0: raise AssertionError(('positive dual', i, yi))
        d, ub = rows[i]
        for k, v in d.items(): acc[k] += yi * v
        dual += yi * ub
    for k in range(N):
        if acc[k] > model['cvec'][k]:
            raise AssertionError(('dual infeasible', k, acc[k], model['cvec'][k]))
    return model['const'] + dual

def verify_record(rec):
    p = tuple(rec['p']); lam = F(rec['lam']); mu = F(rec['mu']); op = bool(rec['op'])
    n = sum(p); q = Q
    model = build_exact(p, lam, mu, op, q)
    lb_phi = verify_dual(model, rec['y'], F(-10**18))
    shift = Phi(q, n) - Bfun(q, n)
    lb_B = lb_phi + shift
    if lb_B <= F(-1):
        raise AssertionError(('B bound not > -1', p, str(lam), str(mu), op, lb_B))
    if 'lower_num' in rec:
        if F(rec['lower_num'], rec['lower_den']) != lb_phi:
            raise AssertionError(('lower mismatch', rec, lb_phi))
    return lb_phi, lb_B, (p, str(lam), str(mu), op)

if __name__ == '__main__':
    # quick self-test of Bfun/Phi
    print('B10', [Bfun(10,n) for n in range(1,11)])
    print('Phi10', [Phi(10,n) for n in range(1,11)])
    print('cells', len(cell_list(10)))
