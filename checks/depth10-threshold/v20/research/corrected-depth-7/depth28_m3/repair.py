#!/usr/bin/env python3
"""Exact greedy dual repair from float LP marginals (discovery oracle only).

Given a cache-free model dict {const,c,rows,N} (integer coefficients/ubs) and
float marginal row_duals, produce a common-denominator exact dual record
D, y=[ [row, num], ... ] with num<=0 and A^T y <= D c in exact integer
arithmetic, and exact LB = const + (sum num*ub)/D + shift > -1.
"""
import math
from fractions import Fraction as F
from math import gcd

def build_cols(model):
    rows = model['rows']
    N = model['N']
    # row-wise entries: list of list of (k,a)
    rn = []
    poscol = [[] for _ in range(N)]   # k -> list of (i, a>0)
    for i, (d, ub) in enumerate(rows):
        items = [(k, a) for k, a in d.items() if a != 0]
        rn.append(items)
        for k, a in items:
            if a > 0:
                poscol[k].append((i, a))
    return rn, poscol

def try_D(model, rn, poscol, marg, D, max_iter=300000, verbose=False):
    N = model['N']; c = model['c']; rows = model['rows']
    yn = {}
    for i, v in enumerate(marg):
        v = float(v)
        if v >= -1e-11:
            continue
        fv = F(v).limit_denominator(D)
        if fv > 0:
            fv = F(0)
        num = int(fv * D)
        if num != 0:
            yn[i] = num
    acc = [0] * N
    dobj = 0
    for i, num in yn.items():
        ub = rows[i][1]
        dobj += num * ub
        for k, a in rn[i]:
            acc[k] += num * a
    # order poscol by ub/a approximate ratio for cheaper greedy choice
    # (computed lazily per k)
    sortedcol = {}
    def get_col(k):
        col = sortedcol.get(k)
        if col is None:
            col = sorted(poscol[k], key=lambda t: F(rows[t[0]][1], t[1]))
            sortedcol[k] = col
        return col
    viol = [k for k in range(N) if acc[k] > D * c[k]]
    it = 0
    # use a stack; each pass fix current worst violation
    import heapq
    heap = [(-(acc[k] - D * c[k]), k) for k in viol]
    heapq.heapify(heap)
    while heap:
        neg_ex, k = heapq.heappop(heap)
        ex = acc[k] - D * c[k]
        if ex <= 0:
            continue
        it += 1
        if it > max_iter:
            return None
        col = get_col(k)
        if not col:
            return None
        best = None
        for (i, a) in col:
            delta = (ex + a - 1) // a
            cost = delta * rows[i][1]
            if best is None or cost < best[0]:
                best = (cost, i, a, delta)
                if best[0] == 0:
                    break
        cost, i, a, delta = best
        # add delta to z_i i.e. num_i -= delta  (num_i<=0)
        yn[i] = yn.get(i, 0) - delta
        dobj -= delta * rows[i][1]
        for kk, aa in rn[i]:
            before = acc[kk] - D * c[kk]
            acc[kk] -= delta * aa
            after = acc[kk] - D * c[kk]
            if before <= 0 and after > 0:
                heapq.heappush(heap, (-after, kk))
    y = [[i, num] for i, num in sorted(yn.items()) if num != 0]
    # exact verify all N
    acc2 = [0] * N
    dobj2 = 0
    for i, num in y:
        if num > 0:
            raise AssertionError('positive')
        ub = rows[i][1]
        dobj2 += num * ub
        for k, a in rn[i]:
            acc2[k] += num * a
    for k in range(N):
        if acc2[k] > D * c[k]:
            raise AssertionError(('infeasible', k, acc2[k], D * c[k]))
    lb0 = F(model['const']) + F(dobj2, D)
    return D, y, lb0

def cert_from_marginals(model, marg, q, n, shift, target, Ds=(10**4, 10**6, 10**8, 10**10), verbose=False):
    rn = None; poscol = None
    for D in Ds:
        # cheap pass first: compute acc without building poscol
        y, lb0, nviol = quick_round(model, marg, D)
        if nviol == 0:
            LB = lb0 + shift
            if LB > -1:
                return D, y, LB
        if rn is None:
            rn, poscol = build_cols(model)
        res = try_D(model, rn, poscol, marg, D)
        if res is not None:
            D2, y, lb0 = res
            LB = lb0 + shift
            if LB > -1:
                return D2, y, LB
    return None

def quick_round(model, marg, D):
    rows = model['rows']; N = model['N']; c = model['c']
    yn = {}
    for i, v in enumerate(marg):
        v = float(v)
        if v >= -1e-11:
            continue
        fv = F(v).limit_denominator(D)
        if fv > 0:
            fv = F(0)
        num = int(fv * D)
        if num != 0:
            yn[i] = num
    acc = [0] * N; dobj = 0
    for i, num in yn.items():
        d, ub = rows[i]
        dobj += num * ub
        for k, a in d.items():
            acc[k] += num * a
    nviol = 0
    for k in range(N):
        if acc[k] > D * c[k]:
            nviol += 1
    y = [[i, num] for i, num in sorted(yn.items()) if num != 0]
    return y, F(model['const']) + F(dobj, D), nviol
