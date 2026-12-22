#!/usr/bin/env python3
"""
Independent audit of the A1=1, k=3 dominance-failing branch for sparse layers.

Audit finding: prior m7 smallq_branches.cpp run_k3() starts its A1 loop at 2,
omitting A1=1.  This script enumerates the full A1=1, k=3 dominance-failing
range from scratch (q>=41, Delta=2q+t, A1=1<=A2<=A3<=floor((q+1)/2),
A2<=2*A1+2=4, R=-q+t+A1+A2+A3>=0, rest partition of R with parts
<=floor((q-2)/2)), computes exact h,Pany,Ppos,pos_mult,Zpos and the exact
refined B4 minimum, and checks exact kills of any survivor (order-3 closure
and/or exact residue-level max flow). Exact Python integers only.
"""
import os, sys
from fractions import Fraction
from collections import deque
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import audit_t27_shapes as A

def partitions(n, maxp):
    if n == 0:
        yield ()
        return
    if maxp > n:
        maxp = n
    for first in range(maxp, 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest

def closure_check(q, As, mu):
    deficits = [q - a for a in As] + list(mu)
    n = len(deficits)
    for i in range(n):
        for j in range(i + 1, n):
            a1 = max(deficits[i], deficits[j]); a2 = min(deficits[i], deficits[j])
            A1 = q - a1; A2 = q - a2
            if A1 > A2:
                continue
            M = max(deficits[k] for k in range(n) if k not in (i, j))
            if q - A1 - A2 - 1 > M and q - 2 * A1 - 1 > M:
                return (A1, A2, M)
    return None

def bad_m_refined(q, t, info, mmax=500):
    Delta = 2 * q + t
    m0 = max(20, info['h'] + 1)
    bad = []
    for m in range(m0, mmax):
        B = A.B4(q, m, info)
        if m * Delta - B * (q + Delta) < 0:
            bad.append((m, B, m * Delta - B * (q + Delta)))
    assert mmax * Delta - info['Pany'] * (q + Delta) > 0
    return bad

def max_matching_flow(info, m):
    mult = info['mult']; h = info['h']; zslots = max(0, m - 1 - h)
    vals = ['zero'] + [c for c in sorted(mult) if c > 0]
    caps = [zslots] + [mult[c] for c in sorted(mult) if c > 0]
    pair_types = [(p['occ'], list(p['targets'])) for p in info['pairs'] if p['targets']]
    N = len(pair_types) + len(vals) + 2; S = N - 2; T = N - 1
    g = [{} for _ in range(N)]
    def add(u, v, c):
        g[u][v] = g[u].get(v, 0) + c; g[v].setdefault(u, 0)
    for i, (occ, targets) in enumerate(pair_types):
        add(S, i, occ)
        for tv in targets:
            key = 'zero' if tv == 0 else tv
            if key in vals:
                add(i, len(pair_types) + vals.index(key), occ)
    for j, c in enumerate(caps):
        if c > 0:
            add(len(pair_types) + j, T, c)
    flow = 0
    while True:
        parent = {S: None}; dq = deque([S])
        while dq and T not in parent:
            u = dq.popleft()
            for v, c in g[u].items():
                if c > 0 and v not in parent:
                    parent[v] = u; dq.append(v)
        if T not in parent:
            break
        b = 10**9; v = T
        while v != S:
            u = parent[v]; b = min(b, g[u][v]); v = u
        v = T
        while v != S:
            u = parent[v]; g[u][v] -= b; g[v][u] += b; v = u
        flow += b
    return flow

def audit(t):
    ncase = 0
    surv = []
    for q in range(41, 2 * t + 12):
        Amax = (q + 1) // 2
        maxrest = (q - 2) // 2
        for A2 in range(1, 5):
            for A3 in range(A2, Amax + 1):
                R = -q + t + 1 + A2 + A3
                if R < 0:
                    continue
                for mu in partitions(R, maxrest):
                    As = (1, A2, A3)
                    info = A.analyse_partition(q, As, mu)
                    ncase += 1
                    bm = bad_m_refined(q, t, info)
                    if bm:
                        cl = closure_check(q, As, mu)
                        unkilled = []
                        for (m, B, val) in bm:
                            if cl is not None and m % 3 != 0:
                                continue  # killed by order-3 closure
                            # otherwise check flow bound (exact value-level)
                            Dflow = max_matching_flow(info, m)
                            Delta = 2 * q + t
                            if Dflow * (q + Delta) < m * Delta:
                                unkilled.append((m, B, val, Dflow))
                        surv.append(dict(q=q, A=As, mu=mu, h=info['h'],
                                         pa=info['Pany'], pp=info['Ppos'],
                                         pm=info['pos_mult'], zp=info['Zpos'],
                                         bad=bm, closure=cl, unkilled=unkilled))
    return ncase, surv

def main():
    for t in range(18, 30):
        ncase, surv = audit(t)
        print(f"t={t}: A1=1,k=3 df cases={ncase} B4-survivors={len(surv)}")
        for s in surv:
            q = s['q']; As = s['A']; mu = s['mu']
            print(f"  SURV q={q} A={As} mu={mu} h={s['h']} pa={s['pa']} pp={s['pp']} "
                  f"pm={s['pm']} zp={s['zp']} bad={s['bad']} closure={s['closure']} "
                  f"unkilled_after_closure_flow={s['unkilled']}")
        if t <= 26:
            # prior theorem regime: every survivor must be killed exactly
            for s in surv:
                assert not s['unkilled'], (t, s)
        if t == 26:
            assert len(surv) == 1
            s = surv[0]
            assert s['q'] == 41 and s['A'] == (1, 2, 21) and s['mu'] == (2, 2, 1, 1, 1, 1, 1)
            assert s['bad'] == [(22, 16, -8)]
            assert s['closure'] == (1, 2, 20)
    print("AUDIT A1=1 K3 BRANCH DONE: prior t<=26 has exactly one B4 survivor, killed by order-3 closure")

if __name__ == '__main__':
    main()
