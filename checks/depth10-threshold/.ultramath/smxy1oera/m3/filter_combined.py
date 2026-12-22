#!/usr/bin/env python3
"""Combined flow-capacity + exact-gain profile filter for q=4 |L|=21 tasks."""
import os, sys, json, time
from math import comb
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from rb_flow import Dinic

def flow_caps(a3, a2, a1, m, rho, z2, z1):
    rstar = m - 1 - rho
    n = {
        (3, 0): a3, (3, 1): 0,
        (2, 0): a2 - z2, (2, 1): z2,
        (1, 0): a1 - z1, (1, 1): z1,
        (0, 0): rstar - (a3 + (a2 - z2) + (a1 - z1)),
        (0, 1): rho - z2 - z1,
    }
    if any(v < 0 for v in n.values()):
        return None
    ints = {0: (1, rstar), 1: (rstar + 1, m - 1)}
    classes = [(u, reg, c) for (u, reg), c in n.items() if c > 0 and u > 0]
    L = len(classes); edges = []
    reach = {}
    for ii in range(L):
        u, ru, cu = classes[ii]
        for jj in range(ii, L):
            v, rv, cv = classes[jj]
            cnt = cu * (cu + 1) // 2 if ii == jj else cu * cv
            if cnt == 0:
                continue
            lo = ints[ru][0] + ints[rv][0]
            hi = ints[ru][1] + ints[rv][1]
            outs = {}
            for s in range(lo, hi + 1):
                if s == m:
                    continue
                eps = 1 if s >= m else 0
                t = s - eps * m
                rt = 0 if t <= rstar else 1
                C = (4 if ru == 0 else 3) + (4 if rv == 0 else 3) + eps - (4 if rt == 0 else 3)
                w = u + v - C
                if 0 <= w <= (4 if rt == 0 else 3) - 1:
                    outs.setdefault((w, rt), set()).add(t)
            if outs:
                for o, ts in outs.items():
                    reach.setdefault(o, set()).update(ts)
                edges.append((cnt, {o: len(ts) for o, ts in outs.items()}))
    caps = {o: min(n.get(o, 0), len(reach.get(o, ()))) for o in reach}
    def maxflow(allowed):
        E = len(edges)
        outcomes = [o for o in caps if o[0] in allowed]
        oi = {o: 1 + E + i for i, o in enumerate(outcomes)}
        s = 0; t = 1 + E + len(outcomes)
        din = Dinic(t + 1)
        for eidx, (cnt, outs) in enumerate(edges):
            node = 1 + eidx
            din.add(s, node, cnt)
            for o, tc in outs.items():
                if o in oi:
                    din.add(node, oi[o], min(cnt, tc))
        for o in outcomes:
            din.add(oi[o], t, caps[o])
        return din.flow(s, t)
    return (maxflow({0}), maxflow({1}), maxflow({2}), maxflow({1, 2}), maxflow({0, 1, 2}))

def ceil_frac(x):
    return -((-x.numerator) // x.denominator)

def gain_bound(p1, p2, p3, m, rho, n):
    if p1 == 1:
        a = p2; b = p3
        if a == 0:
            # w=0 forced; section 5.3 identity
            return comb(n, 3) + b * (b + 1)
        # w=0 vs w>0 subcases; take the guaranteed minimum
        g_w0 = comb(n, 3) + b * (b + 1 - a)
        R = 3 * n * (n - 1) + comb(n, 3)
        Q = comb(a + 1, 2)
        P = a * b
        s = a + b
        K3 = Fraction(R) - Fraction(7, 2) * (Q + P) + Fraction(1 + s, 2) - n * a - 2 * n * b
        g_wpos = ceil_frac(K3 - Q)
        return min(g_w0, g_wpos)
    else:
        if p3 > 0:
            s = p3; k = p1 + p2
            g_base = s * (1 + s - p2) + sum(comb(k + j, 2) for j in range(s))
            # U has profile (p1,p2,0), same m,c,rho and n_U = k
            g_U = gain_bound(p1, p2, 0, m, rho, k)
            return g_base + g_U
        else:
            if p2 == 0:
                return rho
            if 2 * rho > m:
                # Section 7.5: 2W > H >= n(n^2-9n+26)/6
                hmin = Fraction(n * (n * n - 9 * n + 26), 6)
                return int(hmin // 2) + 1
            K2 = (p1 - 1) * comb(p2 + 1, 2)
            K3 = comb(p2 + 2, 3)
            val = Fraction(K2) + Fraction(n + 4, n + 1) * K3 - n * p2
            return max(0, ceil_frac(val))

def feasible_gain(lam, m, rho, T):
    h = len(lam); a3 = lam.count(3); a2 = lam.count(2); a1 = lam.count(1)
    p1 = 1 + a3
    for n in range(5, h + 2):
        if T > m - n:
            continue
        D12 = 1 + h - n
        if D12 < 0:
            continue
        lo = max(0, D12 - a2); hi = min(a1, D12)
        for D1 in range(lo, hi + 1):
            D2 = D12 - D1
            p3 = a1 - D1; p2 = a2 - D2
            if 4 * T <= 17 * n + rho + comb(n, 3) - gain_bound(p1, p2, p3, m, rho, n):
                return True
    return False

def feasible_combined(lam, m, rho, T):
    h = len(lam); a3 = lam.count(3); a2 = lam.count(2); a1 = lam.count(1)
    p1 = 1 + a3; rstar = m - 1 - rho; n0 = m - 1 - h
    for z2 in range(min(a2, rho) + 1):
        if a2 - z2 > rstar - 1:
            continue
        for z1 in range(min(a1, rho - z2) + 1):
            if a1 - z1 > rstar - 1:
                continue
            caps = flow_caps(a3, a2, a1, m, rho, z2, z1)
            if caps is None:
                continue
            c0, c1, c2, c12, ctot = caps
            for D1 in range(0, min(a1, c1) + 1):
                for D2 in range(0, min(a2, c2) + 1):
                    if D1 + D2 > c12:
                        continue
                    n = 1 + h - D1 - D2
                    if n < 5 or n > h + 1:
                        continue
                    if T > n0 + D1 + D2:
                        continue
                    p3 = a1 - D1; p2 = a2 - D2
                    g = gain_bound(p1, p2, p3, m, rho, n)
                    Dmax = (17 * n + rho + comb(n, 3) - g) // 4
                    total_max = min(ctot, c0 + D1 + D2)
                    if Dmax >= T and total_max >= T:
                        return True
    return False

def main():
    inp = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, 'results', 'q4_L21_tasks.jsonl')
    out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, 'results', 'q4_L21_tasks_cand.jsonl')
    tasks = [json.loads(l) for l in open(inp)]
    cand = []
    k1 = 0
    for r in tasks:
        if feasible_gain(tuple(r['lam']), r['m'], r['rho'], r['T']):
            cand.append(r)
        else:
            k1 += 1
    print('input=%d gain_kills=%d cand=%d' % (len(tasks), k1, len(cand)), flush=True)
    surv = []; k2 = 0; t0 = time.time()
    for i, r in enumerate(cand):
        if feasible_combined(tuple(r['lam']), r['m'], r['rho'], r['T']):
            surv.append(r)
        else:
            k2 += 1
        if (i + 1) % 200 == 0:
            print('progress %d/%d combined_kills=%d %.1fs' % (i + 1, len(cand), k2, time.time() - t0), flush=True)
    print('combined_kills=%d survivors=%d time=%.1fs' % (k2, len(surv), time.time() - t0))
    with open(out, 'w') as f:
        for r in surv:
            f.write(json.dumps(r, sort_keys=True) + '\n')

if __name__ == '__main__':
    main()
