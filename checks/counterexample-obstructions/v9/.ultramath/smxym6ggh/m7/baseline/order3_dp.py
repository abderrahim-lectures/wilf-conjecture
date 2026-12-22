#!/usr/bin/env python3
"""Exact DP for D given order-3 closure (top two deficits at u=m/3, v=2m/3).

Given m (3|m), A1<=A2 (top deficits a1=q-A1, a2=q-A2), rest partition (small parts),
compute the maximum possible number D of decomposable Apery elements over all
rho in [0,m-2], both orientations of (a1,a2) on (m/3,2m/3), and all placements of
the rest multiset on the remaining residues, subject to all Kunz inequalities.
Exact integer arithmetic only.
"""
from functools import lru_cache
from collections import Counter

def maxD_order3(m, A1, A2, rest, verbose=False):
    assert m % 3 == 0
    u = m // 3
    v = 2 * u
    rest = list(rest)
    vals = sorted(set(rest))
    mult = Counter(rest)
    # state key: tuple of counts used for each distinct value
    nvals = len(vals)
    full_counts = tuple(mult[x] for x in vals)

    best = -1
    best_info = None
    # orientations: (A_u, A_v)
    orientations = [(A1, A2)]
    if A1 != A2:
        orientations.append((A2, A1))

    for rho in range(0, m - 1):  # rho in [0, m-2]
        rstar = m - 1 - rho
        if rstar == u or rstar == v:
            continue
        delta = [0] * m
        for r in range(1, m):
            delta[r] = 1 if r > rstar else 0
        for (Au, Av) in orientations:
            # k_r >= 1 for large parts: d_u = q - Au <= b_u - 1 = q - delta_u - 1
            if delta[u] > Au - 1: continue
            if delta[v] > Av - 1: continue
            # self-pair inequalities
            eta_uu = 2 * delta[u] - delta[v]          # (u,u)->v, eps=0
            # A_v <= 2 A_u - eta_uu
            if Av > 2 * Au - eta_uu: continue
            eta_vv = 2 * delta[v] - delta[u] - 1      # (v,v)->u, eps=1
            if Au > 2 * Av - eta_vv: continue
            # special targets u and v decomposability
            Dspecial = 0
            # target v via source u (pair u,u): d_v - d_u = eta_uu - Au
            if (qmin_placeholder := 0) or True:
                pass
            # d_v - d_u = (q-Av)-(q-Au) = Au - Av
            if Au - Av == eta_uu - Au:
                Dspecial += 1
            # target u via source v (pair v,v): d_u - d_v = eta_vv - Av
            if Av - Au == eta_vv - Av:
                Dspecial += 1

            # build cycles x in 1..u-1: residues (x, x+u, x+2u)
            cycles = []
            feasible = True
            for x in range(1, u):
                res = (x, x + u, x + 2 * u)
                # precompute target maps and eta
                # for j in res: T_u(j) = (j+u)%m, T_v(j) = (j+v)%m
                info = []
                for j in res:
                    tu = (j + u) % m
                    eps_u = 0 if j + u < m else 1
                    etu = delta[u] + delta[j] - delta[tu] - eps_u
                    tv = (j + v) % m
                    eps_v = 0 if j + v < m else 1
                    etv = delta[v] + delta[j] - delta[tv] - eps_v
                    info.append((j, tu, etu, tv, etv))
                cycles.append((res, info))
            # DP over cycles
            # state: counts tuple -> max local D
            dp = {tuple([0] * nvals): 0}
            for (res, info) in cycles:
                idx_of = {r: k for k, r in enumerate(res)}
                # generate all local assignments (dx,dy,dz) from values ∪ {0} respecting rstar=0 and counts
                local_options = []
                # values allowed at each position
                allowed = []
                for r in res:
                    if r == rstar:
                        allowed.append([0])
                    else:
                        allowed.append([0] + vals)
                for a in allowed[0]:
                    for b in allowed[1]:
                        for c in allowed[2]:
                            dloc = {res[0]: a, res[1]: b, res[2]: c}
                            # count usage
                            use = Counter([a, b, c])
                            use.pop(0, None)
                            okuse = True
                            for val, cnt in use.items():
                                if cnt > mult[val]: okuse = False; break
                            if not okuse: continue
                            # check Kunz inequalities for each j in res
                            ok = True
                            for (j, tu, etu, tv, etv) in info:
                                dj = dloc[j]
                                if dloc[tu] < dj - Au + etu: ok = False; break
                                if dloc[tv] < dj - Av + etv: ok = False; break
                            if not ok: continue
                            # local D contribution
                            locD = 0
                            # decomposition conditions: for target r in res:
                            # via u-source j = (r-u)%m (in res)
                            for r in res:
                                ju = (r - u) % m
                                jv = (r - v) % m
                                # eta for pair (u, ju) -> r
                                eps_u = 0 if ju + u < m else 1
                                etu = delta[u] + delta[ju] - delta[r] - eps_u
                                eps_v = 0 if jv + v < m else 1
                                etv = delta[v] + delta[jv] - delta[r] - eps_v
                                dec = False
                                if dloc[r] - dloc[ju] == etu - Au: dec = True
                                if dloc[r] - dloc[jv] == etv - Av: dec = True
                                if dec: locD += 1
                            local_options.append((use, locD, (a, b, c)))
                if not local_options:
                    feasible = False; break
                newdp = {}
                for state, cur in dp.items():
                    for (use, locD, assign) in local_options:
                        ns = list(state)
                        ok = True
                        for vi, val in enumerate(vals):
                            ns[vi] += use.get(val, 0)
                            if ns[vi] > full_counts[vi]: ok = False; break
                        if not ok: continue
                        nst = tuple(ns)
                        nv = cur + locD
                        if nst not in newdp or nv > newdp[nst]:
                            newdp[nst] = nv
                dp = newdp
                if not dp: feasible = False; break
            if not feasible: continue
            if full_counts in dp:
                tot = dp[full_counts] + Dspecial
                if tot > best:
                    best = tot
                    best_info = (rho, Au, Av, Dspecial, dp[full_counts])
    return best, best_info

if __name__ == '__main__':
    # Validate against t=7 C++ search results:
    # (1,2,(2,2,1^6)) m=21 maxD 12 ; (1,2,(3,2,1^5)) m=21 maxD 10
    # (1,2,(2,2,2,1^4)) m=21 maxD 12 ; (2,2,(2,2,2,1^5)) m=21 maxD 12
    # (1,2,(2,2,1^6)) m=24 maxD 14
    tests = [
        (21, 1, 2, [2,2,1,1,1,1,1,1], 12),
        (21, 1, 2, [3,2,1,1,1,1,1], 10),
        (21, 1, 2, [2,2,2,1,1,1,1], 12),
        (21, 2, 2, [2,2,2,1,1,1,1,1], 12),
        (24, 1, 2, [2,2,1,1,1,1,1,1], 14),
    ]
    for (m, A1, A2, rest, exp) in tests:
        b, info = maxD_order3(m, A1, A2, rest)
        print(f"m={m} A=({A1},{A2}) rest={rest}: maxD={b} expected={exp} info={info} {'OK' if b==exp else 'MISMATCH'}")
