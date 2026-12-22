#!/usr/bin/env python3
"""Independent exact Python verifier for the n=15 type-I q=4 exclusion.

Reads data/survivors_n15_merged_3762rows.txt (SHA-256 checked), verifies
row identities, reproduces the corrected auxiliary enumeration for both
p3=1 and p3=0 rows, and checks the refined structural bound on the four
open p3=0 rows.  All arithmetic is exact Python integer arithmetic.
"""
import sys, os, hashlib
from math import comb

EXPECTED_SHA = "2ed45b43e585ea2494df3c3e50f34258a78f7af0a2ed00c2024af888d0b9d36f"
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data", "survivors_n15_merged_3762rows.txt")

# ---------- exact Macaulay raise ----------
_mr_cache = {}
def mac_raise(mm, rr):
    if mm == 0:
        return 0
    key = (mm, rr)
    if key in _mr_cache:
        return _mr_cache[key]
    rem = mm; prev = 10**9; res = 0
    for i in range(rr, 0, -1):
        lo = i; hi = prev - 1
        if hi < lo:
            continue
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if comb(mid, i) <= rem:
                lo = mid
            else:
                hi = mid - 1
        if comb(lo, i) <= rem:
            rem -= comb(lo, i)
            res += comb(lo + 1, i + 1)
            prev = lo
    assert rem == 0
    _mr_cache[key] = res
    return res

MR2 = [mac_raise(i, 2) for i in range(2000)]
MR3 = [mac_raise(i, 3) for i in range(2000)]

# ---------- Lemma 3.2 greedy packing bound (exact for S<=9, hmax<=3) ----------
def cmult(n, r):
    if r == 0:
        return 1
    if n <= 0:
        return 0
    return comb(n + r - 1, r)

_ub_cache = {}
def ub_delta3_small(k, tau, rho, S):
    key = (k, tau, rho, S)
    if key in _ub_cache:
        return _ub_cache[key]
    T0 = (tau + 1) // 2
    Wup = 2 * tau + rho
    hmax = 0
    while hmax + 1 <= k and (hmax + 1) * (hmax + 2) // 2 <= S:
        hmax += 1
    assert hmax <= 3
    best = 0
    for hh in range(hmax + 1):
        R = S - hh * (hh + 1) // 2
        mM = min(R, k - hh)
        mT = k - hh - mM
        terms = []
        def gen_mult(sz, r, start, cur):
            if len(cur) == r:
                yield tuple(cur); return
            for i in range(start, sz):
                yield from gen_mult(sz, r, i, cur + [i])
        for rP in range(4):
            for I in gen_mult(hh, rP, 0, []):
                for rM in range(4 - rP):
                    rT = 3 - rP - rM
                    cnt = cmult(mM, rM) * cmult(mT, rT)
                    if not cnt:
                        continue
                    c = [0, 0, 0]
                    for i in I:
                        c[i] += 1
                    c[0] -= rT
                    base = rM * T0 + rT * tau
                    terms.append((c, base, cnt))
        def evalv(vals):
            arr = []
            for c, base, cnt in terms:
                LB = base + sum(c[i] * vals[i] for i in range(hh))
                if LB >= Wup:
                    continue
                if LB < tau:
                    LB = tau
                arr.append((LB, cnt))
            arr.sort(key=lambda x: -x[0])
            used = 0
            for LB, cnt in arr:
                avail = Wup - LB - used
                if avail <= 0:
                    continue
                used += min(cnt, avail)
            used = min(used, comb(k + 2, 3))
            if hh > 0:
                glob = Wup - max(tau, 3 * vals[0])
            else:
                glob = Wup - max(tau, 3 * T0)
            used = min(used, max(0, glob))
            return used
        if hh == 0:
            v = min(comb(k + 2, 3), max(0, Wup - 3 * T0))
        elif hh == 1:
            v = max(evalv([d1]) for d1 in range(1, T0))
        elif hh == 2:
            v = max(evalv([d1, d1 + 1]) for d1 in range(1, T0))
        else:
            v = max(evalv([d1, d1 + 1, d1 + 2]) for d1 in range(1, T0))
        best = max(best, v)
    res = min(best, comb(k + 2, 3))
    _ub_cache[key] = res
    return res

# ---------- input and row identities ----------
def load_rows():
    data = open(DATA, "rb").read()
    sha = hashlib.sha256(data).hexdigest()
    assert sha == EXPECTED_SHA, sha
    lines = data.decode().splitlines()
    cols = lines[0].split()
    exp = "n p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4".split()
    assert cols == exp, cols
    rows = [dict(zip(cols, map(int, l.split()))) for l in lines[1:]]
    assert len(rows) == 3762
    for r in rows:
        n, p1, p2, p3 = r['n'], r['p1'], r['p2'], r['p3']
        al1, al2, al3, A = r['al1'], r['al2'], r['al3'], r['A']
        P, H, delta, LT, L = r['P'], r['H'], r['delta'], r['LT'], r['L']
        m, e, rho, WT, W0T = r['m'], r['e'], r['rho'], r['WT'], r['W0T']
        assert n == 15 and p1 + p2 + p3 == 15
        assert al1 == p1 - 1
        assert H == 1 + al1 + al2 + al3
        assert delta == 2 * al1 + al2
        assert LT == 3 + delta
        assert L == H + LT
        assert m == H + A + P
        assert e == n + P
        assert rho == 4 * m - e * L - 1
        W0 = n * L - 4 * (m - P) + rho
        assert W0 == -1 - P * (L - 4)
        assert WT == (e + A) * LT - (3 * m - rho)
        assert W0T == WT - (p3 + P + A) * delta
        assert WT >= 0 and W0T >= 0
        assert 0 <= rho <= m - 3 and m > 3 * rho and P >= 2
    return rows

# ---------- PART 1: p3=1 corrected auxiliary enumeration ----------
def part1(rows):
    p3rows = [r for r in rows if r['p3'] == 1]
    assert len(p3rows) == 184
    nosol = 0; feas_rows = 0; boxes = 0; open_boxes = 0
    min_margin = 10**9; max_S = -1
    for R in p3rows:
        assert (R['p1'], R['p2'], R['p3'], R['al1'], R['P']) == (13, 1, 1, 12, 2)
        n, U, k, p1, p2, p3 = 15, 105, 12, 13, 1, 1
        a = R['al2'] - p2
        R0 = R['al3'] - p3
        A, m, rho = R['A'], R['m'], R['rho']
        tau = m - rho
        if a > p1 * (p1 - 1) // 2:
            nosol += 1; continue
        any_box = False
        umax = min(R0, comb(k + 1, 2) + k * p2 + comb(p2 + 1, 2))
        for u in range(umax + 1):
            r = R0 - u
            if r > MR2[a]:
                continue
            if 3 * r > (p1 + 1) * a:
                continue
            b2max = min(26, U - (a + u), A)
            if b2max < 0:
                continue
            U2 = min(MR2[a + u], (n + 1) * (a + u) // 3)
            ov3max = min(u, U2 - r)
            if ov3max < 0:
                continue
            b4_h2 = min(MR3[r], p1 * (a + r) // 4)
            vmax = r + ov3max
            b4_h1pp = min(MR3[vmax], n * (a + u + vmax) // 4)
            for b2 in range(b2max + 1):
                h2 = a + u + b2
                if h2 > U:
                    continue
                U1 = min(MR2[h2], (n + 1) * h2 // 3,
                         MR2[a + u], (n + 1) * (a + u) // 3)
                b4_up = min(A - b2, b4_h2, b4_h1pp,
                            MR3[U1], n * (h2 + U1) // 4)
                if b4_up < 0:
                    continue
                for b4 in range(b4_up, -1, -1):
                    b3 = A - b2 - b4
                    H0 = r + b3
                    if H0 > U1:
                        break
                    D = U1 - H0
                    ov3 = min(ov3max, D)
                    o = min(b2, D - ov3)
                    v = r + ov3
                    h3 = H0 + ov3 + o
                    zmax = min(A, MR3[h3], n * (h2 + h3) // 4,
                               MR3[v], n * (a + u + v) // 4)
                    if b4 > zmax:
                        continue
                    any_box = True; boxes += 1
                    S = U - u - b2
                    max_S = max(max_S, S)
                    ub3 = (ub_delta3_small(k, tau, rho, S)
                           if S <= 9 else comb(k + 2, 3))
                    hmax = 0
                    while hmax + 1 <= k and (hmax + 1) * (hmax + 2) // 2 <= S:
                        hmax += 1
                    q1 = min(comb(k + 1, 2), S + rho)
                    q2 = min(hmax, max(0, rho - 1))
                    bnd = ub3 + q1 + q2 + b2 + b4
                    marg = A - bnd
                    min_margin = min(min_margin, marg)
                    if marg <= 0:
                        open_boxes += 1
                    break
        if any_box:
            feas_rows += 1
        else:
            nosol += 1
    print(f"PY PART1 p3=1: rows=184 nosol_rows={nosol} feasible_rows={feas_rows} "
          f"boxes={boxes} open_boxes={open_boxes} max_S={max_S} min_margin={min_margin}")
    assert nosol == 180 and feas_rows == 4 and boxes == 18
    assert open_boxes == 0 and min_margin > 0 and max_S == 5

# ---------- PART 2: p3=0 corrected auxiliary enumeration ----------
def part2_aux(rows):
    p0rows = [r for r in rows if r['p3'] == 0]
    assert len(p0rows) == 3578
    killed = 0; nosol = 0; openrows = []
    for idx, R in enumerate(p0rows):
        n, U = 15, 105
        p1, p2 = R['p1'], R['p2']
        k = p1 - 1
        a, A, m, rho = R['al2'] - p2, R['A'], R['m'], R['rho']
        tau = m - rho
        if a > p1 * (p1 - 1) // 2:
            killed += 1; continue
        any_box = False; rowkilled = True
        umax = min(R['al3'], comb(k + 1, 2) + k * p2 + comb(p2 + 1, 2))
        for u in range(min(umax, R['al3']) + 1):
            r = R['al3'] - u
            if r > MR2[a]:
                continue
            if 3 * r > (p1 + 1) * a:
                continue
            b2max = min(k * p2 + comb(p2 + 1, 2), U - (a + u), A)
            if b2max < 0:
                continue
            U2 = min(MR2[a + u], (n + 1) * (a + u) // 3)
            ov3max = min(u, U2 - r)
            if ov3max < 0:
                continue
            b4_h2 = min(MR3[r], p1 * (a + r) // 4)
            vmax = r + ov3max
            b4_h1pp = min(MR3[vmax], n * (a + u + vmax) // 4)
            for b2 in range(b2max + 1):
                h2 = a + u + b2
                if h2 > U:
                    continue
                U1 = min(MR2[h2], (n + 1) * h2 // 3,
                         MR2[a + u], (n + 1) * (a + u) // 3)
                b4_up = min(A - b2, b4_h2, b4_h1pp,
                            MR3[U1], n * (h2 + U1) // 4)
                if b4_up < 0:
                    continue
                for b4 in range(b4_up, -1, -1):
                    b3 = A - b2 - b4
                    H0 = r + b3
                    if H0 > U1:
                        break
                    D = U1 - H0
                    ov3 = min(ov3max, D)
                    o = min(b2, D - ov3)
                    v = r + ov3
                    h3 = H0 + ov3 + o
                    zmax = min(A, MR3[h3], n * (h2 + h3) // 4,
                               MR3[v], n * (a + u + v) // 4)
                    if b4 > zmax:
                        continue
                    any_box = True
                    S = U - u - b2
                    ub3 = (ub_delta3_small(k, tau, rho, S)
                           if S <= 9 else comb(k + 2, 3))
                    hmax = 0
                    while hmax + 1 <= k and (hmax + 1) * (hmax + 2) // 2 <= S:
                        hmax += 1
                    q1 = p2 * min(comb(k + 1, 2), S + rho)
                    q2 = comb(p2 + 1, 2) * min(hmax, max(0, rho - 1))
                    bnd = ub3 + q1 + q2 + b2 + b4
                    if A - bnd <= 0:
                        rowkilled = False
                    break
        if not any_box:
            nosol += 1; killed += 1
        elif rowkilled:
            killed += 1
        else:
            openrows.append((idx, R))
    print(f"PY PART2 p3=0 auxiliary: rows=3578 killed={killed} open_rows={len(openrows)} nosol_rows={nosol}")
    assert len(openrows) == 4 and killed == 3574
    return openrows

def part2_refined(openrows):
    cases = 0; min_margin = 10**9
    for idx, R in openrows:
        assert (R['p1'], R['p2'], R['p3'], R['al1'], R['al2'], R['al3'],
                R['P'], R['H'], R['delta'], R['LT'], R['L'], R['e']) == \
               (13, 2, 0, 12, 2, 102, 2, 117, 26, 29, 146, 17)
        k = 12; tau = R['m'] - R['rho']; rho = R['rho']; A = R['A']
        # closure inequality for p<=3: d1 > (tau-1)/(p+2) > rho
        for p in range(4):
            assert tau - 1 > rho * (p + 2)
        # H2 forces r=0,u=102,b4=0
        assert MR2[0] == 0 and MR3[0] == 0 and R['al3'] == 102
        u = 102; b4 = 0; U = 105
        for b2 in range(4):
            b3 = A - b2 - b4
            if MR2[102] - b3 < 0:
                continue
            cases += 1
            S = U - u - b2
            casemin = 10**9
            for p in range(S + 1):
                ub = ub_delta3_small(k, tau, rho, p)
                for A2 in range(4):
                    for B4 in range(4):
                        if p + A2 + B4 > 3 or A2 + B4 < b2:
                            continue
                        if A2 >= 1:
                            q1 = min(78, p) + min(78, p + rho)
                        elif B4 >= 1:
                            q1 = min(78, p + rho) + min(78, p + rho // 2)
                        else:
                            q1a = min(78, p + rho) + min(78, p + rho - 1)
                            q1b = min(78, p + rho) + min(78, p)
                            q1 = max(q1a, q1b)
                        bnd = ub + q1 + b2
                        casemin = min(casemin, A - bnd)
            min_margin = min(min_margin, casemin)
            print(f"PY OPENP0 row={idx} A={A} m={R['m']} rho={rho} b2={b2} S={S} min_margin={casemin}")
            assert casemin > 0
    print(f"PY PART2 refined: cases={cases} min_margin={min_margin}")
    assert cases == 13 and min_margin > 0

def main():
    rows = load_rows()
    print(f"PY read {len(rows)} rows; identities OK; SHA-256 {EXPECTED_SHA}")
    part1(rows)
    openrows = part2_aux(rows)
    part2_refined(openrows)
    print("VERIFY_N15_PY PASSED")

if __name__ == "__main__":
    main()
