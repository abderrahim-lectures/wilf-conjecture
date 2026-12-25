#!/usr/bin/env python3
"""Independent exact Python verifier for the n=16 type-I q=4
screen/obstruction package.  Exact Python ints / math.comb only.
Reads the canonical 15,668-row screen survivor list, checks screen part
aggregates, row identities, and recomputes the exact three-stage
obstruction partition:
  P1: no feasible auxiliary Hilbert-Macaulay box;
  P2: all feasible boxes killed by the basic triple-window bound;
  P3: p3=0 and all boxes killed by the refined structural bound;
  P4: exact residual candidate rows (82).
Also compares the generated residual candidate table byte-for-byte with
data/residual_candidates_82.txt and prints VERIFY_N16_PY PASSED.
"""
import os, sys, hashlib, time
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
MERGED = os.path.join(ROOT, 'data', 'survivors_n16_merged.txt')
PARTS = os.path.join(ROOT, 'data', 'screen_parts')
RESIDUAL = os.path.join(ROOT, 'data', 'residual_candidates_82.txt')
EXPECTED_SHA = '03b8ab758f8162fdcecb04924628f9dba32b829bfd07fffa66bff919e2a35c22'
EXPECTED_RES_SHA = '8762fda6b02fe808c487ae91209c642e4fa8e23c3eaaf5c74793aefc440cc060'
HEADER = 'n p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4'
EXPECTED_TOT = {
    'orig': 495300413, 'strict': 490091427, 'stage': 110622626,
    'a2': 110622626, 'Rside': 110413667, 'profile': 11021089,
    'pre': 5406746, 'survivors': 15668, 'alpha2_timeouts': 0,
}
EXPECTED_PER_PART = [1878,0,0,0,0,0,0,0,0,0,1,265,1358,3688,5002,3476]

_mr_cache = {}
def mac_raise(mm, rr):
    if mm == 0: return 0
    key = (mm, rr)
    if key in _mr_cache: return _mr_cache[key]
    rem = mm; prev = 10**9; res = 0
    for i in range(rr, 0, -1):
        lo = i; hi = prev - 1
        if hi < lo: continue
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if comb(mid, i) <= rem: lo = mid
            else: hi = mid - 1
        if comb(lo, i) <= rem:
            rem -= comb(lo, i); res += comb(lo + 1, i + 1); prev = lo
    assert rem == 0
    _mr_cache[key] = res
    return res

MR2 = [mac_raise(i, 2) for i in range(4500)]
MR3 = [mac_raise(i, 3) for i in range(4500)]

def cmult(n, r):
    if r == 0: return 1
    if n <= 0: return 0
    return comb(n + r - 1, r)

_ub_cache = {}
def ub_delta3_general(k, tau, rho, S):
    key = (k, tau, rho, S)
    if key in _ub_cache: return _ub_cache[key]
    T0 = (tau + 1) // 2
    Wup = 2 * tau + rho
    hmax = 0
    while hmax + 1 <= k and (hmax + 1) * (hmax + 2) // 2 <= S:
        hmax += 1
    best = 0
    for hh in range(hmax + 1):
        R = S - hh * (hh + 1) // 2
        mM = min(R, k - hh)
        mT = k - hh - mM
        terms = []
        def gen_mult(sz, r, start, cur):
            if len(cur) == r:
                yield tuple(cur); return
            for ii in range(start, sz):
                yield from gen_mult(sz, r, ii, cur + [ii])
        for rP in range(4):
            for I in gen_mult(hh, rP, 0, []):
                for rM in range(4 - rP):
                    rT = 3 - rP - rM
                    cnt = cmult(mM, rM) * cmult(mT, rT)
                    if not cnt: continue
                    c = [0] * hh
                    for ii in I: c[ii] += 1
                    if hh > 0: c[0] -= rT
                    base = rM * T0 + rT * tau
                    terms.append((c, base, cnt))
        def evalv(vals):
            arr = []
            for c, base, cnt in terms:
                LB = base
                for i in range(hh): LB += c[i] * vals[i]
                if LB >= Wup: continue
                if LB < tau: LB = tau
                arr.append((LB, cnt))
            arr.sort(key=lambda x: -x[0])
            used = 0
            for LB, cnt in arr:
                avail = Wup - LB - used
                if avail <= 0: continue
                used += min(cnt, avail)
            used = min(used, comb(k + 2, 3))
            if hh > 0: glob = Wup - max(tau, 3 * vals[0])
            else: glob = Wup - max(tau, 3 * T0)
            used = min(used, max(0, glob))
            return used
        if hh == 0:
            v = min(comb(k + 2, 3), max(0, Wup - 3 * T0))
        else:
            v = 0
            for d1 in range(1, T0):
                vals = [d1 + i for i in range(hh)]
                vv = evalv(vals)
                if vv > v: v = vv
        if v > best: best = v
    res = min(best, comb(k + 2, 3))
    _ub_cache[key] = res
    return res

def q1_bounds(k, p2, rho, p):
    Cap = comb(k + 1, 2)
    def ms(x): return min(Cap, max(0, x))
    high = sum(ms(p + rho - i) for i in range(max(0, p2 - 1)))
    qA2 = ms(p) + high
    qB4 = ms(p + rho // 2) + high
    qzero = sum(ms(p + rho - i) for i in range(p2))
    return qA2, qB4, qzero

def q2_basic(k, p2, rho, S):
    if p2 <= 0: return 0
    hmax = 0
    while hmax + 1 <= k and (hmax + 1) * (hmax + 2) // 2 <= S: hmax += 1
    return comb(p2 + 1, 2) * min(hmax, max(0, rho - 1))

def q2_sound(k, p2, rho, tau, p, a):
    if a == 0 and tau - 1 > rho * (p + 2): return 0
    hmax = 0
    while hmax + 1 <= k and (hmax + 1) * (hmax + 2) // 2 <= p: hmax += 1
    return comb(p2 + 1, 2) * min(hmax, max(0, rho - 1))

def enum_boxes_maxb4(R):
    n, U = 16, 120
    p1, p2, p3 = R['p1'], R['p2'], R['p3']
    k = p1 - 1
    a = R['al2'] - p2
    R0 = R['al3'] - p3
    A, m, rho = R['A'], R['m'], R['rho']
    tau = m - rho
    if a < 0 or a > p1 * (p1 - 1) // 2: return
    umax = min(R0, comb(k + 1, 2) + k * p2 + comb(p2 + 1, 2))
    b2cap = k * (p2 + p3) + comb(p2 + 1, 2) + p2 * p3
    for u in range(umax + 1):
        r = R0 - u
        if r > MR2[a]: continue
        if 3 * r > (p1 + 1) * a: continue
        b2max = min(b2cap, U - (a + u), A)
        if b2max < 0: continue
        U2 = min(MR2[a + u], (n + 1) * (a + u) // 3)
        ov3max = min(u, U2 - r)
        if ov3max < 0: continue
        b4_h2 = min(MR3[r], p1 * (a + r) // 4)
        vmax = r + ov3max
        b4_h1pp = min(MR3[vmax], n * (a + u + vmax) // 4)
        for b2 in range(b2max + 1):
            h2 = a + u + b2
            if h2 > U: continue
            U1 = min(MR2[h2], (n + 1) * h2 // 3,
                     MR2[a + u], (n + 1) * (a + u) // 3)
            b4_up = min(A - b2, b4_h2, b4_h1pp,
                        MR3[U1], n * (h2 + U1) // 4)
            if b4_up < 0: continue
            for b4 in range(b4_up, -1, -1):
                b3 = A - b2 - b4
                H0 = r + b3
                if H0 > U1: break
                D = U1 - H0
                ov3 = min(ov3max, D)
                o = min(b2, D - ov3)
                v = r + ov3
                h3 = H0 + ov3 + o
                zmax = min(A, MR3[h3], n * (h2 + h3) // 4,
                           MR3[v], n * (a + u + v) // 4)
                if b4 > zmax: continue
                yield dict(u=u, r=r, ov3=ov3, o=o, b2=b2, b4=b4, S=U - u - b2)
                break

def eval_row(R):
    n, U = 16, 120
    k = R['p1'] - 1
    p2, p3 = R['p2'], R['p3']
    A, m, rho = R['A'], R['m'], R['rho']
    tau = m - rho
    a = R['al2'] - p2
    boxes = 0
    basic_min = 10**9
    refined_min = 10**9
    refined_worst = None
    Cap = comb(k + 1, 2)
    for box in enum_boxes_maxb4(R):
        boxes += 1
        u, b2, b4 = box['u'], box['b2'], box['b4']
        S = U - u - b2
        Stotal = U - u
        ubS = ub_delta3_general(k, tau, rho, S)
        q1b = p2 * min(Cap, S + rho) if p2 > 0 else 0
        q2b = q2_basic(k, p2, rho, S)
        bnd = ubS + q1b + q2b + b2 + b4
        marg = A - bnd
        if marg < basic_min: basic_min = marg
        if p3 == 0:
            box_min = 10**9
            box_worst = None
            for p in range(S + 1):
                qA2, qB4, qzero = q1_bounds(k, p2, rho, p)
                cap_pair = Stotal - p
                if cap_pair < b2: continue
                q1 = -1; cs = None
                if cap_pair >= max(1, b2):
                    q1 = qA2; cs = 'A2'
                    if qB4 > q1: q1 = qB4; cs = 'B4'
                if b2 == 0 and qzero > q1:
                    q1 = qzero; cs = 'zero'
                if q1 < 0: continue
                ub = ub_delta3_general(k, tau, rho, p)
                q2 = q2_sound(k, p2, rho, tau, p, a)
                marg2 = A - (ub + q1 + q2 + b2 + b4)
                if marg2 < box_min:
                    box_min = marg2
                    box_worst = (p, cs, marg2, q1, q2, ub, b2, b4, S, u)
            if box_min < refined_min:
                refined_min = box_min
                refined_worst = box_worst
    return boxes, basic_min, refined_min, refined_worst

def check_screen_parts():
    data = open(MERGED, 'rb').read()
    sha = hashlib.sha256(data).hexdigest()
    assert sha == EXPECTED_SHA, sha
    lines = data.decode().splitlines()
    assert lines[0].strip() == HEADER
    rows = lines[1:]
    assert len(rows) == 15668
    part_rows = []
    tot = {'n': 16}
    for K in range(16):
        sf = os.path.join(PARTS, f'summary_part{K:02d}.out')
        slines = open(sf).read().splitlines()
        summ = [l for l in slines if l.startswith('SUMMARY')]
        assert len(summ) == 1
        for tok in summ[0].split()[1:]:
            k, v = tok.split('=')
            if k == 'n': assert int(v) == 16
            else: tot[k] = tot.get(k, 0) + int(v)
        pf = os.path.join(PARTS, f'survivors_part{K:02d}.txt')
        pls = open(pf).read().splitlines()
        assert pls[0].strip() == HEADER
        pr = pls[1:]
        assert len(pr) == EXPECTED_PER_PART[K]
        for row in pr:
            assert int(row.split()[1]) % 16 == K
        part_rows.append(pr)
    for k, v in EXPECTED_TOT.items():
        assert tot.get(k) == v, (k, tot.get(k), v)
    merged_rows = []
    for K in range(16): merged_rows.extend(part_rows[K])
    assert merged_rows == rows
    return rows

def main():
    t0 = time.time()
    print('PY loading screen parts and canonical merged list...', flush=True)
    lines = check_screen_parts()
    cols = HEADER.split()
    rows = [dict(zip(cols, map(int, l.split()))) for l in lines]
    for r in rows:
        n, p1, p2, p3 = r['n'], r['p1'], r['p2'], r['p3']
        al1, al2, al3, A = r['al1'], r['al2'], r['al3'], r['A']
        P, H, delta, LT, L = r['P'], r['H'], r['delta'], r['LT'], r['L']
        m, e, rho, WT, W0T = r['m'], r['e'], r['rho'], r['WT'], r['W0T']
        assert n == 16 and p1 + p2 + p3 == 16 and al1 == p1 - 1
        assert H == 1 + al1 + al2 + al3 and delta == 2 * al1 + al2
        assert LT == 3 + delta and L == H + LT and m == H + A + P
        assert e == n + P and rho == 4 * m - e * L - 1
        assert WT == (e + A) * LT - (3 * m - rho)
        assert W0T == WT - (p3 + P + A) * delta
        assert WT >= 0 and W0T >= 0 and 0 <= rho <= m - 3
        assert m > 3 * rho and P >= 2
    print(f'PY row identities OK ({len(rows)} rows); SHA {EXPECTED_SHA}', flush=True)
    P1 = P2 = P3 = 0
    P4 = []
    for idx, R in enumerate(rows):
        boxes, bmin, rmin, rw = eval_row(R)
        if boxes == 0:
            P1 += 1
        elif bmin > 0:
            P2 += 1
        elif R['p3'] == 0 and rmin > 0:
            P3 += 1
        else:
            P4.append((idx, R, bmin, rmin, rw, boxes))
        if (idx + 1) % 2000 == 0:
            print(f'PY progress {idx+1}/15668 P1={P1} P2={P2} P3={P3} P4={len(P4)} elapsed={time.time()-t0:.1f}s', flush=True)
    print(f'PY PARTITION P1={P1} P2={P2} P3={P3} P4={len(P4)} total={P1+P2+P3+len(P4)}', flush=True)
    assert (P1, P2, P3, len(P4)) == (4865, 10659, 62, 82)
    # Compare generated residual lines byte-for-byte with saved file
    rdata = open(RESIDUAL, 'rb').read()
    rsha = hashlib.sha256(rdata).hexdigest()
    assert rsha == EXPECTED_RES_SHA, rsha
    rlines = rdata.decode().splitlines()
    exp_head = 'idx p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4 basic_min refined_min boxes worst_p worst_case worst_margin worst_q1 worst_q2 worst_ub3 worst_b2 worst_b4 worst_S worst_u'
    assert rlines[0] == exp_head
    assert len(rlines) == 83
    for i, (idx, R, bmin, rmin, rw, nb) in enumerate(P4):
        wp, wc, wm, wq1, wq2, wub, wb2, wb4, wS, wu = rw
        vals = ([idx] + [R[c] for c in ['p1','p2','p3','al1','al2','al3','A','P','H','delta','LT','L','m','e','rho','WT','W0T','cap4']]
                + [bmin, rmin, nb, wp, wc, wm, wq1, wq2, wub, wb2, wb4, wS, wu])
        got = ' '.join(map(str, vals))
        assert got == rlines[i + 1], (i, got, rlines[i + 1])
    # smallest candidate by m, then idx
    bi = min(range(len(P4)), key=lambda i: (P4[i][1]['m'], P4[i][0]))
    idx, R, bmin, rmin, rw, nb = P4[bi]
    print(f'PY RESIDUAL file_sha={rsha} rows={len(P4)} smallest_by_m idx={idx} p=({R["p1"]},{R["p2"]},{R["p3"]}) A={R["A"]} m={R["m"]} rho={R["rho"]} refined_min={rmin}', flush=True)
    print('VERIFY_N16_PY PASSED')
    print(f'PY elapsed {time.time()-t0:.1f}s')

if __name__ == '__main__':
    main()
