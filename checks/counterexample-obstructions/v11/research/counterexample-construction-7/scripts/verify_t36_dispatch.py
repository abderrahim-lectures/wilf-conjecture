#!/usr/bin/env python3
"""Coordinator independent exact verifier for sparse layer t=36 at q>=41.

Checks the exact branch scan summary invariants, independent DP counts,
the A1=1 branch enumeration, the five k5 survivors, and applies the
row-level CC6 L1/L2/L3 kill criteria to every B4-negative survivor row.
All arithmetic is exact Python integer arithmetic; no floating point.
"""
import os, sys, re, json, hashlib, subprocess
from collections import Counter
from functools import lru_cache
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.dirname(HERE)
ROOT = os.path.dirname(os.path.dirname(BASE))
RAW = os.path.join(BASE, 'certs', 't36_raw')
T = 36
NCHECK = [0]

def check(cond, msg):
    NCHECK[0] += 1
    if not cond:
        raise AssertionError('CHECK FAILED: %s' % (msg,))

def sha256_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

EXPECTED_SHA = {
 'a1_branch_t36.out': '85f73ad013560456e91d0da180c8013fa7328cf896fda23c7800dc130ccebde4',
 'classify_highq_q41.out': '1cf96ba82f43ffeab80fb8ca8f5a6f319d282b47214edae5a0e731216451036f',
 'classify_highq_q53.out': '701e002b7aa23d7d0ea090d4ddf3761e509fd2a0a3ed1fab69d0a7dce9b7316b',
 'scan_k2df_t36.out': '469107bc7d773e61a821d321947a0088e153e15516869fff89d20537fd88445f',
 'scan_k2dh_t36.out': 'ddd59b798c14b372ed1af59806ca5ee64595ebb832931d13f8e1dd42209ee367',
 'solve_q53_jobs.out': '502d768ff3b1a029f6d80c561e03893821001d22ed27c293d7a734773746c183',
 'sq_t36_k3_q41_61.out': 'f7188a409001d0c5edd2314c3f317e7e096fc59ca57b7638b5fb85f9cf9bb7c6',
 'sq_t36_k3_q62_83.out': '93f7de3441fa5de32fd101e98c8d9dd92c0a49cbf5f53a152647cc6d53f6aadf',
 'sq_t36_k3dh.out': '44b296309402e931a78ad2a30aa3360add50931e161681948881a32494fa6c98',
 'sq_t36_k4.out': 'fe66840ef54d64e32181f80f25985d26f5bb245b1341a55f3e31658185d010b1',
 'sq_t36_k4dh.out': 'dd3dfda3c18a69353d41e8a414f9b570e1cbc95501fcd84dd52b6aaf194d672b',
 'sq_t36_k5.out': '129ca1c357ee7c29039589c7f3956348e664dc0190936df12e24815f9b8b5920',
}

def admissible(q, a, b, c):
    if c < 0 or c > q - 1:
        return False
    s0 = a + b - q
    d = c - s0
    if d < -1 or d > 1:
        return False
    if d == 1 and (a == q - 1 or b == q - 1):
        return False
    return True

def admissible_raw(q, a, b, c):
    for da in (0, 1):
        if a == q - 1 and da != 0: continue
        for db in (0, 1):
            if b == q - 1 and db != 0: continue
            for dc in (0, 1):
                if c == q - 1 and dc != 0: continue
                for eps in (0, 1):
                    if a + b - c - q != eps + dc - da - db: continue
                    if eps == 0 and da + db >= 1 and dc != 1: continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0: continue
                    return True
    return False

def pair_counts(lam, q):
    h = len(lam)
    mult = Counter(lam)
    supp = sorted(mult)
    supp_set = set(supp)
    Pany = Ppos = 0
    occ = {c: 0 for c in supp}
    pos_values = set()
    for i, a in enumerate(supp):
        for b in supp[i:]:
            cnt = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
            s0 = a + b - q
            any_ok = pos_ok = False
            for d in (-1, 0, 1):
                c = s0 + d
                if c < 0 or c > q - 1: continue
                if d == 1 and (a == q - 1 or b == q - 1): continue
                if c == 0:
                    any_ok = True
                elif c in supp_set:
                    any_ok = True; pos_ok = True
                    occ[c] += cnt; pos_values.add(c)
            if any_ok: Pany += cnt
            if pos_ok: Ppos += cnt
    pm = sum(mult[c] for c in pos_values)
    zp = sum(min(mult[c], occ[c]) for c in supp)
    return h, Pany, Ppos, pm, zp

def b4(m, h, pa, pp, pm, zp):
    return min(pa, pp + m - 1 - h, (m - 1 - h) + min(pm, zp))

def fval(m, q, h, pa, pp, pm, zp):
    D = 2 * q + T
    return m * D - b4(m, h, pa, pp, pm, zp) * (q + D)

def bad_m(q, h, pa, pp, pm, zp):
    D = 2 * q + T
    m0 = max(20, h + 1)
    mstar = max(pa - pp, pa - min(pm, zp)) + h + 1
    mtail = max(m0, mstar)
    out = []; m = m0
    while True:
        v = fval(m, q, h, pa, pp, pm, zp)
        if v < 0: out.append(m)
        if m >= mtail and v >= 0: break
        m += 1
        if m > m0 + 200000: raise AssertionError('bad_m runaway')
    return out

def b_match(q, lam, h, m):
    """Exact bipartite max-flow value = B_match. Edmonds-Karp."""
    mult = Counter(lam)
    supp = sorted(mult)
    left = []
    for i, a in enumerate(supp):
        for b in supp[i:]:
            occ = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
            cs = [c for c in [0] + supp if admissible(q, a, b, c)]
            if cs: left.append((occ, cs))
    right = [0] + supp
    rcap = {0: m - 1 - h}
    for c in supp: rcap[c] = mult[c]
    L = len(left); R = len(right)
    S = 0; TT = L + R + 1; N = TT + 1
    INF = sum(c for c, _ in left) + sum(rcap.values()) + 1
    g = [dict() for _ in range(N)]
    def add(u, v, c):
        g[u][v] = g[u].get(v, 0) + c
        g[v][u] = g[v].get(u, 0)
    for i, (occ, cs) in enumerate(left):
        add(S, 1 + i, occ)
        for c in cs:
            add(1 + i, 1 + L + right.index(c), INF)
    for j, c in enumerate(right):
        add(1 + L + j, TT, rcap[c])
    flow = 0
    while True:
        par = {S: None}; qq = [S]
        while qq and TT not in par:
            u = qq.pop(0)
            for v, res in g[u].items():
                if res > 0 and v not in par:
                    par[v] = u; qq.append(v)
        if TT not in par: break
        path = []; v = TT
        while v != S:
            u = par[v]; path.append((u, v)); v = u
        aug = min(g[u][v] for u, v in path)
        for u, v in path:
            g[u][v] -= aug; g[v][u] += aug
        flow += aug
    return flow

def parse_kv(line):
    return {m.group(1): m.group(2) for m in re.finditer(r'([A-Za-z0-9_]+)=([^\s]+)', line)}

def find_line(path, prefix):
    for line in open(path):
        if line.startswith(prefix): return line.strip()
    raise AssertionError(('missing line', path, prefix))

def parse_surv(path, tag):
    out = []
    for line in open(path):
        if not line.startswith(tag): continue
        d = parse_kv(line)
        q = int(d['q'])
        if 'A' in d:
            A = tuple(int(x) for x in d['A'].strip('()').split(',') if x.strip())
        else:
            A = tuple(int(d['A%d' % i]) for i in range(1, 10) if ('A%d' % i) in d)
        mu = tuple(int(x) for x in d['mu'].strip('()').split(',') if x.strip()) if 'mu' in d else ()
        out.append(dict(q=q, A=A, mu=mu, h=int(d['h']), pa=int(d['pa']),
                        pp=int(d['pp']), pm=int(d['pm']), zp=int(d['zp']),
                        minf=int(d['minf'])))
    return out

@lru_cache(maxsize=None)
def ple(n, maxp):
    if n == 0: return 1
    if n < 0 or maxp <= 0: return 0
    if maxp > n: maxp = n
    return ple(n, maxp - 1) + ple(n - maxp, maxp)

def count_parts_ge(n, maxp, th):
    if n == 0: return 0
    maxp = min(maxp, n)
    if th <= 1: return ple(n, maxp)
    if th > maxp: return 0
    return ple(n, maxp) - ple(n, min(maxp, th - 1))

def gen_parts(n, maxp):
    if n == 0:
        yield ()
        return
    if maxp > n: maxp = n
    for first in range(maxp, 0, -1):
        for rest in gen_parts(n - first, first):
            yield (first,) + rest

def gen_parts_atleast(n, k, th):
    # non-increasing partitions of n with at least k parts >= th
    def rec(r, mx, need, cur):
        if r == 0:
            if need <= 0:
                yield tuple(cur)
            return
        if mx > r: mx = r
        if need > 0:
            for first in range(mx, th - 1, -1):
                cur.append(first)
                yield from rec(r - first, first, need - 1, cur)
                cur.pop()
        else:
            for p in gen_parts(r, mx):
                yield tuple(cur) + p
    yield from rec(n, n, k, [])

def rec_fields(r):
    q, A, mu = r['q'], r['A'], r['mu']
    lam = [q - a for a in A] + list(mu)
    h, pa, pp, pm, zp = pair_counts(lam, q)
    return q, A, mu, lam, (h, pa, pp, pm, zp)

def section0():
    for fn, exp in EXPECTED_SHA.items():
        got = sha256_file(os.path.join(RAW, fn))
        check(got == exp, ('raw sha', fn, got, exp))
    cnt = 0
    for q in (2, 3, 5, 8, 13, 21, 41):
        for a in range(q):
            for b in range(a, q):
                for c in range(q):
                    check(admissible(q, a, b, c) == admissible_raw(q, a, b, c), ('admiss', q, a, b, c))
                    cnt += 1
    check(cnt == 41722, ('admiss count', cnt))
    bad = 0; nsub = 0
    for S in combinations(range(1, 21), 5):
        nsub += 1; Ss = set(S); sums = set(); ok = True
        for i in range(5):
            for j in range(i, 5):
                s = (S[i] + S[j]) % 21
                if s == 0 or s in Ss or s in sums:
                    ok = False; break
                sums.add(s)
            if not ok: break
        if ok: bad += 1
    check(nsub == 15504 and bad == 0, ('five subset', nsub, bad))
    print('OK [0] 12 raw SHA-256 hashes, admissibility 41,722 triples, five-subset 15,504 subsets')

def section_k5():
    recs = parse_surv(os.path.join(RAW, 'sq_t36_k5.out'), 'K5_SURV')
    check(len(recs) == 5, len(recs))
    summ = find_line(os.path.join(RAW, 'sq_t36_k5.out'), 'K5_SUMMARY')
    check(summ == 'K5_SUMMARY cases=40047 maxpa=15', summ)
    five = 0; bm = 0
    for r in recs:
        q, A, mu, lam, stats = rec_fields(r)
        h, pa, pp, pm, zp = stats
        check((h, pa, pp, pm, zp) == (r['h'], r['pa'], r['pp'], r['pm'], r['zp']), r)
        bms = bad_m(q, h, pa, pp, pm, zp)
        check(bms and min(fval(m, q, h, pa, pp, pm, zp) for m in bms) == r['minf'], r)
        D = 2 * q + T
        large = set(q - a for a in A)
        if bms == [20]:
            bmv = b_match(q, lam, h, 20)
            maxD0 = 20 * D // (q + D)
            check(bmv == 12 and bmv <= maxD0 and q == 41 and A == (11,21,21,21,21), r)
            check(20 * D - bmv * (q + D) == 452, 'k5 Bmatch margin')
            bm += 1
        else:
            check(bms == [21], bms)
            mult = Counter(lam); supp = sorted(mult)
            contrib = set(); occ = 0; occ_large = 0
            for i, a in enumerate(supp):
                for b in supp[i:]:
                    cnt = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
                    any_ok = False
                    for d in (-1, 0, 1):
                        c = a + b - q + d
                        if c < 0 or c > q - 1: continue
                        if d == 1 and (a == q - 1 or b == q - 1): continue
                        if c == 0 or c in supp:
                            any_ok = True; contrib.add(c)
                    if any_ok:
                        occ += cnt
                        if a in large and b in large: occ_large += cnt
            check(occ == 15 == pa and occ_large == 15, (r, occ, pa, occ_large))
            check(large.isdisjoint(contrib), (r, large, contrib))
            check(all(c == 0 or c < min(large) for c in contrib), (r, contrib))
            check(21 - 1 - 5 == 15, 'nonlarge residues')
            check(21 * D - 14 * (q + D) == 252, 'five-subset margin')
            five += 1
    check(bm == 1 and five == 4, (bm, five))
    print('OK [1] k5: 40,047 cases; 5 survivors closed (1 B_match/B5 margin 452, 4 five-subset margin 252)')

def section_k2pf():
    txt = open(os.path.join(RAW, 'scan_k2df_t36.out')).read()
    m = re.search(r't=36: A1kill=(\d+) q_closure=(\d+) total_k2df_shapes=(\d+) '
                  r'closure_holding=(\d+) closure_failing=(\d+) ub_pruned=(\d+) '
                  r'checked=(\d+) B4_killed=(\d+) survivors=(\d+) '
                  r'maxpa_checked=(\d+) min_B4_bound=(-?\d+)', txt)
    check(m is not None, 'k2df parse')
    vals = list(map(int, m.groups()))
    exp = [18, 144, 98739677907, 90894645324, 7845032583,
           7822043429, 22989154, 22989154, 0, 11, 611]
    check(vals == exp, (vals, exp))
    check(exp[2] == exp[3] + exp[4] and exp[4] == exp[5] + exp[6], 'k2df sums')
    # independent DP count
    A1kill = 18; qcl = 144
    tot = hold = fail = ubp = chk = 0
    for q in range(41, qcl):
        qAmax = (q + 1) // 2; maxrest = (q - 2) // 2
        for A1 in range(1, A1kill):
            for A2 in range(A1, min(2 * A1 + 2, qAmax) + 1):
                R = T + A1 + A2
                n_all = ple(R, maxrest)
                if n_all == 0: continue
                Tfail = min(q - A1 - A2 - 1, q - 2 * A1 - 1)
                n_fail = count_parts_ge(R, maxrest, max(1, Tfail))
                tot += n_all; hold += n_all - n_fail; fail += n_fail
                if n_fail == 0: continue
                if A1 == 1:
                    ub = 3 + 2 * R if A2 == 1 else 3 + R + R // (A2 - 1)
                elif A1 == A2:
                    ub = 3 + 2 * (R // (A1 - 1))
                else:
                    ub = 3 + R // (A1 - 1) + R // (A2 - 1)
                if ub < 14: ubp += n_fail
                else: chk += n_fail
    check((tot, hold, fail, ubp, chk) == (exp[2], exp[3], exp[4], exp[5], exp[6]),
          (tot, hold, fail, ubp, chk))
    for A1 in range(18, 10001):
        check(9 + (2 * (T + 5)) // (A1 - 1) <= 13, ('A1kill', A1))
    check(9 + (2 * (T + 5)) // 16 > 13, 'A1kill minimal')
    print('OK [2] k2df: DP matches 98,739,677,907 shapes, checked 22,989,154 all B4-killed, min margin 611')

def section_k2dh():
    txt = open(os.path.join(RAW, 'scan_k2dh_t36.out')).read()
    m = re.search(r't=36: Apairs=(\d+) partitions_\|T\|>=4=(\d+) closure_failing_checked=(\d+) '
                  r'B3_killed=(\d+) survivors=(\d+) maxpa=(\d+) min_B3=(\S+)', txt)
    check(m is not None, 'k2dh parse')
    check(m.group(1) == '31' and m.group(2) == '70832' and m.group(3) == '0'
          and m.group(4) == '0' and m.group(5) == '0', m.groups())
    # Apairs enumeration exactly as scan_k2dh.apairs_for
    Aps = []
    A1 = 1
    while A1 < 200:
        A2lo = 5 if A1 == 1 else 2 * A1 + 3
        if T + A1 + A2lo < 4 * (A2lo - 1):
            if A1 > 1: break
        A2 = A2lo; added = False
        while T + A1 + A2 >= 4 * (A2 - 1):
            Aps.append((A1, A2, T + A1 + A2)); added = True; A2 += 1
        if A1 > 1 and not added: break
        A1 += 1
    check(len(Aps) == 31, len(Aps))
    ex4 = 0; alla = 0; fail = 0
    for (A1, A2, R) in Aps:
        check(A2 >= 2 * A1 + 3, 'dh dominance')
        th = A2 - 1
        for mu in gen_parts_atleast(R, 4, th):
            alla += 1
            if sum(1 for x in mu if x >= th) == 4: ex4 += 1
            M = mu[0] if mu else 0
            qvalid = max(41, 2 * M + 2, 2 * A2 - 1)
            qcl = max(A1 + A2 + M + 1, 2 * A1 + M + 1) + 1
            for q in range(qvalid, qcl):
                if not ((q - A1 - A2 - 1 > M) and (q - 2 * A1 - 1 > M)):
                    fail += 1; break
                check(q - 2 * A1 - 1 > q - A2, 'closure self-pair')
    check(ex4 == 70832 and alla == 99168 and fail == 0, (ex4, alla, fail))
    check(20 * (2 * 41 + T) - 13 * (3 * 41 + T) == 41 + 7 * T, '|T|<=3 margin')
    check(4 * 41 + 8 * T > 0, 'k3dh T0 margin')
    print('OK [3] k2dh: 31 Apairs; exact-4 70,832; at-least-4 99,168; all closure-holding; 0 residual')

def section_k3df():
    s1 = find_line(os.path.join(RAW, 'sq_t36_k3_q41_61.out'), 'K3_SUMMARY')
    s2 = find_line(os.path.join(RAW, 'sq_t36_k3_q62_83.out'), 'K3_SUMMARY')
    check(s1 == 'K3_SUMMARY maxp=78 cases=552871026 maxpa=41', s1)
    check(s2 == 'K3_SUMMARY maxp=78 cases=263934327 maxpa=19', s2)
    recs = parse_surv(os.path.join(RAW, 'sq_t36_k3_q41_61.out'), 'K3_SURV')
    recs2 = parse_surv(os.path.join(RAW, 'sq_t36_k3_q62_83.out'), 'K3_SURV')
    check(len(recs) == 2710 and len(recs2) == 0, (len(recs), len(recs2)))
    # independent DP of m8 loose counts
    def m8_count(qlo, qhi):
        tot = 0
        A1max = (T + 4) // 2 + 1
        for q in range(qlo, qhi + 1):
            maxrest = (q - 2) // 2
            for A1 in range(2, A1max + 1):
                RAnum = 6 * A1 + 2 * T + 5 - q
                RBn = A1 + T + 1
                if RAnum <= 2 * RBn:
                    if RAnum < 0 or 6 + 3 * ((RAnum // 2) // (A1 - 1)) <= 13: continue
                else:
                    if RBn < 0 or 6 + 3 * (RBn // (A1 - 1)) <= 13: continue
                for A2 in range(A1, min(2 * A1 + 2, (q + 1) // 2) + 1):
                    for A3 in range(A2, (q + 1) // 2 + 1):
                        R = A1 + A2 + A3 - q + T
                        if R < 0: continue
                        if 6 + 3 * (R // (A1 - 1)) <= 13: continue
                        tot += ple(R, maxrest)
        return tot
    check(m8_count(41, 61) == 552871026, 'k3df m8 q41..61 DP')
    check(m8_count(62, 83) == 263934327, 'k3df m8 q62..83 DP')
    # every row: fields, closure+C1 -> L1 kills all valid m
    for r in recs:
        q, A, mu, lam, stats = rec_fields(r)
        h, pa, pp, pm, zp = stats
        check((h, pa, pp, pm, zp) == (r['h'], r['pa'], r['pp'], r['pm'], r['zp']), r)
        bms = bad_m(q, h, pa, pp, pm, zp)
        check(bms and min(fval(m, q, h, pa, pp, pm, zp) for m in bms) == r['minf'], r)
        A1, A2, A3 = A
        check(2 <= A1 <= A2 <= A3 <= (q + 1) // 2 and A2 <= 2 * A1 + 2, r)
        Mmu = mu[0] if mu else 0
        M0 = max(q - A3, Mmu)
        check(q - A1 - A2 - 1 > M0 and q - 2 * A1 - 1 > M0, ('L1 closure', r))
        check(A3 - 1 > Mmu, ('L1 C1', r))
        R = A1 + A2 + A3 - q + T
        check(6 + R // (A1 - 1) + R // (A2 - 1) + R // (A3 - 1) > 13, ('tight filter', r))
    # analytic q>=84, A1<=21 and A1>=22 q=41..83
    for q in range(84, 146):
        Amax = (q + 1) // 2
        for a1 in range(2, Amax + 1):
            Rmax = a1 + min(2 * a1 + 2, Amax) + Amax - q + T
            if Rmax < 0: continue
            check(Rmax <= 3 * (a1 - 1) - 1, ('k3df analytic q>=84', q, a1, Rmax))
    for q in range(41, 84):
        Amax = (q + 1) // 2
        for a1 in range(22, Amax + 1):
            Rmax = a1 + min(2 * a1 + 2, Amax) + Amax - q + T
            if Rmax < 0: continue
            check(Rmax <= a1 + T + 1, ('k3df A1>=22 R', q, a1, Rmax))
            check(6 + 3 * ((a1 + T + 1) // (a1 - 1)) <= 12, ('k3df A1>=22 Pany', a1))
    check(20 * (2 * 41 + T) - 13 * (3 * 41 + T) == 41 + 7 * T, 'Pany<=13 margin')
    print('OK [4] k3df A1>=2: DP 552,871,026 + 263,934,327; 2,710 rows all closure+C1 (L1 kills all); q>=84 analytic')

def section_a1():
    cases = b4k = b4neg = 0
    jobs = set(); job_shapes = set()
    for q in range(41, 2 * T + 12):
        maxrest = (q - 2) // 2
        for A2 in range(1, 5):
            for A3 in range(A2, (q + 1) // 2 + 1):
                R = T + 1 + A2 + A3 - q
                if R < 0: continue
                for mu in gen_parts(R, maxrest):
                    lam = [q - 1, q - A2, q - A3] + list(mu)
                    h, pa, pp, pm, zp = pair_counts(lam, q)
                    bms = bad_m(q, h, pa, pp, pm, zp)
                    cases += 1
                    if not bms:
                        b4k += 1; continue
                    b4neg += 1
                    Mmu = mu[0] if mu else 0
                    M0 = max(q - A3, Mmu)
                    check((q - 1 - A2 - 1 > M0) and (q - 2 - 1 > M0), ('A1 closure', q, A2, A3, mu))
                    check(A3 - 1 > Mmu, ('A1 C1', q, A2, A3, mu))
                    # m8's obstruction branch: A2=2 and Mmu < q-A3-2 is
                    # killed before job enumeration
                    if A2 == 2 and Mmu < q - A3 - 2:
                        continue
                    # record job entries for m divisible by 3 (as m8)
                    for m in bms:
                        if m % 3 == 0:
                            jobs.add((q, m, A2, A3, mu)); job_shapes.add((q, A2, A3, mu))
    check((cases, b4k, b4neg) == (69897, 67147, 2750), (cases, b4k, b4neg))
    check(len(jobs) == 626 and len(job_shapes) == 502, (len(jobs), len(job_shapes)))
    txt = open(os.path.join(RAW, 'a1_branch_t36.out')).read()
    j = json.loads(txt.splitlines()[0])
    check(j['cases'] == 69897 and j['b4_killed'] == 67147 and j['impossible'] == 1800
          and j['closure_killed'] == 448 and j['jobs'] == 626, j)
    print('OK [5] A1=1 branch: 69,897 cases, B4 67,147, all 2,750 B4-negative closure+C1 (L1 kills all)')

def section_k3dh():
    recs = parse_surv(os.path.join(RAW, 'sq_t36_k3dh.out'), 'K3DH_SURV')
    check(len(recs) == 1580, len(recs))
    summ = find_line(os.path.join(RAW, 'sq_t36_k3dh.out'), 'K3DH_SUMMARY')
    check(summ == 'K3DH_SUMMARY cases_with_Teq2plus=8522693 surv=1580', summ)
    # DP count of |Trest|>=1 cases
    tot = 0
    for q in range(41, 4 * T + 2):
        Amax = (q + 1) // 2; maxrest = (q - 2) // 2
        for A1 in range(1, Amax + 1):
            for A2 in range(2 * A1 + 3, Amax + 1):
                for A3 in range(A2, Amax + 1):
                    R = -q + T + A1 + A2 + A3
                    if R < 0: continue
                    tot += count_parts_ge(R, maxrest, A2 - 1)
    check(tot == 8522693, tot)
    # T_rest=0 branch: inv forcing automatic and D<=m/2+2 -> margin 4q+8T>0
    for q in range(41, 4 * T + 2):
        Amax = (q + 1) // 2; maxrest = (q - 2) // 2
        for A1 in range(1, Amax + 1):
            for A2 in range(2 * A1 + 3, Amax + 1):
                maxmu = min(maxrest, A2 - 2)
                for A3 in range(A2, Amax + 1):
                    R = A1 + A2 + A3 - q + T
                    if R < 0: continue
                    thr = q - 2 * A1 - 1
                    check(not (thr <= maxmu and R >= max(0, thr)), ('T0 inv', q, A1, A2, A3))
                    check(thr > q - A2 and thr > q - A3, ('inv each', q, A1, A2, A3))
    for r in recs:
        q, A, mu, lam, stats = rec_fields(r)
        h, pa, pp, pm, zp = stats
        check((h, pa, pp, pm, zp) == (r['h'], r['pa'], r['pp'], r['pm'], r['zp']), r)
        bms = bad_m(q, h, pa, pp, pm, zp)
        check(bms and min(fval(m, q, h, pa, pp, pm, zp) for m in bms) == r['minf'], r)
        A1, A2, A3 = A
        check(1 <= A1 < A2 <= A3 <= (q + 1) // 2 and A2 >= 2 * A1 + 3, r)
        Mmu = mu[0] if mu else 0
        Mother = max(q - A2, q - A3, Mmu)
        check(q - 2 * A1 - 1 > Mother, ('L2 inv', r))
        Trest = sum(1 for x in mu if x >= A2 - 1)
        check(Trest == 1, ('L2 Trest', r))
        m0 = max(20, h + 1)
        me = m0 if m0 % 2 == 0 else m0 + 1
        val = me * (2 * q + T) - (me // 2 + 4) * (3 * q + T)
        check(val >= 0, ('L2 margin', r, me, val))
        check((me + 2) * (2 * q + T) - ((me + 2) // 2 + 4) * (3 * q + T) - val == q + T > 0, 'L2 slope')
    print('OK [6] k3dh: 8,522,693 |T|>=1 cases; 1,580 rows all L2-killed; T_rest=0 analytic; 0 residual')

def section_k4df():
    summ = find_line(os.path.join(RAW, 'sq_t36_k4.out'), 'K4_SUMMARY')
    check(summ == 'K4_SUMMARY cases=30347317 maxpa=14', summ)
    check('SURV' not in open(os.path.join(RAW, 'sq_t36_k4.out')).read(), 'k4df no surv')
    tot = 0
    for q in range(41, 2 * T + 6):
        Amax = (q + 1) // 2; maxrest = (q - 2) // 2
        for A1 in range(1, Amax + 1):
            for A2 in range(A1, min(2 * A1 + 2, Amax) + 1):
                for A3 in range(A2, Amax + 1):
                    for A4 in range(A3, Amax + 1):
                        R = -2 * q + T + A1 + A2 + A3 + A4
                        if R < 0 or R > T + 2 or A1 - 1 > R: continue
                        tot += ple(R, maxrest)
    check(tot == 30347317, tot)
    for q in range(78, 146):
        Amax = (q + 1) // 2
        for A1 in range(1, Amax + 1):
            Rmax = A1 + min(2 * A1 + 2, Amax) + 2 * Amax - 2 * q + T
            if Rmax < 0: continue
            check(Rmax <= A1 - 2, ('k4df analytic', q, A1, Rmax))
            check(2 * Rmax <= q - 3 and A1 - 1 > Rmax, 'k4df no cross pairs')
    check(20 * (2 * 41 + T) - 10 * (3 * 41 + T) == 10 * 41 + 10 * T > 0, 'k4df margin')
    print('OK [7] k4df: 30,347,317 cases all B4-killed; q>=78 analytic Pany<=10; 0 residual')

def section_k4dh():
    recs = parse_surv(os.path.join(RAW, 'sq_t36_k4dh.out'), 'K4DH_SURV')
    check(len(recs) == 1928, len(recs))
    summ = find_line(os.path.join(RAW, 'sq_t36_k4dh.out'), 'K4DH_SUMMARY')
    check(summ == 'K4DH_SUMMARY cases=1233538 surv=1928', summ)
    tot = 0
    for q in range(41, 4 * T + 2):
        Amax = (q + 1) // 2; maxrest = (q - 2) // 2
        for A1 in range(1, Amax + 1):
            for A2 in range(2 * A1 + 3, Amax + 1):
                for A3 in range(A2, Amax + 1):
                    for A4 in range(A3, Amax + 1):
                        R = -2 * q + T + A1 + A2 + A3 + A4
                        if R < 0: continue
                        tot += ple(R, maxrest)
    check(tot == 1233538, tot)
    for r in recs:
        q, A, mu, lam, stats = rec_fields(r)
        h, pa, pp, pm, zp = stats
        check((h, pa, pp, pm, zp) == (r['h'], r['pa'], r['pp'], r['pm'], r['zp']), r)
        bms = bad_m(q, h, pa, pp, pm, zp)
        check(bms and min(fval(m, q, h, pa, pp, pm, zp) for m in bms) == r['minf'], r)
        A1, A2, A3, A4 = A
        check(1 <= A1 < A2 <= A3 <= A4 <= (q + 1) // 2 and A2 >= 2 * A1 + 3, r)
        Mmu = mu[0] if mu else 0
        Mother = max(q - A2, q - A3, q - A4, Mmu)
        check(q - 2 * A1 - 1 > Mother, ('L3 inv', r))
        for Ai in (A2, A3, A4):
            check(q - A1 - Ai - 1 > Mmu, ('L3 exclude', r))
    print('OK [8] k4dh: 1,233,538 cases; 1,928 rows all L3-killed (no valid Kunz vector); 0 residual')

def section_analytic():
    K = (2 * (T + 5)) // 5 + 2
    Q = max(41, 4 * T + 2, T + 6 * K)
    check(K == 18 and Q == 146, (K, Q))
    check(Q > 4 * T + 1 == 145 and Q > 2 * T + 5 == 77 and Q > 2 * T + 11 == 83
          and Q >= 2 * T + 6 == 78 and Q > T + 3 == 39, 'Q thresholds')
    for q in (41, 42, Q, 10 ** 6):
        check(3 * (q - 1) > 2 * q + T, ('k>=6', q))
    for q in (78, 79, Q):
        check(5 * (q - 1) > 2 * (2 * q + T), ('k=5 tail', q))
    maxD = 0
    for q in range(41, Q):
        D = 2 * q + T
        Amin = (q - 3) // 4 + 1
        Dd = 1 + (q + T + Amin) // (Amin - 1)
        maxD = max(maxD, Dd)
        check(20 * D - Dd * (q + D) > 0, ('k1 df', q))
    check(maxD == 10, maxD)
    for q in (41, 100, 145):
        check(20 * (2 * q + T) - 13 * (3 * q + T) == q + 7 * T > 0, 'Pany13 margin')
        check(20 * (2 * q + T) - 12 * (3 * q + T) == 4 * q + 8 * T > 0, 'T0 margin')
    uni = os.path.join(ROOT, '.ultramath', 'smxym6ggh', 'm3', 'verify_large_q_uniform.py')
    r = subprocess.run([sys.executable, uni], capture_output=True, text=True)
    check(r.returncode == 0 and 'ALL UNIFORM LARGE-Q SPARSE THEOREM CHECKS PASSED' in r.stdout,
          ('uniform verifier', r.returncode, r.stderr[-200:]))
    print('OK [9] analytic branches: K(36)=18, Q(36)=146 > 145; k>=6/k5 thresholds; k1 df maxD=10; uniform tail PASSED')

def main():
    section0()
    section_k5()
    section_k2pf()
    section_k2dh()
    section_k3df()
    section_a1()
    section_k3dh()
    section_k4df()
    section_k4dh()
    section_analytic()
    summary = dict(t=36, q_min=41, band=[41,145], Q_tail=146, K_tail=18,
                   k5=dict(cases=40047, surv=5, closed=5),
                   k2df=dict(total=98739677907, checked=22989154, min_margin=611, surv=0),
                   k2dh=dict(Apairs=31, exact4=70832, atleast4=99168, closure_failing=0, surv=0),
                   k3df=dict(m8_total=816805353, surv_rows=2710, l1_closed=2710, surv=0),
                   a1=dict(cases=69897, b4_killed=67147, b4_negative=2750, job_entries=626, surv=0),
                   k3dh=dict(cases=8522693, surv_rows=1580, l2_closed=1580, surv=0),
                   k4df=dict(cases=30347317, surv=0),
                   k4dh=dict(cases=1233538, surv_rows=1928, l3_closed=1928, surv=0),
                   total_residual_SAT_jobs=0, checks_passed=NCHECK[0])
    outp = os.path.join(BASE, 'certs', 't36_dispatch_summary.json')
    with open(outp, 'w') as f:
        json.dump(summary, f, indent=1, sort_keys=True); f.write('\n')
    print('ALL CC7 t=36 DISPATCH CHECKS PASSED: %d exact checks; summary -> %s'
          % (NCHECK[0], os.path.relpath(outp, ROOT)))

if __name__ == '__main__':
    main()
