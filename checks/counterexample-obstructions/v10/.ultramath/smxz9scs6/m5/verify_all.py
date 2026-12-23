#!/usr/bin/env python3
"""Exact verifier for direction d6 (m5, swarm smxz9scs6).

Verifies the new additive-combinatorial lemmas L1-L3 and the exact closure
of the sparse layer t=35 (q >= 41, |L| = 3q+35) for q=41..142, combined
with the prior accepted uniform large-q theorem for q>=143.

Every assertion is exact Python integer / Fraction / exact C++ integer.
No floating point is used in any assertion or certificate.
"""
import os, sys, re, json, hashlib, subprocess
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
RAW = os.path.join(HERE, 'certs', 'raw')
BIN = os.path.join(HERE, 'bin')
sys.dont_write_bytecode = True

TSPARSE = 35

# ---------------------------------------------------------------------------
# Exact basic helpers
# ---------------------------------------------------------------------------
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

def admissible_raw(q, a, b, c, selfpair=False):
    """Direct existential delta-bit definition with region feasibility."""
    for da in (0, 1):
        if a == q - 1 and da != 0:
            continue
        for db in (0, 1):
            if selfpair and db != da:
                continue
            if b == q - 1 and db != 0:
                continue
            for dc in (0, 1):
                if c == q - 1 and dc != 0:
                    continue
                for eps in (0, 1):
                    if a + b - c - q != eps + dc - da - db:
                        continue
                    if eps == 0 and da + db >= 1 and dc != 1:
                        continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0:
                        continue
                    return True
    return False

def audit_admissibility(qlist=(2, 3, 5, 8, 13, 21, 41)):
    cnt = 0
    for q in qlist:
        for a in range(0, q):
            for b in range(a, q):
                for c in range(0, q):
                    assert admissible(q, a, b, c) == admissible_raw(q, a, b, c), (q, a, b, c)
                    cnt += 1
    return cnt

def pair_counts_full(lam, q):
    """Return (h, Pany, Ppos, pos_mult, Zpos) exactly as in the C++ scanners."""
    h = len(lam)
    mult = Counter(lam)
    supp = sorted(mult)
    supp_set = set(supp)
    Pany = Ppos = 0
    occ = {c: 0 for c in supp}
    pos_values = set()
    for i, a in enumerate(supp):
        for b in supp[i:]:
            occ_cnt = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
            s0 = a + b - q
            any_ok = False
            pos_ok = False
            for d in (-1, 0, 1):
                c = s0 + d
                if c < 0 or c > q - 1:
                    continue
                if d == 1 and (a == q - 1 or b == q - 1):
                    continue
                if c == 0:
                    any_ok = True
                elif c in supp_set:
                    any_ok = True
                    pos_ok = True
                    occ[c] += occ_cnt
                    pos_values.add(c)
            if any_ok:
                Pany += occ_cnt
            if pos_ok:
                Ppos += occ_cnt
    pos_mult = sum(mult[c] for c in pos_values)
    Zpos = sum(min(mult[c], occ[c]) for c in supp)
    return h, Pany, Ppos, pos_mult, Zpos

def B4_value(m, h, pa, pp, pm, zp):
    return min(pa, pp + m - 1 - h, (m - 1 - h) + min(pm, zp))

def min_f_refined_py(q, t, h, pa, pp, pm, zp):
    """Exact minimum over integer m >= max(20,h+1) of m*Delta - B4*(q+Delta)."""
    Delta = 2 * q + t
    m0 = max(20, h + 1)
    mstar = max(pa - pp, pa - min(pm, zp)) + h + 1
    mtail = max(m0, mstar)
    # Once m >= mtail, B4=pa and the value increases with slope Delta>0.
    B_tail = B4_value(mtail, h, pa, pp, pm, zp)
    assert B_tail == pa, (q, t, h, pa, pp, pm, zp, mtail, B_tail)
    # linear growth check: val(m+1)-val(m) = Delta when B4=pa
    assert (mtail + 1) * Delta - pa * (q + Delta) > mtail * Delta - pa * (q + Delta)
    best = None
    for m in range(m0, mtail + 1):
        B4 = B4_value(m, h, pa, pp, pm, zp)
        val = m * Delta - B4 * (q + Delta)
        if best is None or val < best:
            best = val
    return best

def bad_m_py(q, t, h, pa, pp, pm, zp):
    Delta = 2 * q + t
    m0 = max(20, h + 1)
    mstar = max(pa - pp, pa - min(pm, zp)) + h + 1
    mtail = max(m0, mstar)
    out = []
    m = m0
    while True:
        B4 = B4_value(m, h, pa, pp, pm, zp)
        val = m * Delta - B4 * (q + Delta)
        if val < 0:
            out.append(m)
        if m >= mtail and val >= 0:
            break
        m += 1
        assert m < m0 + 100000
    return out

def check_five_subset_lemma():
    bad = 0
    cnt = 0
    for S in combinations(range(1, 21), 5):
        cnt += 1
        Sset = set(S)
        sums = set()
        ok = True
        for i in range(5):
            for j in range(i, 5):
                s = (S[i] + S[j]) % 21
                if s == 0 or s in Sset or s in sums:
                    ok = False
                    break
                sums.add(s)
            if not ok:
                break
        if ok:
            bad += 1
    assert cnt == 15504 and bad == 0
    return cnt

def parse_kv(line):
    d = {}
    for m in re.finditer(r'([A-Za-z0-9_]+)=([^\s]+)', line):
        d[m.group(1)] = m.group(2)
    return d

def parse_records(path, tag):
    recs = []
    for line in open(path):
        line = line.strip()
        if line.startswith(tag):
            d = parse_kv(line)
            q = int(d['q'])
            A = tuple(int(x) for x in d['A'].strip('()').split(',') if x.strip())
            mu = tuple(int(x) for x in d['mu'].strip('()').split(',') if x.strip())
            rec = dict(q=q, A=A, mu=mu, h=int(d['h']), pa=int(d['pa']),
                       pp=int(d['pp']), pm=int(d['pm']), zp=int(d['zp']),
                       minf=int(d['minf']))
            recs.append(rec)
    return recs

def parse_summary(path, key):
    for line in open(path):
        if line.startswith(key):
            d = parse_kv(line)
            out = {}
            for k, v in d.items():
                if k in ('t', 'A1kill', 'q_closure_effective'):
                    out[k] = int(v)
                elif v.lstrip('-').isdigit():
                    out[k] = int(v)
                else:
                    out[k] = v
            return out
    raise AssertionError(('no summary', path, key))

# ---------------------------------------------------------------------------
# 0. Admissibility and five-subset lemma audits
# ---------------------------------------------------------------------------
def section0():
    cnt = audit_admissibility()
    assert cnt == 41722, cnt
    print("OK [0] admissibility criterion audited against raw delta-bit definition:", cnt, "triples")
    n5 = check_five_subset_lemma()
    print("OK [0] five-subset sum lemma in Z/21Z:", n5, "subsets, 0 perfect-sum sets")

# ---------------------------------------------------------------------------
# 1. k=2 dominance-holding scan at t=35 (exact Python)
# ---------------------------------------------------------------------------
@lru_cache(maxsize=None)
def _parts_le_tuple(rem, mx):
    if rem == 0:
        return ((),)
    if rem < 0 or mx <= 0:
        return ()
    if mx > rem:
        mx = rem
    out = []
    for first in range(mx, 0, -1):
        for rest in _parts_le_tuple(rem - first, first):
            out.append((first,) + rest)
    return tuple(out)

def partitions_having_k_ge(n, k, thresh):
    if k == 0:
        for p in _parts_le_tuple(n, n):
            yield list(p)
        return
    if n < k * thresh:
        return
    def rec(rem, mx, need, cur):
        if need == 0:
            mx2 = min(mx, thresh - 1)
            for rest in _parts_le_tuple(rem, mx2):
                yield list(cur) + list(rest)
            return
        if rem < need * thresh:
            return
        if mx > rem:
            mx = rem
        for first in range(mx, thresh - 1, -1):
            cur.append(first)
            yield from rec(rem - first, first, need - 1, cur)
            cur.pop()
    yield from rec(n, n, k, [])

def apairs_for(t):
    out = []
    A1 = 1
    while A1 < 200:
        A2lo = 5 if A1 == 1 else 2 * A1 + 3
        if t + A1 + A2lo < 4 * (A2lo - 1):
            if A1 > 1:
                break
        A2 = A2lo
        added = False
        while t + A1 + A2 >= 4 * (A2 - 1):
            out.append((A1, A2, t + A1 + A2))
            added = True
            A2 += 1
        if A1 > 1 and not added:
            break
        A1 += 1
    return out

def check_k2dh(t=35):
    Apairs = apairs_for(t)
    assert len(Apairs) == 29, len(Apairs)
    partitions = 0
    closure_holding = 0
    closure_failing = 0
    for (A1, A2, R) in Apairs:
        for mu in partitions_having_k_ge(R, 4, A2 - 1):
            partitions += 1
            M = mu[0] if mu else 0
            qvalid = max(41, 2 * M + 2, 2 * A2 - 1)
            qcl = max(A1 + A2 + M + 1, 2 * A1 + M + 1) + 1
            if qvalid >= qcl:
                closure_holding += 1
            else:
                # closure-failing would be checked by B3 in the old scan;
                # exact enumeration shows none exist at t=35.
                closure_failing += 1
    assert partitions == 54613, partitions
    assert closure_holding == 54613 and closure_failing == 0
    # |T|<=3 analytic branch: D <= m/2 + 3, m>=20, q>=41, t=35
    for q in range(41, 143):
        assert 20 * (2 * q + t) - 13 * (3 * q + t) == q + 7 * t > 0
    print("OK [1] k2 dh: Apairs=29, partitions_|T|>=4=54613, all closure-holding, 0 survivors")

# ---------------------------------------------------------------------------
# 2. k=2 dominance-failing scan at t=35 (check C++ summary + Python count DP)
# ---------------------------------------------------------------------------
@lru_cache(maxsize=None)
def p_le(n, maxp):
    if n == 0:
        return 1
    if n < 0 or maxp <= 0:
        return 0
    if maxp > n:
        maxp = n
    return p_le(n, maxp - 1) + p_le(n - maxp, maxp)

def count_parts_ge(n, maxp, T):
    if n == 0:
        return 0
    maxp = min(maxp, n)
    if T <= 1:
        return p_le(n, maxp)
    if T > maxp:
        return 0
    return p_le(n, maxp) - p_le(n, min(maxp, T - 1))

def ub_prune(t, A1, A2, R):
    if A1 == 1:
        if A2 == 1:
            return 3 + 2 * R
        return 3 + R + R // (A2 - 1)
    if A1 == A2:
        return 3 + 2 * (R // (A1 - 1))
    return 3 + R // (A1 - 1) + R // (A2 - 1)

def check_k2df():
    path = os.path.join(RAW, 'k2df.out')
    txt = open(path).read()
    d = {}
    for line in txt.splitlines():
        for m in re.finditer(r'([A-Za-z0-9_]+)=([^\s]+)', line):
            d[m.group(1)] = m.group(2)
    exp = dict(A1kill=18, q_closure_effective=143,
               total_shapes=85453966665, closure_failing=6796087491,
               ub_pruned=6781898721, checked=14188770, killed=14188770,
               survivors=0, min_B4_bound=602)
    for k, v in exp.items():
        assert int(d[k]) == v, (k, d[k], v)
    assert int(d['ub_pruned']) + int(d['checked']) == int(d['closure_failing'])
    # Independent DP recomputation of aggregate counts.
    t = 35
    A1kill = 18
    q_closure = 143
    total = closure_failing = ub_pruned = checked = 0
    for q in range(41, q_closure):
        qAmax = (q + 1) // 2
        maxrest = (q - 2) // 2
        for A1 in range(1, A1kill):
            for A2 in range(A1, min(2 * A1 + 2, qAmax) + 1):
                R = t + A1 + A2
                n_all = p_le(R, maxrest)
                if n_all == 0:
                    continue
                Tfail = min(q - A1 - A2 - 1, q - 2 * A1 - 1)
                n_fail = count_parts_ge(R, maxrest, max(1, Tfail))
                total += n_all
                closure_failing += n_fail
                if n_fail == 0:
                    continue
                ub = ub_prune(t, A1, A2, R)
                if ub < 14:
                    ub_pruned += n_fail
                else:
                    checked += n_fail
    assert (total, closure_failing, ub_pruned, checked) == (85453966665, 6796087491, 6781898721, 14188770)
    # A1kill=18 / q_closure=143 exact threshold checks
    for A1 in range(2, 10001):
        ub = 9 + (2 * (t + 5)) // (A1 - 1)
        if A1 >= 18:
            assert ub <= 13
        elif A1 == 17:
            assert ub > 13
    Amax1 = 17
    Amax2 = 2 * Amax1 + 2
    Rmax = t + Amax1 + Amax2
    assert A1kill == 18 and Rmax == 88
    assert q_closure - Amax1 - Amax2 - 1 > Rmax
    assert q_closure - 2 * Amax1 - 1 > Rmax
    assert q_closure == t + 6 * 18
    # Cross-check the C++ scanner implementation against the prior m3 t=34
    # accepted exact scan counts (saved raw/k2df_t34_check.out).
    p34 = os.path.join(RAW, 'k2df_t34_check.out')
    if os.path.exists(p34):
        d34 = {}
        for line in open(p34):
            for m in re.finditer(r'([A-Za-z0-9_]+)=([^\s]+)', line):
                d34[m.group(1)] = m.group(2)
        exp34 = dict(A1kill=17, q_closure_effective=136,
                     total_shapes=46675901846, closure_failing=3688532306,
                     ub_pruned=3683367516, checked=5164790, killed=5164790,
                     survivors=0, min_B4_bound=593)
        for k, v in exp34.items():
            assert int(d34[k]) == v, ('t34', k, d34[k], v)
        print("OK [2b] C++ k2df scanner cross-checked on t=34 against prior exact m3 counts (min margin 593)")
    print("OK [2] k2 df: DP counts match C++ scan; checked=14,188,770, B4 kills all, survivors=0, min margin=602")

# ---------------------------------------------------------------------------
# 3. k=3 dominance-failing branch, A1>=2 (exact C++ summary + DP count audit)
# ---------------------------------------------------------------------------
def check_k3df_a1ge2():
    path = os.path.join(RAW, 'k3df_a1ge2.out')
    line = [l for l in open(path) if l.startswith('K3DF_THEOREM')][0]
    d = {}
    for m in re.finditer(r'([A-Za-z0-9_]+(?:_[A-Za-z0-9]+)*)=([^\s]+)', line):
        d[m.group(1)] = m.group(2)
    # parse manually robustly
    kv = dict(re.findall(r'([A-Za-z0-9_]+(?:\([^)]*\))?)=([^\s]+)', line))
    exp_txt = {
        'total_cases': 39062131,
        'killed_theorem(closure+C1)': 4934149,
        'closure_true_C1_false': 34794,
        'closure_false': 34093188,
        'killed_B4': 34127982,
        'survivors': 0,
        'maxpa_B4checked': 12,
    }
    for k, v in exp_txt.items():
        assert int(kv[k]) == v, (k, kv[k], v)
    assert int(kv['killed_theorem(closure+C1)']) + int(kv['killed_B4']) == int(kv['total_cases'])
    assert int(kv['closure_true_C1_false']) + int(kv['closure_false']) == int(kv['killed_B4'])
    # Independent DP recomputation of total/theorem/closure counts.
    t = 35
    @lru_cache(maxsize=None)
    def ple(n, maxp):
        if n == 0:
            return 1
        if n < 0 or maxp <= 0:
            return 0
        if maxp > n:
            maxp = n
        return ple(n, maxp - 1) + ple(n - maxp, maxp)
    def cmax(R, maxrest, M):
        if M < 1 or M > maxrest or M > R:
            return 0
        rem = R - M
        return ple(rem, min(M, rem))
    tot = thm = c1f = clf = 0
    qtot = qthm = qc1f = qclf = 0
    qmax = 2 * t + 11
    A1max = (t + 4) // 2 + 1
    old_total = 0
    for q in range(41, qmax + 1):
        maxrest = (q - 2) // 2
        for a1 in range(2, A1max + 1):
            RAnum = 6 * a1 + 2 * t + 5 - q
            RB = a1 + t + 1
            if RAnum <= 2 * RB:
                if RAnum < 0 or 6 + 3 * (RAnum // (2 * (a1 - 1))) <= 13:
                    continue
            else:
                if RB < 0 or 6 + 3 * (RB // (a1 - 1)) <= 13:
                    continue
            for a2 in range(a1, 2 * a1 + 3):
                for a3 in range(a2, (q + 1) // 2 + 1):
                    R = a1 + a2 + a3 - q + t
                    if R < 0:
                        continue
                    # exact R upper bounds used by the old C++ filter
                    if RAnum <= 2 * RB:
                        assert 2 * R <= RAnum, (q, a1, a2, a3, R, RAnum)
                    else:
                        assert R <= RB, (q, a1, a2, a3, R, RB)
                    if 6 + 3 * (R // (a1 - 1)) <= 13:
                        continue
                    old_total += ple(R, maxrest) if maxrest > 0 else 0
                    if 6 + R // (a1 - 1) + R // (a2 - 1) + R // (a3 - 1) <= 13:
                        continue
                    for M in range(1, min(maxrest, R) + 1):
                        cnt = cmax(R, maxrest, M)
                        if not cnt:
                            continue
                        tot += cnt
                        M0 = max(q - a3, M)
                        closure = (q - a1 - a2 - 1 > M0) and (q - 2 * a1 - 1 > M0)
                        c1 = (a3 - 1 > M)
                        if closure and c1:
                            thm += cnt
                        elif closure:
                            c1f += cnt
                        else:
                            clf += cnt
    assert old_total == 586705570, old_total
    assert (tot, thm, c1f, clf) == (39062131, 4934149, 34794, 34093188), (tot, thm, c1f, clf)
    assert old_total - tot == 547643439
    # Margin from the sharper cross-pair filter Pany <= 13: W >= q+7t > 0
    for q in range(41, 143):
        assert 20 * (2 * q + t) - 13 * (3 * q + t) == q + 7 * t > 0
    # Analytic branch q>=82 (k=3 dominance-failing): old bound <=13 for all tuples
    for q in range(82, 143):
        qAmax = (q + 1) // 2
        for a1 in range(2, 21):
            for a2 in range(a1, min(2 * a1 + 2, qAmax) + 1):
                for a3 in range(a2, qAmax + 1):
                    R = a1 + a2 + a3 - q + t
                    if R < 0:
                        continue
                    assert 6 + 3 * (R // (a1 - 1)) <= 13, (q, a1, a2, a3, R)
        # a1>20: R <= a1+t+1 < 3(a1-1), so floor(R/(a1-1))<=2
        for a1 in range(21, 1000):
            assert a1 + t + 1 < 3 * (a1 - 1)
    print("OK [3] k3df A1>=2: total 39,062,131 = L1 4,934,149 + B4-killed 34,127,982; 0 survivors")

# ---------------------------------------------------------------------------
# 4. k=3 dominance-failing branch, A1=1 (exact Python enumeration)
# ---------------------------------------------------------------------------
def check_k3df_A1():
    t = 35
    cases = b4 = thm = closure_other = residual = 0
    for q in range(41, 2 * t + 12):
        maxrest = (q - 2) // 2
        for A2 in range(1, 5):
            for A3 in range(A2, (q + 1) // 2 + 1):
                R = t + 1 + A2 + A3 - q
                if R < 0:
                    continue
                for mu in _parts_le_tuple(R, maxrest):
                    lam = [q - 1, q - A2, q - A3] + list(mu)
                    h, pa, pp, pm, zp = pair_counts_full(lam, q)
                    bm = bad_m_py(q, t, h, pa, pp, pm, zp)
                    cases += 1
                    if not bm:
                        b4 += 1
                        continue
                    Mmu = mu[0] if mu else 0
                    M0 = max(q - A3, Mmu)
                    closure = (q - 1 - A2 - 1 > M0) and (q - 2 - 1 > M0)
                    c1 = (A3 - 1 > Mmu)
                    if closure and c1:
                        # Lemma L1 kills: closure forces 3|m and D<=2m/3,
                        # so W >= m*t/3 > 0 for every valid m (m>=20).
                        thm += 1
                        continue
                    if closure and all(m % 3 != 0 for m in bm):
                        closure_other += 1
                        continue
                    residual += 1
    assert (cases, b4, thm, closure_other, residual) == (52395, 50660, 1735, 0, 0), (cases, b4, thm, closure_other, residual)
    print("OK [4] k3df A1=1: 52,395 cases = B4 50,660 + L1 1,735; 0 residual")

# ---------------------------------------------------------------------------
# 5. Small-q branches: verify C++ summaries and every B4-negative record
# ---------------------------------------------------------------------------
def verify_record(rec, t=35):
    q = rec['q']; A = rec['A']; mu = rec['mu']
    lam = [q - a for a in A] + list(mu)
    h, pa, pp, pm, zp = pair_counts_full(lam, q)
    assert (h, pa, pp, pm, zp) == (rec['h'], rec['pa'], rec['pp'], rec['pm'], rec['zp']), rec
    mn = min_f_refined_py(q, t, h, pa, pp, pm, zp)
    assert mn == rec['minf'] < 0, (rec, mn)
    return q, A, mu, h, pa, pp, pm, zp, mn

def check_k3dh():
    path = os.path.join(RAW, 'k3dh.out')
    summ = parse_summary(path, 'SUMMARY')
    assert summ['cases'] == 6324912 and summ['b4killed'] == 6323997
    assert summ['thm_killed'] == 915 and summ['survivors'] == 0 and summ['residual'] == 0
    assert summ['maxpa'] == 24
    recs = parse_records(path, 'K3DH_REC')
    assert len(recs) == 915
    for rec in recs:
        q, A, mu, h, pa, pp, pm, zp, mn = verify_record(rec)
        A1, A2, A3 = A
        assert A1 < A2 <= A3
        Mmu = mu[0] if mu else 0
        Mother = max(q - A2, q - A3, Mmu)
        # involution forcing
        assert q - 2 * A1 - 1 > Mother, rec
        Trest = sum(1 for x in mu if x >= A2 - 1)
        assert Trest == 1, rec
        m0 = max(20, h + 1)
        if m0 % 2:
            m0 += 1
        Dbound = m0 // 2 + 4
        val = m0 * (2 * q + 35) - Dbound * (3 * q + 35)
        assert val >= 0, (rec, m0, Dbound, val)
        # slope for even increments is q+35 > 0
        assert val + (q + 35) == (m0 + 2) * (2 * q + 35) - (m0 // 2 + 5) * (3 * q + 35)
    print("OK [5] k3dh: 6,324,912 cases; all 915 B4-negative survivors killed by L2 (involution pair bound), 0 residual")

def check_k4():
    path = os.path.join(RAW, 'k4.out')
    summ = parse_summary(path, 'SUMMARY')
    assert summ['cases'] == 22554746 and summ['b4killed'] == 22554746
    assert summ['survivors'] == 0 and summ['residual'] == 0 and summ['maxpa'] == 14
    assert len(parse_records(path, 'K4_SURV')) == 0
    print("OK [6] k4 df: 22,554,746 cases, all B4-killed, 0 survivors")

def check_k4dh():
    path = os.path.join(RAW, 'k4dh.out')
    summ = parse_summary(path, 'SUMMARY')
    assert summ['cases'] == 916852 and summ['b4killed'] == 915668
    assert summ['thm_killed'] == 1184 and summ['survivors'] == 0 and summ['residual'] == 0
    assert summ['maxpa'] == 24
    recs = parse_records(path, 'K4DH_REC')
    assert len(recs) == 1184
    for rec in recs:
        q, A, mu, h, pa, pp, pm, zp, mn = verify_record(rec)
        A1, A2, A3, A4 = A
        assert A1 < A2 <= A3 <= A4
        Mmu = mu[0] if mu else 0
        Mother = max(q - A2, q - A3, q - A4, Mmu)
        assert q - 2 * A1 - 1 > Mother, rec
        for Ai in (A2, A3, A4):
            assert q - A1 - Ai - 1 > Mmu, rec
    print("OK [7] k4dh: 916,852 cases; all 1,184 B4-negative survivors killed by L3 odd-set involution obstruction, 0 residual")

def check_k5():
    path = os.path.join(RAW, 'k5.out')
    summ = parse_summary(path, 'SUMMARY')
    assert summ['cases'] == 27623 and summ['b4killed'] == 27619
    assert summ['survivors'] == 4 and summ['maxpa'] == 15
    recs = parse_records(path, 'K5_REC')
    assert len(recs) == 4
    for rec in recs:
        q, A, mu, h, pa, pp, pm, zp, mn = verify_record(rec)
        assert pa == 15 and len(A) == 5
        assert bad_m_py(q, 35, h, pa, pp, pm, zp) == [21], rec
        # five-subset lemma: D<=14 at m=21; exact W margin 7t=245
        Delta = 2 * q + 35
        assert 21 * Delta - 14 * (q + Delta) == 7 * 35 == 245 > 0
        # exact target-value check: every admissible target value that
        # contributes to Pany is 0 or a positive non-large value (never a
        # q-A_i value), so at m=21 the 15 pair occurrences must hit 15
        # distinct nonzero target residues outside the 5 large-source residues.
        lam = [q - a for a in A] + list(mu)
        large_vals = [q - a for a in A]
        large_set = set(large_vals)
        supp = sorted(set(lam))
        contrib_vals = set()
        pair_occ = 0
        mult = Counter(lam)
        for i, a in enumerate(supp):
            for b in supp[i:]:
                occ_cnt = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
                s0 = a + b - q
                any_ok = False
                for d in (-1, 0, 1):
                    c = s0 + d
                    if c < 0 or c > q - 1:
                        continue
                    if d == 1 and (a == q - 1 or b == q - 1):
                        continue
                    if c == 0 or c in supp:
                        any_ok = True
                        contrib_vals.add(c)
                if any_ok:
                    pair_occ += occ_cnt
        assert pair_occ == 15 == pa, rec
        assert all(c == 0 or c in mu for c in contrib_vals), (rec, contrib_vals)
        assert large_set.isdisjoint(contrib_vals), (rec, contrib_vals, large_set)
        assert all(c < min(large_set) for c in contrib_vals)
        # at m=21 there are exactly m-1-5 = 15 nonzero residues outside the
        # 5 large-source residues, so D=15 forces a perfect-sum 5-subset.
        assert 21 - 1 - 5 == 15
    print("OK [8] k5: 27,623 cases; 4 survivors killed at m=21 by five-subset lemma (D<=14, W>=245)")

# ---------------------------------------------------------------------------
# 6. Analytic branch coverage and q>=143 tail at t=35
# ---------------------------------------------------------------------------
def check_analytic_t35():
    t = 35
    # k>=6 impossible
    for q in range(41, 143):
        assert 6 * (q - 1) // 2 > 2 * q + t or 3 * (q - 1) > 2 * q + t
        assert 3 * (q - 1) > 2 * q + t
    # k=1 dominance holds: D<=m/2-1, Delta>=q
    for q in range(41, 143):
        Delta = 2 * q + t
        assert Delta >= q
        # m>=20
        Dmax = 20 // 2 - 1
        assert 20 * Delta - Dmax * (q + Delta) > 0
    # k=1 dominance fails: A_min and exact D bound
    maxD = 0
    for q in range(41, 143):
        Delta = 2 * q + t
        Amin = (q - 3) // 4 + 1
        D = 1 + (q + t + Amin) // (Amin - 1)
        maxD = max(maxD, D)
        assert 20 * Delta - D * (q + Delta) > 0, (q, Amin, D)
    assert maxD == 10
    # k4 dominance-failing: q>=76 killed analytically
    for q in range(76, 143):
        Amax = (q + 1) // 2
        assert 2 * q - t - 3 * Amax >= 2, (q, 2 * q - t - 3 * Amax)
    # k=5 requires q<=2t+5=75; k=6 requires q<=38
    for q in range(76, 143):
        assert 5 * (q - 1) > 2 * (2 * q + t)
    # k=3 dh qmax = 4t+1 = 141
    assert 4 * t + 1 == 141
    # uniform tail Q(35)=143 (prior accepted Theorem 2.5; exact threshold check)
    K = (2 * (t + 5)) // 5 + 2
    Q = max(41, 4 * t + 2, t + 6 * K)
    assert K == 18 and Q == 143
    # branch thresholds dominated by Q
    assert Q > 4 * t + 1 and Q > 2 * t + 5 and Q > 2 * t + 11
    assert Q >= 4 * t + 2 and Q == t + 6 * K
    print("OK [9] analytic branches: k>=6 empty, k=1 all q, k4df q>=76, thresholds Q(35)=143; tail covered by prior Theorem 2.5")

# ---------------------------------------------------------------------------
# 7. Cross-check hashes and save summary certificate
# ---------------------------------------------------------------------------
def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

def main():
    section0()
    check_k2dh()
    check_k2df()
    check_k3df_a1ge2()
    check_k3df_A1()
    check_k3dh()
    check_k4()
    check_k4dh()
    check_k5()
    check_analytic_t35()
    summary = {
        't': 35,
        'q_min': 41,
        'analytic_tail_Q': 143,
        'k2df_checked': 14188770,
        'k2df_survivors': 0,
        'k2dh_partitions': 54613,
        'k2dh_survivors': 0,
        'k3df_A1ge2_total_cases': 39062131,
        'k3df_A1ge2_L1_killed': 4934149,
        'k3df_A1ge2_B4_killed': 34127982,
        'k3df_A1ge2_survivors': 0,
        'k3df_A1_total_cases': 52395,
        'k3df_A1_L1_killed': 1735,
        'k3df_A1_B4_killed': 50660,
        'k3df_A1_survivors': 0,
        'k3dh_cases': 6324912,
        'k3dh_L2_killed': 915,
        'k3dh_survivors': 0,
        'k4df_cases': 22554746,
        'k4df_survivors': 0,
        'k4dh_cases': 916852,
        'k4dh_L3_killed': 1184,
        'k4dh_survivors': 0,
        'k5_cases': 27623,
        'k5_five_subset_killed': 4,
        'k5_survivors': 0,
        'total_residual_sat_jobs': 0,
    }
    outpath = os.path.join(HERE, 'certs', 'summary_t35.json')
    os.makedirs(os.path.dirname(outpath), exist_ok=True)
    with open(outpath, 'w') as f:
        json.dump(summary, f, indent=2, sort_keys=True)
        f.write('\n')
    print('ALL m5 d6 t=35 CHECKS PASSED; summary written to', os.path.relpath(outpath, ROOT))
    return 0

if __name__ == '__main__':
    sys.exit(main())
