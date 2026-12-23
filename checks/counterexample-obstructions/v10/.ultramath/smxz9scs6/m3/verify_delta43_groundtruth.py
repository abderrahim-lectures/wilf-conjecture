#!/usr/bin/env python3
"""Independent exact ground-truth verifier for the q=9, p_q=1, Delta=43
pre-SAT census (swarm smxz9scs6 member m3, direction d8).

Everything asserted here is derived from the definitions with exact Python
integers.  The m2 prior package is read only as the object under audit
(cross-check of the ordered hit list and of the saved files); the hit
enumeration, max-flow capacities, geometric region caps, bounds, KDC test,
allocation test and B/K/A/R classification are re-implemented from scratch.

Checks
  A. Re-enumerate all partitions of Delta=43 into parts 1..8 with
     4 <= h <= Delta-3; recompute the full hit list from the necessary
     conditions (Theorem 3.5.3 + Lemma 3.5.2 flow bounds).
     Expect partitions=14008, hits=26460, calls=625495.
  B. Rebuild the geometric pair counts directly by enumerating residue
     pairs for every m in 35..66 and rho in 0..m-2.
  C. Recompute every bounds list in bounds_cache_delta43.jsonl from the
     five component formulas and the geometric caps (no Pareto pruning,
     plain maximisation over all h2..h8).
  D. Recompute the B/K/A/residual classification for every call:
       B <=> bound[rho] < alpha_q
       K <=> KDC divisor-closure violation (all tuples/divisors)
       A <=> no allocation h satisfies the region test and P_caps>=alpha_q
       R <=> otherwise (residual SAT call)
     Expect B=368680, K=96519, A=8016, R=152280, zero discrepancies.
  E. Compare the exact residual set (idx,rho) and its by-m / by-slack
     distributions with work/delta43_afterAK.pkl and
     certs/delta43_presat_summary.json; compare with
     summary_delta41_42_43.json.
  F. Emit a compact canonical per-hit certificate (gzip JSONL, mtime=0) and
     a verification summary with SHA-256 hashes.

Exact integer arithmetic only; no floating point is used in any assertion.
"""
import os, sys, json, gzip, hashlib, itertools, pickle, time
from collections import Counter, defaultdict, deque

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
if not os.path.isdir(os.path.join(REPO, '.ultramath', 'smxym6ggh')):
    REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'v9'))
M2 = os.path.join(REPO, '.ultramath', 'smxym6ggh', 'm2')
OUT = os.path.join(HERE, 'out')

Q = 9
DELTA = 43
D0 = Q // 2 - 1          # top-heaviness floor
EXPECT = dict(partitions=14008, hits=26460, calls=625495,
              B=368680, K=96519, A=8016, residual=152280)


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


# ----------------------------------------------------------------------------
# A. Independent hit enumeration
# ----------------------------------------------------------------------------

def admissible(a, b, c, q):
    """Source-pair (a,b) admissible to target deficit c (Lemma 3.5.2)."""
    s0 = a + b - q
    if c == 0:
        if s0 not in (-1, 0, 1):
            return False
        return not (s0 == -1 and (a > q - 2 or b > q - 2))
    if c < 0 or c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a > q - 2 or b > q - 2):
        return False
    return True


def bipartite_maxflow(pair_types, target_caps, q):
    """Exact integer max flow by Edmonds-Karp (independent of m2 Dinic).

    pair_types: list of (a,b,multiplicity); target_caps: dict c->capacity.
    """
    targets = [c for c, cap in sorted(target_caps.items()) if cap > 0]
    P = len(pair_types)
    T = len(targets)
    S = 0
    first_pair = 1
    first_tgt = 1 + P
    sink = 1 + P + T
    N = sink + 1
    cap = [[0] * N for _ in range(N)]
    for i, (a, b, mult) in enumerate(pair_types):
        cap[S][first_pair + i] = mult
        for j, c in enumerate(targets):
            if admissible(a, b, c, q):
                cap[first_pair + i][first_tgt + j] = mult
    for j, c in enumerate(targets):
        cap[first_tgt + j][sink] = target_caps[c]
    flow = 0
    while True:
        parent = [-1] * N
        parent[S] = S
        dq = deque([S])
        while dq and parent[sink] < 0:
            u = dq.popleft()
            for v in range(N):
                if parent[v] < 0 and cap[u][v] > 0:
                    parent[v] = u
                    dq.append(v)
                    if v == sink:
                        break
        if parent[sink] < 0:
            return flow
        aug = 10 ** 9
        v = sink
        while v != S:
            u = parent[v]
            if cap[u][v] < aug:
                aug = cap[u][v]
            v = u
        v = sink
        while v != S:
            u = parent[v]
            cap[u][v] -= aug
            cap[v][u] += aug
            v = u
        flow += aug


def independent_hits(q, delta):
    """Enumerate the formal hit list in the canonical descending partition
    order.  Returns (partitions_checked, hits)."""
    d0 = q // 2 - 1
    multv = {}
    hits = []
    part_count = 0

    def process(h):
        nonlocal part_count
        part_count += 1
        vals = sorted(multv.items())
        pair_types = []
        for i, (a, na) in enumerate(vals):
            pair_types.append((a, a, na))                 # self-pair
            if na >= 2:
                pair_types.append((a, a, na * (na - 1) // 2))
            for b, nb in vals[i + 1:]:
                pair_types.append((a, b, na * nb))
        poscaps = [(c, mult) for c, mult in vals if c <= q - 2]
        post = [c for c, _ in poscaps]
        Ppos = 0
        Pany = 0
        for a, b, mult in pair_types:
            pos = any(admissible(a, b, c, q) for c in post)
            zer = admissible(a, b, 0, q)
            if pos:
                Ppos += mult
            if pos or zer:
                Pany += mult
        tc0 = {c: mult for c, mult in poscaps}
        tcinf = dict(tc0)
        tcinf[0] = Pany + 1
        B0 = bipartite_maxflow(pair_types, tc0, q)
        Binf = bipartite_maxflow(pair_types, tcinf, q)
        if delta - h < d0:
            return
        nmin = max(5, multv.get(q - 1, 0) + 1)
        if nmin > h + 1:
            return
        ell = q + delta
        for n in range(nmin, h + 2):
            if B0 < h + 1 - n:
                continue
            amax = Binf - h - 1 + n
            if amax < 1:
                continue
            e = n + 1
            for alpha in range(1, amax + 1):
                m = h + alpha + 2
                if m < 20 or 3 * e >= m:
                    continue
                A = q * m - e * ell
                B = (q - 1) * m - (e + alpha) * (ell - h - 1)
                lo = max(0, B)
                hi = min(A - 1, m - 2)
                if lo <= hi:
                    hits.append(dict(
                        q=q, Delta=delta, lam=dict(vals), h=h, n=n,
                        alpha_q=alpha, m=m, e=e, D=m - e,
                        B0=B0, Binf=Binf, Ppos=Ppos, Pany=Pany,
                        A=A, B=B, rho=(lo, hi),
                        prof_p1=multv.get(1, 0) + 1))

    def rec(rem, maxpart, h):
        if h > delta - d0:
            return
        if rem == 0:
            if h < 4 or h > delta - d0:
                return
            process(h)
            return
        mx = min(rem, maxpart)
        for v in range(mx, 0, -1):
            if h + 1 > delta - d0:
                break
            multv[v] = multv.get(v, 0) + 1
            rec(rem - v, v, h + 1)
            multv[v] -= 1
            if multv[v] == 0:
                del multv[v]

    rec(delta, q - 1, 0)
    return part_count, hits


# ----------------------------------------------------------------------------
# B. Geometric pair caps by direct residue-pair enumeration
# ----------------------------------------------------------------------------

def geom_caps_brute(m, rho):
    """Exact geometric pair counts for L=[1,r*], H=[r*+1,m-1], r*=m-1-rho."""
    rstar = m - 1 - rho
    LL_lo = LL_hi_mid = LL_diag = LL_hi_wrap = 0
    for r in range(1, rstar + 1):
        for s in range(r, rstar + 1):
            sm = r + s
            if sm <= rstar:
                LL_lo += 1
            elif sm < m:
                LL_hi_mid += 1
            elif sm == m:
                LL_diag += 1
            else:
                LL_hi_wrap += 1
    LH_mid = LH_diag = LH_wrap = 0
    for r in range(1, rstar + 1):
        for a in range(1, rho + 1):
            sm = r + (rstar + a)
            if sm < m:
                LH_mid += 1
            elif sm == m:
                LH_diag += 1
            else:
                LH_wrap += 1
    T = 2 * rho + 2 - m
    HH_low = HH_high = HH10_H = HH10_L = HH10_0 = 0
    for a in range(1, rho + 1):
        for b in range(a, rho + 1):
            sm = a + b
            if sm <= rho + 1:
                HH_low += 1
                if sm < T:
                    HH10_H += 1
                elif sm == T:
                    HH10_0 += 1
                else:
                    HH10_L += 1
            else:
                HH_high += 1
    return dict(LL_lo=LL_lo, LL_hi_mid=LL_hi_mid, LL_diag=LL_diag,
                LL_hi_wrap=LL_hi_wrap,
                LL_hi=LL_hi_mid + LL_diag + LL_hi_wrap,
                LH_mid=LH_mid, LH_diag=LH_diag, LH_wrap=LH_wrap,
                HH_low=HH_low, HH_high=HH_high,
                HH10_H=HH10_H, HH10_L=HH10_L, HH10_0=HH10_0)


CAPS_CACHE = {}


def get_caps(m, rho):
    key = (m, rho)
    c = CAPS_CACHE.get(key)
    if c is None:
        c = geom_caps_brute(m, rho)
        CAPS_CACHE[key] = c
    return c


# ----------------------------------------------------------------------------
# C. Independent bounds recomputation (plain maximisation, no Pareto pruning)
# ----------------------------------------------------------------------------

def components(n, h2, h3, h4, h5, h6, h7, h8):
    """The five level-9 pair contributions for allocation h (h1=0)."""
    l1 = n[0]
    l2 = n[1] - h2
    l3 = n[2] - h3
    l4 = n[3] - h4
    l5 = n[4] - h5
    l6 = n[5] - h6
    l7 = n[6] - h7
    l8 = n[7] - h8
    r4 = l4 * (l4 + 1) // 2
    hh55 = h5 * (h5 + 1) // 2
    LL8 = l1 * l7 + l2 * l6 + l3 * l5 + r4
    LL9 = l1 * l8 + l2 * l7 + l3 * l6 + l4 * l5
    LH9 = (l1 * h8 + l2 * h7 + h2 * l7 + l3 * h6 + h3 * l6
           + l4 * h5 + h4 * l5)
    HH9 = h2 * h7 + h3 * h6 + h4 * h5
    HH10 = h2 * h8 + h3 * h7 + h4 * h6 + hh55
    return LL8, LL9, LH9, HH9, HH10


def pareto_maxima(comps):
    """Return the coordinatewise-maximal 5-tuples among comps.

    Exact integer pruning: for a fixed rho the capped score
    min(LL8,A_hi)+min(LL9,A_lo)+LH9+min(HH9,B_hi)+min(HH10,B_lo)
    is coordinatewise nondecreasing in (LL8,LL9,LH9,HH9,HH10), so a
    componentwise dominated tuple can never be the unique maximiser.
    """
    pts = list(set(comps))
    pts.sort(key=lambda v: (-sum(v), v))
    keep = []
    for v in pts:
        dominated = False
        for u in keep:
            if (u[0] >= v[0] and u[1] >= v[1] and u[2] >= v[2]
                    and u[3] >= v[3] and u[4] >= v[4]):
                dominated = True
                break
        if not dominated:
            keep.append(v)
    return keep


def group_combos(n):
    """All allocations h2..h8 grouped by s=sum(h): s -> [(hs, components)]."""
    bys = defaultdict(list)
    for hs in itertools.product(*[range(n[u - 1] + 1) for u in range(2, 9)]):
        s = sum(hs)
        bys[s].append((hs, components(n, *hs)))
    return bys


def compute_bounds_from_combos(n, m, pruned_by_s):
    """Recompute N[rho] for rho=0..m-2 from Pareto-maximal combos."""
    n9 = n[8]
    smax = sum(n[u - 1] for u in range(2, 9))
    out = []
    for rho in range(m - 1):
        c = get_caps(m, rho)
        A_lo = c['LL_lo']
        A_hi = c['LL_hi']
        B_lo = c['HH_low']
        B_hi = c['HH_high']
        best = -1
        lo = max(0, rho - n9)
        hi = min(rho, smax)
        for s in range(lo, hi + 1):
            for LL8, LL9, LH9, HH9, HH10 in pruned_by_s.get(s, ()):
                val = (min(LL8, A_hi) + min(LL9, A_lo) + LH9
                       + min(HH9, B_hi) + min(HH10, B_lo))
                if val > best:
                    best = val
        out.append(best)
    return out


def compute_bounds_brute(n, m):
    """Reference unpruned recomputation (kept for the pruning self-test)."""
    n9 = n[8]
    bys = group_combos(n)
    pruned_full = {s: [c for _, c in lst] for s, lst in bys.items()}
    return compute_bounds_from_combos(n, m, pruned_full)


# ----------------------------------------------------------------------------
# D. Independent KDC and allocation tests
# ----------------------------------------------------------------------------

def all_kdc_tuples(q):
    """All nondecreasing tuples a1<=...<=ak, k>=2, sum(a)+k-1 <= q-1."""
    out = []

    def gen_parts(total, k, minv, acc):
        if k == 0:
            if total == 0:
                yield tuple(acc)
            return
        for a in range(minv, total // k + 1):
            acc.append(a)
            yield from gen_parts(total - a, k - 1, a, acc)
            acc.pop()

    for k in range(2, q):
        for total in range(k, q - k + 1):  # sum + k - 1 <= q-1
            for tup in gen_parts(total, k, 1, []):
                out.append((tup, total + k - 1))
    return out


KDC_TUPLES = all_kdc_tuples(Q)


def kdc_kill_indep(S, m, rho):
    rstar = m - 1 - rho
    ds = [d for d in range(1, m) if m % d == 0 and rstar % (m // d) != 0]
    if not ds:
        return False
    for tup, r in KDC_TUPLES:
        sr = S[r]
        ok = False
        for d in ds:
            bound = d * (sum((S[a] + d - 1) // d for a in tup)
                         - (len(tup) - 1))
            if bound <= sr:
                ok = True
                break
        if not ok:
            return True
    return False


def has_allocation_indep(n, m, rho):
    """Exact existence of h2..h9 passing region allocation_ok and P_caps>=aq."""
    n9 = n[8]
    aq = n9 - 1
    c = get_caps(m, rho)
    A_lo = c['LL_lo']
    A_hi = c['LL_hi']
    B_lo = c['HH_low']
    B_hi = c['HH_high']
    ranges = [range(n[u - 1] + 1) for u in range(2, 9)]
    for hs in itertools.product(*ranges):
        s = sum(hs)
        h9 = rho - s
        if h9 < 0 or h9 > n9 - 1:
            continue
        h2, h3, h4, h5, h6, h7, h8 = hs
        h = {1: 0, 2: h2, 3: h3, 4: h4, 5: h5, 6: h6, 7: h7, 9: h9}
        l9 = n9 - h9
        l1 = n[0]
        l2 = n[1] - h2
        l3 = n[2] - h3
        l4 = n[3] - h4
        l5 = n[4] - h5
        l6 = n[5] - h6
        l7 = n[6] - h7
        l8 = n[7] - h8
        r4 = l4 * (l4 + 1) // 2
        hh55 = h5 * (h5 + 1) // 2
        LL8 = l1 * l7 + l2 * l6 + l3 * l5 + r4
        LL9 = l1 * l8 + l2 * l7 + l3 * l6 + l4 * l5
        LH9 = (l1 * h8 + l2 * h7 + h2 * l7 + l3 * h6 + h3 * l6
               + l4 * h5 + h4 * l5)
        HH9 = h2 * h7 + h3 * h6 + h4 * h5
        HH10 = h2 * h8 + h3 * h7 + h4 * h6 + hh55
        # region allocation_ok (fine caps)
        PL = (min(LL8, c['LL_hi_wrap']) + min(LL9, c['LL_lo'])
              + min(LH9, c['LH_wrap']) + min(HH10, c['HH10_L']))
        PH = (min(LL8, c['LL_hi_mid'])
              + min(LH9, c['LH_mid'])
              + min(HH9, c['HH_high'])
              + min(HH10, c['HH10_H']))
        ok = False
        if l9 >= 1 and PL >= l9 - 1 and PH >= h9:
            ok = True
        if h9 >= 1 and l9 >= 1 and PL >= l9 and PH >= h9 - 1:
            ok = True
        if not ok:
            continue
        # coarse capped pair bound P_caps >= alpha_q
        Pcaps = (min(LL8, A_hi) + min(LL9, A_lo) + LH9
                 + min(HH9, B_hi) + min(HH10, B_lo))
        if Pcaps >= aq:
            return True
    return False


def has_allocation_from_combos(n, m, rho, bys):
    """Exact allocation test using precomputed group combos.

    Equivalent to has_allocation_indep; iterates s in [max(0,rho-n9+1),rho]
    so that h9=rho-s lies in [0,n9-1].
    """
    n9 = n[8]
    aq = n9 - 1
    c = get_caps(m, rho)
    A_lo = c['LL_lo']
    A_hi = c['LL_hi']
    B_lo = c['HH_low']
    B_hi = c['HH_high']
    lo_s = max(0, rho - n9 + 1)
    for s in range(lo_s, rho + 1):
        lst = bys.get(s)
        if not lst:
            continue
        h9 = rho - s
        if h9 < 0 or h9 > n9 - 1:
            continue
        l9 = n9 - h9
        for hs, comp in lst:
            h2, h3, h4, h5, h6, h7, h8 = hs
            LL8, LL9, LH9, HH9, HH10 = comp
            # region allocation_ok (fine caps)
            PL = (min(LL8, c['LL_hi_wrap']) + min(LL9, c['LL_lo'])
                  + min(LH9, c['LH_wrap']) + min(HH10, c['HH10_L']))
            PH = (min(LL8, c['LL_hi_mid'])
                  + min(LH9, c['LH_mid'])
                  + min(HH9, c['HH_high'])
                  + min(HH10, c['HH10_H']))
            ok = False
            if l9 >= 1 and PL >= l9 - 1 and PH >= h9:
                ok = True
            if h9 >= 1 and l9 >= 1 and PL >= l9 and PH >= h9 - 1:
                ok = True
            if not ok:
                continue
            # coarse capped pair bound P_caps >= alpha_q
            Pcaps = (min(LL8, A_hi) + min(LL9, A_lo) + LH9
                     + min(HH9, B_hi) + min(HH10, B_lo))
            if Pcaps >= aq:
                return True
    return False


def classify_group_from_combos(n, m, bounds, bys):
    """Return full length-(m-1) status string for level-count vector n."""
    aq = n[8] - 1
    # S[a] = |{r: l_r <= a}| including r=0, for a=0..8
    S = [0] * Q
    S[0] = 1
    cur = 1
    for a in range(1, Q):
        cur += n[a - 1]
        S[a] = cur
    st = []
    for rho in range(m - 1):
        if bounds[rho] < aq:
            st.append('B')
        elif kdc_kill_indep(S, m, rho):
            st.append('K')
        elif not has_allocation_from_combos(n, m, rho, bys):
            st.append('A')
        else:
            st.append('R')
    return ''.join(st)


def classify_group(n, bounds):
    """Reference wrapper rebuilding combos (kept for self-tests)."""
    m = sum(n) + 1
    return classify_group_from_combos(n, m, bounds, group_combos(n))


# ----------------------------------------------------------------------------
# Main verification driver
# ----------------------------------------------------------------------------

def main():
    t_start = time.time()
    os.makedirs(OUT, exist_ok=True)
    report = {'delta': DELTA, 'q': Q, 'checks': {}, 'mismatches': [],
              'hashes': {}, 'timings': {}}
    print('=== independent ground-truth verification Delta=43 ===', flush=True)

    # saved files
    p_summary = os.path.join(M2, 'certs', 'delta43_presat_summary.json')
    p_summary_all = os.path.join(M2, 'certs', 'summary_delta41_42_43.json')
    p_cache = os.path.join(M2, 'bounds_cache_delta43.jsonl')
    p_pkl = os.path.join(M2, 'work', 'delta43_afterAK.pkl')
    for p in (p_summary, p_summary_all, p_cache, p_pkl):
        report['hashes'][os.path.relpath(p, REPO)] = sha256_file(p)

    saved_summary = json.load(open(p_summary))
    saved_all = json.load(open(p_summary_all))
    saved_cache = {}
    cache_order = []
    with open(p_cache) as f:
        for line in f:
            if line.strip():
                r = json.loads(line)
                key = (tuple(r['n']), r['m'])
                assert key not in saved_cache
                saved_cache[key] = r['bounds']
                cache_order.append(key)
    saved_alive = pickle.load(open(p_pkl, 'rb'))

    # ---- A. independent hit enumeration
    t0 = time.time()
    part_count, hits = independent_hits(Q, DELTA)
    report['timings']['hit_enumeration_s'] = round(time.time() - t0, 2)
    calls = sum(h['rho'][1] - h['rho'][0] + 1 for h in hits)
    print(f'A. partitions={part_count} hits={len(hits)} calls={calls} '
          f'({report["timings"]["hit_enumeration_s"]}s)', flush=True)
    if part_count != EXPECT['partitions']:
        report['mismatches'].append(['partitions', part_count, EXPECT['partitions']])
    if len(hits) != EXPECT['hits']:
        report['mismatches'].append(['hits', len(hits), EXPECT['hits']])
    if calls != EXPECT['calls']:
        report['mismatches'].append(['calls', calls, EXPECT['calls']])

    # cross-check ordered hit list against m2 scan_pq1_hits (object under audit)
    try:
        sys.path.insert(0, M2)
        import scan_pq1_hits as sph
        m2_cnt, m2_hits = sph.partition_hits(Q, DELTA)
        hit_diffs = 0
        if m2_cnt != part_count or len(m2_hits) != len(hits):
            hit_diffs += 1
            report['mismatches'].append(['m2_scan_shape', [m2_cnt, len(m2_hits)],
                                         [part_count, len(hits)]])
        for i in range(min(len(hits), len(m2_hits))):
            if hits[i] != m2_hits[i]:
                hit_diffs += 1
                if len(report['mismatches']) < 20:
                    report['mismatches'].append(['m2_hit_diff', i,
                                                 hits[i], m2_hits[i]])
        report['checks']['m2_hit_list_identical'] = (hit_diffs == 0)
        report['hashes'][os.path.relpath(
            os.path.join(M2, 'scan_pq1_hits.py'), REPO)] = sha256_file(
                os.path.join(M2, 'scan_pq1_hits.py'))
        print(f'   m2 hit list cross-check: diffs={hit_diffs}', flush=True)
    except Exception as e:
        report['mismatches'].append(['m2_scan_import_error', repr(e)])
        print('   WARNING: m2 scan cross-check unavailable:', repr(e), flush=True)

    # ---- B. geometric caps brute vs m2 regionbound formulas (cross-check)
    t0 = time.time()
    ms = sorted(set(h['m'] for h in hits))
    caps = {}
    for m in ms:
        for rho in range(m - 1):
            caps[(m, rho)] = geom_caps_brute(m, rho)
    cap_diffs = 0
    try:
        import regionbound as rb
        import pairbound as pb
        for (m, rho), cbr in caps.items():
            c2 = rb.region_caps_split(m, rho)
            if cbr != c2:
                cap_diffs += 1
                report['mismatches'].append(['m2_caps_diff', m, rho, cbr, c2])
            A_lo, A_hi, B_lo, B_hi = pb.region_caps(m - 1 - rho, rho)
            if (A_lo, A_hi, B_lo, B_hi) != (cbr['LL_lo'], cbr['LL_hi'],
                                            cbr['HH_low'], cbr['HH_high']):
                cap_diffs += 1
                report['mismatches'].append(['m2_coarse_caps_diff', m, rho])
    except Exception as e:
        report['mismatches'].append(['caps_crosscheck_error', repr(e)])
    report['checks']['geometry_caps_match_m2'] = (cap_diffs == 0)
    report['timings']['geometry_caps_s'] = round(time.time() - t0, 2)
    print(f'B. geometry caps ({len(caps)} pairs): diffs={cap_diffs} '
          f'({report["timings"]["geometry_caps_s"]}s)', flush=True)

    # group census from the independently enumerated hits
    groups = {}
    for h in hits:
        n = [0] * 9
        for d, mu in h['lam'].items():
            n[(Q - d) - 1] += mu
        n[8] += h['alpha_q'] + 1
        nt = tuple(n)
        assert sum(nt) + 1 == h['m'], ('nvec sum', h)
        groups[(nt, h['m'])] = nt
    cache_keys = set(saved_cache)
    missing_cache = set(groups) - cache_keys
    extra_cache = cache_keys - set(groups)
    if missing_cache or extra_cache:
        report['mismatches'].append(['cache_key_set', len(missing_cache),
                                     len(extra_cache)])
    report['checks']['cache_keys_equal_hit_groups'] = (
        not missing_cache and not extra_cache)
    for n, m in cache_keys:
        if sum(n) + 1 != m:
            report['mismatches'].append(['cache_m_not_sum', n, m])

    # ---- C+D. bounds recomputation and classification per unique group
    t0 = time.time()
    bounds_by_group = {}
    status_by_group = {}
    bound_diffs = 0
    n_groups_done = 0
    selftest_groups = 0
    # prune-lemma self-test on the first 20 cache groups (unpruned reference)
    for key in cache_order[:20]:
        n, m = key
        bys = group_combos(list(n))
        pruned = {s: pareto_maxima([c for _, c in lst])
                  for s, lst in bys.items()}
        got = compute_bounds_from_combos(list(n), m, pruned)
        ref = compute_bounds_brute(list(n), m)
        if got != ref:
            report['mismatches'].append(['pareto_selftest', list(n), m])
        if classify_group(list(n), ref) != classify_group_from_combos(
                list(n), m, got, bys):
            report['mismatches'].append(['classify_selftest', list(n), m])
        selftest_groups += 1
    report['checks']['pareto_and_alloc_selftest_groups'] = selftest_groups
    for key in cache_order:
        n, m = key
        nlist = list(n)
        bys = group_combos(nlist)
        pruned = {s: pareto_maxima([c for _, c in lst])
                  for s, lst in bys.items()}
        got = compute_bounds_from_combos(nlist, m, pruned)
        bounds_by_group[key] = got
        if got != saved_cache[key]:
            bound_diffs += 1
            if len(report['mismatches']) < 30:
                report['mismatches'].append(['bounds_diff', list(n), m,
                                             got, saved_cache[key]])
        status_by_group[key] = classify_group_from_combos(
            nlist, m, got, bys)
        n_groups_done += 1
        if n_groups_done % 3000 == 0:
            print(f'   groups bounds+status {n_groups_done}/{len(cache_order)} '
                  f'({time.time() - t0:.1f}s)', flush=True)
    report['checks']['bounds_cache_identical'] = (bound_diffs == 0)
    report['timings']['groups_bounds_status_s'] = round(time.time() - t0, 2)
    print(f'C+D. {n_groups_done} groups bounds+status: '
          f'bounds_diffs={bound_diffs} ({report["timings"]["groups_bounds_status_s"]}s)',
          flush=True)

    counts = Counter()
    residual_list = []
    residual_by_m = Counter()
    residual_by_slack = Counter()
    cert_records = []
    hit_status = []
    alive_hits = set()
    for idx, h in enumerate(hits):
        n = [0] * 9
        for d, mu in h['lam'].items():
            n[(Q - d) - 1] += mu
        n[8] += h['alpha_q'] + 1
        nt = tuple(n)
        key = (nt, h['m'])
        bounds = bounds_by_group[key]
        st_full = status_by_group[key]
        lo, hi = h['rho']
        st = st_full[lo:hi + 1]
        hit_status.append(st)
        counts.update(st)
        rlist = []
        for j, rho in enumerate(range(lo, hi + 1)):
            if st[j] == 'R':
                residual_list.append((idx, rho))
                alive_hits.add(idx)
                residual_by_m[h['m']] += 1
                residual_by_slack[bounds[rho] - h['alpha_q']] += 1
                rlist.append(rho)
        if len(cert_records) < 100000:
            cert_records.append({
                'idx': idx, 'Delta': DELTA, 'lam': {str(k): v for k, v in h['lam'].items()},
                'h': h['h'], 'n': h['n'], 'alpha_q': h['alpha_q'],
                'm': h['m'], 'e': h['e'], 'D': h['D'],
                'B0': h['B0'], 'Binf': h['Binf'],
                'Ppos': h['Ppos'], 'Pany': h['Pany'],
                'A': h['A'], 'B': h['B'], 'rho_lo': lo, 'rho_hi': hi,
                'bounds': bounds, 'status': st, 'residual_rhos': rlist,
            })
    report['computed_counts'] = {
        'partitions': part_count, 'hits': len(hits), 'calls': calls,
        'B': counts['B'], 'K': counts['K'], 'A': counts['A'],
        'residual': counts['R'], 'S': 0,
        'hits_with_residual': len(alive_hits),
        'residual_by_m': {str(k): v for k, v in sorted(residual_by_m.items())},
        'residual_by_slack': {str(k): v for k, v in sorted(residual_by_slack.items())},
    }
    print('D. status counts:', dict(counts), 'residual_hits=',
          len(alive_hits), flush=True)
    for k, exp in (('B', EXPECT['B']), ('K', EXPECT['K']), ('A', EXPECT['A']),
                   ('residual', EXPECT['residual'])):
        if report['computed_counts'][k] != exp:
            report['mismatches'].append(['status_count_' + k,
                                         report['computed_counts'][k], exp])

    # ---- E. compare with saved artifacts
    if sorted(residual_list) != list(saved_alive):
        report['mismatches'].append(['residual_list_vs_pkl',
                                     len(residual_list), len(saved_alive)])
        # first diffs
        sa = set(saved_alive)
        sl = set(residual_list)
        report['mismatches'].append(['residual_pkl_only', sorted(sa - sl)[:10]])
        report['mismatches'].append(['residual_ours_only', sorted(sl - sa)[:10]])
    report['checks']['residual_exact_set_equals_pkl'] = (
        sorted(residual_list) == list(saved_alive))
    report['checks']['pkl_unique_and_sorted'] = (
        len(saved_alive) == len(set(saved_alive))
        and list(saved_alive) == sorted(saved_alive))
    for k in ('partitions', 'hits', 'calls', 'B', 'K', 'A', 'residual',
              'residual_by_m', 'residual_by_slack'):
        if saved_summary.get(k) != report['computed_counts'].get(k):
            report['mismatches'].append(['saved_summary_' + k,
                                         saved_summary.get(k),
                                         report['computed_counts'].get(k)])
    report['checks']['saved_summary_equals_computed'] = all(
        saved_summary.get(k) == report['computed_counts'].get(k)
        for k in ('partitions', 'hits', 'calls', 'B', 'K', 'A', 'residual',
                  'residual_by_m', 'residual_by_slack'))
    # summary_delta41_42_43 block
    blk = saved_all.get('delta43_open', {})
    for k in ('partitions', 'hits', 'calls', 'B', 'K', 'A', 'residual'):
        if blk.get(k) != report['computed_counts'][k]:
            report['mismatches'].append(['all_summary_' + k, blk.get(k),
                                         report['computed_counts'][k]])
    if blk.get('old_survivors') != calls - counts['B']:
        report['mismatches'].append(['old_survivors', blk.get('old_survivors'),
                                     calls - counts['B']])
    # In summary_delta41_42_43.json, new_preSAT_kills = K + A, the kills
    # contributed beyond the old pair bound B (checked on 41 and 42 too:
    # 44810+3482=48292 and 66672+5516=72188).
    if blk.get('new_preSAT_kills') != counts['K'] + counts['A']:
        report['mismatches'].append(['new_preSAT_kills',
                                     blk.get('new_preSAT_kills'),
                                     counts['K'] + counts['A']])
    report['checks']['all_summary_block_equals_computed'] = not any(
        m[0].startswith('all_summary') for m in report['mismatches'])

    # ---- F. emit canonical certificate + summary
    t0 = time.time()
    cert_bytes = ''.join(json.dumps(r, sort_keys=True, separators=(',', ':')) + '\n'
                         for r in cert_records).encode('utf-8')
    cert_gz = gzip.compress(cert_bytes, mtime=0)
    p_cert = os.path.join(OUT, 'delta43_groundtruth_cert.jsonl.gz')
    with open(p_cert, 'wb') as f:
        f.write(cert_gz)
    report['certificate'] = {
        'path': os.path.relpath(p_cert, REPO),
        'records': len(cert_records),
        'uncompressed_bytes': len(cert_bytes),
        'gzip_bytes': len(cert_gz),
        'sha256_gz': sha256_bytes(cert_gz),
    }
    report['timings']['certificate_write_s'] = round(time.time() - t0, 2)
    report['timings']['total_s'] = round(time.time() - t_start, 2)
    report['status'] = 'PASS' if not report['mismatches'] else 'FAIL'
    p_sum = os.path.join(OUT, 'delta43_verification_summary.json')
    with open(p_sum, 'w') as f:
        json.dump(report, f, indent=1, sort_keys=True)
    # SHA256SUMS for own outputs
    with open(os.path.join(OUT, 'SHA256SUMS'), 'w') as f:
        for fn in sorted(os.listdir(OUT)):
            if fn == 'SHA256SUMS':
                continue
            f.write(f'{sha256_file(os.path.join(OUT, fn))}  {fn}\n')
    print(f'F. certificate {report["certificate"]["records"]} records, '
          f'{len(cert_gz)} gz bytes, sha256={report["certificate"]["sha256_gz"][:16]}...',
          flush=True)
    print(f'=== {report["status"]} mismatches={len(report["mismatches"])} '
          f'total={report["timings"]["total_s"]}s ===', flush=True)
    if report['mismatches']:
        for m in report['mismatches'][:20]:
            print('MISMATCH:', m, flush=True)
        sys.exit(1)


if __name__ == '__main__':
    main()
