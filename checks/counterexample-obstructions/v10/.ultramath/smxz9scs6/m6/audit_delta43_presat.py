#!/usr/bin/env python3
"""Independent exact audit of the q=9, p_q=1 Delta=43 pre-SAT classification.

Steps (all exact Python integer arithmetic):
 1. Independent partition scan of Theorem 3.5.3 conditions at Delta=43:
    partitions of 43 into parts 1..8, length 4..40; own max-flow
    (BFS augmenting paths) for B0*, Binf*; compare full hit multiset with
    m2 scan_pq1_hits.partition_hits(9,43).
 2. Independently re-derive every (hit,rho) call status using:
      B: bounds from the saved bounds cache (checked against independent
         recomputation on a deterministic sample);
      K: independent KDC check from the deficit partition;
      A: independent allocation existence check using brute-force region caps
         and component formulas;
    and compare exact totals B/K/A/residual with the m2 summary, and the
    residual (idx,rho) list with delta43_afterAK.pkl.
 3. Cross-check m2 KDC function on a stratified sample of calls.
No floating point is used in any assertion.
"""
import os, sys, json, pickle, time, random, itertools
from collections import Counter, deque

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
M2 = os.path.join(REPO, '.ultramath', 'smxym6ggh', 'm2')
sys.path.insert(0, M2)
import scan_pq1_hits as sph
import pairbound as m2_pb
import kdc as m2_kdc
sys.path.insert(0, HERE)
import audit_actual_filters as AAF

Q = 9
D = 43


# ---------------- independent scan of Theorem 3.5.3 conditions ----------------
def admissible_ind(a, b, c, q):
    s0 = a + b - q
    if c == 0:
        if s0 not in (-1, 0, 1):
            return False
        if s0 == -1 and (a > q - 2 or b > q - 2):
            return False
        return True
    if c < 0 or c > q - 1:
        return False
    if c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a > q - 2 or b > q - 2):
        return False
    return True


def maxflow_bipartite(pairs, poscaps, zerocap, q):
    """Own exact max flow by repeated BFS augmenting paths.
    Source -> pair-occurrence nodes (cap mult) -> target nodes (cap mult) -> sink.
    """
    targets = [c for c, cap in poscaps if cap > 0]
    caps = [cap for c, cap in poscaps if cap > 0]
    if zerocap > 0:
        targets.append(0)
        caps.append(zerocap)
    nt = len(targets)
    np_ = len(pairs)
    # adjacency with residual capacities
    # nodes: 0=S, 1..np_ pair nodes, 1+np_..1+np_+nt-1 targets, last=T
    N = 1 + np_ + nt + 1
    S, T = 0, N - 1
    cap = [[0] * N for _ in range(N)]
    for i, (a, b, mult) in enumerate(pairs):
        u = 1 + i
        cap[S][u] += mult
        for j, c in enumerate(targets):
            if admissible_ind(a, b, c, q):
                cap[u][1 + np_ + j] += mult
    for j in range(nt):
        cap[1 + np_ + j][T] = caps[j]
    flow = 0
    while True:
        par = [-1] * N
        par[S] = S
        dq = deque([S])
        while dq and par[T] == -1:
            u = dq.popleft()
            for v in range(N):
                if cap[u][v] > 0 and par[v] == -1:
                    par[v] = u
                    dq.append(v)
                    if v == T:
                        break
        if par[T] == -1:
            return flow
        aug = 10**18
        v = T
        while v != S:
            u = par[v]
            aug = min(aug, cap[u][v])
            v = u
        v = T
        while v != S:
            u = par[v]
            cap[u][v] -= aug
            cap[v][u] += aug
            v = u
        flow += aug


def partitions_ind(n, maxpart):
    """Yield nonincreasing partitions of n with all parts <= maxpart."""
    def rec(rem, mx, cur):
        if rem == 0:
            yield tuple(cur)
            return
        for v in range(min(rem, mx), 0, -1):
            cur.append(v)
            yield from rec(rem - v, v, cur)
            cur.pop()
    return rec(n, min(n, maxpart), [])


def scan_ind(q, Delta):
    d0 = q // 2 - 1
    part_count = 0
    hits = []
    for parts in partitions_ind(Delta, q - 1):
        h = len(parts)
        if h < 4 or h > Delta - d0:
            continue
        part_count += 1
        multv = Counter(parts)
        vals = sorted(multv.items())
        pairs = []
        for i, (a, na) in enumerate(vals):
            pairs.append((a, a, na))
            if na >= 2:
                pairs.append((a, a, na * (na - 1) // 2))
            for b, nb in vals[i + 1:]:
                pairs.append((a, b, na * nb))
        poscaps = [(c, mult) for c, mult in vals if c <= q - 2]
        post = [c for c, _ in poscaps]
        Ppos = Pany = 0
        for a, b, mult in pairs:
            pos = any(admissible_ind(a, b, c, q) for c in post)
            zer = admissible_ind(a, b, 0, q)
            if pos:
                Ppos += mult
            if pos or zer:
                Pany += mult
        B0 = maxflow_bipartite(pairs, poscaps, 0, q)
        Binf = maxflow_bipartite(pairs, poscaps, Pany + 1, q)
        nmin = max(5, multv[q - 1] + 1)
        if nmin > h + 1:
            continue
        ell = q + Delta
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
                Amat = q * m - e * ell
                Bmat = (q - 1) * m - (e + alpha) * (ell - h - 1)
                lo = max(0, Bmat)
                hi = min(Amat - 1, m - 2)
                if lo <= hi and Delta - h >= d0:
                    hits.append(dict(
                        q=q, Delta=Delta,
                        lam=tuple(sorted(multv.items())),
                        h=h, n=n, alpha_q=alpha, m=m, e=e, D=m - e,
                        B0=B0, Binf=Binf, Ppos=Ppos, Pany=Pany,
                        A=Amat, B=Bmat, rho=(lo, hi),
                        prof_p1=multv.get(1, 0) + 1))
    return part_count, hits


# ---------------- independent KDC / allocation filters ----------------
def kdc_kill_S_ind(S, m, rho):
    rstar = m - 1 - rho
    ds = [d for d in AAF.divisors(m) if d < m and rstar % (m // d) != 0]
    if not ds:
        return False
    for tup, r in AAF._TUPLES:
        sr = S[r]
        ok = False
        for d in ds:
            b = d * (sum((S[a] + d - 1) // d for a in tup) - (len(tup) - 1))
            if b <= sr:
                ok = True
                break
        if not ok:
            return True
    return False


def S_from_lam(lam, q=9):
    mult = Counter(lam)
    S = [0] * q
    S[0] = 1
    cur = 1
    for a in range(1, q):
        cur += sum(cnt for d, cnt in mult.items() if q - d == a)
        S[a] = cur
    return S


def has_alloc_ind(n, m, rho, aq):
    caps = AAF.caps_ind(m, rho)
    n9 = n[9]
    rstar = m - 1 - rho
    A_lo = caps['LL_lo']
    A_hi = caps['LL_hi']
    B_lo = caps['HH10_H'] + caps['HH10_L'] + caps['HH10_0']
    B_hi = caps['HH_high']
    ranges = [range(n[u] + 1) for u in range(2, 9)]
    for hs in itertools.product(*ranges):
        s = sum(hs)
        h9 = rho - s
        if h9 < 0 or h9 > n9 - 1:
            continue
        hd = {1: 0, 2: hs[0], 3: hs[1], 4: hs[2], 5: hs[3],
              6: hs[4], 7: hs[5], 8: hs[6], 9: h9}
        l, LL8, LL9, LH9, HH9, HH10 = AAF.components(n, hd)
        PL = (min(LL8, caps['LL_hi_wrap']) + min(LL9, caps['LL_lo'])
              + min(LH9, caps['LH_wrap']) + min(HH10, caps['HH10_L']))
        PH = (min(LL8, caps['LL_hi_mid']) + min(LH9, caps['LH_mid'])
              + min(HH9, caps['HH_high']) + min(HH10, caps['HH10_H']))
        l9 = n9 - h9
        if l9 < 1:
            continue
        r1 = ((PL >= l9 - 1 and PH >= h9)
              or (h9 >= 1 and PL >= l9 and PH >= h9 - 1))
        if not r1:
            continue
        Pcap = (min(LL8, A_hi) + min(LL9, A_lo) + LH9
                + min(HH9, B_hi) + min(HH10, B_lo))
        if Pcap >= aq:
            return True
    return False


def bounds_at_rho_ind(n, m, rho):
    """Slow independent exact N[rho] directly from definitions (all allocations)."""
    caps = AAF.caps_ind(m, rho)
    n9 = n[9]
    rstar = m - 1 - rho
    A_lo = caps['LL_lo']
    A_hi = caps['LL_hi']
    B_lo = caps['HH10_H'] + caps['HH10_L'] + caps['HH10_0']
    B_hi = caps['HH_high']
    best = -1
    for hs in itertools.product(*[range(n[u] + 1) for u in range(2, 9)]):
        s = sum(hs)
        h9 = rho - s
        if h9 < 0 or h9 > n9:
            continue
        hd = {1: 0, 2: hs[0], 3: hs[1], 4: hs[2], 5: hs[3],
              6: hs[4], 7: hs[5], 8: hs[6], 9: h9}
        l, LL8, LL9, LH9, HH9, HH10 = AAF.components(n, hd)
        val = (min(LL8, A_hi) + min(LL9, A_lo) + LH9
               + min(HH9, B_hi) + min(HH10, B_lo))
        if val > best:
            best = val
    return best


def main():
    t0 = time.time()
    # ---- Step 1: independent scan ----
    cnt_ind, hits_ind = scan_ind(Q, D)
    t1 = time.time()
    cnt_m2, hits_m2 = sph.partition_hits(Q, D)
    assert cnt_ind == cnt_m2 == 14008, (cnt_ind, cnt_m2)
    assert len(hits_ind) == len(hits_m2), (len(hits_ind), len(hits_m2))
    def canon(h):
        return (h['q'], h['Delta'], tuple(sorted(h['lam'].items())) if isinstance(h['lam'], dict) else h['lam'],
                h['h'], h['n'], h['alpha_q'], h['m'], h['e'], h['D'],
                h['B0'], h['Binf'], h['Ppos'], h['Pany'], h['A'], h['B'],
                tuple(h['rho']), h['prof_p1'])
    c_ind = Counter(canon(h) for h in hits_ind)
    c_m2 = Counter(canon(h) for h in hits_m2)
    assert c_ind == c_m2, "independent scan hit multiset differs from m2"
    print(f"OK step1: independent scan matches m2: partitions={cnt_ind}, hits={len(hits_ind)} "
          f"({t1-t0:.1f}s scan_ind, {time.time()-t1:.1f}s m2 scan)", flush=True)

    # ---- Load cache and precompute per-hit data ----
    cache = {}
    for line in open(os.path.join(M2, 'bounds_cache_delta43.jsonl')):
        r = json.loads(line)
        cache[(tuple(r['n']), r['m'])] = r['bounds']
    assert len(cache) == 22192, len(cache)
    summary = json.load(open(os.path.join(M2, 'certs', 'delta43_presat_summary.json')))
    alive_m2 = pickle.load(open(os.path.join(M2, 'work', 'delta43_afterAK.pkl'), 'rb'))
    alive_set_m2 = set(map(tuple, alive_m2))
    assert len(alive_m2) == len(alive_set_m2) == 152280

    # Precompute hit-level fields
    hit_data = []
    for h in hits_m2:
        nfull = m2_pb.level_counts(h['lam'], h['alpha_q'])
        nvec = tuple(nfull[u] for u in range(1, 10))
        n = {u: nfull[u] for u in range(1, 10)}
        b = cache[(nvec, h['m'])]
        lam = h['lam']
        S = S_from_lam(lam, 9)
        # verify S matches m2 level sizes
        assert tuple(S) == tuple(m2_kdc.level_sizes_from_lam(lam, 9))
        hit_data.append(dict(n=n, nvec=nvec, m=h['m'], aq=h['alpha_q'], b=b,
                             lo=h['rho'][0], hi=h['rho'][1], S=S, h=h))

    # ---- Step 2: full classification ----
    t2 = time.time()
    B = K = A = alive = calls = 0
    alive_list = []
    kdc_m2_checked = 0
    kdc_m2_diffs = 0
    rng = random.Random(430043)
    sample_for_m2_kdc = set(rng.sample(range(len(alive_m2)), 2000))
    alive_index = 0
    for idx, hd in enumerate(hit_data):
        aq = hd['aq']; m = hd['m']; n = hd['n']; b = hd['b']; S = hd['S']
        for rho in range(hd['lo'], hd['hi'] + 1):
            calls += 1
            if b[rho] < aq:
                B += 1
                continue
            if kdc_kill_S_ind(S, m, rho):
                K += 1
                continue
            if has_alloc_ind(n, m, rho, aq):
                alive += 1
                alive_list.append((idx, rho))
                if alive_index in sample_for_m2_kdc:
                    kdc_m2_checked += 1
                    # m2 says no kill for alive call
                    if m2_kdc.kdc_kill(S, 9, m, rho):
                        kdc_m2_diffs += 1
                alive_index += 1
            else:
                A += 1
    assert kdc_m2_diffs == 0
    print(f"step2 classification: calls={calls} B={B} K={K} A={A} residual={alive} "
          f"time={time.time()-t2:.1f}s", flush=True)
    assert (calls, B, K, A, alive) == (625495, 368680, 96519, 8016, 152280)
    assert alive_list == [tuple(x) for x in alive_m2], "residual (idx,rho) list differs"
    print("OK step2: counts and residual list match m2 exactly", flush=True)

    # ---- Step 3: independent bound checks on sample ----
    t3 = time.time()
    keys = sorted(cache.keys())
    rng2 = random.Random(43)
    sample_keys = rng2.sample(keys, 300)
    max_rho_checked = 0
    for nvec, m in sample_keys:
        n = {u: nvec[u - 1] for u in range(1, 10)}
        for rho in range(0, min(m - 1, 6)):
            bi = bounds_at_rho_ind(n, m, rho)
            if bi != cache[(nvec, m)][rho]:
                raise AssertionError(("cache bound mismatch", nvec, m, rho, bi, cache[(nvec, m)][rho]))
            max_rho_checked += 1
    print(f"OK step3: independent N[rho] equals saved cache on {len(sample_keys)} groups / "
          f"{max_rho_checked} (group,rho) values ({time.time()-t3:.1f}s)", flush=True)

    out = dict(Delta=D, partitions=cnt_ind, hits=len(hits_ind), calls=calls,
               B=B, K=K, A=A, residual=alive,
               residual_list_sha256=__import__('hashlib').sha256(
                   repr(alive_list).encode()).hexdigest(),
               bound_sample_groups=len(sample_keys), bound_sample_values=max_rho_checked,
               m2_kdc_sample_checked=kdc_m2_checked,
               elapsed_seconds=round(time.time() - t0, 1),
               status="INDEPENDENT DELTA43 PRESAT AUDIT PASSED")
    json.dump(out, open(os.path.join(HERE, 'audit_delta43_presat_summary.json'), 'w'),
              indent=1, sort_keys=True)
    print(out['status'], f"elapsed={out['elapsed_seconds']}s")


if __name__ == '__main__':
    main()
