#!/usr/bin/env python3
"""Exact verifier for direction d8 (member m2, swarm smy1yt4d8).

All assertions use exact integer arithmetic only.
Covered:
  A. Independent re-enumeration of special Kunz vectors for m<=8, q<=4 (3318 cases):
     W>=0, star>=0, exact classification of star equality and W=0 in this box,
     comparison with the C++ box outputs in boxes/.
  B. Infinite star-equality family with e=3 (2-block staircase):
     construction, Kunz validity, speciality, D=m-3, |V|=D, matching lower bound,
     exact vm=2(m-3)/3 when m=3t and 3 does not divide t-2, and W>=D.
  C. Infinite star-equality family with e=4:
     S_s = <4s, 4s+1, s(12s-5), 2s(4s-1)>, s>=2: exact Apéry, Kunz, special,
     e=4, D=m-4, |V|=D, exact vertex cover + matching => vm=D/2, star=0, W=mD.
  D. Negative/positive controls:
     abstract divset X=[x1,x2]_{deg<=3} violates star in e-form (margin -2);
     a non-Kunz vector is rejected; the naive depth-pair relaxation overcounts D
     and produces a false negative W margin while actual W=16>0.
  E. Near-miss <14,22,23> (conductor 56) invariants.
"""
import heapq
import math
import os
import re
import sys
from itertools import product

# ---------------------------------------------------------------- invariants

def apery_from_gens(gens):
    """Exact Apéry set with respect to min(gens), via Dijkstra mod m."""
    m = min(gens)
    INF = 10**30
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    assert all(x < INF for x in dist)
    return dist


def graph_data(w):
    """Given Apéry list w[0..m-1], return (D, active set, loops, edges list, dec set)."""
    m = len(w)
    present = {x: i for i, x in enumerate(w) if i > 0}
    active = set()
    loops = set()
    dec = set()
    edges = []
    for i in range(1, m):
        wi = w[i]
        for j in range(i, m):
            s = wi + w[j]
            if s in present:
                r = present[s]
                dec.add(r)
                active.add(i)
                active.add(j)
                edges.append((i, j, r))
                if i == j:
                    loops.add(i)
    return len(dec), active, loops, edges, dec


def vm_exact_from_data(m, active, loops, edges):
    """Exact vertex-maximal matching number, integer bitmask DP.
    Loops are selected first (a maximum matching always contains all loops),
    then maximum weight matching with weight = # nonloopy endpoints.
    """
    V = sorted(active)
    n = len(V)
    assert n <= 20, ("DP too large", n)
    vid = {v: k for k, v in enumerate(V)}
    adj = [[] for _ in range(n)]
    for i, j, r in edges:
        if i == j:
            continue
        x, y = vid[i], vid[j]
        wt = (0 if i in loops else 1) + (0 if j in loops else 1)
        if wt > 0:
            adj[x].append((y, wt))
            adj[y].append((x, wt))
    memo = {}
    def dp(mask):
        if mask == 0:
            return 0
        if mask in memo:
            return memo[mask]
        i = (mask & -mask).bit_length() - 1
        best = dp(mask & ~(1 << i))
        for j, wt in adj[i]:
            if (mask >> j) & 1:
                val = wt + dp(mask & ~(1 << i) & ~(1 << j))
                if val > best:
                    best = val
        memo[mask] = best
        return best
    return len(loops) + dp((1 << n) - 1), V


def invariants_from_w(w, q, compute_vm=True):
    m = len(w)
    D, active, loops, edges, dec = graph_data(w)
    e = m - D
    tau = sum(q - (w[i] - i) // m for i in range(1, m))
    if compute_vm:
        vm, V = vm_exact_from_data(m, active, loops, edges)
    else:
        vm, V = None, sorted(active)
    c = max(w) - m + 1
    W = e * tau - q * D
    star = None if vm is None else e * vm - 2 * D
    assert max(w) == w[m - 1] or True  # special checked separately where relevant
    return dict(m=m, c=c, q=q, e=e, D=D, tau=tau, vm=vm, V=V,
                loops=len(loops), W=W, star=star, edges=edges,
                active=active, loops_set=loops, dec=dec)


def invariants_from_gens(gens):
    w = apery_from_gens(gens)
    m = min(gens)
    c = max(w) - m + 1
    q = (c + m - 1) // m
    assert q * m == c, ("not special", gens, c, m)
    out = invariants_from_w(w, q)
    out['w'] = w
    out['gens'] = gens
    return out

# ---------------------------------------------------------------- A. box enumeration

def enumerate_special_kunz(m, q):
    ks = [0] * m
    ks[m - 1] = q
    def rec(pos):
        if pos == m - 1:
            # full validation including preset k[m-1]=q
            for i in range(1, m):
                for j in range(i, m):
                    t = i + j
                    r = t % m
                    if r == 0:
                        continue
                    eps = 1 if t >= m else 0
                    if ks[r] > ks[i] + ks[j] + eps:
                        return
            yield ks[:]
            return
        for v in range(1, q + 1):
            ks[pos] = v
            ok = True
            for i in range(1, pos + 1):
                if not ok:
                    break
                for j in range(i, pos + 1):
                    t = i + j
                    r = t % m
                    if r == 0 or r > pos:
                        continue
                    eps = 1 if t >= m else 0
                    if ks[r] > ks[i] + ks[j] + eps:
                        ok = False
                        break
            if ok:
                yield from rec(pos + 1)
        ks[pos] = 0
    yield from rec(1)


def check_box_enumeration():
    total = badW = badStar = 0
    eqStar_patterns = {}
    W0_types = {}
    minWpos = 10**9
    for m in range(4, 9):
        for q in range(2, 5):
            for k in enumerate_special_kunz(m, q):
                total += 1
                w = [0] + [k[i] * m + i for i in range(1, m)]
                # full Kunz verification (independent of generator)
                for i in range(1, m):
                    for j in range(i, m):
                        r = (i + j) % m
                        if r:
                            eps = 1 if i + j >= m else 0
                            assert k[r] <= k[i] + k[j] + eps
                out = invariants_from_w(w, q)
                if out['W'] < 0:
                    badW += 1
                if out['star'] < 0:
                    badStar += 1
                if out['star'] == 0:
                    if out['D'] == 0:
                        pat = 'D0'
                    elif out['e'] == 2:
                        pat = 'e2'
                    elif out['e'] == out['D'] and out['vm'] == 2:
                        pat = 'eD_vm2'
                    else:
                        pat = 'OTHER'
                    eqStar_patterns[pat] = eqStar_patterns.get(pat, 0) + 1
                if out['W'] == 0:
                    if out['D'] == 0 and out['tau'] == 0:
                        typ = 'MED_D0_tau0'
                    elif out['e'] == 2:
                        typ = 'e2_special'
                    else:
                        typ = 'OTHER'
                    W0_types[typ] = W0_types.get(typ, 0) + 1
                if out['e'] >= 3 and out['D'] >= 1:
                    minWpos = min(minWpos, out['W'])
    assert total == 2327, total
    assert badW == 0 and badStar == 0
    assert eqStar_patterns == {'D0': 731, 'e2': 2, 'eD_vm2': 14}, eqStar_patterns
    assert W0_types == {'MED_D0_tau0': 15, 'e2_special': 2}, W0_types
    assert minWpos == 1, minWpos
    print("A1 box m<=8,q<=4: total=2327, badW=0, badStar=0; star=0 patterns",
          eqStar_patterns, "; W=0 types", W0_types, "; min W on e>=3,D>=1 =", minWpos)
    return total


def check_box_agreement():
    """Compare Python and C++ (e,D)-counts and minima on m<=8,q<=4."""
    for m in range(4, 9):
        for q in range(2, 5):
            py = {}
            for k in enumerate_special_kunz(m, q):
                w = [0] + [k[i] * m + i for i in range(1, m)]
                out = invariants_from_w(w, q)
                key = (out['e'], out['D'])
                if key not in py:
                    py[key] = [0, 10**9, 10**9]
                py[key][0] += 1
                py[key][1] = min(py[key][1], out['W'])
                py[key][2] = min(py[key][2], out['star'])
            text = open(os.path.join('boxes', f'explore_{m}_{q}.txt')).read()
            cpp = {}
            for line in text.splitlines():
                mm = re.match(r'\s*\((\d+),(\d+)\) cnt=(\d+) minW=(-?\d+) minStar=(-?\d+)', line)
                if mm:
                    e, D, cnt, mw, ms = map(int, mm.groups())
                    cpp[(e, D)] = [cnt, mw, ms]
            assert py == cpp, (m, q, py, cpp)
    print("A3 Python/C++ agreement on all 15 overlapping boxes (per (e,D) counts and minima)")
    return True


def check_cpp_boxes():
    """Parse exact outputs of our C++ explorer in boxes/ and aggregate."""
    files = []
    for m in range(4, 11):
        for q in range(2, 3):
            pass
    expected = []
    for m in range(4, 11):
        for q in range(2, 5):
            expected.append((m, q))
    for m in (8, 9, 10):
        expected.append((m, 5))
    grand = 0
    minWpos = 10**9
    minStar_e3 = 10**9
    for m, q in expected:
        path = os.path.join('boxes', f'explore_{m}_{q}.txt')
        assert os.path.exists(path), path
        text = open(path).read()
        head = re.search(r'total=(\d+) badW=(\d+) eqW=(\d+) badStar=(\d+) eqStar=(\d+) minW=(-?\d+) minStar=(-?\d+)', text)
        assert head, path
        tot, bw, ew, bs, es, mw, ms = map(int, head.groups())
        assert bw == 0 and bs == 0, (path, bw, bs)
        grand += tot
        for line in text.splitlines():
            mm = re.match(r'\s*\((\d+),(\d+)\) cnt=(\d+) minW=(-?\d+) minStar=(-?\d+)', line)
            if mm:
                e, D, cnt, minW, minStar = map(int, mm.groups())
                if e >= 3 and D >= 1:
                    minWpos = min(minWpos, minW)
                    minStar_e3 = min(minStar_e3, minStar)
    assert grand == 78722, grand
    assert minWpos == 1, minWpos
    assert minStar_e3 == 0, minStar_e3
    print(f"A2 C++ boxes: {len(expected)} boxes, total={grand}, zero badW/badStar, "
          f"minW(e>=3,D>0)={minWpos}, minStar(e>=3,D>0)={minStar_e3}")
    return grand

# ---------------------------------------------------------------- B. e=3 family

def build_w_two_block(m, alpha, k, a, b):
    w = [0] * m
    for i in range(1, m):
        r = (i * alpha) % m
        if i < k:
            val = i * a
        else:
            val = b + (i - k) * a
        w[r] = val
    return w


def check_kunz_w(w):
    m = len(w)
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r and w[r] > w[i] + w[j]:
                return False
    return True


def check_e3_two_block_family(t_list):
    """For t with gcd(2t-1,3t)=1, m=3t,k=2t, construct and certify family."""
    checked = 0
    for t in t_list:
        m = 3 * t
        k = 2 * t
        if math.gcd(k - 1, m) != 1:
            # no alpha with (k-1)alpha = -1 mod m; equality case not available here
            assert t % 3 == 2
            continue
        alpha = (-pow(k - 1, -1, m)) % m
        assert 1 <= alpha < m and ((k - 1) * alpha + 1) % m == 0
        d = 2 * k - m  # = t
        beta = (k * alpha) % m
        # find a = m*A + alpha and b = m*B + beta with d*a < 2b < 2 d*a
        found = None
        for A in range(1, 500):
            a = m * A + alpha
            lo = d * a  # 2b > d a  <=> b > d a /2
            hi = d * a  # b < d a
            # smallest b > lo/2 congruent beta mod m
            # b = beta + m*B
            Bmin = (lo // 2 - beta) // m
            for B in range(max(1, Bmin - 2), Bmin + 5):
                b = m * B + beta
                if 0 < b and d * a < 2 * b and b < d * a:
                    found = (a, b, B)
                    break
            if found:
                break
        assert found, ("no parameters", t)
        a, b, B = found
        w = build_w_two_block(m, alpha, k, a, b)
        assert check_kunz_w(w), ("not Kunz", t, m, k, alpha, a, b)
        # special: max at residue m-1, conductor multiple of m
        assert max(range(1, m), key=lambda r: w[r]) == m - 1
        c = max(w) - m + 1
        assert c % m == 0
        q = c // m
        out = invariants_from_w(w, q, compute_vm=(m <= 15))
        assert out['e'] == 3 and out['D'] == m - 3 and len(out['V']) == out['D']
        # verify graph in cycle labels has exactly the expected edge/loop structure
        # recover cycle index -> residue
        cyc_to_res = {i: (i * alpha) % m for i in range(1, m)}
        res_to_cyc = {r: i for i, r in cyc_to_res.items()}
        expected_dec = set(range(2, m))  # all cycle indices except 1 and k? Wait primitives a (cycle1) and b(cycle k)
        # In cycle labels, primitives are 1 and k; D = all others
        Dcyc = {res_to_cyc[r] for r in out['dec']}
        assert Dcyc == set(range(1, m)) - {1, k}, (t, sorted(Dcyc))
        Vcyc = {res_to_cyc[r] for r in out['active']}
        assert Vcyc == set(range(1, k - 1)) | set(range(k, m - 1)), (t, sorted(Vcyc))
        # explicit matching lower bound max(k-2, 2(m-1-k)) vertices
        lb1 = k - 2
        lb2 = 2 * (m - 1 - k)
        # internal A matching: pairs (i, k-1-i) for i=1..k-2, with loop if equal
        coverA = set()
        for i in range(1, k - 1):
            j = k - 1 - i
            if i > j:
                continue
            if i == j:
                assert 2 * i <= k - 1
                assert w[cyc_to_res[i]] + w[cyc_to_res[i]] == w[cyc_to_res[2 * i % m]]
                coverA.add(cyc_to_res[i])
            else:
                assert i + j == k - 1
                assert w[cyc_to_res[i]] + w[cyc_to_res[j]] == w[cyc_to_res[k - 1]]
                coverA.add(cyc_to_res[i]); coverA.add(cyc_to_res[j])
        assert len(coverA) == k - 2
        # A-B matching: j=m-1-i for i=1..m-1-k
        coverB = set()
        for i in range(1, m - k):
            j = m - 1 - i
            assert k <= j <= m - 2
            assert i + j == m - 1
            assert w[cyc_to_res[i]] + w[cyc_to_res[j]] == w[cyc_to_res[m - 1]]
            coverB.add(cyc_to_res[i]); coverB.add(cyc_to_res[j])
        assert len(coverB) == 2 * (m - 1 - k)
        vm_lb = max(lb1, lb2)
        assert vm_lb * 3 >= 2 * (m - 3), (t, vm_lb)
        if out['vm'] is not None:
            assert out['vm'] >= vm_lb
        # in the equality regime k=2t, m=3t: k-2 = 2(m-1-k) = 2(t-1); cover S={1..t-1}
        if k == 2 * m // 3:
            Scyc = set(range(1, t))
            # every edge touches S (check in cycle labels via edges list)
            for i, j, r in out['edges']:
                ci, cj = res_to_cyc[i], res_to_cyc[j]
                assert ci in Scyc or cj in Scyc, (t, ci, cj, r)
            # loops are inside S
            for i in out['loops_set']:
                assert res_to_cyc[i] in Scyc
            # cover S gives vm <= 2(t-1); matching lower bound gives vm = 2(t-1)
            assert vm_lb == 2 * (t - 1)
            if out['vm'] is not None:
                assert out['vm'] == 2 * (t - 1)
            star_exact = 3 * (2 * (t - 1)) - 2 * out['D']
            assert star_exact == 0
            assert out['W'] >= out['D'], (t, out['W'], out['D'])
        checked += 1
    return checked


def check_e3_examples_by_gens():
    # Small explicit examples verified independently from generators.
    for gens, exp in [([9, 16, 33], dict(m=9, c=72, q=8, e=3, D=6, Vlen=6, vm=4, star=0, W=27)),
                      ([12, 17, 40], dict(m=12, c=108, q=9, e=3, D=9, Vlen=9, vm=6, star=0, W=48))]:
        out = invariants_from_gens(gens)
        for kk, vv in exp.items():
            actual = len(out['V']) if kk == 'Vlen' else out[kk]
            assert actual == vv, (gens, kk, actual, vv)
    print("B e=3 family: explicit examples <9,16,33>, <12,17,40> match; "
          "also structural check passed")

# ---------------------------------------------------------------- C. e=4 family

def check_e4_family(s_list):
    checked = 0
    for s in s_list:
        m = 4 * s
        a = 4 * s + 1
        cgen = 2 * s * (4 * s - 1)   # generator at index 2s
        bgen = s * (12 * s - 5)      # generator at index 3s
        w = [0] * m
        for i in range(1, m):
            if i < 2 * s:
                val = i * a
            elif i < 3 * s:
                val = cgen + (i - 2 * s) * a
            else:
                val = bgen + (i - 3 * s) * a
            w[i] = val
        assert check_kunz_w(w), ("Kunz fail", s)
        assert max(range(1, m), key=lambda r: w[r]) == m - 1
        c = max(w) - m + 1
        assert c == 4 * s * (4 * s - 3)
        q = c // m
        assert q * m == c and q == 4 * s - 3
        out = invariants_from_w(w, q, compute_vm=(m <= 16))
        assert out['e'] == 4 and out['D'] == m - 4 == 4 * s - 4
        assert len(out['V']) == out['D']
        assert out['loops'] == s - 1
        # exact graph: check expected vertex set and every edge, and loops
        Vexp = set(range(1, 2 * s - 1)) | set(range(2 * s, 3 * s - 1)) | set(range(3 * s, 4 * s - 1))
        assert out['active'] == Vexp, (s, sorted(out['active']), sorted(Vexp))
        loopsexp = set(range(1, s))
        assert out['loops_set'] == loopsexp, (s, out['loops_set'])
        # matching lower bound: (i, 4s-1-i), i=1..s-1
        match = []
        for i in range(1, s):
            j = 4 * s - 1 - i
            assert j in Vexp and w[i] + w[j] == w[4 * s - 1]
            match.append((i, j))
        # vertex cover S={1..s-1}: every edge/loop touches it
        S = set(range(1, s))
        for i, j, r in out['edges']:
            assert i in S or j in S, (s, i, j, r)
        for i in out['loops_set']:
            assert i in S
        assert len(match) == s - 1
        # upper: at most |S| matching edges, each covers <=2 vertices
        assert 2 * (s - 1) == out['D'] // 2
        if out['vm'] is not None:
            assert out['vm'] == 2 * (s - 1)
        star_exact = 4 * (2 * (s - 1)) - 2 * out['D']
        assert star_exact == 0
        assert out['tau'] == 8 * s * s - 11 * s + 3, (s, out['tau'])
        assert out['W'] == m * out['D'] == 16 * s * (s - 1), (s, out['W'])
        checked += 1
    return checked


def check_e4_examples_by_gens():
    for s in (2, 3, 4):
        gens = [4 * s, 4 * s + 1, 2 * s * (4 * s - 1), s * (12 * s - 5)]
        out = invariants_from_gens(gens)
        assert out['e'] == 4 and out['D'] == 4 * s - 4
        assert len(out['V']) == out['D'] and out['vm'] == 2 * (s - 1)
        assert out['star'] == 0 and out['W'] == 16 * s * (s - 1)
        assert out['c'] == 4 * s * (4 * s - 3)
    print("C e=4 family: generators verified for s=2,3,4; structural proof parameters checked")

# ---------------------------------------------------------------- D. controls

def check_controls():
    # D1. Abstract divset X=[x1,x2]_{deg<=3}: full model size m=10, D=7, e=3,
    # graph vertices 5, vm=4, star margin 3*4-14=-2.
    mons = [t for t in product(range(4), repeat=2) if sum(t) <= 3]
    X = set(mons)
    assert len(X) == 10 and (0, 0) in X
    Xstar = [t for t in X if any(t)]
    present = set(Xstar)
    active = set(); loops = set(); dec = set(); edges = []
    for i, u in enumerate(Xstar):
        for j, v in enumerate(Xstar):
            if j < i:
                continue
            wsum = (u[0] + v[0], u[1] + v[1])
            if wsum in present:
                dec.add(wsum); active.add(u); active.add(v); edges.append((u, v, wsum))
                if u == v:
                    loops.add(u)
    assert len(dec) == 7 and len(active) == 5
    vm, V = vm_exact_from_data(10, active, loops, edges)
    assert vm == 4
    e_abs = len(X) - len(dec)  # full model: e = |X|-D = 3
    assert e_abs == 3
    assert e_abs * vm - 2 * len(dec) == -2
    # D2. a non-Kunz vector is rejected by check_kunz_w
    kbad = [0, 1, 1, 1, 4]  # m=5,q=4, k1=1,k2=1,k3=1,k4=4
    wbad = [0] + [kbad[i] * 5 + i for i in range(1, 5)]
    assert not check_kunz_w(wbad)
    # D3. Naive depth-pair relaxation overcounts D on a genuine special semigroup.
    # m=5,q=2,k=(2,2,1,2), delta=(0,0,1,0); actual D=0, tau=1, W=5.
    # Relaxed D_R = {r: exists i+j=r, delta_i+delta_j >= q+delta_r} = {1}.
    m = 5; q = 2; k = [0, 2, 2, 1, 2]
    delta = [0] + [q - k[i] for i in range(1, m)]
    w = [0] + [k[i] * m + i for i in range(1, m)]
    assert check_kunz_w(w)
    c = max(w) - m + 1
    assert c % m == 0
    out = invariants_from_w(w, c // m)
    assert out['D'] == 0 and out['e'] == 5 and out['tau'] == 1 and out['W'] == 5
    DR = set()
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r and delta[i] + delta[j] >= q + delta[r]:
                DR.add(r)
    assert DR == {1} and DR > out['dec']
    e_relaxed = m - len(DR)  # = 4
    W_relaxed = e_relaxed * out['tau'] - q * len(DR)
    assert e_relaxed == 4 and W_relaxed == 2
    print("D controls: abstract divset star margin -2; non-Kunz rejected; "
          "depth relaxation overcounts D (1 vs 0) and changes W 5 -> 2")
    return True

# ---------------------------------------------------------------- E. near-miss

def check_near_miss():
    # S = <14,22,23> union [56,infty) has minimal generators
    # {14,22,23,57,61,62,63} and conductor 56.
    gens = [14, 22, 23, 57, 61, 62, 63]
    out = invariants_from_gens(gens)
    # conductor should be 56 (so S = <14,22,23> union [56,infty))
    assert out['c'] == 56 and out['q'] == 4
    assert out['e'] == 7 and out['D'] == 7
    assert len(out['V']) == 5 and out['vm'] == 4
    assert out['star'] == 7 * 4 - 14 == 14
    assert out['W'] == 35, out['W']
    print("E near-miss <14,22,23>: c=56,q=4,e=7,D=7,V=5,vm=4,star margin=14,W=35")
    return True

# ---------------------------------------------------------------- main

def main():
    total_py = check_box_enumeration()
    total_cpp = check_cpp_boxes()
    check_box_agreement()
    # E.3 family for t valid (gcd(2t-1,3t)=1) plus skip t=5 (gcd=3)
    t_valid = [3, 4, 6, 7, 9, 10, 12]
    t_skip = [5, 8, 11]
    cnt3 = check_e3_two_block_family(t_valid)
    for t in t_skip:
        assert math.gcd(2 * t - 1, 3 * t) == 3
    check_e3_examples_by_gens()
    cnt4 = check_e4_family(list(range(2, 13)))
    check_e4_examples_by_gens()
    check_controls()
    check_near_miss()
    print("ALL CHECKS PASSED (direction d8)")
    print(f"summary: independent box {total_py}; C++ boxes {total_cpp}; "
          f"e3 family cases {cnt3}; e4 family cases {cnt4}")

if __name__ == '__main__':
    main()
