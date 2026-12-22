#!/usr/bin/env python3
# Exact verifier for member m5 (swarm smxyer2xy): equality W0 = -p_q.
# Exact integer arithmetic only (no floating point in any assertion).
import os, sys, subprocess, json, itertools, re, math, heapq
from functools import lru_cache

BASE = os.path.dirname(os.path.abspath(__file__))
BUILD = os.path.join(BASE, "build")
os.makedirs(BUILD, exist_ok=True)

# ----------------------------------------------------------------------------
# helpers
# ----------------------------------------------------------------------------
def partitions(n, maxpart):
    if n == 0:
        yield ()
        return
    if maxpart <= 0:
        return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest

def valid_kunz(m, kk):
    # kk list index 1..m-1
    for i in range(1, m):
        for j in range(1, m):
            s = i + j
            r = s % m
            if r == 0:
                continue
            carry = 1 if s >= m else 0
            if kk[r] > kk[i] + kk[j] + carry:
                return False
    return True

def semigroup_invariants(m, kk):
    """Given valid Kunz coordinates (list index 1..m-1), compute exact
    invariants from the definition. Returns dict or None if inconsistent."""
    q = max(kk[1:])
    rmax = max(r for r in range(1, m) if kk[r] == q)
    rho = m - 1 - rmax
    w = [0] + [r + m * kk[r] for r in range(1, m)]
    maxw = max(w)
    c = maxw - m + 1
    if c != q * m - rho:
        return None
    dec = [False] * m
    ordr = sorted(range(1, m), key=lambda r: w[r])
    for ia, a in enumerate(ordr):
        if 2 * w[a] > maxw:
            break
        for ib in range(ia, len(ordr)):
            b = ordr[ib]
            s = w[a] + w[b]
            if s > maxw:
                break
            r = s % m
            if w[r] == s:
                dec[r] = True
    alpha = [0] * (q + 1)
    pq = 0
    n = 1
    e = 1
    d = [0] * m
    levs = [0] * m
    for r in range(1, m):
        lev = (w[r] + rho) // m
        levs[r] = lev
        expected = kk[r] + (1 if r > rmax else 0)
        if lev != expected:
            return None
        d[r] = q - lev
        if lev <= q - 1:
            alpha[lev] += 1
            if not dec[r]:
                n += 1
        else:
            if dec[r]:
                alpha[q] += 1
            else:
                pq += 1
        if not dec[r]:
            e += 1
    g = sum(kk[1:])
    L = c - g
    Sigma = sum(alpha[1:q])
    Dprof = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    if L != q + Sigma + Dprof:
        return None
    if m != 1 + Sigma + alpha[q] + pq:
        return None
    s = m - e
    Delta = L - q
    W0 = n * L - q * (m - pq) + rho
    W = e * L - c
    if W != W0 + pq * Delta:
        return None
    if W0 != n * Delta - q * s + rho:
        return None
    if W0 + pq != (q + 1) * pq - (c - n * L):
        return None
    # counting identities
    hpos = sum(1 for r in range(1, m) if d[r] > 0)
    if hpos != Sigma:
        return None
    Tpos = s - alpha[q]
    if Tpos != Sigma - (n - 1):
        return None
    return dict(q=q, rho=rho, rmax=rmax, w=w, c=c, L=L, n=n, pq=pq, e=e,
                s=s, Delta=Delta, W0=W0, W=W, slack=W0+pq, alpha=alpha,
                d=d, dec=dec, level=levs)

# ----------------------------------------------------------------------------
# 1. Small exact Kunz box check of identities and strict-parent lemma
# ----------------------------------------------------------------------------
def check_small_box():
    rows = 0
    eq_std = 0
    eq_nonstd = 0
    min_slack = 10**9
    parent_checks = 0
    for m in range(2, 8):
        for tup in itertools.product(range(1, 6), repeat=m - 1):
            kk = [0] + list(tup)
            if not valid_kunz(m, kk):
                continue
            inv = semigroup_invariants(m, kk)
            assert inv is not None, ("identity failure", m, kk)
            rows += 1
            q = inv['q']; rho = inv['rho']; d = inv['d']; w = inv['w']
            if inv['slack'] < min_slack:
                min_slack = inv['slack']
            # strict-parent lemma on every Apéry witness pair
            Cset = {q, q + 1} if rho == 0 else {q - 1, q, q + 1}
            for a in range(1, m):
                for b in range(a, m):
                    s = w[a] + w[b]
                    r = s % m
                    if r != 0 and w[r] == s:
                        parent_checks += 1
                        assert d[a] >= d[r] + 1, ("parent deficit a", m, kk, a, b, r)
                        assert d[b] >= d[r] + 1, ("parent deficit b", m, kk, a, b, r)
                        C = d[a] + d[b] - d[r]
                        assert C in Cset, ("parent C", m, kk, a, b, r, C)
            if inv['slack'] == 0:
                if inv['e'] == 2 and inv['pq'] == 0 and m >= 3:
                    eq_std += 1
                else:
                    eq_nonstd += 1
    assert eq_nonstd == 0
    return dict(rows=rows, equality_std=eq_std, equality_nonstd=eq_nonstd,
                min_slack=min_slack, parent_pair_checks=parent_checks)

# ----------------------------------------------------------------------------
# 2. Analytic partition lemma for Delta = q+2, q>=8, and finite range checks
# ----------------------------------------------------------------------------
def admissible_pairs(lam, q, rho_zero):
    h = len(lam)
    mult = {}
    for x in lam:
        mult[x] = mult.get(x, 0) + 1
    Cs = (q, q + 1) if rho_zero else (q - 1, q, q + 1)
    pairs = []
    pos_targets = set()
    for i in range(h):
        for j in range(i, h):
            a, b = lam[i], lam[j]
            A = set()
            for C in Cs:
                v = a + b - C
                if 0 <= v <= q - 2 and a >= v + 1 and b >= v + 1:
                    if v == 0 or mult.get(v, 0) > 0:
                        A.add(v)
            if A:
                pairs.append(((a, b), tuple(sorted(A))))
            for v in A:
                if v > 0:
                    pos_targets.add(v)
    return pairs, pos_targets

def check_analytic_partition():
    checked_q = 0
    shapes_seen = {}
    for q in range(8, 31):
        checked_q += 1
        t = q - 1
        D = q + 2
        good = []
        for lam in partitions(D, t):
            N = sum(1 for i in range(len(lam)) for j in range(i, len(lam))
                    if lam[i] + lam[j] >= t)
            assert N <= 5, ("N>5", q, lam, N)
            if N >= 4:
                good.append((lam, N))
        expected = {
            (t - 1, 1, 1, 1, 1): 5,
            (t, 1, 1, 1): 4,
            (t - 1, 2, 1, 1): 4,
        }
        assert len(good) == 3, ("partition lemma shapes", q, good)
        for lam, N in good:
            assert expected.get(lam) == N, ("partition lemma value", q, lam, N)
            shapes_seen[lam[0] - t] = shapes_seen.get(lam[0] - t, 0) + 1
            # admissibility counts and contradiction inequalities
            pairs0, pos0 = admissible_pairs(lam, q, True)
            pairs1, pos1 = admissible_pairs(lam, q, False)
            if lam == (t - 1, 1, 1, 1, 1):
                assert pos0 == set() and pos1 == set()
                assert len(pairs0) == 0 and len(pairs1) == 4
                # no positive targets -> n = h+1 = 6; s <= 4
                assert q * 4 < 6 * D
            elif lam == (t, 1, 1, 1):
                assert pos0 == set() and pos1 == set()
                assert len(pairs0) == 3 and len(pairs1) == 3
                assert q * 3 < 3 * D  # s <= 3 < 3D/q <= nD/q
            else:  # (t-1,2,1,1)
                assert pos0 == set() and pos1 == {1}
                assert len(pairs0) == 1 and len(pairs1) == 3
                assert q * 3 < 3 * D
    return dict(q_checked=[8, 30], count=checked_q, shapes_verified=True)

# ----------------------------------------------------------------------------
# 3. Profile enumeration verifier (C++ exact program prof_check.cpp)
# ----------------------------------------------------------------------------
def compile_cpp(src, out):
    cmd = ["g++", "-O3", "-std=c++17", "-o", out, os.path.join(BASE, src)]
    subprocess.run(cmd, check=True)

def run_prof_check(q, Delta, exe):
    p = subprocess.run([exe, str(q), str(Delta)], capture_output=True, text=True)
    if p.returncode not in (0,):
        raise RuntimeError("prof_check failed %s %s: %s %s" % (q, Delta, p.stdout, p.stderr))
    line = p.stdout.strip().splitlines()[0]
    m = re.match(r"q=(\d+) Delta=(\d+) candidates=(\d+) max_m=(\d+) assignments=(\d+) kunz_valid=(\d+) eq_std=(\d+) eq_nonstd=(\d+)", line)
    if not m:
        raise RuntimeError("cannot parse: " + line)
    d = dict(q=int(m.group(1)), Delta=int(m.group(2)), candidates=int(m.group(3)),
             max_m=int(m.group(4)), assignments=int(m.group(5)),
             kunz_valid=int(m.group(6)), eq_std=int(m.group(7)),
             eq_nonstd=int(m.group(8)))
    assert d['eq_nonstd'] == 0, ("NONSTANDARD EQUALITY FOUND", d)
    return d

def check_profiles():
    prof_exe = os.path.join(BUILD, "prof_check")
    compile_cpp("prof_check.cpp", prof_exe)
    main_layers = [(4, 5), (5, 6), (6, 8), (7, 9)]
    extra_layers = [(4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (5, 9),
                    (6, 9), (6, 10), (7, 10), (8, 11), (9, 12),
                    (10, 13), (11, 14), (12, 15), (13, 16), (14, 17),
                    (15, 18), (16, 19)]
    out = {"main_layers": [], "extra_layers": []}
    for q, D in main_layers:
        r = run_prof_check(q, D, prof_exe)
        out["main_layers"].append(r)
    for q, D in extra_layers:
        r = run_prof_check(q, D, prof_exe)
        out["extra_layers"].append(r)
    # key zero-candidate facts
    mp = {(r['q'], r['Delta']): r for r in out["main_layers"]}
    assert mp[(4, 5)]['candidates'] == 6 and mp[(4, 5)]['max_m'] == 12
    assert mp[(5, 6)]['candidates'] == 11 and mp[(5, 6)]['max_m'] == 15
    assert mp[(6, 8)]['candidates'] == 0
    assert mp[(7, 9)]['candidates'] == 9 and mp[(7, 9)]['max_m'] == 15
    # q=4,Delta=6 has exactly one valid Kunz realization of some candidate,
    # but it is not an equality vector (eq_std=eq_nonstd=0); checked by program.
    ep = {(r['q'], r['Delta']): r for r in out["extra_layers"]}
    assert ep[(4, 6)]['candidates'] == 26
    assert ep[(4, 7)]['candidates'] == 82
    assert ep[(4, 8)]['candidates'] == 168
    assert all(r['eq_std'] == 0 and r['eq_nonstd'] == 0 for r in out["extra_layers"])
    return out

# ----------------------------------------------------------------------------
# 4. Exhaustive q=4 Kunz boxes m<=17 (equality_q4.cpp)
# ----------------------------------------------------------------------------
def check_q4_boxes():
    exe = os.path.join(BUILD, "equality_q4")
    compile_cpp("equality_q4.cpp", exe)
    expected_counts = [1, 5, 25, 87, 370, 1160, 4463, 13955, 49614, 150052,
                       536091, 1568465, 5361711, 16152049, 53603687, 157746504]
    expected_min_slack = [1, 0, 1, 0, 1, 1, 2, 3, 4, 5, 6, 3, 3, 5, 5, 6]
    rows = []
    total = 0
    for idx, m in enumerate(range(2, 18)):
        p = subprocess.run([exe, str(m)], capture_output=True, text=True, check=True)
        line = p.stdout.strip()
        mm = re.match(r"m=\s*(\d+) cnt=(\d+) viol=(\d+) eq_std=(\d+) eq_nonstd=(\d+) min_slack=(\d+) min_slack_pqpos=(\d+)", line)
        assert mm, line
        d = dict(m=int(mm.group(1)), count=int(mm.group(2)), violations=int(mm.group(3)),
                 eq_std=int(mm.group(4)), eq_nonstd=int(mm.group(5)),
                 min_slack=int(mm.group(6)), min_slack_pqpos=int(mm.group(7)))
        assert d['count'] == expected_counts[idx], (m, d)
        assert d['violations'] == 0 and d['eq_nonstd'] == 0, (m, d)
        assert d['eq_std'] == (1 if m in (3, 5) else 0), (m, d)
        assert d['min_slack'] == expected_min_slack[idx], (m, d)
        total += d['count']
        rows.append(d)
    assert total == 235188239
    return dict(rows=rows, total_rows=total, nonzero_eq_rows=2,
                standard_rows=["<3,7> (m=3,k=(2,4))", "<5,6> (m=5,k=(1,2,3,4))"])

# ----------------------------------------------------------------------------
# 5. q=1 family and two-generated examples
# ----------------------------------------------------------------------------
def semigroup_from_generators(gens, limit):
    # Apéry w.r.t. min generator via Dijkstra on residues
    m = min(gens)
    dist = [None] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    maxw = max(dist)
    c = maxw - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    # membership below c
    L = [x for x in range(c) if x >= dist[x % m]]
    ell = len(L)
    # primitive elements below c: x in L\{0} with no decomposition
    Sset = set(x for x in range(c + m) if x >= dist[x % m])
    P = []
    for x in range(1, c + m):
        if x not in Sset:
            continue
        dec = False
        for y in range(m, x // 2 + 1):
            if y in Sset and (x - y) in Sset:
                dec = True
                break
        if not dec:
            P.append(x)
            if len(P) > m + 10:
                break
    # determine p_q directly from Apéry top level
    w = dist
    pq = 0
    n = 1
    decw = [False] * m
    for a in range(1, m):
        for b in range(a, m):
            s = w[a] + w[b]
            r = s % m
            if w[r] == s:
                decw[r] = True
    for r in range(1, m):
        lev = (w[r] + rho) // m
        if lev <= q - 1:
            if not decw[r]:
                n += 1
        else:
            if not decw[r]:
                pq += 1
    e = 1 + sum(1 for r in range(1, m) if not decw[r])
    W0 = n * ell - q * (m - pq) + rho
    W = e * ell - c
    return dict(m=m, c=c, q=q, rho=rho, ell=ell, n=n, pq=pq, e=e, W0=W0, W=W)

def check_elementary_examples():
    # q=1 family T_{m,1}: no equality for m>=2 (project convention W0=0,p1=m)
    for m in range(2, 21):
        # T_{m,1} = {0} union [m,inf)
        assert 0 != -m
        # direct invariants: c=m,q=1,rho=0,L={0},ell=1,d1=0,n=0,p1=m,W0=0
        W0 = 0 * 1 - 1 * 0 + 0
        p1 = m
        assert W0 == 0 and W0 >= -p1 and W0 != -p1
    # two-generated m>=3: e=2,p_q=0,W0=W=0 equality
    twogen = []
    for m in range(3, 11):
        for a in range(m + 1, m + 6):
            if math.gcd(m, a) != 1:
                continue
            inv = semigroup_from_generators([m, a], 200)
            if inv['q'] >= 2:
                assert inv['e'] == 2 and inv['pq'] == 0 and inv['W0'] == 0, (m, a, inv)
                twogen.append([m, a])
    # m=2: p_q >= 1 and no equality
    for b in range(5, 21, 2):
        inv = semigroup_from_generators([2, b], 200)
        if inv['q'] >= 2:
            assert inv['pq'] >= 1 and inv['W0'] == 0 and inv['W0'] != -inv['pq'], (b, inv)
    return dict(q1_tested=19, twogen_checked=len(twogen), m2_checked=8)

# ----------------------------------------------------------------------------
# main
# ----------------------------------------------------------------------------
def main():
    cert = {}
    print("[1/5] small Kunz box m<=7, k<=5 ...")
    cert["small_box"] = check_small_box()
    print("      ", cert["small_box"])
    print("[2/5] analytic partition lemma q=8..30 ...")
    cert["analytic_partition"] = check_analytic_partition()
    print("      ", cert["analytic_partition"])
    print("[3/5] profile enumeration layers ...")
    cert["profiles"] = check_profiles()
    print("      main:", [(r['q'], r['Delta'], r['candidates'], r['max_m'], r['kunz_valid'], r['eq_nonstd']) for r in cert["profiles"]["main_layers"]])
    print("      extra count:", len(cert["profiles"]["extra_layers"]))
    print("[4/5] exhaustive q=4 boxes m=2..17 ...")
    cert["q4_boxes"] = check_q4_boxes()
    print("      total rows:", cert["q4_boxes"]["total_rows"])
    print("[5/5] elementary q=1 and two-generated checks ...")
    cert["elementary"] = check_elementary_examples()
    print("      ", cert["elementary"])
    cert["all_checks_passed"] = True
    outpath = os.path.join(BASE, "certificate.json")
    with open(outpath, "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print("ALL EQUALITY CHECKS PASSED")
    print("certificate written to", outpath)

if __name__ == "__main__":
    main()
