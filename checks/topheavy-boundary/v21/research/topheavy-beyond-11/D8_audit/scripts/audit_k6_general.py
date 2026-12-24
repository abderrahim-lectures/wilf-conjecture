#!/usr/bin/env python3
"""D8 independent audit of D2's K=6 general-K package (K6_general).

Fresh implementation from saved raw data and definitions (exact integers /
SHA-256 only; no floating point):
  * static: source CHAs, fresh -O2 rebuilds byte-identical to package
    binaries enum_abstract_stream / analyze_k / search_k6_gen;
  * stream k6_stream.txt: SHA b7bca1..., 12,510 SOL lines all satisfying the
    exact auxiliary constraints, 61 SIG lines, independent tuple/signature
    aggregation matches k6_all_tuples/k6_signatures_all, classification
    27 forced-both + 34 nonforced;
  * forced-both structural exclusion: 26 killed by bound A and boundary
    (3,19,56) killed by the exact D3 bound for every rho in 0..10;
  * nonforced reduction from tuples: raw 433 / 34 -> D3gen 433 -> range 272
    / 28; independent construction of cases/allowed bytes matches saved
    files/SHAs (p4=0, dmax {0:230,1:42}, nallow=1);
  * fresh search_k6_gen -O2 rebuild run on all 272 cases in 8 idx%8 shards
    reproduces saved outputs byte-identically; parse CASE6 lines (D length 7,
    D[0]=1, sum(D)=nodes, leaves=found=0) -> nodes=621, canonical SHA
    951b4733...;
  * independent definition-based evaluator for all 34 near-miss witnesses
    (reachability, conductor, primitives, concentration, Apéry levels,
    signature, p4>0, W0<0, W>0) -> witness canonical SHA 04d27a6e...;
  * controls: saved brute (82 realizations/20 groups) + fresh engine rerun
    on the 20 brute cases in both modes reproduces saved CASE6 lines.
Writes logs/k6_general_audit.json and prints K6_GENERAL_D8_AUDIT_PASSED.
"""
import ast
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import defaultdict
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
K6 = os.path.join(REPO, "research", "topheavy-beyond-11", "K6_general")
LOGDIR = os.path.join(PKG, "logs")
WORK = os.path.join(PKG, "work", "k6_audit")
os.makedirs(LOGDIR, exist_ok=True)
os.makedirs(WORK, exist_ok=True)

K = 6
KP1 = 7
MAXA = 21
R = 161
DMAX = 34
C3TOT = 56
EXP_STREAM_SHA = "b7bca1c4b429b0f4b1d909f740ed8a8d748d31f7d23f908aaf22d57c3874cb8d"
EXP_SIGLIST_SHA = "efbde19b04cdeffdfc0f177d78e4180681d63b05e86640455c056cf22d8bb01c"
EXP_NF_CASES_SHA = "e0560fd49830e0ce667659a69902308fe5562704af25a6bb48ea46e07bc4ab49"
EXP_NF_ALLOWED_SHA = "665fbb4b8512430b33585600b6968330c47da01f8a67232a5dcf48afe3a8cade"
EXP_SEARCH_SHA = "951b473363556261caaf65d5224abc3a1410e1123b3aa321ab281090d4ac4429"
EXP_WITNESS_SHA = "04d27a6ebdb7669a513655ae1b48b38f7a7e55794eff3a037183ed03358109c0"

CASE_RE = re.compile(
    r"^CASE6 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def sha_text(t):
    return hashlib.sha256(t.encode()).hexdigest()


def macc3(h):
    # Macaulay M_3(h) exact (used for z<=M3(V+W), q0<=M3(r))
    if h <= 0:
        return 0
    rem = h
    kd = 0
    while comb(kd + 1, 3) <= rem:
        kd += 1
    parts = []
    dd = 3
    while rem > 0 and dd >= 1:
        while kd >= dd and comb(kd, dd) > rem:
            kd -= 1
        if kd < dd:
            break
        rem -= comb(kd, dd)
        parts.append((kd, dd))
        kd -= 1
        dd -= 1
    return sum(comb(a + 1, b + 1) for a, b in parts)


def macc2(h):
    if h <= 0:
        return 0
    rem = h
    kd = 0
    while comb(kd + 1, 2) <= rem:
        kd += 1
    parts = []
    dd = 2
    while rem > 0 and dd >= 1:
        while kd >= dd and comb(kd, dd) > rem:
            kd -= 1
        if kd < dd:
            break
        rem -= comb(kd, dd)
        parts.append((kd, dd))
        kd -= 1
        dd -= 1
    return sum(comb(a + 1, b + 1) for a, b in parts)


MA2 = [macc2(h) for h in range(0, 400)]
MA3 = [macc3(h) for h in range(0, 400)]


def load_d3():
    d3 = {}
    for m in range(1, 6):
        for ln in open(os.path.join(K6, "data", "d3", "d3_m%d_60.txt" % m)):
            a, b, c = map(int, ln.split())
            assert a == m
            d3[(a, b)] = c
    for ln in open(os.path.join(K6, "data", "d3", "d3_m6.txt")):
        a, b, c = map(int, ln.split())
        d3[(a, b)] = c
    for ln in open(os.path.join(K6, "data", "d3", "d3_m6_27_60.txt")):
        s = ln.strip()
        if not s:
            continue
        p = s.split()
        d3[(6, int(p[0].split("=")[1]))] = int(p[1].split("=")[1])
    return d3


def d3ub_factory(d3):
    def d3ub(m, L):
        if L <= 0 or m <= 0:
            return 0
        if m > L:
            m = L
        if m <= 6:
            if (m, L) in d3:
                return d3[(m, L)]
            if m <= 4:
                return [0, 1, 4, 10, 20][m]
        return min(comb(m + 2, 3), L)
    return d3ub


def eval_semigroup(m, rho, Delta):
    """Fresh exact definition-based evaluator of a concentrated depth-4
    numerical semigroup S = <m> U {m+d} U [c, inf), c=4m-rho."""
    Delta = tuple(sorted(Delta))
    Kd = len(Delta)
    assert 1 <= Kd
    assert 0 <= rho < m
    assert len(set(Delta)) == Kd
    tau = m - rho
    assert all(1 <= d < tau for d in Delta)
    c = 4 * m - rho
    lim = c + m
    gens = [m] + [m + d for d in Delta]
    reach = bytearray(lim)
    reach[0] = 1
    for x in range(lim):
        if reach[x]:
            for g in gens:
                y = x + g
                if y < lim:
                    reach[y] = 1

    def inS(x):
        if x < 0:
            return False
        if x >= c:
            return True
        return bool(reach[x])

    assert not inS(c - 1), "conductor smaller than c"
    X = [None] * m
    for x in range(lim):
        if inS(x):
            r = x % m
            if X[r] is None:
                X[r] = x
    assert all(v is not None for v in X)

    def level(x):
        return (x + rho) // m

    alpha = [0] * 5
    for x in X:
        j = level(x)
        assert 0 <= j <= 4
        alpha[j] += 1
    assert alpha[0] == 1 and alpha[1] == Kd

    def decomposable(x):
        for g in gens:
            if x > g and inS(x - g):
                return True
        return False

    P = [x for x in range(1, lim) if inS(x) and not decomposable(x)]
    P_L = [x for x in P if x < c]
    assert sorted(P_L) == sorted([m] + [m + d for d in Delta])
    p4 = sum(1 for x in P if c <= x < c + m)
    alpha4D = sum(1 for x in X if level(x) == 4 and decomposable(x))
    assert alpha[4] == alpha4D + p4
    Lcnt = sum(1 for x in range(c) if inS(x))
    n = len(P_L)
    e = len(P)
    d4 = sum(alpha[:4]) + alpha4D
    W0 = n * Lcnt - 4 * d4 + rho
    W = e * Lcnt - c
    assert d4 == m - p4
    assert Lcnt == 4 + 3 * Kd + 2 * alpha[2] + alpha[3]
    assert W == W0 + p4 * (Lcnt - 4)
    X4D = [x for x in X if level(x) == 4 and decomposable(x)]
    return dict(m=m, rho=rho, c=c, L=Lcnt, n=n, e=e, p4=p4, d4=d4,
                W0=W0, W=W, alpha2=alpha[2], alpha3=alpha[3],
                alpha4=alpha4D, K=Kd, X4D=X4D, X=X)


def main():
    log = []

    def out(s):
        print(s)
        log.append(s)

    out("== D8 independent audit of K6_general (D2) ==")
    # ---- static rebuilds ----
    srcs = {
        "enum_abstract_stream": "enum_abstract_stream.cpp",
        "analyze_k": "analyze_k.cpp",
        "search_k6_gen": "search_k6_gen.cpp",
    }
    bshas = {}
    for b, s in srcs.items():
        outbin = os.path.join(WORK, b)
        r = subprocess.run(["g++", "-O2", "-std=c++17", "-o", outbin,
                            os.path.join(K6, "scripts", s)],
                           capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        bshas[b] = sha_file(outbin)
        assert bshas[b] == sha_file(os.path.join(K6, "bin", b)), (b, bshas[b])
    out("static: fresh -O2 rebuilds byte-identical to package binaries (%s)" %
        ", ".join("%s=%s" % (k, v[:8]) for k, v in sorted(bshas.items())))

    # ---- stream validation ----
    stream_path = os.path.join(K6, "data", "k6_stream.txt")
    assert sha_file(stream_path) == EXP_STREAM_SHA
    sols = []
    sig_lines = []
    header = None
    for ln in open(stream_path):
        s = ln.rstrip("\n")
        if s.startswith("SOL "):
            p = s.split()
            assert len(p) == 16
            sols.append(tuple(map(int, p[1:])))
        elif s.startswith("SIG "):
            sig_lines.append(s)
        elif s.startswith("K="):
            assert header is None
            header = s
        else:
            assert False, s[:80]
    assert header == "K=6 k=7 R=161 Ck=35 Dmax=34 max_a=21 auxsols=12510 signatures=61"
    assert len(sols) == 12510 and len(sig_lines) == 61
    for s in sols:
        (K0, a, a3, a4, de, U, V, W, o, r, q0, z, q, S2, S3) = s
        assert K0 == K and 0 <= a and a + U <= MAXA
        assert U >= 0 and V >= 0 and W >= 0
        assert 0 <= o <= min(U, V) and r == V - o
        assert V + W <= MA2[a + U] and r <= MA2[a]
        assert z <= MA3[V + W] and 0 <= q0 <= z and q == z - q0 and q <= W
        assert q0 <= MA3[r]
        assert a3 == U + r and a4 == W + q0
        assert S2 == R + (K - 3) * (a + U) - 4 * (V + W) and S2 >= 0
        assert S3 == KP1 * (a + r) - 4 * q0 and S3 >= 0
        assert de == S2 + S3 + 4 * o
        assert de == R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        assert 0 <= de <= DMAX
    by = defaultdict(list)
    for s in sols:
        by[(s[1], s[2], s[3])].append(s)
    assert len(by) == 61
    # compare tuple aggregation with saved all_tuples
    exp_tuples = []
    for key in sorted(by):
        a, a3, a4 = key
        ts = sorted({(a + s[5], s[6], s[7]) for s in by[key]})
        for g, V, W in ts:
            exp_tuples.append("%d %d %d %d %d %d\n" % (a, a3, a4, g, V, W))
    assert "".join(exp_tuples) == open(os.path.join(K6, "data", "enum_k6", "k6_all_tuples.txt")).read()
    # SIG lines and signature file
    exp_sig = []
    for key in sorted(by):
        a, a3, a4 = key
        ss = by[key]
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        exp_sig.append((key, dict(
            def_=de, cnt=len(ss), minW=min(x[7] for x in ss), maxW=max(x[7] for x in ss),
            minV=min(x[6] for x in ss), maxA2U=max(a + x[5] for x in ss),
            allA2Umax=1 if all(a + x[5] == MAXA for x in ss) else 0)))
    sig_txt = "".join(
        "%d %d %d def=%d cnt=%d minW=%d maxW=%d minV=%d maxA2U=%d allA2Umax=%d\n" %
        (k[0], k[1], k[2], d["def_"], d["cnt"], d["minW"], d["maxW"],
         d["minV"], d["maxA2U"], d["allA2Umax"]) for k, d in exp_sig)
    assert sig_txt == open(os.path.join(K6, "data", "enum_k6", "k6_signatures_all.txt")).read()
    siglist = "\n".join(str(tuple(k) + (d["def_"],)) for k, d in exp_sig) + "\n"
    assert sha_text(siglist) == EXP_SIGLIST_SHA, sha_text(siglist)
    forced = sorted(k for k in by
                    if all(k[0] + s[5] == MAXA and s[6] >= 1 for s in by[k]))
    nonforced = sorted(k for k in by if k not in forced)
    assert len(forced) == 27 and len(nonforced) == 34
    assert "".join("%d %d %d\n" % k for k in forced) == \
        open(os.path.join(K6, "data", "enum_k6", "k6_forced.txt")).read()
    out("stream: 12510 SOL valid / 61 SIG / 27 forced-both + 34 nonforced; "
        "tuples+signatures match saved bytes; siglist sha=%s" % EXP_SIGLIST_SHA)

    # ---- forced-both structural exclusion ----
    d3 = load_d3()
    d3ub = d3ub_factory(d3)
    kills = []
    survA = []
    for key in forced:
        a, a3, a4 = key
        ts = by[key]
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        rmax = DMAX - de
        nA = K + 2 - a
        cA = comb(nA, 3) if nA >= 3 else 0
        bA = C3TOT - cA + max(0, rmax - 1)
        minW = min(s[7] for s in ts)
        if minW > bA:
            kills.append((key, de, rmax, minW, bA))
        else:
            survA.append(key)
    assert len(kills) == 26 and survA == [(3, 19, 56)], (len(kills), survA)
    # boundary sharp D3 table for all rho in 0..rmax
    key = (3, 19, 56)
    a, a3, a4 = key
    de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
    rmax = DMAX - de
    ts = by[key]
    assert all(s[5] + a == MAXA and s[6] >= 1 for s in ts)
    minW = min(s[7] for s in ts)
    maxWbound = -1
    for rho in range(rmax + 1):
        tau = K + 1 + a + a3 + a4 - rho
        T = 2 * tau + rho
        b0 = (2 * tau) // 3 + 1
        L = T - 3 * b0
        mup = max(0, K - a)
        dd = d3ub(mup, max(0, L))
        # forced D3 necessary condition: V + W <= C3TOT - C(mup+2,3) + D3
        # for the unique boundary tuple V=1, W=minW this bounds W.
        wb = C3TOT - comb(mup + 2, 3) + dd - 1
        maxWbound = max(maxWbound, wb)
        assert minW > wb, (rho, tau, T, L, dd, minW, wb)
    out("forced-both exclusion: 26 bound-A kills; boundary (3,19,56) minW=%d, "
        "D3 bound max W<=%d < minW for all rho=0..%d; 0 forced cases" %
        (minW, maxWbound, rmax))

    # ---- nonforced reduction ----
    nf_rows = []
    nf_groups = {}
    p4c = defaultdict(int)
    raw = d3g = rng = 0
    for key in sorted(nonforced):
        a, a3, a4 = key
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        rmax = DMAX - de
        Lm4 = 3 * K + 2 * a + a3
        pm = rmax // Lm4
        ts = sorted({(s[5] + a, s[6], s[7]) for s in by[key]})
        for p4 in range(pm + 1):
            rhimax = rmax - p4 * Lm4
            if rhimax < 0:
                continue
            mbase = K + 1 + a + a3 + a4 + p4
            for rho in range(rhimax + 1):
                raw += 1
                tau = mbase - rho
                T = 2 * mbase - rho
                b0 = (2 * tau) // 3 + 1
                L = T - 3 * b0
                good1 = False
                good2 = []
                for g, V, W in ts:
                    if V >= 1:
                        mup = K - a - (MAXA - g)
                        if mup < 0:
                            mup = 0
                        ok1 = V + W <= C3TOT - comb(mup + 2, 3) + d3ub(mup, max(0, L))
                    else:
                        ok1 = True
                    if ok1:
                        good1 = True
                        A = a + (MAXA - g)
                        e1min = (tau + 1) // 2 if A == 0 else max(1, K + 1 - A)
                        Rb = min(T - 1, 3 * (tau - 2)) - max(tau, 3 * e1min) + 1
                        if Rb < 0:
                            Rb = 0
                        if W <= Rb:
                            good2.append((g - a, V, W))
                if good1:
                    d3g += 1
                if good2:
                    rng += 1
                    p4c[p4] += 1
                    nf_rows.append((a, a3, a4, de, rho, p4, len(good2)))
                    nf_groups[(a, a3, a4, rho, p4)] = good2
    assert raw == 433 and d3g == 433 and rng == 272
    assert len(nf_rows) == 272 and len({(r[0], r[1], r[2]) for r in nf_rows}) == 28
    assert dict(p4c) == {0: 272}
    dmaxc = defaultdict(int)
    for a, a3, a4, de, rho, p4, na in nf_rows:
        grp = nf_groups[(a, a3, a4, rho, p4)]
        ming = min(a + U for U, V, W in grp)
        dmax = MAXA - ming
        dmaxc[dmax] += 1
        assert na == 1
    assert dict(sorted(dmaxc.items())) == {0: 230, 1: 42}, dmaxc
    cases_bytes = "".join("nonforced %d %d %d %d %d %d %d %d\n" %
                          (a, a3, a4, de, rho, p4,
                           MAXA - min(a + U for U, V, W in nf_groups[(a, a3, a4, rho, p4)]),
                           len(nf_groups[(a, a3, a4, rho, p4)]))
                          for a, a3, a4, de, rho, p4, na in nf_rows)
    allowed_bytes = ""
    for key in sorted(nf_groups):
        a, a3, a4, rho, p4 = key
        for U, V, W in nf_groups[key]:
            allowed_bytes += "%d %d %d %d %d nonforced %d %d %d\n" % (
                a, a3, a4, rho, p4, U, V, W)
    assert cases_bytes == open(os.path.join(K6, "data", "k6_nonforced_cases.txt")).read()
    assert allowed_bytes == open(os.path.join(K6, "data", "k6_nonforced_allowed.txt")).read()
    assert sha_text(cases_bytes) == EXP_NF_CASES_SHA
    assert sha_text(allowed_bytes) == EXP_NF_ALLOWED_SHA
    out("nonforced reduction: raw %d -> D3gen %d -> range %d / 28 sigs; p4={0:272}; "
        "dmax={0:230,1:42}; cases/allowed byte-identical" % (raw, d3g, rng))

    # ---- fresh search rerun ----
    fresh = os.path.join(WORK, "search_k6_gen")
    outdir = os.path.join(WORK, "shards")
    os.makedirs(outdir, exist_ok=True)
    saved_dir = os.path.join(K6, "outputs", "nonforced_shards")
    canon_lines = {}
    total_nodes = 0
    for si in range(8):
        sf = "%02d" % si
        outfn = os.path.join(outdir, "shard_%s_of_8.txt" % sf)
        if os.path.exists(outfn):
            os.remove(outfn)
        r = subprocess.run([fresh, "--batch",
                            os.path.join(K6, "data", "k6_nonforced_cases.txt"),
                            os.path.join(K6, "data", "k6_nonforced_allowed.txt"),
                            outfn, str(si), "8"], capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        savedfn = os.path.join(saved_dir, "shard_%s_of_8.txt" % sf)
        got = open(outfn, "rb").read()
        assert got == open(savedfn, "rb").read(), ("shard differs", si)
    # parse all outputs independently
    seen = {}
    per_shard = {i: 0 for i in range(8)}
    for si in range(8):
        fn = os.path.join(saved_dir, "shard_%02d_of_8.txt" % si)
        for ln in open(fn):
            m = CASE_RE.match(ln.rstrip("\n"))
            assert m, ln
            a2, a3, a4, de, rho, p4, dmax, nd, lv, fd = map(int, m.groups()[:10])
            D = list(map(int, m.group(11).split(",")))
            rest = m.group(12)
            assert rest == ""
            key = (a2, a3, a4, de, rho, p4)
            assert key not in seen
            assert len(D) == 7 and D[0] == 1 and sum(D) == nd and nd >= 1
            assert lv == 0 and fd == 0
            seen[key] = (nd, ln.rstrip("\n"))
            per_shard[si] += 1
            total_nodes += nd
    assert len(seen) == 272 and total_nodes == 621
    assert all(v == 34 for v in per_shard.values())
    # key coverage against cases file order and canonical sha
    rows = []
    for ln in open(os.path.join(K6, "data", "k6_nonforced_cases.txt")):
        p = ln.split()
        rows.append(tuple(map(int, p[1:7])))
    assert set(rows) == set(seen)
    h = hashlib.sha256()
    for k in rows:
        h.update((seen[k][1] + "\n").encode())
    assert h.hexdigest() == EXP_SEARCH_SHA, h.hexdigest()
    out("search: fresh -O2 binary reproduces 8/8 saved shards byte-identically; "
        "272/272 unique keys, nodes=621, leaves=found=0, canonical SHA %s" % EXP_SEARCH_SHA)

    # ---- witness independent verification ----
    wmod = {}
    exec(open(os.path.join(K6, "data", "inherited", "witnesses_k6.py")).read(), wmod)
    WIT = wmod["WITNESSES"]
    assert len(WIT) == 34 and set(WIT) == set(nonforced)
    tupset = {(k[0], k[1], k[2], g, V, W)
              for k in by for (g, V, W) in
              [(s[5] + k[0], s[6], s[7]) for s in by[k]]}
    wlines = []
    for sig in sorted(WIT):
        m, rho, Delta = WIT[sig]
        r = eval_semigroup(m, rho, Delta)
        assert (r["alpha2"], r["alpha3"], r["alpha4"]) == sig, (sig, r)
        assert r["K"] == K and r["p4"] > 0 and r["W0"] < 0 and r["W"] > 0
        wlines.append("WITNESS sig=(%d,%d,%d) m=%d rho=%d Delta=(%s) W0=%d W=%d p4=%d d4=%d L=%d" %
                      (sig[0], sig[1], sig[2], m, rho,
                       ",".join(map(str, Delta)), r["W0"], r["W"], r["p4"],
                       r["d4"], r["L"]))
    wsha = sha_text("\n".join(wlines) + "\n")
    assert wsha == EXP_WITNESS_SHA, wsha
    out("witnesses: 34/34 verified from definitions (reachability/conductor/primitives/"
        "concentration/Apéry/signature/p4>0/W0<0/W>0); canonical SHA %s" % wsha)

    # ---- controls (saved + fresh engine rerun on brute cases) ----
    ctrl = os.path.join(K6, "outputs", "controls")
    brute_groups = defaultdict(list)
    for ln in open(os.path.join(ctrl, "brute_k6.txt")):
        p = ln.split()
        if p[0] == "GRP":
            a2, a3, a4, rho, p4, cnt = map(int, p[1:])
            assert cnt > 0
            brute_groups[(a2, a3, a4, rho, p4)] = cnt
        elif p[0] == "REAL":
            pass
        else:
            assert False, ln
    assert len(brute_groups) == 20 and sum(brute_groups.values()) == 82
    for suf, exp_nodes, exp_leaves, exp_found in (("none", 1855, 179, 82),
                                                  ("tuple", 1362, 82, 82)):
        cases = os.path.join(ctrl, "brute_cases_%s.txt" % suf)
        allow = os.path.join(ctrl, "brute_allowed_tuple.txt") if suf == "tuple" else "NONE"
        outfn = os.path.join(WORK, "ctrl_%s_out.txt" % suf)
        if os.path.exists(outfn):
            os.remove(outfn)
        r = subprocess.run([fresh, "--batch", cases, allow, outfn, "0", "1"],
                           capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        got = open(outfn, "rb").read()
        saved = open(os.path.join(ctrl, "brute_%s_out.txt" % suf), "rb").read()
        assert got == saved, ("control output differs", suf)
        lines = [x for x in got.decode().splitlines() if x.strip()]
        assert len(lines) == 20
        nodes = leaves = found = 0
        for ln in lines:
            m = CASE_RE.match(ln)
            assert m
            nodes += int(m.group(8)); leaves += int(m.group(9)); found += int(m.group(10))
            D = list(map(int, m.group(11).split(",")))
            assert len(D) == 7 and D[0] == 1 and sum(D) == int(m.group(8))
        assert (nodes, leaves, found) == (exp_nodes, exp_leaves, exp_found), (suf, nodes, leaves, found)
    out("controls: brute 82 realizations/20 groups; fresh engine reproduces saved "
        "NONE (20 cases/1855/179/82) and tuple (1362/82/82) outputs byte-identically")

    out("K6_GENERAL_D8_AUDIT_PASSED")
    res = dict(stream_sha=EXP_STREAM_SHA, siglist_sha=EXP_SIGLIST_SHA,
               forced=27, nonforced=34, raw=433, d3gen=433, range_cases=272,
               range_sigs=28, search_cases=272, search_nodes=621,
               search_leaves=0, search_found=0, search_sha=EXP_SEARCH_SHA,
               witness_sha=wsha, status="K6_GENERAL_D8_AUDIT_PASSED")
    with open(os.path.join(LOGDIR, "k6_general_audit.json"), "w") as f:
        json.dump(res, f, indent=2, sort_keys=True)
        f.write("\n")
    with open(os.path.join(LOGDIR, "k6_general_audit.log"), "w") as f:
        f.write("\n".join(log) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
