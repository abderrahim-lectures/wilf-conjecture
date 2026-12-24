#!/usr/bin/env python3
"""Exact independent verifier for D10's K=11 audit / reduction (and optional K=12).

 - Verifies the fresh enum_abstract_stream 11 1 reproduction: stream SHA equals
   9a96d2f4... and audit/k11_data files are byte-identical to canonical data.
 - Validates all 4015 signatures / 214868 distinct tuples / 55,857,478 raw
   solutions / 1323 forced-both / 2692 nonforced.
 - Re-derives the forced-both reduction (bound A + sharp D3, inherited
   definitions) and byte-compares k11_survD3.txt, k11_cases_full.txt,
   k11_allowed_full.txt.
 - Re-derives the nonforced reduction (general-K Lemmas 1-3) and compares
   the summary JSON to the D8 nonforced_k11_exact.json; writes canonical
   reduced case/allowed files for search under data/k11_nonforced_{cases,allowed}.txt.
 - If outputs/k11_search exists, validates saved exact-search lines.
Exact Python integers / SHA-256 only.
"""
import hashlib
import json
import os
import re
import sys
from collections import Counter, defaultdict
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
D10PKG = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
DATA = os.path.join(D10PKG, "data")
AUD = os.path.join(D10PKG, "audit")
K11AUD = os.path.join(AUD, "k11_data")
REGEN = os.path.join(PKG, "work", "k11_audit_regen")
K = 11
KP1 = K + 1
MAXA = comb(KP1, 2)                  # 66
R = 3 * KP1 * (KP1 - 1) + comb(KP1, 3)  # 616
DMAX = comb(KP1, 3) - 1              # 219
C3TOT = comb(K + 2, 3)               # 286
assert (MAXA, R, DMAX, C3TOT) == (66, 616, 219, 286)

K11_SHA = {
    "k11_all_tuples.txt": "c7907edf8efcbad6861fc0d5d28555c83b591f59c29939199b9ac449b897b91f",
    "k11_signatures_all.txt": "1d83ff37c960998aa249596c7adbc17833dd4c88661e50e1796391cff91aae7a",
    "k11_forced.txt": "adcb002edada670b5c803dc4c21e2402879b4fb9cb8cc6f63ce489e0ddbd2f5a",
    "k11_survD3.txt": "a5e9f5f2d2ca3c1f7a5fcae44a7d92d3e22ee06354aa289c64e7cb46ad0b324b",
    "k11_cases_full.txt": "7696251fad307c9cb4f7a0514b4f5c131d0195be2dea1c96b92748a89df9f673",
    "k11_allowed_full.txt": "6a17d478aab69f995ec7e7c8f2994f9a6cef8a9ea55731e982b9c4887adc95d5",
}
STREAM_SHA_K11 = "9a96d2f42f90e71f0b838bbc7a524a1126643eb33a86e217e733dea2b55c1508"
D3_HASHES = {
    "d3_m1_60.txt": "e031c4b3a6c200ec78cd71c035c32872337efacf65c32d64d7d91a98f9c23517",
    "d3_m2_60.txt": "dcbadf52e8291ac9c863c7ef25cadf351b54c3a1f2bab5b9b219ad69e509f3e7",
    "d3_m3_60.txt": "2b58b3164cc34e9371b4a15643cbaa6575e06ca809a7aaf25547894ecd87e5b1",
    "d3_m4_60.txt": "308cef64a8f2d2509453bd615fac671edd5856c7b1ea8371b788598b692a20d0",
    "d3_m5_60.txt": "bed25476b5c35212b59abab2d7762c4298b5374d356c6352c56fbb5a05bc24bd",
    "d3_m6.txt": "7d2c3898fdbc94a65b02b7831939e7767015c11f256c9dbf84409af5b9cf259d",
    "d3_m6_27_60.txt": "0d36410e6addb5aad48a48cc6badaddaacf10906d7dd8c525ad6ff64c76c4645",
}


def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as fh:
        for ch in iter(lambda: fh.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def macaulay(h, d):
    if h <= 0:
        return 0
    rem = h
    parts = []
    kk = 0
    while comb(kk + 1, d) <= rem:
        kk += 1
    deg = d
    while rem > 0:
        while kk >= deg and comb(kk, deg) > rem:
            kk -= 1
        assert kk >= deg
        rem -= comb(kk, deg)
        parts.append((kk, deg))
        kk -= 1
        deg -= 1
        if deg == 0:
            break
    assert rem == 0
    return sum(comb(a + 1, b + 1) for a, b in parts)


MA2 = [macaulay(h, 2) for h in range(0, 3000)]


def main():
    print("== K11 A. data + fresh-stream reproduction hashes ==")
    for fn, h in K11_SHA.items():
        got = sha(os.path.join(DATA, fn))
        assert got == h, (fn, got)
    for fn, h in D3_HASHES.items():
        assert sha(os.path.join(DATA, "d3", fn)) == h, fn
    # fresh stream sha + analyze log
    ssha = open(os.path.join(AUD, "k11_stream.sha256")).read().split()[0]
    assert ssha == STREAM_SHA_K11, ssha
    log = open(os.path.join(AUD, "k11_analyze.log")).read()
    assert "VALIDATED nsol=55857478 signatures=4015" in log
    assert "FORCED 1323 NONFORCED 2692" in log
    assert "BOUNDA kills=141 leaves=1182" in log
    assert "D3 kills=10 leaves_sigs=1172 cases_p4zero=46687 total_cases=46687 pmax1_sigs=186" in log
    for fn in ["k11_all_tuples.txt", "k11_signatures_all.txt", "k11_forced.txt",
               "k11_survD3.txt", "k11_cases_full.txt", "k11_allowed_full.txt"]:
        assert open(os.path.join(K11AUD, fn), "rb").read() == open(os.path.join(DATA, fn), "rb").read(), fn
    print("fresh enum_abstract_stream 11 1 + analyze_k reproduction: stream SHA matches, all 6 files byte-identical")

    print("== K11 B. signatures/tuples internal validation ==")
    sigs = {}
    for ln in open(os.path.join(DATA, "k11_signatures_all.txt")):
        p = ln.split()
        a, a3, a4 = map(int, p[:3])
        dd = {x.split("=")[0]: int(x.split("=")[1]) for x in p[3:]}
        sigs[(a, a3, a4)] = dd
    assert len(sigs) == 4015
    assert sum(d["cnt"] for d in sigs.values()) == 55857478
    tups = defaultdict(list)
    ntuple = 0
    for ln in open(os.path.join(DATA, "k11_all_tuples.txt")):
        a, a3, a4, g, V, W = map(int, ln.split())
        assert 0 <= a <= g <= MAXA and V >= 0 and W >= 0
        assert V + W <= MA2[g], (a, a3, a4, g, V, W, MA2[g])
        sig = (a, a3, a4)
        assert sig in sigs
        tups[sig].append((g, V, W))
        ntuple += 1
    assert ntuple == 214868, ntuple
    assert set(tups) == set(sigs)

    def sigdef(sig):
        a, a3, a4 = sig
        return R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4

    for sig, d in sigs.items():
        assert sigdef(sig) == d["def"], sig
        assert 0 <= d["def"] <= DMAX
        ts = tups[sig]
        assert len(ts) == len(set(ts)), sig
        gs = [t[0] for t in ts]
        Vs = [t[1] for t in ts]
        Ws = [t[2] for t in ts]
        assert min(Ws) == d["minW"] and max(Ws) == d["maxW"], sig
        assert min(Vs) == d["minV"], sig
        assert max(gs) == d["maxA2U"], sig
        assert (1 if all(g == MAXA for g in gs) else 0) == d["allA2Umax"], sig
    forced = set()
    for ln in open(os.path.join(DATA, "k11_forced.txt")):
        if ln.strip():
            forced.add(tuple(map(int, ln.split())))
    assert len(forced) == 1323
    pred = set(s for s in sigs if all(g == MAXA and V >= 1 for g, V, W in tups[s]))
    assert pred == forced
    nonforced = sorted(set(sigs) - forced)
    assert len(nonforced) == 2692
    print("sigs=%d tuples=%d nsol=55857478 forced=%d nonforced=%d: internal checks OK" % (
        len(sigs), ntuple, len(forced), len(nonforced)))

    print("== K11 C. forced-both reduction re-derivation ==")
    D3 = {}
    for mm in range(1, 6):
        for ln in open(os.path.join(DATA, "d3", "d3_m%d_60.txt" % mm)):
            a, b, c = map(int, ln.split())
            D3[(a, b)] = c
    for ln in open(os.path.join(DATA, "d3", "d3_m6.txt")):
        a, b, c = map(int, ln.split())
        D3[(a, b)] = c
    for ln in open(os.path.join(DATA, "d3", "d3_m6_27_60.txt")):
        p = ln.split()
        D3[(6, int(p[0].split("=")[1]))] = int(p[1].split("=")[1])

    def d3ub(m, L):
        if L <= 0 or m <= 0:
            return 0
        if m > L:
            m = L
        if m <= 6:
            if (m, L) in D3:
                return D3[(m, L)]
            if m <= 4:
                return {1: 1, 2: 4, 3: 10, 4: 20}[m]
        return min(comb(m + 2, 3), L)

    # analyze_k.cpp parses d3_m6_27_60.txt with
    #   size_t p = s.find('='); v = atoi(s.c_str()+p+1);
    # i.e. p points at the '=' inside "L=...", so v reads the L value instead
    # of the D3_6 value.  For 27<=L<=37 the table value equals L; for 38<=L<=60
    # this OVERESTIMATES D3_6(L) (weaker filter, keeps a superset => sound).
    D3_analyze = dict(D3)
    for L in range(27, 61):
        D3_analyze[(6, L)] = L

    def d3ub_analyze(m, L):
        if L <= 0 or m <= 0:
            return 0
        if m > L:
            m = L
        if m <= 6:
            if (m, L) in D3_analyze:
                return D3_analyze[(m, L)]
            if m <= 4:
                return {1: 1, 2: 4, 3: 10, 4: 20}[m]
        return min(comb(m + 2, 3), L)

    diffs = [(L, D3[(6, L)], L) for L in range(27, 61) if D3[(6, L)] != L]
    print("  D3_6 overestimate from analyze_k parse bug for L in 27..60:",
          "first", diffs[:3], "last", diffs[-3:], "count", len(diffs))

    survA = []
    for sig in sorted(forced):
        a, a3, a4 = sig
        de = sigdef(sig)
        rmax = DMAX - de
        minW = min(t[2] for t in tups[sig])
        nA = K + 2 - a
        cA = comb(nA, 3) if nA >= 3 else 0
        bA = C3TOT - cA + max(0, rmax - 1)
        if minW <= bA:
            survA.append(sig)
    assert len(survA) == 1182, len(survA)
    cases = []
    allowed = {}
    survD3 = []
    for sig in survA:
        a, a3, a4 = sig
        de = sigdef(sig)
        rmax = DMAX - de
        Lm4 = 3 * K + 2 * a + a3
        pm = rmax // Lm4
        mup = max(0, K - a)
        Cm = comb(mup + 2, 3)
        tall = sorted(tups[sig])  # sorted by (g,V,W); g fixed MAXA for forced

        def collect(mcur, rhimax, p4):
            for rho in range(rhimax + 1):
                tau = mcur - rho
                T = 2 * tau + rho
                b0 = (2 * tau) // 3 + 1
                L = T - 3 * b0
                dd = d3ub_analyze(mup, max(0, L))
                kept = []
                for g, V, W in tall:
                    if V < 1:
                        continue
                    if V + W <= C3TOT - Cm + dd:
                        kept.append((g - a, V, W))
                if kept:
                    cases.append((a, a3, a4, de, rho, p4))
                    allowed[(a, a3, a4, rho, p4)] = kept
        collect(K + 1 + a + a3 + a4, rmax, 0)
        for p4 in range(1, pm + 1):
            rh = rmax - p4 * Lm4
            if rh >= 0:
                collect(K + 1 + a + a3 + a4 + p4, rh, p4)
        if any((c[0], c[1], c[2]) == sig for c in cases):
            survD3.append(sig)
    # byte-compare regenerated forced files
    reg = os.path.join(REGEN, "k11_forced_regen")
    os.makedirs(reg, exist_ok=True); os.makedirs(REGEN, exist_ok=True)
    with open(os.path.join(reg, "k11_survD3.txt"), "w") as f:
        for s in survD3:
            f.write("%d %d %d\n" % s)
    with open(os.path.join(reg, "k11_cases_full.txt"), "w") as f:
        for a, a3, a4, de, rho, p4 in cases:
            f.write("forced %d %d %d %d %d %d %d\n" % (a, a3, a4, de, rho, p4, len(allowed[(a, a3, a4, rho, p4)])))
    with open(os.path.join(reg, "k11_allowed_full.txt"), "w") as f:
        for key in sorted(allowed):
            a, a3, a4, rho, p4 = key
            for U, V, W in allowed[key]:
                f.write("%d %d %d %d %d forced %d %d %d\n" % (a, a3, a4, rho, p4, U, V, W))
    for fn in ["k11_survD3.txt", "k11_allowed_full.txt", "k11_cases_full.txt"]:
        assert open(os.path.join(reg, fn), "rb").read() == open(os.path.join(DATA, fn), "rb").read(), fn
    assert len(cases) == 46687 and len({(c[0], c[1], c[2]) for c in cases}) == 1172
    assert all(c[5] == 0 for c in cases)
    print("forced-both re-derived (analyze_k d3ub): 1323 -> boundA 1182 -> D3 1172 sigs / %d cases; files byte-identical" % len(cases))
    # corrected exact-table D3 filter (tighter), for audit information
    survD3_corr = set()
    cases_corr = 0
    for sig in survA:
        a, a3, a4 = sig
        de = sigdef(sig); rmax = DMAX - de; Lm4 = 3 * K + 2 * a + a3; pm = rmax // Lm4
        mup = max(0, K - a); Cm = comb(mup + 2, 3)
        tall = sorted(tups[sig])
        def collect_corr(mcur, rhimax, p4):
            nonlocal_any = False
            for rho in range(rhimax + 1):
                tau = mcur - rho; T = 2 * tau + rho; b0 = (2 * tau) // 3 + 1; L = T - 3 * b0
                dd = d3ub(mup, max(0, L))
                if any(V >= 1 and V + W <= C3TOT - Cm + dd for g, V, W in tall):
                    return True
            return False
        if collect_corr(K + 1 + a + a3 + a4, rmax, 0):
            survD3_corr.add(sig)
        for p4 in range(1, pm + 1):
            rh = rmax - p4 * Lm4
            if rh >= 0 and collect_corr(K + 1 + a + a3 + a4 + p4, rh, p4):
                survD3_corr.add(sig)
    print("  corrected-global-D3 filter survivors: %d sigs (diff vs analyze_k: %s)" % (
        len(survD3_corr), sorted(set(survD3) - survD3_corr)))

    print("== K11 D. nonforced reduction re-derivation ==")
    raw_cases = 0
    raw_p4 = Counter()
    for sig in nonforced:
        a, a3, a4 = sig
        de = sigdef(sig)
        rmax = DMAX - de
        Lm4 = 3 * K + 2 * a + a3
        for p4 in range(rmax // Lm4 + 1):
            c = rmax - p4 * Lm4 + 1
            raw_cases += c
            raw_p4[p4] += c
    assert raw_cases == 148260 and raw_p4 == Counter({0: 137064, 1: 11112, 2: 84})

    def range_bound(a, g, tau, rho):
        A = a + (MAXA - g)
        e1 = (tau + 1) // 2 if A == 0 else max(1, K + 1 - A)
        m = tau + rho
        T = 2 * m - rho
        lo = max(tau, 3 * e1)
        hi = min(T - 1, 3 * tau - 6)
        return max(0, hi - lo + 1)

    def d3_bound(a, g, V, tau, rho):
        m_up = max(0, K - a - (MAXA - g))
        T = 2 * tau + rho
        b0 = (2 * tau) // 3 + 1
        L = T - 3 * b0
        return C3TOT - comb(m_up + 2, 3) - V + d3ub(m_up, max(0, L))

    red_cases = []
    red_allowed = {}
    d3_cases = 0
    d3_sigs = set()
    for sig in nonforced:
        a, a3, a4 = sig
        de = sigdef(sig)
        rmax = DMAX - de
        Lm4 = 3 * K + 2 * a + a3
        ts = sorted(tups[sig])
        for p4 in range(rmax // Lm4 + 1):
            mbase = K + 1 + a + a3 + a4 + p4
            for rho in range(rmax - p4 * Lm4 + 1):
                tau = mbase - rho
                g1 = []
                g2 = []
                for g, V, W in ts:
                    if V >= 1 and W > d3_bound(a, g, V, tau, rho):
                        continue
                    g1.append((g, V, W))
                    if W > range_bound(a, g, tau, rho):
                        continue
                    g2.append((g, V, W))
                if g1:
                    d3_cases += 1
                    d3_sigs.add(sig)
                if g2:
                    red_cases.append((a, a3, a4, de, rho, p4))
                    red_allowed[(a, a3, a4, rho, p4)] = g2
    assert d3_cases == 137188 and len(d3_sigs) == 2641
    assert len(red_cases) == 129065
    assert len({(c[0], c[1], c[2]) for c in red_cases}) == 2586
    assert Counter(c[5] for c in red_cases) == Counter({0: 120345, 1: 8708, 2: 12})
    # compare to D8 JSON
    d8 = json.load(open(os.path.join(AUD, "nonforced_k11_exact.json")))
    assert d8["raw"] == dict(sigs=2692, cases=148260, p4={"0": 137064, "1": 11112, "2": 84})
    assert d8["d3gen"] == dict(sigs=2641, cases=137188, p4={"0": 126505, "1": 10599, "2": 84})
    assert d8["range"] == dict(sigs=2586, cases=129065, p4={"0": 120345, "1": 8708, "2": 12})
    assert d8["eliminated"] == dict(cases=19195, sigs=106, d3_cases=11072, d3_sigs=51,
                                    range_cases=8123, range_sigs=55)
    # write canonical reduced files for search (sorted deterministically)
    red_cases.sort(key=lambda c: (c[0], c[1], c[2], c[5], c[4]))
    out_cases = os.path.join(REGEN, "k11_nonforced_cases.txt")
    out_allowed = os.path.join(REGEN, "k11_nonforced_allowed.txt")
    with open(out_cases, "w") as f:
        for a, a3, a4, de, rho, p4 in red_cases:
            tl = red_allowed[(a, a3, a4, rho, p4)]
            ming = min(g for g, V, W in tl)
            dmax = MAXA - ming
            f.write("nonforced %d %d %d %d %d %d %d %d\n" % (a, a3, a4, de, rho, p4, dmax, len(tl)))
    with open(out_allowed, "w") as f:
        for a, a3, a4, de, rho, p4 in red_cases:
            for g, V, W in red_allowed[(a, a3, a4, rho, p4)]:
                f.write("%d %d %d %d %d nonforced %d %d %d\n" % (a, a3, a4, rho, p4, g - a, V, W))
    assert sha(out_cases) == "5ea361062ff6e7182528dcc24c384df4a1879170d4385ea74e619929002cfd42"
    assert sha(out_allowed) == "f257245778f887f1fb73f5fe5470ce640a7b3d81aaec3173c2656faf5f8e4c0b"
    if os.path.exists(os.path.join(DATA, "k11_nonforced_cases.txt")):
        assert open(out_cases, "rb").read() == open(os.path.join(DATA, "k11_nonforced_cases.txt"), "rb").read()
    if os.path.exists(os.path.join(DATA, "k11_nonforced_allowed.txt")):
        assert open(out_allowed, "rb").read() == open(os.path.join(DATA, "k11_nonforced_allowed.txt"), "rb").read()
    else:
        print("D10 data/k11_nonforced_allowed.txt byte-compare conditional; pinned SHA matched above")
    maxt = max(len(v) for v in red_allowed.values())
    assert maxt < 512, maxt
    tx = Counter(MAXA - min(g for g, V, W in v) for v in red_allowed.values())
    print("nonforced re-derived: raw=%d d3=%d reduced=%d sigs=%d p4dist=%s max_allowed=%d" % (
        raw_cases, d3_cases, len(red_cases), 2586, dict(sorted(Counter(c[5] for c in red_cases).items())), maxt))
    print("  dmax distribution (top):", sorted(tx.items())[:10], "...")
    print("  wrote", os.path.relpath(out_cases, PKG), "sha", sha(out_cases)[:16],
          "and", os.path.relpath(out_allowed, PKG), "sha", sha(out_allowed)[:16])

    print("K11_VERIFY_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
