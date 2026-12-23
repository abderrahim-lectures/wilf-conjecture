#!/usr/bin/env python3
"""D8 independent integration audit of the saved K=11 and K=12 D10 artifacts.

Exact Python integers / SHA-256 only; no floating point anywhere.

What it establishes (from the saved D10 files, without re-enumerating any
abstract stream):
  * canonical file SHA-256 hashes for all saved K=11 and K=12 data files;
  * K=11: 4,015 signatures, 214,868 distinct tuples, 55,857,478 raw
    solutions, 1,323 forced-both + 2,692 nonforced; forced-both reduction
    1,172 signatures / 46,687 p4=0 cases / 627,998 allowed lines (max group
    95); nonforced reduction raw 148,260 -> D3gen 137,188 -> range 129,065
    cases / 2,586 signatures, independently recomputed here and compared to
    D10 audit/nonforced_k11_exact.json;
  * K=12: 7,824 signatures, 711,686 distinct tuples, 234,358,112 raw
    solutions, 2,247 forced-both + 5,577 nonforced; saved forced-both
    reduction 2,037 signatures / 116,858 p4=0 cases / 2,122,287 allowed
    lines; nonforced reduction raw 391,621 -> D3gen 362,823 -> range 348,219
    cases / 5,421 signatures, independently recomputed here and compared to
    D10 audit/nonforced_k12_exact.json;
  * the recorded raw K=12 stream SHA-256 (D8 report
    70dd041b8436d0120351eac5b22d20458894e18f4088234b058bfe7e0d616b79) is
    recorded as a claim only: it is NOT re-enumerated or verified here.
    Likewise the K=11 stream SHA 9a96d2f4... is read from D10's saved
    audit/k11_stream.sha256 reproduction record.

Writes D8/logs/k11_k12_audit.json and prints K11_K12_AUDIT_PASSED.
"""
import hashlib
import json
import os
import sys
from collections import Counter, defaultdict
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
D8 = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(D8, "..", "..", ".."))
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
DATA = os.path.join(D10, "data")
AUD = os.path.join(D10, "audit")
LOGDIR = os.path.join(D8, "logs")
os.makedirs(LOGDIR, exist_ok=True)

EXPECTED_SHA = {
    "k11_all_tuples.txt": "c7907edf8efcbad6861fc0d5d28555c83b591f59c29939199b9ac449b897b91f",
    "k11_signatures_all.txt": "1d83ff37c960998aa249596c7adbc17833dd4c88661e50e1796391cff91aae7a",
    "k11_forced.txt": "adcb002edada670b5c803dc4c21e2402879b4fb9cb8cc6f63ce489e0ddbd2f5a",
    "k11_survD3.txt": "a5e9f5f2d2ca3c1f7a5fcae44a7d92d3e22ee06354aa289c64e7cb46ad0b324b",
    "k11_cases_full.txt": "7696251fad307c9cb4f7a0514b4f5c131d0195be2dea1c96b92748a89df9f673",
    "k11_allowed_full.txt": "6a17d478aab69f995ec7e7c8f2994f9a6cef8a9ea55731e982b9c4887adc95d5",
    "k11_nonforced_cases.txt": "5ea361062ff6e7182528dcc24c384df4a1879170d4385ea74e619929002cfd42",
    "k11_nonforced_allowed.txt": "f257245778f887f1fb73f5fe5470ce640a7b3d81aaec3173c2656faf5f8e4c0b",
    "k12_all_tuples.txt": "ad39b64826c44632914ef90bda837e1a0f57e72f9edca34bab5d133510c54373",
    "k12_signatures_all.txt": "51c5c2836c19fd9b0acc72024d9d50b8500ce96bc6af7cf144ba6ec565d55efd",
    "k12_forced.txt": "efa61ea044d542d388243994d2829c18aac2d6b3fc453d729629b0e59b6e16ee",
    "k12_survD3.txt": "6c062bd3a8be21b25182432c4895fab6d4a2297a2f218d214c46f3d21549377d",
    "k12_cases_full.txt": "ef53e0ad9191f9b1e929d598df5f9a3753f41fa01dd3f7764cc75a42f6c49580",
    "k12_allowed_full.txt": "3501a883d7d86175b428e1704eef96c817f6a546631089a4887ffd63ba23227d",
}
D3_SHA = {
    "d3_m1_60.txt": "e031c4b3a6c200ec78cd71c035c32872337efacf65c32d64d7d91a98f9c23517",
    "d3_m2_60.txt": "dcbadf52e8291ac9c863c7ef25cadf351b54c3a1f2bab5b9b219ad69e509f3e7",
    "d3_m3_60.txt": "2b58b3164cc34e9371b4a15643cbaa6575e06ca809a7aaf25547894ecd87e5b1",
    "d3_m4_60.txt": "308cef64a8f2d2509453bd615fac671edd5856c7b1ea8371b788598b692a20d0",
    "d3_m5_60.txt": "bed25476b5c35212b59abab2d7762c4298b5374d356c6352c56fbb5a05bc24bd",
    "d3_m6.txt": "7d2c3898fdbc94a65b02b7831939e7767015c11f256c9dbf84409af5b9cf259d",
    "d3_m6_27_60.txt": "0d36410e6addb5aad48a48cc6badaddaacf10906d7dd8c525ad6ff64c76c4645",
}
K11_STREAM_SHA_RECORDED = "9a96d2f42f90e71f0b838bbc7a524a1126643eb33a86e217e733dea2b55c1508"
K12_STREAM_SHA_RECORDED = "70dd041b8436d0120351eac5b22d20458894e18f4088234b058bfe7e0d616b79"


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def macaulay2(h):
    if h <= 0:
        return 0
    rem = h
    parts = []
    kk = 0
    while comb(kk + 1, 2) <= rem:
        kk += 1
    deg = 2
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


MA2 = [macaulay2(h) for h in range(0, 3000)]


def load_d3():
    d3 = {}
    for mm in range(1, 6):
        for ln in open(os.path.join(DATA, "d3", "d3_m%d_60.txt" % mm)):
            a, b, c = map(int, ln.split())
            d3[(a, b)] = c
    for ln in open(os.path.join(DATA, "d3", "d3_m6.txt")):
        a, b, c = map(int, ln.split())
        d3[(a, b)] = c
    for ln in open(os.path.join(DATA, "d3", "d3_m6_27_60.txt")):
        p = ln.split()
        d3[(6, int(p[0].split("=")[1]))] = int(p[1].split("=")[1])
    return d3


def load_k_data(K):
    sigs = {}
    for ln in open(os.path.join(DATA, "k%d_signatures_all.txt" % K)):
        p = ln.split()
        a, a3, a4 = map(int, p[:3])
        dd = {x.split("=")[0]: int(x.split("=")[1]) for x in p[3:]}
        sigs[(a, a3, a4)] = dd
    tups = defaultdict(list)
    nlines = 0
    MAXA = comb(K + 1, 2)
    for ln in open(os.path.join(DATA, "k%d_all_tuples.txt" % K)):
        a, a3, a4, g, V, W = map(int, ln.split())
        nlines += 1
        sig = (a, a3, a4)
        assert sig in sigs
        assert 0 <= a <= g <= MAXA and V >= 0 and W >= 0
        assert V + W <= MA2[g], (K, sig, g, V, W, MA2[g])
        tups[sig].append((g, V, W))
    for sig, d in sigs.items():
        ts = tups[sig]
        assert len(ts) == len(set(ts)), (K, sig)
        assert min(t[2] for t in ts) == d["minW"]
        assert max(t[2] for t in ts) == d["maxW"]
        assert min(t[1] for t in ts) == d["minV"]
        assert max(t[0] for t in ts) == d["maxA2U"]
        assert (1 if all(t[0] == MAXA for t in ts) else 0) == d["allA2Umax"]
    forced = set()
    for ln in open(os.path.join(DATA, "k%d_forced.txt" % K)):
        if ln.strip():
            forced.add(tuple(map(int, ln.split())))
    pred = set(s for s in sigs if all(g == MAXA and V >= 1 for g, V, W in tups[s]))
    assert forced == pred
    kp1 = K + 1
    R = 3 * kp1 * (kp1 - 1) + comb(kp1, 3)
    DMAX = comb(kp1, 3) - 1
    for (a, a3, a4), d in sigs.items():
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        assert de == d["def"], (K, (a, a3, a4), de, d["def"])
        assert 0 <= de <= DMAX
    return sigs, tups, forced, nlines, R, DMAX


def audit_forced(K, sigs, tups, forced, R):
    MAXA = comb(K + 1, 2)
    surv = set()
    for ln in open(os.path.join(DATA, "k%d_survD3.txt" % K)):
        if ln.strip():
            s = tuple(map(int, ln.split()))
            assert s in forced and len(s) == 3
            surv.add(s)
    case_keys = {}
    p4dist = Counter()
    for ln in open(os.path.join(DATA, "k%d_cases_full.txt" % K)):
        p = ln.split()
        assert len(p) == 8 and p[0] == "forced", (K, ln)
        a, a3, a4, de, rho, p4, nallow = map(int, p[1:])
        sig = (a, a3, a4)
        key = (a, a3, a4, rho, p4)
        assert sig in surv and key not in case_keys
        assert de == R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        p4dist[p4] += 1
        case_keys[key] = (sig, de, nallow)
    assert len({v[0] for v in case_keys.values()}) == len(surv)
    groups = defaultdict(list)
    for ln in open(os.path.join(DATA, "k%d_allowed_full.txt" % K)):
        p = ln.split()
        assert len(p) == 9 and p[5] == "forced", (K, ln)
        a, a3, a4, rho, p4, U, V, W = map(int, [p[0], p[1], p[2], p[3], p[4], p[6], p[7], p[8]])
        key = (a, a3, a4, rho, p4)
        assert key in case_keys
        assert V >= 1 and W >= 0
        g = a + U
        assert g == MAXA, (K, key, U, g)
        assert V + W <= MA2[g], (K, key, U, V, W, g)
        groups[key].append((U, V, W))
    assert set(groups) == set(case_keys), (K, len(groups), len(case_keys))
    for key, (sig, de, nallow) in case_keys.items():
        assert len(groups[key]) == nallow
        assert len(set(groups[key])) == nallow
    return dict(surv_sigs=len(surv), cases=len(case_keys),
                p4=dict(sorted(p4dist.items())),
                allowed_lines=sum(len(v) for v in groups.values()),
                max_group=max(len(v) for v in groups.values()))


def audit_nonforced_files(K, sigs, tups, forced):
    MAXA = comb(K + 1, 2)
    case_keys = {}
    for ln in open(os.path.join(DATA, "k%d_nonforced_cases.txt" % K)):
        p = ln.split()
        assert len(p) == 9 and p[0] == "nonforced", (K, ln)
        a, a3, a4, de, rho, p4, dmax, nallow = map(int, p[1:])
        sig = (a, a3, a4)
        key = (a, a3, a4, rho, p4)
        assert sig in sigs and sig not in forced and key not in case_keys
        assert de == sigs[sig]["def"]
        assert 0 <= dmax <= MAXA
        case_keys[key] = (sig, de, p4, dmax, nallow)
    groups = defaultdict(list)
    for ln in open(os.path.join(DATA, "k%d_nonforced_allowed.txt" % K)):
        p = ln.split()
        assert len(p) == 9 and p[5] == "nonforced", (K, ln)
        a, a3, a4, rho, p4, U, V, W = map(int, [p[0], p[1], p[2], p[3], p[4], p[6], p[7], p[8]])
        key = (a, a3, a4, rho, p4)
        assert key in case_keys
        g = a + U
        assert a <= g <= MAXA and V >= 0 and W >= 0 and V + W <= MA2[g], (K, key, U, V, W, g)
        groups[key].append((U, V, W))
    assert set(groups) == set(case_keys)
    for key, (sig, de, p4, dmax, nallow) in case_keys.items():
        grp = groups[key]
        assert len(grp) == nallow and len(set(grp)) == nallow
        ming = min(key[0] + U for U, V, W in grp)
        assert dmax == MAXA - ming, (K, key, dmax, MAXA - ming)
    return dict(cases=len(case_keys), sigs=len({v[0] for v in case_keys.values()}),
                p4=dict(sorted(Counter(v[2] for v in case_keys.values()).items())),
                allowed_lines=sum(len(v) for v in groups.values()),
                max_group=max(len(v) for v in groups.values()))


def reduce_nonforced_independent(K, sigs, tups, forced, d3):
    kp1 = K + 1
    MAXA = comb(kp1, 2)
    R = 3 * kp1 * (kp1 - 1) + comb(kp1, 3)
    DMAX = comb(kp1, 3) - 1
    Ckp2 = comb(K + 2, 3)

    def d3ub(m, L):
        if L <= 0 or m <= 0:
            return 0
        if m > L:
            m = L
        if m <= 6:
            if (m, L) in d3:
                return d3[(m, L)]
            if m <= 4:
                return {1: 1, 2: 4, 3: 10, 4: 20}[m]
        return min(comb(m + 2, 3), L)

    raw = d3g = rng = 0
    raw_p4 = Counter(); d3_p4 = Counter(); rng_p4 = Counter()
    raw_s = set(); d3_s = set(); rng_s = set()
    for sig in sorted(sigs):
        if sig in forced:
            continue
        a, a3, a4 = sig
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        rmax = DMAX - de
        Lm4 = 3 * K + 2 * a + a3
        pm = rmax // Lm4
        ts = tups[sig]
        for p4 in range(pm + 1):
            rhimax = rmax - p4 * Lm4
            if rhimax < 0:
                continue
            mbase = K + 1 + a + a3 + a4 + p4
            for rho in range(rhimax + 1):
                raw += 1; raw_p4[p4] += 1; raw_s.add(sig)
                tau = mbase - rho
                T = 2 * mbase - rho
                b0 = (2 * tau) // 3 + 1
                L = T - 3 * b0
                good1 = good2 = False
                for g, V, W in ts:
                    ok1 = True
                    if V >= 1:
                        mup = K - a - (MAXA - g)
                        if mup < 0:
                            mup = 0
                        Cm = comb(mup + 2, 3)
                        dd = d3ub(mup, max(0, L))
                        ok1 = (V + W <= Ckp2 - Cm + dd)
                    if ok1:
                        good1 = True
                        A = a + (MAXA - g)
                        e1min = (tau + 1) // 2 if A == 0 else max(1, K + 1 - A)
                        Rb = min(T - 1, 3 * (tau - 2)) - max(tau, 3 * e1min) + 1
                        if W <= max(0, Rb):
                            good2 = True
                            break
                if good1:
                    d3g += 1; d3_p4[p4] += 1; d3_s.add(sig)
                if good2:
                    rng += 1; rng_p4[p4] += 1; rng_s.add(sig)
    return dict(
        K=K, d3mode="exact", nsigs=len(sigs), nforced=len(forced),
        nnonforced=len(sigs) - len(forced), distinct_all_tuples=None,
        raw=dict(sigs=len(raw_s), cases=raw, p4={str(k): v for k, v in sorted(raw_p4.items())}),
        d3gen=dict(sigs=len(d3_s), cases=d3g, p4={str(k): v for k, v in sorted(d3_p4.items())}),
        range=dict(sigs=len(rng_s), cases=rng, p4={str(k): v for k, v in sorted(rng_p4.items())}),
        eliminated=dict(cases=raw - rng, sigs=len(raw_s) - len(rng_s),
                        d3_cases=raw - d3g, d3_sigs=len(raw_s) - len(d3_s),
                        range_cases=d3g - rng, range_sigs=len(d3_s) - len(rng_s)))


def main():
    print("== A. canonical K=11/K=12 file SHA-256 checks ==")
    for fn, h in EXPECTED_SHA.items():
        got = sha(os.path.join(DATA, fn))
        assert got == h, (fn, got, h)
    for fn, h in D3_SHA.items():
        got = sha(os.path.join(DATA, "d3", fn))
        assert got == h, (fn, got, h)
    k11_stream_rec = open(os.path.join(AUD, "k11_stream.sha256")).read().split()[0]
    assert k11_stream_rec == K11_STREAM_SHA_RECORDED
    print("all 14 K11/K12 data hashes + 7 D3 tables match")
    print("recorded K11 stream sha:", K11_STREAM_SHA_RECORDED, "(saved D10 audit record)")
    print("recorded K12 stream sha:", K12_STREAM_SHA_RECORDED, "(D8 claim only; NOT re-enumerated)")

    d3 = load_d3()
    out = {"expected_sha": EXPECTED_SHA, "d3_sha": D3_SHA,
           "k11_stream_sha_recorded": K11_STREAM_SHA_RECORDED,
           "k12_stream_sha_recorded": K12_STREAM_SHA_RECORDED,
           "k12_stream_reenumerated": False}

    for K in (11, 12):
        print("== B. K=%d signatures/tuples/classification ==" % K)
        sigs, tups, forced, nlines, R, DMAX = load_k_data(K)
        nsol = sum(d["cnt"] for d in sigs.values())
        exp = {11: (4015, 214868, 55857478, 1323, 2692),
               12: (7824, 711686, 234358112, 2247, 5577)}[K]
        got = (len(sigs), nlines, nsol, len(forced), len(sigs) - len(forced))
        assert got == exp, (K, got, exp)
        print("K=%d sigs=%d tuples=%d nsol=%d forced=%d nonforced=%d" %
              ((K,) + got))
        out["k%d" % K] = {"signatures": len(sigs), "distinct_tuples": nlines,
                          "raw_solutions": nsol, "forced": len(forced),
                          "nonforced": len(sigs) - len(forced)}
        if K == 11:
            nf = audit_nonforced_files(K, sigs, tups, forced)
            print("K=11 nonforced files: cases=%d sigs=%d p4=%s allowed_lines=%d max_group=%d" %
                  (nf["cases"], nf["sigs"], nf["p4"], nf["allowed_lines"], nf["max_group"]))
            assert nf["cases"] == 129065 and nf["sigs"] == 2586
            assert nf["p4"] == {0: 120345, 1: 8708, 2: 12}
            assert nf["allowed_lines"] == 2016823 and nf["max_group"] == 169
            out["k11"]["nonforced_files"] = nf
        forced_info = audit_forced(K, sigs, tups, forced, R)
        print("K=%d forced-both files: surv_sigs=%d cases=%d p4=%s allowed_lines=%d max_group=%d" %
              (K, forced_info["surv_sigs"], forced_info["cases"], forced_info["p4"],
               forced_info["allowed_lines"], forced_info["max_group"]))
        if K == 11:
            assert forced_info == dict(surv_sigs=1172, cases=46687, p4={0: 46687},
                                       allowed_lines=627998, max_group=95), forced_info
        else:
            assert forced_info["surv_sigs"] == 2037 and forced_info["cases"] == 116858
            assert forced_info["p4"] == {0: 116345, 1: 513}, forced_info
            assert forced_info["allowed_lines"] == 2122287
        out["k%d" % K]["forced_files"] = forced_info

        print("== C. K=%d independent nonforced reduction (Lemmas 1-3) ==" % K)
        red = reduce_nonforced_independent(K, sigs, tups, forced, d3)
        red["distinct_all_tuples"] = nlines
        ref = json.load(open(os.path.join(AUD, "nonforced_k%d_exact.json" % K)))
        assert red == ref, (K, red, ref)
        if K == 11:
            assert red["raw"]["cases"] == 148260 and red["d3gen"]["cases"] == 137188
            assert red["range"]["cases"] == 129065 and red["range"]["sigs"] == 2586
            assert red["range"]["p4"] == {"0": 120345, "1": 8708, "2": 12}
        else:
            assert red["raw"]["cases"] == 391621 and red["d3gen"]["cases"] == 362823
            assert red["range"]["cases"] == 348219 and red["range"]["sigs"] == 5421
            assert red["range"]["p4"] == {"0": 319407, "1": 28345, "2": 467}
        print("K=%d nonforced reduction matches D10 audit JSON: raw=%d d3=%d range=%d cases/%d sigs" %
              (K, red["raw"]["cases"], red["d3gen"]["cases"], red["range"]["cases"],
               red["range"]["sigs"]))
        out["k%d" % K]["nonforced_reduction"] = red
        out["k%d" % K]["nonforced_reduction_json_sha"] = hashlib.sha256(
            json.dumps(red, sort_keys=True, indent=2).encode()).hexdigest()

    with open(os.path.join(LOGDIR, "k11_k12_audit.json"), "w") as f:
        json.dump(out, f, indent=2, sort_keys=True)
    print("K11_K12_AUDIT_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
