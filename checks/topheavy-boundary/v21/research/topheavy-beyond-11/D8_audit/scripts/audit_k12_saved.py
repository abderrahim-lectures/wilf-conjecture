#!/usr/bin/env python3
"""D8 independent audit of the saved K=12 D10 data and reductions.

Fresh implementation for beyond-11 D8 (does not import any prior verifier code).
Exact Python integers and SHA-256 only; no floating point.

What is checked from the saved D10 files (research/topheavy-beyond-9/D10/data):
  A. Pinned SHA-256 of all six K=12 data files and the seven D3 tables, plus
     the saved nonforced_k12_exact.json against its pinned SHA.
  B. Internal exact consistency of k12_signatures_all.txt and
     k12_all_tuples.txt: 7,824 signatures; 711,686 distinct tuples sorted per
     signature; 234,358,112 raw solutions; 2,247 forced-both + 5,577
     nonforced; defect formula 754 + 22*a2 + 9*a3 - 4*a4 in [0,285];
     signature min/max statistics recomputed from tuples; Macaulay bound
     V+W <= M_2(alpha2+U).
  C. Re-derivation of the saved forced-both reduction from the forced
     signatures and their tuples: bound A survival, sharpened-D3 survival
     (k12_survD3.txt), all p4>=0 case rows (k12_cases_full.txt) and allowed
     tuples (k12_allowed_full.txt); byte-identical to the saved files.
  D. Independent re-derivation of the general-K Lemmas 1-3 nonforced
     reduction (raw 391,621 -> D3gen 362,823 -> range 348,219 cases /
     5,421 signatures, p4 319,407/28,345/467) and equality with the saved
     audit JSON and its pinned SHA.

The recorded raw K=12 stream SHA-256 is reported as a claim only; it is not
re-enumerated here (see audit_k12_stream.py for D5's fresh reproduction).
Writes logs/k12_saved_audit.json and prints K12_SAVED_AUDIT_PASSED.
"""
import hashlib
import json
import os
import sys
from collections import Counter, defaultdict
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
DATA = os.path.join(D10, "data")
AUD = os.path.join(D10, "audit")
LOGDIR = os.path.join(PKG, "logs")
os.makedirs(LOGDIR, exist_ok=True)

K = 12
KP1 = K + 1
MAXA = comb(KP1, 2)          # 78
R = 3 * KP1 * (KP1 - 1) + comb(KP1, 3)   # 754
DMAX = comb(KP1, 3) - 1      # 285
C3TOT = comb(K + 2, 3)       # 364
assert (MAXA, R, DMAX, C3TOT) == (78, 754, 285, 364)

SHA_PIN = {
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
SHA_NONF_JSON = "380ba7850bfcf5e10adc37e381944475f47648b9a60c6eb78b2a6739f55db439"
STREAM_SHA_RECORDED = "70dd041b8436d0120351eac5b22d20458894e18f4088234b058bfe7e0d616b79"


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def macc2(h):
    """Macaulay 2-nd Hilbert function M_2(h), exact integer implementation of
    the analyze_k.cpp macc(h, 2) (binomial expansion, shifted)."""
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
    s = 0
    for a, b in parts:
        s += comb(a + 1, b + 1)
    return s


MA2 = [macc2(h) for h in range(0, 3201)]


def load_d3():
    """Return (exact_table, analyze_k_buggy_table).

    exact_table parses d3_m6_27_60.txt values correctly (second field).
    The saved D10 forced-both files were produced by analyze_k.cpp whose
    parser reads the first '=' twice, so for L=27..60 it sets D3(6,L)=L
    (a documented overestimate for L>=38 that only weakens the filter).
    """
    exact = {}
    for m in range(1, 6):
        for ln in open(os.path.join(DATA, "d3", "d3_m%d_60.txt" % m)):
            a, b, c = map(int, ln.split())
            assert a == m
            exact[(a, b)] = c
    for ln in open(os.path.join(DATA, "d3", "d3_m6.txt")):
        a, b, c = map(int, ln.split())
        assert a == 6
        exact[(a, b)] = c
    buggy = dict(exact)
    over = []
    for ln in open(os.path.join(DATA, "d3", "d3_m6_27_60.txt")):
        s = ln.strip()
        if not s:
            continue
        parts = s.split()
        L = int(parts[0].split("=")[1])
        v = int(parts[1].split("=")[1])
        exact[(6, L)] = v
        buggy[(6, L)] = L  # analyze_k.cpp atoi(s.c_str()+2)
        if L != v:
            over.append((L, v))
    assert over, "expected overestimated D3_6 rows"
    return exact, buggy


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


def load_sigs():
    sigs = {}
    order = []
    for ln in open(os.path.join(DATA, "k12_signatures_all.txt")):
        p = ln.split()
        a, a3, a4 = map(int, p[:3])
        dd = {}
        for x in p[3:]:
            k, v = x.split("=")
            dd[k] = int(v)
        sig = (a, a3, a4)
        assert sig not in sigs
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        assert de == dd["def"], (sig, de, dd)
        assert 0 <= de <= DMAX, (sig, de)
        assert dd["allA2Umax"] in (0, 1)
        assert dd["cnt"] >= 1
        sigs[sig] = dd
        order.append(sig)
    assert order == sorted(order), "signature file not lexicographically sorted"
    return sigs


def main():
    log = []

    def out(s):
        print(s)
        log.append(s)

    out("== A. pinned SHA-256 checks (D10 K=12 data, D3 tables, audit JSON) ==")
    for fn, h in SHA_PIN.items():
        got = sha(os.path.join(DATA, fn))
        assert got == h, (fn, got, h)
    for fn, h in D3_SHA.items():
        got = sha(os.path.join(DATA, "d3", fn))
        assert got == h, (fn, got, h)
    nonf_json_path = os.path.join(AUD, "nonforced_k12_exact.json")
    nonf_json_sha = sha(nonf_json_path)
    assert nonf_json_sha == SHA_NONF_JSON, nonf_json_sha
    out("pinned files OK: %d K12 data + %d D3 + nonforced JSON sha=%s" %
        (len(SHA_PIN), len(D3_SHA), nonf_json_sha))

    out("== B. signatures / tuples / classification ==")
    sigs = load_sigs()
    tups = defaultdict(list)
    nt = 0
    last_sig = None
    last_tup = None
    for ln in open(os.path.join(DATA, "k12_all_tuples.txt")):
        a, a3, a4, g, V, W = map(int, ln.split())
        nt += 1
        sig = (a, a3, a4)
        assert sig in sigs, sig
        assert a <= g <= MAXA, (sig, g)
        assert V >= 0 and W >= 0, (sig, g, V, W)
        assert g <= 3200 and V + W <= 3200
        assert V + W <= MA2[g], (sig, g, V, W, MA2[g])
        t = (g, V, W)
        if sig == last_sig:
            assert t > last_tup, ("tuple order/duplicate", sig, t, last_tup)
        else:
            if last_sig is not None:
                assert sig > last_sig, "signature order in tuples file"
        tups[sig].append(t)
        last_sig = sig
        last_tup = t
    assert nt == 711686, nt
    assert len(sigs) == 7824, len(sigs)
    assert set(tups) == set(sigs)
    nsol = sum(d["cnt"] for d in sigs.values())
    assert nsol == 234358112, nsol
    for sig, d in sigs.items():
        ts = tups[sig]
        assert len(ts) == len(set(ts))
        assert min(t[2] for t in ts) == d["minW"], sig
        assert max(t[2] for t in ts) == d["maxW"], sig
        assert min(t[1] for t in ts) == d["minV"], sig
        assert max(t[0] for t in ts) == d["maxA2U"], sig
        assert max(t[0] for t in ts) <= MAXA
        allmax = 1 if all(t[0] == MAXA for t in ts) else 0
        assert allmax == d["allA2Umax"], sig
    forced_pred = {s for s, ts in tups.items()
                   if all(g == MAXA for g, V, W in ts) and min(V for g, V, W in ts) >= 1}
    forced = set()
    for ln in open(os.path.join(DATA, "k12_forced.txt")):
        if ln.strip():
            p = tuple(map(int, ln.split()))
            assert len(p) == 3
            forced.add(p)
    assert len(forced) == 2247 and forced == forced_pred, (len(forced), len(forced_pred))
    out("sigs=7824 tuples=711686 nsol=234358112 forced=2247 nonforced=5577 (classification exact)")

    out("== C. forced-both reduction re-derivation (bound A + sharp D3) ==")
    d3_exact, d3_buggy = load_d3()
    d3ub_exact = d3ub_factory(d3_exact)
    d3ub = d3ub_factory(d3_buggy)
    forced_sorted = sorted(forced)
    killA = []
    survA = []
    for sig in forced_sorted:
        a, a3, a4 = sig
        ts = tups[sig]
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        rmax = DMAX - de
        nA = K + 2 - a
        cA = comb(nA, 3) if nA >= 3 else 0
        bA = C3TOT - cA + max(0, rmax - 1)
        minW = min(W for g, V, W in ts)
        if minW > bA:
            killA.append(sig)
        else:
            survA.append(sig)
    surv_saved = []
    for ln in open(os.path.join(DATA, "k12_survD3.txt")):
        if ln.strip():
            surv_saved.append(tuple(map(int, ln.split())))
    assert surv_saved == sorted(surv_saved)
    out("bound A: kills=%d leaves=%d" % (len(killA), len(survA)))

    # reconstruct cases_full and allowed_full exactly as analyze_k does
    cases_bytes = []
    allowed_groups = {}
    p4dist = Counter()
    group_count = 0
    max_group = 0
    total_allowed = 0
    case_keys = {}
    pmax1_sigs = 0
    surv_d3_mine = []
    for sig in survA:
        a, a3, a4 = sig
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        rmax = DMAX - de
        Lm4 = 3 * K + 2 * a + a3
        pm = rmax // Lm4
        if pm >= 1:
            pmax1_sigs += 1
        m0 = K + 1 + a + a3 + a4
        mup = max(0, K - a)
        Cm = comb(mup + 2, 3)
        ts = tups[sig]  # forced: all g=MAXA (assert), sorted by (g,V,W)

        sig_has_case = [False]

        def collect(m0cur, rhimax, p4):
            nonlocal group_count, max_group, total_allowed
            for rho in range(0, rhimax + 1):
                tau = m0cur - rho
                T = 2 * tau + rho
                b0 = (2 * tau) // 3 + 1
                L = T - 3 * b0
                dd = d3ub(mup, max(0, L))
                kept = []
                for g, V, W in ts:
                    assert g == MAXA
                    if V < 1:
                        continue
                    if V + W <= C3TOT - Cm + dd:
                        kept.append((g - a, V, W))
                if kept:
                    sig_has_case[0] = True
                    key = (a, a3, a4, rho, p4)
                    assert key not in case_keys
                    case_keys[key] = (sig, de, len(kept))
                    cases_bytes.append(("forced %d %d %d %d %d %d %d\n" %
                                        (a, a3, a4, de, rho, p4, len(kept))).encode())
                    p4dist[p4] += 1
                    group_count += 1
                    total_allowed += len(kept)
                    if len(kept) > max_group:
                        max_group = len(kept)
                    allowed_groups[key] = kept

        collect(m0, rmax, 0)
        for p4 in range(1, pm + 1):
            rhimax = rmax - p4 * Lm4
            if rhimax < 0:
                continue
            collect(m0 + p4, rhimax, p4)
        if sig_has_case[0]:
            surv_d3_mine.append(sig)
    assert surv_saved == surv_d3_mine, (len(surv_saved), len(surv_d3_mine))
    out("sharp D3 survivors=%d (saved k12_survD3 matches exactly; D3 kills=%d)" %
        (len(surv_d3_mine), len(survA) - len(surv_d3_mine)))
    # exact-table filter: must keep a subset of the saved (buggy-superset) cases
    exact_groups = {}
    exact_surv = set()
    exact_cases = 0
    exact_allowed = 0
    for sig in survA:
        a, a3, a4 = sig
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        rmax = DMAX - de
        Lm4 = 3 * K + 2 * a + a3
        pm = rmax // Lm4
        m0 = K + 1 + a + a3 + a4
        mup = max(0, K - a)
        Cm = comb(mup + 2, 3)
        ts = tups[sig]
        for p4 in range(pm + 1):
            rhimax = rmax - p4 * Lm4
            if rhimax < 0:
                continue
            m0cur = m0 + p4
            for rho in range(rhimax + 1):
                tau = m0cur - rho
                T = 2 * tau + rho
                b0 = (2 * tau) // 3 + 1
                L = T - 3 * b0
                dd = d3ub_exact(mup, max(0, L))
                kept = [(g - a, V, W) for g, V, W in ts
                        if V >= 1 and V + W <= C3TOT - Cm + dd]
                if kept:
                    exact_surv.add(sig)
                    exact_cases += 1
                    exact_allowed += len(kept)
                    exact_groups[(a, a3, a4, rho, p4)] = kept
    assert exact_surv <= set(surv_saved), "exact D3 survivor not in saved superset"
    saved_groups = {}
    for ln in open(os.path.join(DATA, "k12_allowed_full.txt")):
        p = ln.split()
        key = (int(p[0]), int(p[1]), int(p[2]), int(p[3]), int(p[4]))
        saved_groups.setdefault(key, set()).add((int(p[6]), int(p[7]), int(p[8])))
    for key, kept in exact_groups.items():
        assert key in saved_groups, ("exact case missing from saved", key)
        assert set(kept) <= saved_groups[key], ("exact tuple missing from saved", key)
    out("exact-table D3 filter: survivors=%d cases=%d allowed_lines=%d (strict subset of saved superset)" %
        (len(exact_surv), exact_cases, exact_allowed))
    # analyze_k writes allowed_full iterating its std::map keyed by
    # (a,a3,a4,rho,p4), i.e. lexicographic key order, tuples in sorted order.
    allowed_lines = []
    for key in sorted(allowed_groups):
        a, a3, a4, rho, p4 = key
        for U, V, W in allowed_groups[key]:
            allowed_lines.append(("%d %d %d %d %d forced %d %d %d\n" %
                                  (a, a3, a4, rho, p4, U, V, W)).encode())
    reg_cases = b"".join(cases_bytes)
    reg_allowed = b"".join(allowed_lines)
    saved_cases = open(os.path.join(DATA, "k12_cases_full.txt"), "rb").read()
    saved_allowed = open(os.path.join(DATA, "k12_allowed_full.txt"), "rb").read()
    assert reg_cases == saved_cases, (len(reg_cases), len(saved_cases),
                                      hashlib.sha256(reg_cases).hexdigest())
    assert reg_allowed == saved_allowed, (len(reg_allowed), len(saved_allowed),
                                          hashlib.sha256(reg_allowed).hexdigest())
    assert len(cases_bytes) == 116858, len(cases_bytes)
    assert dict(sorted(p4dist.items())) == {0: 116345, 1: 513}, p4dist
    assert total_allowed == 2122287, total_allowed
    assert group_count == 116858
    assert max_group == 200, max_group
    out("forced cases=%d p4=%s allowed_lines=%d max_group=%d pmax1_sigs=%d (rebuilt byte-identical)" %
        (len(cases_bytes), dict(sorted(p4dist.items())), total_allowed, max_group, pmax1_sigs))
    assert len(case_keys) == 116858

    out("== D. nonforced reduction re-derivation (general-K Lemmas 1-3) ==")
    d3ub = d3ub_exact
    raw = d3g = rng = 0
    raw_p4 = Counter()
    d3_p4 = Counter()
    rng_p4 = Counter()
    raw_s, d3_s, rng_s = set(), set(), set()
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
                raw += 1
                raw_p4[p4] += 1
                raw_s.add(sig)
                m = mbase
                tau = m - rho
                T = 2 * m - rho
                b0 = (2 * tau) // 3 + 1
                L = T - 3 * b0
                good1 = False
                good2 = False
                for g, V, W in ts:
                    if V >= 1:
                        mup = K - a - (MAXA - g)
                        if mup < 0:
                            mup = 0
                        Cm = comb(mup + 2, 3)
                        dd = d3ub(mup, max(0, L))
                        ok1 = (V + W <= C3TOT - Cm + dd)
                    else:
                        ok1 = True
                    if ok1:
                        good1 = True
                        A = a + (MAXA - g)
                        if A == 0:
                            e1min = (tau + 1) // 2
                        else:
                            e1min = K + 1 - A
                            if e1min < 1:
                                e1min = 1
                        Rb = min(T - 1, 3 * (tau - 2)) - max(tau, 3 * e1min) + 1
                        if Rb < 0:
                            Rb = 0
                        if W <= Rb:
                            good2 = True
                if good1:
                    d3g += 1
                    d3_p4[p4] += 1
                    d3_s.add(sig)
                if good2:
                    rng += 1
                    rng_p4[p4] += 1
                    rng_s.add(sig)
    red = dict(
        K=K, d3mode="exact", nsigs=len(sigs), nforced=len(forced),
        nnonforced=len(sigs) - len(forced), distinct_all_tuples=nt,
        raw=dict(sigs=len(raw_s), cases=raw, p4={str(k): v for k, v in sorted(raw_p4.items())}),
        d3gen=dict(sigs=len(d3_s), cases=d3g, p4={str(k): v for k, v in sorted(d3_p4.items())}),
        range=dict(sigs=len(rng_s), cases=rng, p4={str(k): v for k, v in sorted(rng_p4.items())}),
        eliminated=dict(cases=raw - rng, sigs=len(raw_s) - len(rng_s),
                        d3_cases=raw - d3g, d3_sigs=len(raw_s) - len(d3_s),
                        range_cases=d3g - rng, range_sigs=len(d3_s) - len(rng_s)))
    ref = json.load(open(nonf_json_path))
    assert red == ref, (red, ref)
    assert red["raw"]["cases"] == 391621 and red["raw"]["sigs"] == 5577
    assert red["d3gen"]["cases"] == 362823 and red["d3gen"]["sigs"] == 5493
    assert red["range"]["cases"] == 348219 and red["range"]["sigs"] == 5421
    assert red["range"]["p4"] == {"0": 319407, "1": 28345, "2": 467}
    out("nonforced reduction exact: raw %d -> D3gen %d -> range %d cases / %d sigs; p4 %s" %
        (raw, d3g, rng, len(rng_s), red["range"]["p4"]))

    result = {
        "k12_data_sha": SHA_PIN,
        "d3_sha": D3_SHA,
        "nonforced_json_sha": nonf_json_sha,
        "k12_stream_sha_recorded": STREAM_SHA_RECORDED,
        "k12_stream_reenumerated_here": False,
        "signatures": 7824, "distinct_tuples": 711686,
        "raw_solutions": 234358112, "forced": 2247, "nonforced": 5577,
        "forced_reduction": {
            "boundA_kills": len(killA), "boundA_survivors": len(survA),
            "d3_kills": len(survA) - len(surv_saved),
            "d3_survivors": len(surv_saved), "cases": len(cases_bytes),
            "exact_d3_survivors": len(exact_surv), "exact_d3_cases": exact_cases,
            "exact_d3_allowed_lines": exact_allowed,
            "p4": {str(k): v for k, v in sorted(p4dist.items())},
            "allowed_lines": total_allowed, "max_group": max_group,
            "pmax1_sigs": pmax1_sigs,
            "cases_sha": hashlib.sha256(reg_cases).hexdigest(),
            "allowed_sha": hashlib.sha256(reg_allowed).hexdigest(),
        },
        "nonforced_reduction": red,
        "status": "K12_SAVED_AUDIT_PASSED",
    }
    with open(os.path.join(LOGDIR, "k12_saved_audit.json"), "w") as f:
        json.dump(result, f, indent=2, sort_keys=True)
        f.write("\n")
    out("K12_SAVED_AUDIT_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
