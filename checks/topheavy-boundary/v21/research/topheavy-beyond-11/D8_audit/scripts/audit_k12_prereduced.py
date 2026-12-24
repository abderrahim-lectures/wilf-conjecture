#!/usr/bin/env python3
"""D8 independent re-derivation and byte comparison of the K=12 search-ready
forced-both data (D6 package) and nonforced reduced data (D7 package).

Fresh implementation from the saved D10 K=12 tuples/signatures/D3 tables;
no prior verifier or generator code is executed for the claims.

Checks (exact integers / SHA-256 only):
  * K12_forced/data/k12_forced_cases_search.txt == independent byte stream
    "forced a2 a3 a4 def rho p4 0 nallow" from D10 k12_cases_full.txt
    (116,858 rows; expected SHA 3b3f951b...); k12_allowed_full.txt SHA
    3501a883...; group sizes == nallow, max group 200, U+a2 == 78, V>=1.
  * K12_nonforced/data/k12_nonforced_cases.txt and k12_nonforced_allowed.txt
    == independent byte streams from the general-K Lemmas 1-3 reduction
    over D10 k12_all_tuples.txt with exact D3 tables (348,219 cases / 5,421
    sigs / p4 319407,28345,467; 12,041,709 allowed lines; dmax =
    78 - min(a2+U); max group 367).
Writes the independently generated copies under work/k12_prereduced/ for
byte comparison (cmp) and logs sha256 values.
Prints K12_PREREDUCED_AUDIT_PASSED.
"""
import hashlib
import os
import sys
from collections import Counter, defaultdict
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
DATA = os.path.join(D10, "data")
D6 = os.path.join(REPO, "research", "topheavy-beyond-11", "K12_forced")
D7 = os.path.join(REPO, "research", "topheavy-beyond-11", "K12_nonforced")
LOGDIR = os.path.join(PKG, "logs")
WORK = os.path.join(PKG, "work", "k12_prereduced")
os.makedirs(LOGDIR, exist_ok=True)
os.makedirs(WORK, exist_ok=True)

K = 12
MAXA = comb(K + 1, 2)
R = 3 * (K + 1) * K + comb(K + 1, 3)
DMAX = comb(K + 1, 3) - 1
C3TOT = comb(K + 2, 3)
assert (MAXA, R, DMAX, C3TOT) == (78, 754, 285, 364)
SHA_FORCED_SEARCH_EXPECT = "3b3f951bdd8b32686fe6439b4d1ed3c6bca33a035fd4b5f1bfe6920a644e5e18"
SHA_FORCED_ALLOWED_EXPECT = "3501a883d7d86175b428e1704eef96c817f6a546631089a4887ffd63ba23227d"
SHA_NF_CASES_EXPECT = "e91c5770ccd2b78acce2ae4486ac9a73c302aa39ca5a68c5eb373e2ca442e516"
SHA_NF_ALLOWED_EXPECT = "36c5fcb3f42354f76a093b051c85bf808dc28a8a1f4c8726088e41950848bb2c"


def sha_stream(fp):
    h = hashlib.sha256()
    fp.seek(0)
    for b in iter(lambda: fp.read(1 << 20), b""):
        h.update(b)
    return h.hexdigest()


def load_d3_exact():
    d3 = {}
    for m in range(1, 6):
        for ln in open(os.path.join(DATA, "d3", "d3_m%d_60.txt" % m)):
            a, b, c = map(int, ln.split())
            assert a == m
            d3[(a, b)] = c
    for ln in open(os.path.join(DATA, "d3", "d3_m6.txt")):
        a, b, c = map(int, ln.split())
        assert a == 6
        d3[(a, b)] = c
    for ln in open(os.path.join(DATA, "d3", "d3_m6_27_60.txt")):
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


def main():
    out = []

    def log(s):
        print(s)
        out.append(s)

    # ---------- forced-both search-ready file (independent conversion) -----
    log("== A. K12_forced search-ready cases / allowed ==")
    forced_search_src = os.path.join(D10, "data", "k12_cases_full.txt")
    tmp = os.path.join(WORK, "forced_cases_search.txt")
    nrows = 0
    keys = set()
    nallow_idx = {}
    p4dist = Counter()
    with open(tmp, "wb") as fo:
        for ln in open(forced_search_src):
            p = ln.split()
            if not p:
                continue
            assert len(p) == 8 and p[0] == "forced", ln
            a2, a3, a4, de, rho, p4, nallow = map(int, p[1:])
            assert de == R + (2 * K - 2) * a2 + (K - 3) * a3 - 4 * a4
            key = (a2, a3, a4, de, rho, p4)
            assert key not in keys
            keys.add(key)
            nallow_idx[(a2, a3, a4, rho, p4)] = nallow
            p4dist[p4] += 1
            fo.write(("forced %d %d %d %d %d %d %d %d\n" %
                      (a2, a3, a4, de, rho, p4, 0, nallow)).encode())
            nrows += 1
    assert nrows == 116858 and dict(sorted(p4dist.items())) == {0: 116345, 1: 513}
    with open(tmp, "rb") as f:
        got_f = sha_stream(f)
    assert got_f == SHA_FORCED_SEARCH_EXPECT, got_f
    d6f = os.path.join(D6, "data", "k12_forced_cases_search.txt")
    assert sha_stream(open(d6f, "rb")) == got_f
    assert open(d6f, "rb").read() == open(tmp, "rb").read()
    log("forced search-ready cases: %d rows, sha=%s (byte-identical to D6 data)" % (nrows, got_f))
    # allowed_full from D10 = D6 copy: parse groups and verify counts
    allowed_src = os.path.join(D10, "data", "k12_allowed_full.txt")
    assert sha_stream(open(allowed_src, "rb")) == SHA_FORCED_ALLOWED_EXPECT
    d6a = os.path.join(D6, "data", "k12_allowed_full.txt")
    assert open(d6a, "rb").read() == open(allowed_src, "rb").read()
    gcnt = Counter()
    maxg = 0
    nlines = 0
    with open(allowed_src) as f:
        for ln in f:
            p = ln.split()
            if not p:
                continue
            assert len(p) == 9 and p[5] == "forced", ln
            a2, a3, a4, rho, p4 = map(int, p[:5])
            U, V, W = map(int, p[6:])
            assert U + a2 == MAXA and V >= 1 and W >= 0
            gcnt[(a2, a3, a4, rho, p4)] += 1
            if gcnt[(a2, a3, a4, rho, p4)] > maxg:
                maxg = gcnt[(a2, a3, a4, rho, p4)]
            nlines += 1
    assert nlines == 2122287
    assert len(gcnt) == 116858 and set(gcnt) == set(nallow_idx)
    for k, v in nallow_idx.items():
        assert gcnt[k] == v
    assert maxg == 200
    log("forced allowed full: %d lines / %d groups / max_group=%d / every U+a2=78, V>=1, sizes==nallow" %
        (nlines, len(gcnt), maxg))
    assert len({(k[0], k[1], k[2]) for k in keys}) == 2037

    # ---------- nonforced reduction (independent byte streams) -------------
    log("== B. K12_nonforced reduced cases / allowed (independent Lemmas 1-3) ==")
    sigs = {}
    for ln in open(os.path.join(DATA, "k12_signatures_all.txt")):
        p = ln.split()
        a, a3, a4 = map(int, p[:3])
        d = {x.split("=")[0]: int(x.split("=")[1]) for x in p[3:]}
        assert d["def"] == R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        sigs[(a, a3, a4)] = d
    forced = set(tuple(map(int, l.split())) for l in open(os.path.join(DATA, "k12_forced.txt")) if l.strip())
    tups = defaultdict(list)
    last_sig = None
    for ln in open(os.path.join(DATA, "k12_all_tuples.txt")):
        a, a3, a4, g, V, W = map(int, ln.split())
        sig = (a, a3, a4)
        t = (g, V, W)
        if sig == last_sig:
            assert t > tups[sig][-1]
        tups[sig].append(t)
        last_sig = sig
    d3 = load_d3_exact()
    d3ub = d3ub_factory(d3)
    nf_cases_path = os.path.join(WORK, "nonforced_cases.txt")
    nf_allow_path = os.path.join(WORK, "nonforced_allowed.txt")
    rows = []
    p4dist = Counter()
    allow_groups = {}
    for sig in sorted(sigs):
        if sig in forced:
            continue
        a, a3, a4 = sig
        de = sigs[sig]["def"]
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
                tau = mbase - rho
                T = 2 * mbase - rho
                b0 = (2 * tau) // 3 + 1
                L = T - 3 * b0
                good2 = []
                for g, V, W in ts:
                    if V >= 1:
                        mup = K - a - (MAXA - g)
                        if mup < 0:
                            mup = 0
                        dd = d3ub(mup, max(0, L))
                        ok1 = (V + W <= C3TOT - comb(mup + 2, 3) + dd)
                    else:
                        ok1 = True
                    if ok1:
                        A = a + (MAXA - g)
                        e1min = (tau + 1) // 2 if A == 0 else max(1, K + 1 - A)
                        Rb = min(T - 1, 3 * (tau - 2)) - max(tau, 3 * e1min) + 1
                        if Rb < 0:
                            Rb = 0
                        if W <= Rb:
                            good2.append((g - a, V, W))
                if good2:
                    rows.append((a, a3, a4, de, rho, p4, len(good2)))
                    p4dist[p4] += 1
                    allow_groups[(a, a3, a4, rho, p4)] = good2
    assert len(rows) == 348219, len(rows)
    assert len({(r[0], r[1], r[2]) for r in rows}) == 5421
    assert dict(sorted(p4dist.items())) == {0: 319407, 1: 28345, 2: 467}
    dmax_dist = Counter()
    maxgrp = 0
    with open(nf_cases_path, "wb") as f:
        for a, a3, a4, de, rho, p4, nallow in rows:
            grp = allow_groups[(a, a3, a4, rho, p4)]
            ming = min(a + U for U, V, W in grp)
            dmax = MAXA - ming
            dmax_dist[dmax] += 1
            if nallow > maxgrp:
                maxgrp = nallow
            f.write(("nonforced %d %d %d %d %d %d %d %d\n" %
                     (a, a3, a4, de, rho, p4, dmax, nallow)).encode())
    total_allowed = sum(len(v) for v in allow_groups.values())
    assert total_allowed == 12041709, total_allowed
    assert maxgrp == 367, maxgrp
    with open(nf_allow_path, "wb") as f:
        for key in sorted(allow_groups):
            a, a3, a4, rho, p4 = key
            for U, V, W in allow_groups[key]:
                f.write(("%d %d %d %d %d nonforced %d %d %d\n" %
                         (a, a3, a4, rho, p4, U, V, W)).encode())
    with open(nf_cases_path, "rb") as f:
        got_c = sha_stream(f)
    with open(nf_allow_path, "rb") as f:
        got_a = sha_stream(f)
    assert got_c == SHA_NF_CASES_EXPECT, got_c
    assert got_a == SHA_NF_ALLOWED_EXPECT, got_a
    d7c = os.path.join(D7, "data", "k12_nonforced_cases.txt")
    d7a = os.path.join(D7, "data", "k12_nonforced_allowed.txt")
    assert open(d7c, "rb").read() == open(nf_cases_path, "rb").read()
    assert open(d7a, "rb").read() == open(nf_allow_path, "rb").read()
    log("nonforced cases: %d rows / 5421 sigs / p4=%s / dmax dist=%s" %
        (len(rows), dict(sorted(p4dist.items())), dict(sorted(dmax_dist.items()))))
    log("nonforced allowed: %d lines / %d groups / max_group=%d" %
        (total_allowed, len(allow_groups), maxgrp))
    log("nonforced file SHAs match independent regeneration and D7 data byte-identically: cases=%s allowed=%s" %
        (got_c, got_a))
    log("K12_PREREDUCED_AUDIT_PASSED")
    with open(os.path.join(LOGDIR, "k12_prereduced_audit.log"), "w") as f:
        f.write("\n".join(out) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
