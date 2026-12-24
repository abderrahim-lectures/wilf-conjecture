#!/usr/bin/env python3
"""Build the search-ready canonical K=11 forced-both cases file.

Input : research/topheavy-beyond-9/D10/data/k11_cases_full.txt
        format: "forced a2 a3 a4 def rho p4 nallow" (8 fields; no dmax)
Output: data/k11_forced_cases_search.txt
        format: "forced a2 a3 a4 def rho p4 dmax nallow" (9 fields; engine needs dmax)
All forced-both allowed tuples have g=MAXA=66, hence loss = MAXA-g = 0 and
dmax=0.  Exact integer checks only.
"""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10", "data")

K = 11
MAXA = K * (K + 1) // 2  # 66


def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def main():
    cases_src = os.path.join(D10, "k11_cases_full.txt")
    allow_src = os.path.join(D10, "k11_allowed_full.txt")
    surv_src = os.path.join(D10, "k11_survD3.txt")
    assert sha(cases_src) == "7696251fad307c9cb4f7a0514b4f5c131d0195be2dea1c96b92748a89df9f673"
    assert sha(allow_src) == "6a17d478aab69f995ec7e7c8f2994f9a6cef8a9ea55731e982b9c4887adc95d5"
    assert sha(surv_src) == "a5e9f5f2d2ca3c1f7a5fcae44a7d92d3e22ee06354aa289c64e7cb46ad0b324b"

    rows = []
    keys = set()
    sigs = set()
    nallow_expect = {}
    with open(cases_src) as f:
        for ln in f:
            p = ln.split()
            assert len(p) == 8 and p[0] == "forced", ln
            a2, a3, a4, de, rho, p4, nallow = map(int, p[1:])
            de_chk = 616 + 20 * a2 + 8 * a3 - 4 * a4
            assert de == de_chk, (ln, de_chk)
            key = (a2, a3, a4, de, rho, p4)
            assert key not in keys, key
            keys.add(key)
            sigs.add((a2, a3, a4))
            nallow_expect[(a2, a3, a4, rho, p4)] = nallow
            rows.append((a2, a3, a4, de, rho, p4, 0, nallow))
    assert len(rows) == 46687, len(rows)
    surv = set(tuple(map(int, ln.split())) for ln in open(surv_src) if ln.strip())
    assert len(surv) == 1172
    assert sigs == surv, (len(sigs), len(surv))

    # allowed file: a2 a3 a4 rho p4 forced U V W, U = g - a2, g = MAXA (forced)
    group = {}
    nlines = 0
    maxg = 0
    with open(allow_src) as f:
        for ln in f:
            p = ln.split()
            assert len(p) == 9 and p[5] == "forced", ln
            a2, a3, a4, rho, p4, U, V, W = map(int, [p[0], p[1], p[2], p[3], p[4], p[6], p[7], p[8]])
            assert U + a2 == MAXA, (ln, a2, U)  # loss = MAXA - g = 0 forced
            assert 0 <= V and 0 <= W
            k = (a2, a3, a4, rho, p4)
            assert k in nallow_expect, k
            group.setdefault(k, []).append((U, V, W))
            nlines += 1
    assert nlines == 627998, nlines
    assert len(group) == len(nallow_expect), (len(group), len(nallow_expect))
    for k, v in group.items():
        assert len(v) == nallow_expect[k], (k, len(v), nallow_expect[k])
        assert len(set(v)) == len(v), k
        maxg = max(maxg, len(v))
    assert maxg == 95, maxg
    # every key of the allowed file corresponds to exactly one case row
    assert set(group) == {(a2, a3, a4, rho, p4) for (a2, a3, a4, de, rho, p4) in keys}

    out = os.path.join(PKG, "data", "k11_forced_cases_search.txt")
    with open(out, "w") as f:
        for a2, a3, a4, de, rho, p4, dmax, nallow in rows:
            f.write("forced %d %d %d %d %d %d %d %d\n" % (a2, a3, a4, de, rho, p4, dmax, nallow))
    print("rows=%d keys=%d sigs=%d allowed_lines=%d groups=%d max_group=%d" %
          (len(rows), len(keys), len(sigs), nlines, len(group), maxg))
    print("wrote", os.path.relpath(out, REPO), "sha256", sha(out))
    assert all(r[6] == 0 for r in rows)
    print("MAKE_CASES_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
