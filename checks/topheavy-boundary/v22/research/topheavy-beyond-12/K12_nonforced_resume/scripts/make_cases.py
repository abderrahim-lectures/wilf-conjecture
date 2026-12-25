#!/usr/bin/env python3
"""Build search-ready canonical K=12 nonforced cases from reduce_nonforced.py output.

Input : work/d10copy/k12_nonforced_cases_reduced.txt
          format: "nonforced a2 a3 a4 def rho p4 nallow" (8 fields)
        work/d10copy/k12_nonforced_allowed_reduced.txt
          format: "a2 a3 a4 rho p4 nonforced U V W" (9 fields)
Output: data/k12_nonforced_cases.txt
          format: "nonforced a2 a3 a4 def rho p4 dmax nallow" (9 fields)
        data/k12_nonforced_allowed.txt (byte-identical copy of reduced allowed file)
Exact integer checks only; no floating point.
"""
import hashlib, json, os, shutil, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
K = 12
MAXA = K * (K + 1) // 2  # 78

def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()

def main():
    wd = os.path.join(PKG, "work", "d10copy")
    cf = os.path.join(wd, "k12_nonforced_cases_reduced.txt")
    af = os.path.join(wd, "k12_nonforced_allowed_reduced.txt")
    jf = os.path.join(PKG, "work", "reduction_regen.json")
    saved_j = os.path.join(D10, "audit", "nonforced_k12_exact.json")
    assert json.load(open(jf)) == json.load(open(saved_j)), "reduction JSON mismatch"

    rows = []
    keys = {}
    sigs = set()
    p4count = {}
    with open(cf) as f:
        for ln in f:
            p = ln.split()
            if not p: continue
            assert len(p) == 8 and p[0] == "nonforced", ln
            a2, a3, a4, de, rho, p4, nallow = map(int, p[1:])
            de_chk = K * (K + 1) * (K + 2) // 3 - 0  # placeholder; exact formula checked below
            # def = R + (2K-2)a2 + (K-3)a3 - 4a4 with R = 3(k)(k-1) + C(k,3), k=K+1
            k = K + 1
            R = 3 * k * (k - 1) + k * (k - 1) * (k - 2) // 6
            assert R == 754, R
            de_chk = R + (2 * K - 2) * a2 + (K - 3) * a3 - 4 * a4
            assert de == de_chk, (ln, de_chk)
            key = (a2, a3, a4, de, rho, p4)
            assert key not in keys, key
            keys[key] = [nallow, None]  # nallow, ming
            sigs.add((a2, a3, a4))
            p4count[p4] = p4count.get(p4, 0) + 1
            rows.append((a2, a3, a4, de, rho, p4, nallow))
    assert len(rows) == 348219, len(rows)
    assert len(sigs) == 5421, len(sigs)
    assert p4count == {0: 319407, 1: 28345, 2: 467}, p4count

    # Streaming verification of allowed file: every key present, count == nallow,
    # tuples strictly increasing within group, dmax = MAXA - min(U+a2).
    afields = {"nonforced"}
    cnt = {}
    ming = {}
    prev = None
    prevkey = None
    nlines = 0
    maxgrp = 0
    with open(af) as f:
        for ln in f:
            p = ln.split()
            if not p: continue
            assert len(p) == 9 and p[5] == "nonforced", ln
            a2, a3, a4, rho, p4, U, V, W = map(int, [p[0], p[1], p[2], p[3], p[4], p[6], p[7], p[8]])
            g = U + a2
            assert a2 <= g <= MAXA and V >= 0 and W >= 0, ln
            kk = (a2, a3, a4, rho, p4)
            t = (U, V, W)
            if kk == prevkey:
                assert t > prev, (ln, prev, t)
            else:
                assert kk not in cnt, ("group order/duplicate key", kk)
                cnt[kk] = 0
                ming[kk] = g
                prevkey = kk
            prev = t
            cnt[kk] += 1
            if g < ming[kk]: ming[kk] = g
            nlines += 1
    assert nlines == 12041709, nlines
    assert len(cnt) == len(keys) == 348219, (len(cnt), len(keys))
    outrows = []
    for a2, a3, a4, de, rho, p4, nallow in rows:
        kk = (a2, a3, a4, rho, p4)
        assert kk in cnt and cnt[kk] == nallow, (kk, nallow, cnt.get(kk))
        dmax = MAXA - ming[kk]
        assert dmax >= 0
        if nallow > maxgrp: maxgrp = nallow
        outrows.append((a2, a3, a4, de, rho, p4, dmax, nallow))
    assert len(cnt) == len(keys)
    print("rows=%d sigs=%d allowed_lines=%d groups=%d max_group=%d" %
          (len(rows), len(sigs), nlines, len(cnt), maxgrp))

    out_cases = os.path.join(PKG, "data", "k12_nonforced_cases.txt")
    with open(out_cases, "w") as f:
        for a2, a3, a4, de, rho, p4, dmax, nallow in outrows:
            f.write("nonforced %d %d %d %d %d %d %d %d\n" %
                    (a2, a3, a4, de, rho, p4, dmax, nallow))
    out_allow = os.path.join(PKG, "data", "k12_nonforced_allowed.txt")
    shutil.copyfile(af, out_allow)
    print("cases_sha256", sha(out_cases))
    print("allowed_sha256", sha(out_allow))
    print("MAKE_CASES_OK")
    return 0

if __name__ == "__main__":
    sys.exit(main())
