#!/usr/bin/env python3
"""Build search-ready canonical K=6 nonforced cases/allowed files and the
(empty) forced-both cases file from the fresh general-K enumeration and the
exact Lemma 1-3 reduction.

Inputs (fresh general-K stream / analyze_k / reduce_nonforced outputs):
  data/enum_k6/k6_cases_full.txt                  forced-both cases (bound A + D3)
  data/enum_k6/k6_nonforced_cases_reduced.txt     "nonforced a2 a3 a4 def rho p4 nallow"
  data/enum_k6/k6_nonforced_allowed_reduced.txt   "a2 a3 a4 rho p4 nonforced U V W"
Outputs (canonical search-ready):
  data/k6_forced_cases_search.txt        "forced a2 a3 a4 def rho p4 dmax nallow"
  data/k6_nonforced_cases.txt            "nonforced a2 a3 a4 def rho p4 dmax nallow"
  data/k6_nonforced_allowed.txt          "a2 a3 a4 rho p4 nonforced U V W"
Exact integer arithmetic only.
"""
import hashlib
import os
import sys
from collections import defaultdict
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
K = 6
MAXA = comb(K + 1, 2)          # 21
R = 3 * (K + 1) * K + comb(K + 1, 3)   # 161
DMAX = comb(K + 1, 3) - 1      # 34
C3TOT = comb(K + 2, 3)         # 56
assert (MAXA, R, DMAX, C3TOT) == (21, 161, 34, 56)


def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def main():
    ed = os.path.join(PKG, "data", "enum_k6")
    outdir = os.path.join(PKG, "data")
    args = sys.argv[1:]
    i = 0
    while i < len(args):
        if args[i] == "--enum-dir":
            ed = os.path.abspath(args[i + 1]); i += 2
        elif args[i] == "--out-dir":
            outdir = os.path.abspath(args[i + 1]); i += 2
        else:
            raise SystemExit("bad arg " + args[i])
    os.makedirs(outdir, exist_ok=True)

    # ---- forced-both cases (bound A + sharp D3 survivors; expected empty) ----
    forced_rows = []
    fkeys = set()
    fsigs = set()
    with open(os.path.join(ed, "k6_cases_full.txt")) as f:
        for ln in f:
            p = ln.split()
            assert len(p) == 8 and p[0] == "forced", ln
            a2, a3, a4, de, rho, p4, nallow = map(int, p[1:])
            assert de == R + (2 * K - 2) * a2 + (K - 3) * a3 - 4 * a4, ln
            key = (a2, a3, a4, de, rho, p4)
            assert key not in fkeys
            fkeys.add(key)
            fsigs.add((a2, a3, a4))
            # forced-both tuples have g = MAXA => loss 0 => dmax = 0
            forced_rows.append((a2, a3, a4, de, rho, p4, 0, nallow))
    fout = os.path.join(outdir, "k6_forced_cases_search.txt")
    with open(fout, "w") as f:
        for r in forced_rows:
            f.write("forced %d %d %d %d %d %d %d %d\n" % r)
    print("forced rows=%d sigs=%d sha=%s" % (len(forced_rows), len(fsigs), sha(fout)))

    # ---- nonforced reduced cases + allowed tuples ----
    rows = []
    group = defaultdict(list)
    nallow_expect = {}
    sigs = set()
    with open(os.path.join(ed, "k6_nonforced_allowed_reduced.txt")) as f:
        for ln in f:
            p = ln.split()
            assert len(p) == 9 and p[5] == "nonforced", ln
            a2, a3, a4, rho, p4 = map(int, [p[0], p[1], p[2], p[3], p[4]])
            U, V, W = map(int, [p[6], p[7], p[8]])
            assert 0 <= U + a2 <= MAXA and V >= 0 and W >= 0, ln
            assert p4 >= 0 and rho >= 0
            group[(a2, a3, a4, rho, p4)].append((U, V, W))
    with open(os.path.join(ed, "k6_nonforced_cases_reduced.txt")) as f:
        for ln in f:
            p = ln.split()
            assert len(p) == 8 and p[0] == "nonforced", ln
            a2, a3, a4, de, rho, p4, cnt = map(int, p[1:])
            assert de == R + (2 * K - 2) * a2 + (K - 3) * a3 - 4 * a4, ln
            key = (a2, a3, a4, rho, p4)
            assert key not in nallow_expect, key
            nallow_expect[key] = cnt
            sigs.add((a2, a3, a4))
            rows.append((a2, a3, a4, de, rho, p4))
    assert set(group) == set(nallow_expect), (len(group), len(nallow_expect))
    for key, cnt in nallow_expect.items():
        assert len(group[key]) == cnt, (key, cnt, len(group[key]))
        assert len(set(group[key])) == cnt, key
    # canonical deterministic order: (a2,a3,a4,p4,rho) as in K11
    rows.sort(key=lambda c: (c[0], c[1], c[2], c[5], c[4]))
    out_cases = os.path.join(outdir, "k6_nonforced_cases.txt")
    out_allow = os.path.join(outdir, "k6_nonforced_allowed.txt")
    with open(out_cases, "w") as f:
        for a2, a3, a4, de, rho, p4 in rows:
            tl = group[(a2, a3, a4, rho, p4)]
            ming = min(U + a2 for U, V, W in tl)
            dmax = MAXA - ming
            assert 0 <= dmax <= MAXA
            f.write("nonforced %d %d %d %d %d %d %d %d\n" %
                    (a2, a3, a4, de, rho, p4, dmax, len(tl)))
    with open(out_allow, "w") as f:
        for a2, a3, a4, de, rho, p4 in rows:
            for U, V, W in group[(a2, a3, a4, rho, p4)]:
                f.write("%d %d %d %d %d nonforced %d %d %d\n" %
                        (a2, a3, a4, rho, p4, U, V, W))
    p4dist = defaultdict(int)
    for r in rows:
        p4dist[r[5]] += 1
    print("nonforced rows=%d sigs=%d p4dist=%s sha_cases=%s sha_allowed=%s" %
          (len(rows), len(sigs), dict(sorted(p4dist.items())), sha(out_cases), sha(out_allow)))
    print("MAKE_CASES_K6_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
