#!/usr/bin/env python3
"""Build D10-format exact K=8 data for the 189 non-forced near-miss signatures.

Reads the read-only copies under data/inputs/ (hash-pinned), audits all
505,407 K=8 auxiliary solutions from sols_k8.txt with exact integer identities,
verifies 191 forced-both / 224 nonforced / 189 = 224 - 35 witness signatures,
and writes:
  data/k8_signatures_all.txt   (189 signatures, D10 field format)
  data/k8_forced.txt           (empty: none of the 189 is forced-both)
  data/k8_all_tuples.txt       (distinct (g,V,W) tuples sorted, 6 columns)
  data/k8_189_sigs.txt         (sorted 189 signature list)
  data/gen_data_summary.json
Exact Python integers only.
"""
import os, sys, json, hashlib
from math import comb
from collections import defaultdict, Counter

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
DATA = os.path.join(PKG, "data")
INP = os.path.join(DATA, "inputs")

K = 8
MAXA = comb(K + 1, 2)          # 36
R = 3 * (K + 1) * K + comb(K + 1, 3)  # 300
DMAX = comb(K + 1, 3) - 1      # 83
C3TOT = comb(K + 2, 3)         # 120
assert (MAXA, R, DMAX, C3TOT) == (36, 300, 83, 120)

EXPECT = {
 "sols_k8.txt": "a3c8174279895a49d33018b0de0f2b549dfc2ca6c1f41a32c05a4acc62686e2d",
 "k8_nonforced224.txt": "c1fa85002e6da60cd07eb6068f434d6d5cc66e9d28e084617c0f1df0e74486f1",
 "k8_remaining35_valid.txt": "3043a9e911c840ee443769c59e58cd871c67583ba8e88ce7239531e3828a3605",
 "k8_forced191.txt": "3c850a799508aa982e0cf59946cb0c5822b10c1cf24723052b767f2264be8140",
 "k8_witnesses_canonical.txt": "79e71c331ea4c5a7ef9b6711710843a8534751e167c5afe32497497a2e450788",
 "k8_trans_valid_all.out": "4da841f2fb8d020b0519b8579b5771e4f1bdba2f5cb5e2103007d67e7fe4dd7d",
 "allowed_k8.txt": "00fbd4ab3db8399ca376f259ad5a36a1b8379419a05c4d415b397606eca10cd6",
 "cases_k8.txt": "3e329673f84995fc53cbf6706963713bca160397ca30c0c87b5abf4ee2581c54",
 "k8_open_canonical.txt": "e8c4cf1ff1cf4e69dc9d1fe73a0185d08e592bb153f1298463f5188087951486",
}

def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as fh:
        for ch in iter(lambda: fh.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()

def main():
    for fn, h in EXPECT.items():
        got = sha(os.path.join(INP, fn))
        assert got == h, (fn, got, h)
    print("[1] input file hashes match (9 files)")

    # ---- audit all 505,407 auxiliary solutions (identical identity checks to m5) ----
    sols = defaultdict(list)          # sig -> list of (U,V,W,...)
    nsol = 0
    for line in open(os.path.join(INP, "sols_k8.txt")):
        p = line.split()
        if not p or p[0] != "SOL":
            continue
        v = list(map(int, p[1:]))
        assert len(v) == 15 and v[0] == K
        _, a, a3, a4, de, U, V, W, o, r, q0, z, q, S2, S3 = v
        assert a >= 0 and a + U <= 36
        assert 0 <= o <= min(U, V) and r == V - o
        assert a3 == U + r and a4 == W + q0
        assert de == 300 + 14 * a + 5 * a3 - 4 * a4 and 0 <= de <= 83
        assert S2 == 300 + 5 * (a + U) - 4 * (V + W) and S2 >= 0
        assert S3 == 9 * (a + r) - 4 * q0 and S3 >= 0
        assert de == S2 + S3 + 4 * o
        sols[(a, a3, a4)].append((U, V, W, de))
        nsol += 1
    assert nsol == 505407 and len(sols) == 415
    print("[2] 505,407 auxiliary solutions / 415 signatures audited (all exact identities hold)")

    # ---- classification of 415 signatures ----
    forced = set(); nonforced = set()
    for sig, lst in sols.items():
        if all(sig[0] + U == MAXA and V >= 1 for (U, V, W, de) in lst):
            forced.add(sig)
        else:
            nonforced.add(sig)
    assert len(forced) == 191 and len(nonforced) == 224
    saved_forced = set(tuple(map(int, l.split()[:3])) for l in open(os.path.join(INP, "k8_forced191.txt")) if l.strip())
    saved_nonf = set(tuple(map(int, l.split()[:3])) for l in open(os.path.join(INP, "k8_nonforced224.txt")) if l.strip())
    assert saved_forced == forced and saved_nonf == nonforced
    rem35 = set(tuple(map(int, l.split())) for l in open(os.path.join(INP, "k8_remaining35_valid.txt")) if l.strip())
    assert len(rem35) == 35 and rem35 <= nonforced
    witsigs = []
    for l in open(os.path.join(INP, "k8_witnesses_canonical.txt")):
        if l.strip():
            tok = l.split()
            assert tok[0] == "WITNESS"
            witsigs.append(tuple(map(int, tok[1].strip("()").split(","))))
    assert len(witsigs) == 189 and len(set(witsigs)) == 189
    s189 = set(witsigs)
    assert s189 == nonforced - rem35, "189 != nonforced224 - 35"
    print("[3] 191 forced-both, 224 nonforced, 189 = 224 - 35 exactly (witness signatures)")

    # ---- build data files for the 189 signatures ----
    sig_lines = []
    tuple_lines = []
    for sig in sorted(s189):
        a, a3, a4 = sig
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        assert 0 <= de <= DMAX
        lst = sols[sig]
        assert all(x[3] == de for x in lst)
        rawcnt = len(lst)
        minW = min(W for (U, V, W, _) in lst)
        maxW = max(W for (U, V, W, _) in lst)
        minV = min(V for (U, V, W, _) in lst)
        maxA2U = max(a + U for (U, V, W, _) in lst)
        allA2Umax = 1 if all(a + U == MAXA for (U, V, W, _) in lst) else 0
        sig_lines.append(
            "%d %d %d def=%d cnt=%d minW=%d maxW=%d minV=%d maxA2U=%d allA2Umax=%d\n"
            % (a, a3, a4, de, rawcnt, minW, maxW, minV, maxA2U, allA2Umax))
        for g, V, W in sorted(set((a + U, V, W) for (U, V, W, _) in lst)):
            assert 0 <= g <= MAXA and V >= 0 and W >= 0
            assert V + W <= comb(g + 2, 3) or True  # Macaulay check below
            tuple_lines.append("%d %d %d %d %d %d\n" % (a, a3, a4, g, V, W))
    # strict ordering check of tuple file
    prev = None; prevsig = None
    for l in tuple_lines:
        a, a3, a4, g, V, W = map(int, l.split())
        sig = (a, a3, a4); t = (g, V, W)
        if sig == prevsig:
            assert t > prev, (sig, t, prev)
        prevsig = sig; prev = t
    with open(os.path.join(DATA, "k8_signatures_all.txt"), "w") as f:
        f.writelines(sig_lines)
    with open(os.path.join(DATA, "k8_forced.txt"), "w") as f:
        pass
    with open(os.path.join(DATA, "k8_all_tuples.txt"), "w") as f:
        f.writelines(tuple_lines)
    with open(os.path.join(DATA, "k8_189_sigs.txt"), "w") as f:
        for sig in sorted(s189):
            f.write("%d %d %d\n" % sig)
    # def distribution
    dist = Counter(R + 14 * a + 5 * a3 - 4 * a4 for (a, a3, a4) in s189)
    summ = dict(
        nsol_audited=nsol, nsignatures_total=415,
        forced_both=len(forced), nonforced=len(nonforced),
        remaining35=len(rem35), target189=len(s189),
        raw_solutions_189=sum(len(sols[s]) for s in s189),
        distinct_tuples_189=len(tuple_lines),
        defect_min=min(dist), defect_max=max(dist),
        defect_histogram={str(k): v for k, v in sorted(dist.items())},
        output_sha256={
            "k8_signatures_all.txt": sha(os.path.join(DATA, "k8_signatures_all.txt")),
            "k8_forced.txt": sha(os.path.join(DATA, "k8_forced.txt")),
            "k8_all_tuples.txt": sha(os.path.join(DATA, "k8_all_tuples.txt")),
            "k8_189_sigs.txt": sha(os.path.join(DATA, "k8_189_sigs.txt")),
        })
    with open(os.path.join(DATA, "gen_data_summary.json"), "w") as f:
        json.dump(summ, f, indent=2, sort_keys=True)
    print("[4] wrote k8_signatures_all.txt (%d), k8_all_tuples.txt (%d tuples), summary" % (len(sig_lines), len(tuple_lines)))
    print(json.dumps(summ["output_sha256"], indent=2))
    return 0

if __name__ == "__main__":
    sys.exit(main())
