#!/usr/bin/env python3
"""Build the search-ready canonical K=12 forced-both cases file.

Input : data/k12_cases_full.txt   (copied byte-identically from D10 data/)
        format: "forced a2 a3 a4 def rho p4 nallow" (8 fields; no dmax)
Output: data/k12_forced_cases_search.txt
        format: "forced a2 a3 a4 def rho p4 dmax nallow" (9 fields; engine needs dmax)
All K=12 forced-both allowed tuples have g = U + a2 = MAXA = 78, hence
loss = MAXA - g = 0 and dmax = 0.  Exact integer checks only.
"""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
def _find_repo(start):
    d = start
    for _ in range(12):
        if os.path.isdir(os.path.join(d, "research", "topheavy-beyond-9", "D10")):
            return d
        d = os.path.dirname(d)
    raise SystemExit("repo root with research/topheavy-beyond-9/D10 not found")

REPO = _find_repo(PKG)
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10", "data")
DATA = os.path.join(PKG, "data")

K = 12
MAXA = K * (K + 1) // 2  # 78
R = 3 * (K + 1) * K + (K + 1) * K * (K - 1) // 6  # 754
assert (MAXA, R) == (78, 754)

PIN = {
    "k12_cases_full.txt": "ef53e0ad9191f9b1e929d598df5f9a3753f41fa01dd3f7764cc75a42f6c49580",
    "k12_allowed_full.txt": "3501a883d7d86175b428e1704eef96c817f6a546631089a4887ffd63ba23227d",
    "k12_survD3.txt": "6c062bd3a8be21b25182432c4895fab6d4a2297a2f218d214c46f3d21549377d",
    "k12_all_tuples.txt": "ad39b64826c44632914ef90bda837e1a0f57e72f9edca34bab5d133510c54373",
    "k12_signatures_all.txt": "51c5c2836c19fd9b0acc72024d9d50b8500ce96bc6af7cf144ba6ec565d55efd",
    "k12_forced.txt": "efa61ea044d542d388243994d2829c18aac2d6b3fc453d729629b0e59b6e16ee",
}


def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def main():
    for fn, h in PIN.items():
        got = sha(os.path.join(DATA, fn))
        assert got == h, (fn, got, h)
        assert got == sha(os.path.join(D10, fn)), (fn, "differs from D10")

    rows = []
    keys = set()
    sigs = set()
    nallow_expect = {}
    with open(os.path.join(DATA, "k12_cases_full.txt")) as f:
        for ln in f:
            q = ln.split()
            if not q:
                continue
            assert len(q) == 8 and q[0] == "forced", ln
            a2, a3, a4, de, rho, p4, nallow = map(int, q[1:])
            de_chk = R + (2 * K - 2) * a2 + (K - 3) * a3 - 4 * a4
            assert de == de_chk, (ln, de_chk)
            key = (a2, a3, a4, de, rho, p4)
            assert key not in keys, key
            keys.add(key)
            sigs.add((a2, a3, a4))
            nallow_expect[(a2, a3, a4, rho, p4)] = nallow
            rows.append((a2, a3, a4, de, rho, p4, 0, nallow))
    assert len(rows) == 116858, len(rows)
    surv = set(tuple(map(int, ln.split())) for ln in open(os.path.join(DATA, "k12_survD3.txt")) if ln.strip())
    assert len(surv) == 2037
    assert sigs == surv, (len(sigs), len(surv))

    group = {}
    nlines = 0
    maxg = 0
    with open(os.path.join(DATA, "k12_allowed_full.txt")) as f:
        for ln in f:
            q = ln.split()
            if not q:
                continue
            assert len(q) == 9 and q[5] == "forced", ln
            a2, a3, a4, rho, p4, U, V, W = map(int, [q[0], q[1], q[2], q[3], q[4], q[6], q[7], q[8]])
            assert U + a2 == MAXA, (ln, a2, U)
            assert 0 <= V and 0 <= W, ln
            kk = (a2, a3, a4, rho, p4)
            assert kk in nallow_expect, kk
            group.setdefault(kk, []).append((U, V, W))
            nlines += 1
    assert nlines == 2122287, nlines
    assert len(group) == len(nallow_expect), (len(group), len(nallow_expect))
    for kk, v in group.items():
        assert len(v) == nallow_expect[kk], (kk, len(v), nallow_expect[kk])
        assert len(set(v)) == len(v), kk
        maxg = max(maxg, len(v))
    assert maxg == 200, maxg
    assert set(group) == {(a2, a3, a4, rho, p4) for (a2, a3, a4, de, rho, p4) in keys}

    out = os.path.join(DATA, "k12_forced_cases_search.txt")
    with open(out, "w") as f:
        for a2, a3, a4, de, rho, p4, dmax, nallow in rows:
            f.write("forced %d %d %d %d %d %d %d %d\n" % (a2, a3, a4, de, rho, p4, dmax, nallow))
    print("rows=%d keys=%d sigs=%d allowed_lines=%d groups=%d max_group=%d" %
          (len(rows), len(keys), len(sigs), nlines, len(group), maxg))
    print("wrote", os.path.relpath(out, REPO), "sha256", sha(out))
    assert all(r[6] == 0 for r in rows)
    print("MAKE_K12_CASES_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
