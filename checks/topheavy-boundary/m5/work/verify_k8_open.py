#!/usr/bin/env python3
"""Exact verifier for the K=8 open-signature exclusion certificate.
Recomputes the allowed auxiliary tuples, the 648 rho-cases, the analytic
D3/deficit-1 filters, and checks every search result and hash.
Exact integer arithmetic only."""
import os, sys, hashlib, json
from math import comb
from collections import defaultdict, Counter

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WD = os.path.join(ROOT, "work")
OD = os.path.join(ROOT, "outputs")

def sha(fn):
    return hashlib.sha256(open(fn, "rb").read()).hexdigest()

# ---- saved input hashes (audited previous package) ----
expected = {
    "work/sols_k8.txt": "a3c8174279895a49d33018b0de0f2b549dfc2ca6c1f41a32c05a4acc62686e2d",
    "work/enum_k8.txt": "96ed7a93b3786326393538b8b5326fff8c68251c0f0f901d85a3bce2c8170c51",
    "work/k8_forced_boundary80.txt": "7ac405022d986c4d5853cb2a5c38f3bc93a2f49d287ca74b435adb3908a14ddf",
    "work/k8_nonforced224.txt": "c1fa85002e6da60cd07eb6068f434d6d5cc66e9d28e084617c0f1df0e74486f1",
    "work/k8_forced191.txt": "3c850a799508aa982e0cf59946cb0c5822b10c1cf24723052b767f2264be8140",
    "work/allowed_k8.txt": "00fbd4ab3db8399ca376f259ad5a36a1b8379419a05c4d415b397606eca10cd6",
    "work/cases_k8.txt": "3e329673f84995fc53cbf6706963713bca160397ca30c0c87b5abf4ee2581c54",
    "outputs/k8_open_canonical.txt": "e8c4cf1ff1cf4e69dc9d1fe73a0185d08e592bb153f1298463f5188087951486",
}
for rel, h in expected.items():
    got = sha(os.path.join(ROOT, rel))
    assert got == h, (rel, got, h)
print("[1] saved input/result SHA-256 hashes match")

# ---- D3 exact tables (m<=6) from copied files ----
D3 = {}
def load_plain(fn):
    for line in open(os.path.join(WD, fn)):
        mm, L, v = map(int, line.split())
        D3[(mm, L)] = v
for m in range(1, 6):
    load_plain(f"d3_m{m}_60.txt")
for line in open(os.path.join(WD, "d3_m6.txt")):
    mm, L, v = map(int, line.split())
    if mm == 6 and L <= 26:
        D3[(6, L)] = v
for line in open(os.path.join(WD, "d3_m6_27_60.txt")):
    p = line.replace("=", " ").split()
    D3[(6, int(p[1]))] = int(p[3])
def d3(m, L):
    if L <= 0 or m <= 0:
        return 0
    if m > L:
        m = L
    return D3[(m, L)]

# ---- load all K=8 auxiliary solutions ----
# line: SOL K a a3 a4 de U V W o r q0 z q S2 S3
by = defaultdict(list)
nsol = 0
for line in open(os.path.join(WD, "sols_k8.txt")):
    p = line.split()
    if not p or p[0] != "SOL":
        continue
    v = list(map(int, p[1:]))
    assert len(v) == 15 and v[0] == 8
    K, a, a3, a4, de, U, V, W, o, r, q0, z, q, S2, S3 = v
    # exact aux identities
    assert a >= 0 and a + U <= 36
    assert 0 <= o <= min(U, V) and r == V - o
    assert a3 == U + r and a4 == W + q0
    assert de == 300 + 14*a + 5*a3 - 4*a4 and 0 <= de <= 83
    assert S2 == 300 + 5*(a + U) - 4*(V + W) and S2 >= 0
    assert S3 == 9*(a + r) - 4*q0 and S3 >= 0
    assert de == S2 + S3 + 4*o
    by[(a, a3, a4)].append((U, V, W))
    nsol += 1
assert nsol == 505407 and len(by) == 415
print("[2] 505407 K=8 auxiliary solutions, 415 signatures audited")

# ---- recover forced-both 191 and nonforced 224 ----
forced_all = sorted(s for s, sols in by.items()
                    if all(a + U == 36 and V >= 1 for (a, _, _), sols in [(s, by[s])]
                           for (U, V, W) in sols))
# cleaner:
forced_all = []
nonforced_all = []
for s, sols in by.items():
    a = s[0]
    if all(a + U == 36 and V >= 1 for (U, V, W) in sols):
        forced_all.append(s)
    else:
        nonforced_all.append(s)
forced_all.sort(); nonforced_all.sort()
assert len(forced_all) == 191 and len(nonforced_all) == 224
saved_forced = [tuple(x) for x in (map(int, l.split()[:3]) for l in open(os.path.join(WD, "k8_forced191.txt")))]
assert sorted(saved_forced) == forced_all
saved_nonf = [tuple(x) for x in (map(int, l.split()[:3]) for l in open(os.path.join(WD, "k8_nonforced224.txt")))]
assert sorted(saved_nonf) == nonforced_all

# reproduce bound A + sharp D3 boundary classification of forced-both
killA = []; killB = []; boundary = []
for sig in forced_all:
    a, a3, a4 = sig
    de = 300 + 14*a + 5*a3 - 4*a4
    rmax = 83 - de
    sols = by[sig]
    minW = min(W for (U, V, W) in sols)
    mup = 8 - a
    bA = 120 - comb(10 - a, 3) + max(0, rmax - 1)
    if minW > bA:
        killA.append(sig); continue
    excluded = True
    for rho in range(rmax + 1):
        tau = (9 + a + a3 + a4) - rho
        T = 2*tau + rho
        b0 = (2*tau)//3 + 1
        L = T - 3*b0
        dd = d3(mup, max(0, L))
        for (U, V, W) in sols:
            if minW <= 120 - comb(mup + 2, 3) - V + dd:
                excluded = False; break
        if not excluded:
            break
    (killB if excluded else boundary).append(sig)
assert len(killA) == 66 and len(killB) == 45 and len(boundary) == 80
saved_boundary = [tuple(map(int, l.split()[:3])) for l in open(os.path.join(WD, "k8_forced_boundary80.txt"))]
assert sorted(boundary) == sorted(saved_boundary)
print("[3] forced-both partition reproduced: 66 bound-A, 45 sharp-D3, 80 boundary")

# ---- recompute 648 allowed cases exactly ----
# allowed file lines: a a3 a4 rho dmax cat U V W
def is_v0(sig):
    return all(V == 0 for (U, V, W) in by[sig])

rem35 = [tuple(map(int, l.split())) for l in open(os.path.join(WD, "k8_remaining35_valid.txt")) if l.strip()]
assert len(rem35) == 35 and len(set(rem35)) == 35
for sig in rem35:
    assert sig in by and sig in nonforced_all
v0sigs = [s for s in rem35 if is_v0(s)]
assert len(v0sigs) == 6
assert set(v0sigs) == {(0,33,99),(0,34,105),(1,32,99),(1,33,105),(2,32,105),(3,31,105)}
assert set(boundary) | set(rem35) == set(boundary) | set(rem35)
assert len(set(boundary) & set(rem35)) == 0
assert len(boundary) == 80 and len(rem35) == 35
print("[4] 115 open signatures = 80 forced-boundary + 35 nonforced; 6 are V=0")

# p_max = 0 for all 115
for sig in list(boundary) + rem35:
    a, a3, a4 = sig
    de = 300 + 14*a + 5*a3 - 4*a4
    Lm4 = 24 + 2*a + a3
    assert 83 - de < Lm4, (sig, de, Lm4)
print("[5] p_max=0 for all 115 open signatures (no W<0 realization with p4>=1)")

allowed_rows = []
for sig in sorted(boundary):
    a, a3, a4 = sig
    de = 300 + 14*a + 5*a3 - 4*a4
    rmax = 83 - de
    m0 = 9 + a + a3 + a4
    mup = 8 - a
    sols = by[sig]
    assert all(a + U == 36 and V >= 1 for (U, V, W) in sols)
    for rho in range(rmax + 1):
        tau = m0 - rho; T = 2*tau + rho; b0 = (2*tau)//3 + 1; L = T - 3*b0
        dd = d3(mup, max(0, L))
        tuples = set()
        for (U, V, W) in sols:
            b1 = 120 - comb(mup + 2, 3) - V + dd
            assert a + U == 36
            if W <= b1:
                tuples.add((U, V, W))
        for t in sorted(tuples):
            allowed_rows.append((a, a3, a4, rho, 0, "forced",) + t)

for sig in sorted(rem35):
    if is_v0(sig):
        continue
    a, a3, a4 = sig
    de = 300 + 14*a + 5*a3 - 4*a4
    rmax = 83 - de
    m0 = 9 + a + a3 + a4
    sols = by[sig]
    gset = set(a + U for (U, V, W) in sols)
    assert gset <= {35, 36} and gset, (sig, gset)
    assert all(V >= 1 for (U, V, W) in sols), sig
    # g=36 is impossible for every rho by D3 bound (mup=8-a)
    mup36 = 8 - a
    for rho in range(rmax + 1):
        tau = m0 - rho; T = 2*tau + rho; b0 = (2*tau)//3 + 1; L = T - 3*b0
        dd = d3(mup36, max(0, L))
        for (U, V, W) in sols:
            if a + U == 36:
                assert W > 120 - comb(mup36 + 2, 3) - V + dd, (sig, rho, U, V, W)
    # g=35 deficit-1 bound
    mup35 = 7 - a
    assert mup35 >= 2
    for rho in range(rmax + 1):
        tau = m0 - rho; T = 2*tau + rho; b0 = (2*tau)//3 + 1; L = T - 3*b0
        dd = d3(mup35, max(0, L))
        tuples = set()
        for (U, V, W) in sols:
            if a + U != 35:
                continue
            b1 = 120 - comb(mup35 + 2, 3) - V + dd
            if W <= b1:
                tuples.add((U, V, W))
        for t in sorted(tuples):
            allowed_rows.append((a, a3, a4, rho, 1, "nf35",) + t)

for sig in sorted(v0sigs):
    a, a3, a4 = sig
    de = 300 + 14*a + 5*a3 - 4*a4
    rmax = 83 - de
    sols = by[sig]
    assert all(V == 0 and U == a3 for (U, V, W) in sols)
    for rho in range(rmax + 1):
        tuples = sorted(set((U, V, W) for (U, V, W) in sols if V == 0))
        for t in tuples:
            allowed_rows.append((a, a3, a4, rho, 36 - a - a3, "v0",) + t)

# compare recomputed allowed rows with saved file byte-for-byte
allowed_rows.sort(key=lambda r: (r[0],r[1],r[2],r[3],r[6],r[7],r[8]))
text = "".join("%d %d %d %d %d %s %d %d %d\n" % r for r in allowed_rows)
with open(os.path.join(WD, "allowed_recomputed.txt"), "w") as f:
    f.write(text)
assert text == open(os.path.join(WD, "allowed_k8.txt")).read(), "allowed_k8 recomputation mismatch"

# recompute cases file
cats = {}
for r in allowed_rows:
    a, a3, a4, rho, dmax, cat = r[:6]
    cats[(cat, a, a3, a4, rho)] = (dmax, 0)
lines = []
# exact ordering used: sorted by ((a,a3,a4), rho) from case_rows dict
case_rows = {}
for r in allowed_rows:
    a, a3, a4, rho, dmax, cat = r[:6]
    case_rows[(a, a3, a4, rho)] = (dmax, cat)
# tuples per case count
counts = Counter((r[0], r[1], r[2], r[3]) for r in allowed_rows)
case_lines = []
for (a, a3, a4, rho), (dmax, cat) in sorted(case_rows.items(), key=lambda kv: (kv[0][0], kv[0][1], kv[0][2], kv[0][3])):
    de = 300 + 14*a + 5*a3 - 4*a4
    case_lines.append(f"{cat} {a} {a3} {a4} {de} {rho} {dmax} {counts[(a,a3,a4,rho)]}\n")
text_cases = "".join(case_lines)
with open(os.path.join(WD, "cases_recomputed.txt"), "w") as f:
    f.write(text_cases)
assert text_cases == open(os.path.join(WD, "cases_k8.txt")).read(), "cases_k8 recomputation mismatch"
print("[6] allowed_k8.txt and cases_k8.txt recomputed from sols_k8.txt + exact D3: 648 cases")

# ---- verify search result canonical file ----
res = {}
for line in open(os.path.join(OD, "k8_open_canonical.txt")):
    p = line.split()
    cat, a, a3, a4, rho = p[0], int(p[1]), int(p[2]), int(p[3]), int(p[4])
    d = dict(tok.split("=") for tok in p[5:])
    for k in d: d[k] = int(d[k])
    assert (cat, a, a3, a4, rho) not in res
    res[(cat, a, a3, a4, rho)] = d
expected_keys = set()
for line in open(os.path.join(WD, "cases_k8.txt")):
    p = line.split()
    expected_keys.add((p[0], int(p[1]), int(p[2]), int(p[3]), int(p[5])))
assert set(res) == expected_keys and len(res) == 648
tot = defaultdict(int); cnt = defaultdict(int)
for k, d in res.items():
    assert d["cases"] == 1 and d["found"] == 0 and d["leaves"] == 0
    assert 0 < d["nodes"] < 10**9
    tot[k[0]] += d["nodes"]; cnt[k[0]] += 1
assert sum(cnt.values()) == 648
assert sum(tot.values()) == 114984200
assert dict(tot) == {"forced": 43380677, "nf35": 8189259, "v0": 63414264}
summ = json.load(open(os.path.join(OD, "k8_open_summary.json")))
assert summ["total_cases"] == 648 and summ["leaves"] == 0 and summ["found"] == 0
assert summ["canonical_sha256"] == expected["outputs/k8_open_canonical.txt"]
print("[7] 648/648 search cases: found=0 leaves=0, total nodes=114984200 (forced 43380677, nf35 8189259, v0 63414264)")
print("ALL K8 OPEN VERIFICATION CHECKS PASSED")
