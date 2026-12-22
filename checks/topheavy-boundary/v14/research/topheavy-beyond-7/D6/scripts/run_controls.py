#!/usr/bin/env python3
"""Positive controls for the exact K=9 nonforced search engine.

1. Exhaustive brute-force enumeration of all 9-subsets Delta for
   m=14..24, rho=0..4 (tau=m-rho), grouped by exact signature/p4, compared
   field-by-field with search_k9_gen (ignoring allowed filtering, dmax=45).
2. Representative actual concentrated semigroups from the exhaustive scan:
   each is run with its exact carry-corrected (U,V,W) tuple as the only
   allowed tuple and tight loss budget dmax=45-(alpha2+U); engine must find
   it.  The independently compiled inherited search_k is run on the same 23
   cases and its found counts must agree exactly.
3. Four actual reduced p4=1 dmax=0 cases are cross-checked against the
   inherited search_k binary (found=0 in both).
"""
import os, sys, subprocess, re, tempfile, shutil
from collections import defaultdict

PKG = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = sys.argv[1] if len(sys.argv) > 1 else os.path.join(PKG, ".build")
WORK = os.path.join(PKG, ".build", "tmp_controls")
os.makedirs(WORK, exist_ok=True)

def run(args, timeout=300):
    r = subprocess.run(args, capture_output=True, text=True, timeout=timeout)
    if r.returncode != 0:
        sys.stderr.write(r.stdout[-2000:] + "\n" + r.stderr[-2000:] + "\n")
        raise RuntimeError(f"command failed rc={r.returncode}: {args[0]}")
    return r.stdout

# ---------- 1. exhaustive small brute controls ----------
agg = defaultdict(int)
for m in range(14, 25):
    for rho in range(0, 5):
        if rho >= m:
            continue
        out = run([os.path.join(BIN, "brute_enum"), str(m), str(rho)])
        for line in out.splitlines():
            a2, a3, a4, rr, p4, c = map(int, line.split())
            agg[(a2, a3, a4, rr, p4)] += c
cases_path = os.path.join(WORK, "brute_cases.txt")
with open(cases_path, "w") as f:
    for (a2, a3, a4, rho, p4) in sorted(agg):
        de = 390 + 16 * a2 + 6 * a3 - 4 * a4
        f.write(f"ctrl {a2} {a3} {a4} {de} {rho} {p4} 45 0\n")
out_path = os.path.join(WORK, "brute_out.txt")
if os.path.exists(out_path):
    os.remove(out_path)
run([os.path.join(BIN, "search_k9_gen"), "--batch", cases_path, "NONE", out_path, "0", "1", "100000000"])
got = {}
for line in open(out_path):
    p = line.split()
    key = (int(p[1]), int(p[2]), int(p[3]), int(p[5]), int(p[6]))
    got[key] = int(re.search(r"found=(\d+)", line).group(1))
    assert "CAPPED" not in line
bad = [(k, c, got.get(k)) for k, c in agg.items() if got.get(k) != c]
assert not bad, bad[:5]
assert len(got) == len(agg)
total_real = sum(agg.values())
print(f"[control1] exhaustive K=9 brute force m=14..24 rho=0..4: "
      f"{len(agg)} groups, {total_real} realizations, found counts exact match")

# ---------- 2. representative actual semigroups, tight allow/dmax ----------
reps = []
for m in range(15, 23):
    for rho in range(0, 4):
        if rho >= m:
            continue
        out = run([os.path.join(BIN, "brute_enum_rep"), str(m), str(rho)])
        for line in out.splitlines():
            p = list(map(int, line.split()))
            reps.append(p)
K = 9

def calc_UVW(m, rho, D):
    D = sorted(D)
    tau = m - rho
    T = 2 * m - rho
    Dset = set(D)
    D2 = set(); D2low = set(); D3 = set(); D3low = set()
    for i in range(K):
        for j in range(i, K):
            s = D[i] + D[j]
            D2.add(s)
            if s < tau:
                D2low.add(s)
    for i in range(K):
        for j in range(i, K):
            for l in range(j, K):
                s = D[i] + D[j] + D[l]
                D3.add(s)
                if 0 < s < tau:
                    D3low.add(s)
    a2 = len(D2low - Dset)
    U = 0
    for s in D2:
        if tau <= s < T:
            if s == m:
                continue
            if s < m:
                U += 1
            else:
                t = s - m
                if 0 < t < tau and t not in Dset and t not in D2low:
                    U += 1
    V = sum(1 for s in D3low if s not in Dset and s not in D2low)
    Wc = 0
    for s in D3:
        if tau <= s < T:
            if s in D2 or s == m:
                continue
            if s < m:
                Wc += 1
            else:
                t = s - m
                if 0 < t < tau and t not in Dset and t not in D2 and t not in D3low:
                    Wc += 1
    return a2, U, V, Wc

rep_cases = []
rep_allow = []
rep_meta = []
for p in reps:
    a2, a3, a4, rho, p4, count = p[:6]
    D = p[6:15]
    m = 10 + a2 + a3 + a4 + p4
    a2c, U, V, Wc = calc_UVW(m, rho, D)
    assert a2c == a2
    g = a2 + U
    assert 0 <= g <= 45
    dmax = 45 - g
    de = 390 + 16 * a2 + 6 * a3 - 4 * a4
    rep_cases.append(f"ctrl {a2} {a3} {a4} {de} {rho} {p4} {dmax} 1\n")
    rep_allow.append(f"{a2} {a3} {a4} {rho} {p4} ctrl {U} {V} {Wc}\n")
    rep_meta.append((a2, a3, a4, de, rho, p4, dmax, U, V, Wc))
rc_path = os.path.join(WORK, "rep_cases.txt")
ra_path = os.path.join(WORK, "rep_allow.txt")
open(rc_path, "w").writelines(rep_cases)
open(ra_path, "w").writelines(rep_allow)
ro_path = os.path.join(WORK, "rep_out.txt")
if os.path.exists(ro_path):
    os.remove(ro_path)
run([os.path.join(BIN, "search_k9_gen"), "--batch", rc_path, ra_path, ro_path, "0", "1", "100000000"])
rep_found = {}
for line in open(ro_path):
    p = line.split()
    key = (int(p[1]), int(p[2]), int(p[3]), int(p[5]), int(p[6]))
    rep_found[key] = int(re.search(r"found=(\d+)", line).group(1))
    assert "CAPPED" not in line
assert len(rep_found) == len(rep_meta)
for key, f in rep_found.items():
    assert f >= 1, (key, f)
print(f"[control2] {len(rep_meta)} representative actual semigroups (tight allow/dmax=dmax..45): "
      f"all found>=1 by search_k9_gen")

# inherited cross-check on the same 23 cases
inh_bad = []
for (a2, a3, a4, de, rho, p4, dmax, U, V, Wc) in rep_meta:
    af = os.path.join(WORK, "inh_one_allow.txt")
    with open(af, "w") as f:
        f.write(f"{a2} {a3} {a4} {rho} {p4} ctrl {U} {V} {Wc}\n")
    args = [os.path.join(BIN, "search_k_inherited"), "9", str(a2), str(a3), str(a4),
            str(de), str(rho), str(rho), str(p4), "0", str(dmax), "1000000", af]
    r = subprocess.run(args, capture_output=True, text=True, timeout=60)
    m = re.search(r"TOTAL .*found=(\d+)", r.stdout)
    f = int(m.group(1)) if m else -1
    if f != rep_found[(a2, a3, a4, rho, p4)]:
        inh_bad.append(((a2, a3, a4, rho, p4), f, rep_found[(a2, a3, a4, rho, p4)]))
assert not inh_bad, inh_bad
print(f"[control2b] inherited search_k agrees on all {len(rep_meta)} found counts")

# ---------- 3. inherited cross-check on four reduced p4=1 dmax=0 cases ----------
cases_p4 = []
for line in open(os.path.join(PKG, "data", "cases_p4ge1.txt")):
    p = line.split()
    cases_p4.append((int(p[1]), int(p[2]), int(p[3]), int(p[5]), int(p[6]), int(p[7])))
allow_map = defaultdict(list)
for line in open(os.path.join(PKG, "data", "allowed_p4ge1.txt")):
    q = line.split()
    allow_map[tuple(map(int, q[:5]))].append(tuple(map(int, q[6:9])))
want = [(1, 44, 156, 0, 1), (1, 44, 162, 16, 1), (1, 44, 165, 11, 1), (4, 41, 165, 3, 1)]
by_key = {(a2, a3, a4, rho, p4): dmax for a2, a3, a4, rho, p4, dmax in cases_p4}
for key in want:
    assert key in by_key, key
    a2, a3, a4, rho, p4 = key
    af = os.path.join(WORK, "inh_red_allow.txt")
    with open(af, "w") as f:
        for u, v, w in allow_map[key]:
            f.write(f"{a2} {a3} {a4} {rho} {p4} x {u} {v} {w}\n")
    de = 390 + 16 * a2 + 6 * a3 - 4 * a4
    args = [os.path.join(BIN, "search_k_inherited"), "9", str(a2), str(a3), str(a4),
            str(de), str(rho), str(rho), str(p4), "0", str(by_key[key]), "5000000", af]
    r = subprocess.run(args, capture_output=True, text=True, timeout=120)
    m = re.search(r"TOTAL .*found=(\d+)", r.stdout)
    assert m and int(m.group(1)) == 0, (key, r.stdout[-300:], r.stderr[-300:])
print("[control3] inherited search_k agrees found=0 on 4 reduced p4=1 dmax=0 cases")
print("D6_CONTROLS_PASSED")
