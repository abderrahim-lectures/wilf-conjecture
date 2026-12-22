#!/usr/bin/env python3
"""Exact verifier for the D6 K=9 nonforced package.

Checks:
  * accepted sols_k9.txt SHA-256;
  * canonical data files (hashes + internal structure + counts);
  * reduction summary arithmetic;
  * full exact search output for all reduced p4>=1 cases
    (395/395 keys, leaves=found=0, no CAP cap, depth sums, total nodes, SHA);
  * pilot p4=0 heavy-case output (exact line/format checks only; not used as
    an exclusion claim).
Every assertion is exact Python integer / SHA-256.
"""
import os, sys, re, json, hashlib
from collections import Counter, defaultdict

PKG = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
DAT = os.path.join(PKG, "data")
OUT = os.path.join(PKG, "outputs")

EXPECT = {
    "nonforced_signatures.txt": "0821b834902cf1d44f0856e0e9d53dd3c28afc894eb0e5322cd6115982ee5c03",
    "cases_genD3R.txt": "54833c4c46eb2d3f65ab2976ef1cf85dac975cbd1b790e2693c8d15ea8662c4b",
    "allowed_genD3R.txt": "f959195c8b9f3fa469de58f5395d8e66b30302b1771c771cd641a38849a59b6e",
    "cases_p4ge1.txt": "c3f3363efe761042b68045f318df95884a7aa0904aa202522221901521301523",
    "allowed_p4ge1.txt": "9e58d89431f260ee6841ab8711fed39709fccfe28d21f0315473f17ae8c953e8",
    "reduction_summary.json": "20d8f82030ba9cc8f36662b863801b5dfd97497def4d66adb2852dbec3bd9610",
}
EXPECT_OUT = {
    "p4ge1_search.txt": "be61ba90a410764c371164688669d6ec68dd9cbd8c1d2c10064e45b0982c1d61",
    "p4zero_pilot_heavy.txt": "5f01980d3a74554ce788ca0ac4035f98d708a11065987141df8d76c0fb039f62",
}
SOLS_SHA = "27f3f975ef4834f973133ad142f2f8f664f305797fe75b9a57f2112b28b50631"
SOLS = os.path.join(REPO, ".ultramath/smxxp4gfx/m5/work/sols_k9.txt")
P4GE1_NODES = 3893542

def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

assert sha(SOLS) == SOLS_SHA, "sols_k9.txt SHA mismatch"
print("[0] sols_k9.txt SHA verified")

for fn, exp in EXPECT.items():
    p = os.path.join(DAT, fn)
    assert sha(p) == exp, (fn, sha(p), exp)
for fn, exp in EXPECT_OUT.items():
    p = os.path.join(OUT, fn)
    assert sha(p) == exp, (fn, sha(p), exp)
print("[1] data and output SHA-256 hashes verified")

# ---- nonforced signatures file ----
rows = []
with open(os.path.join(DAT, "nonforced_signatures.txt")) as f:
    header = f.readline().strip().split()
    for line in f:
        p = list(map(int, line.split()))
        assert len(p) == 13
        rows.append(dict(zip(header[1:], p)))
assert header == ["#", "a2", "a3", "a4", "defect", "rmax", "pmax", "nsol_raw",
                  "nsol_distinct", "gmin", "gmax", "Vmin", "Vmax", "nV0_gVW"]
assert len(rows) == 538, len(rows)
assert len(set((r["a2"], r["a3"], r["a4"]) for r in rows)) == 538
assert sum(r["nsol_raw"] for r in rows) > 0
assert sum(1 for r in rows if r["Vmax"] == 0) == 37
assert sum(1 for r in rows if r["gmin"] == 45) == 118
assert Counter(r["pmax"] for r in rows) == Counter({0: 497, 1: 41})
for r in rows:
    a, a3, a4 = r["a2"], r["a3"], r["a4"]
    assert r["defect"] == 390 + 16 * a + 6 * a3 - 4 * a4
    assert 0 <= r["defect"] <= 119
    assert r["rmax"] == 119 - r["defect"]
    assert r["pmax"] == r["rmax"] // (27 + 2 * a + a3)
print("[2] 538 nonforced signature summaries checked")

# ---- summary JSON ----
S = json.load(open(os.path.join(DAT, "reduction_summary.json")))
assert S["sols_sha256"] == SOLS_SHA
assert S["auxiliary_solutions"] == 2655082
assert S["signatures_total"] == 941
assert S["forced_both"] == 403
assert S["nonforced"] == 538
assert S["nonforced_pmax"] == {"0": 497, "1": 41}
assert S["nonforced_all_V0"] == 37
assert S["nonforced_all_g45"] == 118
assert S["raw_nonforced_cases"] == 17305
assert S["raw_nonforced_p4"] == {"0": 16598, "1": 707}
assert S["stage1_D3_only_signatures"] == 513
assert S["stage1_D3_only_cases"] == 16001
assert S["stage1_D3_only_p4"] == {"0": 15294, "1": 707}
assert S["range_eliminated_cases"] == 2172
assert S["range_eliminated_signatures"] == 30
assert S["reduced_signatures"] == 483
assert S["killed_signatures"] == 55
assert S["reduced_cases"] == 13829
assert S["reduced_p4"] == {"0": 13434, "1": 395}
assert S["reduced_p4ge1_cases"] == 395
assert S["reduced_p4ge1_signatures"] == 29
assert S["reduced_dmax"] == {"0": 6258, "1": 5035, "2": 1813, "3": 573, "4": 132, "5": 18}
print("[3] reduction summary counts checked")

# ---- canonical cases and allowed files ----
cases = []
seen = set()
for line in open(os.path.join(DAT, "cases_genD3R.txt")):
    p = line.split()
    assert p[0] == "genD3R" and len(p) == 9
    a2, a3, a4, de, rho, p4, dmax, nallow = map(int, p[1:])
    key = (a2, a3, a4, rho, p4)
    assert key not in seen and p4 in (0, 1)
    seen.add(key)
    assert de == 390 + 16 * a2 + 6 * a3 - 4 * a4
    cases.append((a2, a3, a4, de, rho, p4, dmax, nallow))
assert len(cases) == 13829
assert cases == sorted(cases)
allow = defaultdict(list)
for line in open(os.path.join(DAT, "allowed_genD3R.txt")):
    q = line.split()
    assert q[5] == "genD3R" and len(q) == 9
    key = (int(q[0]), int(q[1]), int(q[2]), int(q[3]), int(q[4]))
    U, V, W = int(q[6]), int(q[7]), int(q[8])
    assert 0 <= U <= 45 and 0 <= V <= 165 and 0 <= W <= 165
    allow[key].append((U, V, W))
for a2, a3, a4, de, rho, p4, dmax, nallow in cases:
    key = (a2, a3, a4, rho, p4)
    ts = allow.get(key, [])
    assert len(ts) == nallow and nallow >= 1
    assert len(set(ts)) == nallow
    gs = [a2 + U for U, V, W in ts]
    assert dmax == 45 - min(gs)
    assert max(gs) <= 45
print("[4] canonical 13,829 cases and allowed tuples checked")

# p4>=1 subset files
p1_cases = []
for line in open(os.path.join(DAT, "cases_p4ge1.txt")):
    p = line.split()
    assert p[0] == "genD3R" and len(p) == 9
    p1_cases.append(tuple(map(int, p[1:])))
expect_p1 = [c for c in cases if c[5] >= 1]
assert p1_cases == expect_p1 and len(p1_cases) == 395
p1_allow = []
for line in open(os.path.join(DAT, "allowed_p4ge1.txt")):
    q = line.split()
    p1_allow.append((int(q[0]), int(q[1]), int(q[2]), int(q[3]), int(q[4]), int(q[6]), int(q[7]), int(q[8])))
exp_allow = []
for a2, a3, a4, de, rho, p4, dmax, nallow in p1_cases:
    for U, V, W in allow[(a2, a3, a4, rho, p4)]:
        exp_allow.append((a2, a3, a4, rho, p4, U, V, W))
assert p1_allow == exp_allow and len(p1_allow) == 395
print("[5] p4>=1 slice files checked (395 cases, 395 allowed tuples)")

# ---- exact search output for p4>=1 ----
lines = [l.strip() for l in open(os.path.join(OUT, "p4ge1_search.txt")) if l.strip()]
assert len(lines) == 395, len(lines)
keys_out = []
tot_nodes = 0
for line in lines:
    m = re.match(r"^CASE9 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$", line)
    assert m, line[:200]
    a2, a3, a4, de, rho, p4, dmax, nodes, leaves, found = map(int, m.groups()[:10])
    D = list(map(int, m.group(11).split(",")))
    key = (a2, a3, a4, rho, p4)
    keys_out.append(key)
    assert key in seen
    assert de == 390 + 16 * a2 + 6 * a3 - 4 * a4
    assert len(D) == 10 and D[0] == 1 and sum(D) == nodes
    assert leaves == 0 and found == 0 and "CAPPED" not in line
    tot_nodes += nodes
assert len(set(keys_out)) == 395
assert set(keys_out) == set((c[0], c[1], c[2], c[4], c[5]) for c in p1_cases)
assert tot_nodes == P4GE1_NODES, tot_nodes
assert max(int(re.search(r"nodes=(\d+)", l).group(1)) for l in lines) == 69630
print(f"[6] p4>=1 exact search output checked: 395 cases, nodes={tot_nodes}, leaves=found=0, no cap")

# ---- pilot p4=0 heavy cases (not an exclusion claim) ----
plines = [l.strip() for l in open(os.path.join(OUT, "p4zero_pilot_heavy.txt")) if l.strip()]
assert len(plines) == 5
pilot_nodes = 0
pkeys = []
for line in plines:
    m = re.match(r"^CASE9 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$", line)
    assert m, line[:200]
    a2, a3, a4, de, rho, p4, dmax, nodes, leaves, found = map(int, m.groups()[:10])
    D = list(map(int, m.group(11).split(",")))
    assert (a2, a3, a4, rho, p4) in seen
    assert p4 == 0 and len(D) == 10 and D[0] == 1 and sum(D) == nodes
    assert leaves == 0 and found == 0 and "CAPPED" not in line
    pilot_nodes += nodes
    pkeys.append((a2, a3, a4, rho, p4))
assert len(set(pkeys)) == 5
print(f"[7] p4=0 pilot output format checked: 5 cases, nodes={pilot_nodes} (not an exclusion claim)")
print("D6_VERIFY_PASSED")
