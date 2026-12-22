#!/usr/bin/env python3
"""Exact verifier for the K=9 forced-both exclusion certificate (D5).
Rechecks hashes, recomputes the full reduction from sols_k9.txt via
audit_k9.py, verifies data-file byte identity and checks the canonical
search output key-by-key and count-by-count. Exact integer arithmetic only.
"""
import os, sys, hashlib, subprocess, re, json

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.dirname(os.path.dirname(os.path.dirname(PKG)))
DAT = os.path.join(PKG, "data")
OUT = os.path.join(PKG, "outputs")

def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

EXPECT = {
    os.path.join(REPO, ".ultramath/smxxp4gfx/m5/work/sols_k9.txt"):
        "27f3f975ef4834f973133ad142f2f8f664f305797fe75b9a57f2112b28b50631",
    os.path.join(DAT, "d3/d3_m1_60.txt"): "e031c4b3a6c200ec78cd71c035c32872337efacf65c32d64d7d91a98f9c23517",
    os.path.join(DAT, "d3/d3_m2_60.txt"): "dcbadf52e8291ac9c863c7ef25cadf351b54c3a1f2bab5b9b219ad69e509f3e7",
    os.path.join(DAT, "d3/d3_m3_60.txt"): "2b58b3164cc34e9371b4a15643cbaa6575e06ca809a7aaf25547894ecd87e5b1",
    os.path.join(DAT, "d3/d3_m4_60.txt"): "308cef64a8f2d2509453bd615fac671edd5856c7b1ea8371b788598b692a20d0",
    os.path.join(HERE, "search_k9_fast.cpp"):
        "520f71b0c3b9ad64659335cad4e469f0a37356b614280db22314a5ad99977b1c",
    os.path.join(OUT, "search_k9_fast"):
        "cb820d5091fcc25a8f7d05a1af7bac44167bec9e9583d21350a61126f2f64421",
    os.path.join(HERE, "audit_k9.py"):
        "80ecc026824f00d8267fd2447e139234ec2500513e8ed2c2958c20d635824a1d",
    os.path.join(HERE, "search_k_inherited.cpp"):
        "eeaa39e40f21bab1e2dce903a6a752288a487c944bfea2a98f5476b2ffc00f2c",
    os.path.join(OUT, "search_k_inherited"):
        "ccfeb1f810b0f7ff343d1c4fd69d15200d1b8e7047302c0c5e6594dd5d6207b3",
    os.path.join(DAT, "k9_signatures_all941.txt"):
        "50f3445343c21cdec8759b621591ab7ab23fbd34731216fd7cbd94c3dc76b4b6",
    os.path.join(DAT, "k9_forced403.txt"):
        "8d659a68858398008054e1c8c1fcf72709a384e71cdddd1dad34709756cde2f6",
    os.path.join(DAT, "k9_boundA_survivors330.txt"):
        "df15c872a6ffff152b675607a7ef2f187db3890dd3566bba2fb4e99c7e83d76a",
    os.path.join(DAT, "k9_search_survivors299.txt"):
        "8cabfd27a37898fbd8cb864d890bf6ffe09f2048d710188b5aede2caf87ba29f",
    os.path.join(DAT, "k9_cases_full.txt"):
        "def24253384001630fe04563cdd564627c4b1dfbe53e3742339a53133829802d",
    os.path.join(DAT, "k9_allowed_full.txt"):
        "63400dc494b0f50410534c3134fd77aa57e599979d25164f89ac452fca6409b8",
    os.path.join(OUT, "search_canonical.txt"):
        "acd0a0039958ba47ec24f5e5978ff2f63569f769302dbf045f7637ec9fd0e608",
}
for fn, h in EXPECT.items():
    assert os.path.exists(fn), fn
    got = sha(fn)
    assert got == h, (fn, got, h)
print("[1] all input/certificate SHA-256 hashes match")

# [2] recompute reduction from sols_k9.txt (audit_k9.py rewrites data/k9_*)
p = subprocess.run([sys.executable, os.path.join(HERE, "audit_k9.py")],
                   capture_output=True, text=True)
assert p.returncode == 0, p.stdout + p.stderr
assert "AUDIT K9 OK" in p.stdout
assert sha(os.path.join(DAT, "k9_cases_full.txt")) == EXPECT[os.path.join(DAT, "k9_cases_full.txt")]
assert sha(os.path.join(DAT, "k9_allowed_full.txt")) == EXPECT[os.path.join(DAT, "k9_allowed_full.txt")]
print("[2] independent reduction audit passed and data files are byte-identical")

# [3] parse cases, allowed, canonical output
cases = []
for line in open(os.path.join(DAT, "k9_cases_full.txt")):
    p = line.split()
    assert p[0] == "forced" and len(p) == 8
    cat, a2, a3, a4, de, rho, p4, cnt = p[0], *map(int, p[1:])
    assert p4 == 0
    cases.append((a2, a3, a4, de, rho, p4, cnt))
assert len(cases) == 4163
assert len(set((c[0],c[1],c[2],c[4],c[5]) for c in cases)) == 4163
# allowed counts
allow_counts = {}
for line in open(os.path.join(DAT, "k9_allowed_full.txt")):
    p = line.split()
    assert len(p) == 9 and p[5] == "forced"
    a2, a3, a4, rho, p4 = map(int, [p[0], p[1], p[2], p[3], p[4]])
    U, V, W = map(int, [p[6], p[7], p[8]])
    assert U == 45 - a2
    allow_counts[(a2,a3,a4,rho,p4)] = allow_counts.get((a2,a3,a4,rho,p4), 0) + 1
for c in cases:
    assert allow_counts[(c[0],c[1],c[2],c[4],c[5])] == c[6]

pat = re.compile(r"^CASE9 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]( CAPPED)?$")
seen = set()
tot_nodes = tot_leaves = tot_found = 0
max_nodes = 0; max_case = None
for line in open(os.path.join(OUT, "search_canonical.txt")):
    line = line.rstrip("\n")
    m = pat.match(line)
    assert m, line
    a2, a3, a4, de, rho, p4 = map(int, m.groups()[:6])
    key = (a2, a3, a4, rho, p4)
    assert key not in seen, key
    seen.add(key)
    nodes = int(m.group(7)); leaves = int(m.group(8)); found = int(m.group(9))
    D = [int(x) for x in m.group(10).split(",")]
    assert not m.group(11), "capped case in certificate"
    assert len(D) == 10 and D[0] == 1
    assert sum(D) == nodes, (key, nodes, sum(D))
    assert leaves == 0 and found == 0, key
    assert nodes > 0
    tot_nodes += nodes; tot_leaves += leaves; tot_found += found
    if nodes > max_nodes:
        max_nodes = nodes; max_case = key
case_keys = set((c[0],c[1],c[2],c[4],c[5]) for c in cases)
assert seen == case_keys, (len(seen), len(case_keys))
assert tot_nodes == 278648214
assert tot_leaves == 0 and tot_found == 0
print(f"[3] canonical search: 4163/4163 cases, nodes={tot_nodes}, leaves=0, found=0, no cap; max case {max_case} nodes={max_nodes}")

# [4] theorem-level summary checks
assert max_nodes == 1280854 and max_case == (9, 37, 160, 2, 0)
print("[4] summary counts verified: 278648214 nodes, max case (9,37,160,rho=2) 1280854 nodes")
print("VERIFY K9 FINAL PASSED")
