#!/usr/bin/env python3
"""Exact verifier for D4/K7_p4ge2: near-miss realizability of the four
unresolved K=7 signatures at p4=2..5.

All assertions use exact Python integers / strings / SHA-256.  Timing fields
printed by the inherited C++ search are matched syntactically and ignored;
no floating-point value is used in any assertion or numeric check.

What is verified:
  1. Input cases and inherited sources/prior logs are byte-pinned by SHA-256;
     the inherited search source is byte-identical to the accepted m5 source.
  2. The four signatures, their defect, m0=8+a2+a3+a4 and near-miss bound
     rmax=55-defect (W0=defect-56+rho < 0 iff rho <= 55-defect) are
     re-derived in exact integer arithmetic.
  3. The saved search log is parsed line by line:
       - every (signature,p4,rho) case for p4=1..5 and 0<=rho<=rmax
         occurs exactly once, with no missing/extra/duplicate case;
       - p4=1 reproduces the accepted m5 per-(signature,rho) node counts
         exactly (positive regression control);
       - p4=2..5 are complete, each with 28 cases, leaves=0, found=0,
         and the pinned exact node counts; no FOUND and no CAPPED line;
       - RESULT and GRAND totals agree with the per-case PROG lines.
  4. Pruning cross-check log reports the accepted unpruned brute-force
     control for K=3,4,5 (78 signature counts matched), and the binary/source
     hashes are pinned.
  5. An independent definition-level evaluator (exact reachability, Apéry,
     primitives, conductor, W0,W) is exercised on one accepted m5 K=7
     translation witness as a positive control.
  6. The exact wall is printed: p4=2..5 are verified found=0; p4>=6 is NOT
     excluded because no finite bound on p4 for these four signatures is
     proved here.

Exit 0 iff every check passes.
"""
import os, re, sys, json, hashlib
from collections import defaultdict

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def P(*parts): return os.path.join(HERE, *parts)

def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def ok(msg):
    print("[OK]", msg)

# ---- pinned SHA-256 values ----
PIN = {
    "scripts/search_nearmiss.cpp": "1cecc6aa2e8425ce960a2365961f9c730ada2472079de276444221f21770b5f0",
    "scripts/test_pruning.cpp":    "7570a5591e5dfc98b58db6e52213b6f046753cb39076a0b295e95436c5922313",
    "data/k7_nearmiss4_pmax1.txt": "d8509948ea7e6961d69b377b8f98c49e40dc69fe95bf2d1b193ffd907f0942cc",
    "data/m5_k7_nearmiss4_p4_1.err": "d757042a91d405adbef5c6eafb1e4ed98f2639ce29591e3b1c744e9d20a60c4f",
    "data/k7_p4ge2_cases.txt":     "a70dcccc56d8ecde9287336801968abe1a5d5578a8ffa736efa3c05d22c59686",
    "bin/search_nearmiss":         "dc16d020630c8f7e4e082856936b5e6ae95dbd7e86f49995f5b1285bd5b24c11",
    "bin/test_pruning":            "08c563b861ca79a585eed104d20c6d8c29d66eef0296ecf282001dd826ef16b4",
    "logs/search_p4ge2.out":       "915ea62628d5dcea2cb61b0b4e632700038213737349af74c623a147541ad203",
    "logs/search_p4ge2.stdout":    "915ea62628d5dcea2cb61b0b4e632700038213737349af74c623a147541ad203",
    "logs/search_p4ge2.stderr":    "36e8e5804687825b231500d36528d0bdc509176299bf7018c15621c46cf10a8d",
    "logs/test_pruning.log":       "19b749442430389a9bb027d62ec043352f26c2c14f1a0dca1638b58b589382e7",
}
for rel, want in PIN.items():
    got = sha_file(P(rel))
    assert got == want, (rel, got, want)
ok("pinned SHA-256 of inherited sources, inputs, binaries and saved logs")

# ---- Expected signatures and exact constants ----
EXPECTED = [(0,26,71), (1,25,71), (2,27,76), (2,27,77)]
sigs_data = []
for line in open(P("data/k7_nearmiss4_pmax1.txt")):
    if line.strip():
        a2,a3,a4,de,m0,rmax,pmax = map(int, line.split())
        sigs_data.append((a2,a3,a4,de,m0,rmax,pmax))
assert [x[:3] for x in sigs_data] == EXPECTED, sigs_data
for a2,a3,a4,de,m0,rmax,pmax in sigs_data:
    # K=7 exact identities
    K = 7
    R = 3*(K+1)*K + (K+1)*K*(K-1)//6  # 224
    assert R == 224
    de2 = R + (2*K-2)*a2 + (K-3)*a3 - 4*a4
    m02 = 8 + a2 + a3 + a4
    rmax2 = 55 - de2
    assert (de2, m02, rmax2) == (de, m0, rmax), (a2,a3,a4,de2,m02,rmax2)
    assert pmax == 1
    # W0 = defect - 56 + rho; W0 < 0 iff rho <= 55-defect
    assert de - 56 + rmax2 == -1
    assert de - 56 + (rmax2 + 1) == 0
ok("four signatures re-derived: defect, m0, rmax and W0<0 range exact")

# Cases file for p4=1..5
cases = []
for line in open(P("data/k7_p4ge2_cases.txt")):
    if line.strip():
        cases.append(tuple(map(int, line.split())))
assert len(cases) == 4
for row, base in zip(cases, sigs_data):
    a2,a3,a4,de,m0,rmax,pmax = row
    assert (a2,a3,a4,de,m0,rmax) == base[:6]
    assert pmax == 5
P4MIN, P4MAX = 1, 5
ok("search cases file: four exact signatures, p4 range 1..5")

# ---- Parse inherited search logs ----
PROG = re.compile(r"^  PROG \((\d+),(\d+),(\d+)\) p4=(\d+) rho=(\d+) "
                  r"nodes=(\d+) leaves=(\d+) found=(\d+) time=[0-9]+\.[0-9]+$")
RES  = re.compile(r"^RESULT \((\d+),(\d+),(\d+)\) def=(\d+) m0=(\d+) rmax=(\d+) "
                  r"cases=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) time=[0-9]+\.[0-9]+$")
GRAND = re.compile(r"^GRAND cases=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+)$")

stderr_lines = open(P("logs/search_p4ge2.stderr")).read().splitlines()
# total cases = sum_{p4} sum_sig (rmax+1) = (P4MAX-P4MIN+1)*sum_sig(rmax+1)
total_expected_prog = (P4MAX - P4MIN + 1) * sum(x[5]+1 for x in sigs_data)
assert len(stderr_lines) == total_expected_prog, (len(stderr_lines), total_expected_prog)

prog = {}
per_p4 = defaultdict(lambda: {"cases":0, "nodes":0, "leaves":0, "found":0})
per_sig = defaultdict(lambda: {"cases":0, "nodes":0, "leaves":0, "found":0})
for ln in stderr_lines:
    m = PROG.match(ln)
    assert m, "bad PROG line: " + ln
    a2,a3,a4,p4,rho,nodes,leaves,found = map(int, m.groups())
    sig = (a2,a3,a4)
    assert sig in EXPECTED
    base = next(x for x in sigs_data if x[:3] == sig)
    assert P4MIN <= p4 <= P4MAX
    assert 0 <= rho <= base[5]
    key = (sig, p4, rho)
    assert key not in prog, ("duplicate PROG", key)
    prog[key] = (nodes, leaves, found)
    for D, K in ((per_p4[p4], None), (per_sig[sig], None)):
        D["cases"] += 1; D["nodes"] += nodes; D["leaves"] += leaves; D["found"] += found

# exact full coverage of cases
for sig in EXPECTED:
    base = next(x for x in sigs_data if x[:3] == sig)
    for p4 in range(P4MIN, P4MAX+1):
        for rho in range(base[5]+1):
            assert (sig, p4, rho) in prog, ("missing", sig, p4, rho)
assert len(prog) == total_expected_prog
assert all(v[1] == 0 and v[2] == 0 for v in prog.values())
assert all(v["leaves"] == 0 and v["found"] == 0 for v in per_p4.values())
assert all(v["leaves"] == 0 and v["found"] == 0 for v in per_sig.values())
ok(f"all {len(prog)} (signature,p4,rho) PROG cases covered exactly once; leaves=0 found=0")

# pinned exact node totals per p4 (discovered from exact integer run, re-checked here)
NODES_BY_P4 = {1: 10886489, 2: 11404330, 3: 11946665, 4: 12517895, 5: 13105080}
for p4 in range(P4MIN, P4MAX+1):
    assert per_p4[p4] == {"cases": 28, "nodes": NODES_BY_P4[p4], "leaves": 0, "found": 0}, (p4, per_p4[p4])
WALL_CASES = sum(per_p4[p]["cases"] for p in range(2, P4MAX+1))
WALL_NODES = sum(per_p4[p]["nodes"] for p in range(2, P4MAX+1))
assert WALL_CASES == 112 and WALL_NODES == 48973970, (WALL_CASES, WALL_NODES)
ok(f"p4=2..5 exact wall: cases={WALL_CASES} nodes={WALL_NODES} leaves=0 found=0")
ok("per-p4 nodes: " + " ".join(f"p4={p}:{NODES_BY_P4[p]}" for p in range(1,6)))

# p4=1 positive regression control against accepted m5 log
PRIOR_PROG = re.compile(r"^  PROG \((\d+),(\d+),(\d+)\) p4=(\d+) rho=(\d+) "
                        r"nodes=(\d+) leaves=(\d+) found=(\d+) time=[0-9]+\.[0-9]+$")
prior = {}
for ln in open(P("data/m5_k7_nearmiss4_p4_1.err")).read().splitlines():
    m = PRIOR_PROG.match(ln)
    assert m, "bad prior line: " + ln
    a2,a3,a4,p4,rho,nodes,leaves,found = map(int, m.groups())
    assert p4 == 1 and leaves == 0 and found == 0
    prior[((a2,a3,a4), rho)] = nodes
assert len(prior) == 28
assert sum(prior.values()) == 10886489
for (sig, p4, rho), (nodes, leaves, found) in prog.items():
    if p4 == 1:
        assert prior[(sig, rho)] == nodes, (sig, rho, prior[(sig,rho)], nodes)
ok("p4=1 positive regression: 28 per-case node counts identical to accepted m5")

# ---- Parse RESULT and GRAND lines ----
res_text = open(P("logs/search_p4ge2.out")).read()
assert res_text == open(P("logs/search_p4ge2.stdout")).read()
assert "FOUND" not in res_text and "CAPPED" not in res_text
assert "FOUND" not in "\n".join(stderr_lines) and "CAPPED" not in "\n".join(stderr_lines)
res_lines = [l for l in res_text.splitlines() if l.startswith("RESULT")]
grand_lines = [l for l in res_text.splitlines() if l.startswith("GRAND")]
assert len(res_lines) == 4 and len(grand_lines) == 1
seen_res = set()
for ln in res_lines:
    m = RES.match(ln)
    assert m, "bad RESULT line: " + ln
    a2,a3,a4,de,m0,rmax,cases, nodes, leaves, found = map(int, m.groups())
    sig = (a2,a3,a4)
    assert sig in EXPECTED and sig not in seen_res
    seen_res.add(sig)
    base = next(x for x in sigs_data if x[:3] == sig)
    assert (de,m0,rmax) == base[3:6]
    exp = per_sig[sig]
    assert (cases,nodes,leaves,found) == (exp["cases"],exp["nodes"],exp["leaves"],exp["found"])
    assert cases == (P4MAX-P4MIN+1)*(rmax+1)
assert seen_res == set(EXPECTED)
mg = GRAND.match(grand_lines[0]); assert mg, grand_lines[0]
gc,gn,gl,gf = map(int, mg.groups())
assert (gc,gn,gl,gf) == (140, 59860459, 0, 0)
assert gc == sum(x["cases"] for x in per_sig.values())
assert gn == sum(x["nodes"] for x in per_sig.values())
ok("RESULT/GRAND totals match per-case PROG aggregation; no FOUND/CAPPED")

# ---- Pruning control ----
pr = open(P("logs/test_pruning.log")).read().strip()
assert pr == "PRUNING CROSS-CHECK PASSED: 78 signature counts matched brute force", pr
ok("unpruned-vs-pruned control log: 78 signature counts matched (K=3,4,5)")

# ---- Independent definition-level evaluator positive control ----
def eval_definitions(m, rho, Delta):
    """Exact reachability/conductor/Apery/primitives evaluator for a
    concentrated depth-4 semigroup S=<m,m+Delta> U [4m-rho,inf)."""
    Delta = tuple(sorted(Delta)); K = len(Delta)
    assert K == 7
    assert 0 <= rho < m
    assert len(set(Delta)) == K and all(1 <= d < m-rho for d in Delta)
    tau = m - rho; c = 4*m - rho; lim = c + m
    gens = [m] + [m + d for d in Delta]
    reach = bytearray(lim); reach[0] = 1
    for x in range(lim):
        if reach[x]:
            for g in gens:
                y = x + g
                if y < lim: reach[y] = 1
    assert reach[c-1] == 0, "conductor smaller than c"
    def inS(x):
        if x < 0: return False
        if x >= c: return True
        return bool(reach[x])
    X = [None]*m
    for x in range(lim):
        if inS(x):
            r = x % m
            if X[r] is None: X[r] = x
    assert all(x is not None for x in X)
    alpha = [0]*5
    for x in X:
        lev = (x + rho)//m
        assert 0 <= lev <= 4
        alpha[lev] += 1
    assert alpha[0] == 1
    # primitives P
    Pset = []
    for x in range(1, lim):
        if not inS(x): continue
        prim = True
        for g in gens:
            if x > g and inS(x-g):
                prim = False; break
        if prim: Pset.append(x)
    PL = [x for x in Pset if x < c]
    assert sorted(PL) == sorted([m] + [m+d for d in Delta])
    def decomposable(x):
        for g in gens:
            if x > g and inS(x-g): return True
        return False
    p4 = 0
    for x in range(c, c+m):
        if inS(x) and not decomposable(x): p4 += 1
    alpha4D = 0
    for x in X:
        if (x+rho)//m == 4 and decomposable(x): alpha4D += 1
    assert alpha[4] == alpha4D + p4
    L = sum(1 for x in range(c) if inS(x))
    n = len(PL); e = len(Pset)
    d4 = sum(alpha[:4]) + alpha4D
    assert d4 == m - p4
    W0 = n*L - 4*d4 + rho
    W = e*L - c
    assert L == 4 + 3*K + 2*alpha[2] + alpha[3]
    assert W == W0 + p4*(L-4)
    return dict(m=m,rho=rho,c=c,L=L,n=n,e=e,a2=alpha[2],a3=alpha[3],
                a4=alpha4D,p4=p4,W0=W0,W=W)

# Accepted m5 translation witness for signature (1,26,72) as positive control
ctrl = eval_definitions(860, 2, (428,438,452,456,502,503,506))
assert (ctrl["a2"],ctrl["a3"],ctrl["a4"]) == (1,26,72), ctrl
assert ctrl["W0"] == -2 and ctrl["W"] == 36895 and ctrl["p4"] == 753, ctrl
assert ctrl["W0"] < 0 < ctrl["W"]
ok("independent definition-level evaluator positive control: (1,26,72), p4=753, W0=-2, W=36895")

# ---- Exact statement / wall ----
summary = {
    "direction": "D4/K7_p4ge2",
    "signatures": [list(x) for x in EXPECTED],
    "p4_checked": [P4MIN, P4MAX],
    "cases_per_p4": 28,
    "nodes_by_p4": {str(k): v for k, v in NODES_BY_P4.items()},
    "leaves_by_p4": {str(k): 0 for k in range(P4MIN, P4MAX+1)},
    "found_by_p4": {str(k): 0 for k in range(P4MIN, P4MAX+1)},
    "p4_2_to_5_total_cases": WALL_CASES,
    "p4_2_to_5_total_nodes": WALL_NODES,
    "leaves": 0,
    "found": 0,
    "wall": "p4>=6 remains open (no finite bound on p4 is proved)",
}
print("D4_VERIFICATION_SUMMARY " + json.dumps(summary, sort_keys=True))
print("D4_P4GE2_VERIFY_PASSED: p4=2..5 complete found=0 leaves=0; "
      f"cases={WALL_CASES} nodes={WALL_NODES}; wall p4>=6 unproven")
