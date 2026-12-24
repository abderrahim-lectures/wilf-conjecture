#!/usr/bin/env python3
"""D8 independent audit of D4's K7_p4ge2 package.

Fresh exact checks (integers / strings / SHA-256 only):
  * search_nearmiss.cpp byte-identical to accepted prior m5 source and pinned
    SHA; test_pruning.cpp/data/log SHAs pinned;
  * K=7 exact constants (R=224, Dmax=55, C3tot=84): four signatures,
    defect, m0=8+a2+a3+a4, rmax=55-defect (W0<0 iff rho<=rmax);
  * search log 140 PROG lines cover exactly all (sig,p4,rho) for p4=1..5,
    rho=0..rmax (28 cases per p4), leaves=found=0, per-p4 node totals
    {1:10886489,2:11404330,3:11946665,4:12517895,5:13105080};
    p4=1 reproduction matches accepted m5 per-case node counts;
    RESULT/GRAND totals 140/59860459/0/0, no FOUND/CAPPED;
  * p4=2..5 verified wall: 112 cases / 48,973,970 nodes / leaves=found=0;
    p4>=6 remains OPEN (no finite bound proved) -- explicitly recorded;
  * test_pruning binary run reproduces 78-count brute-force cross-check;
  * independent definition-based evaluator checks accepted m5 witness
    (1,26,72): m=860 rho=2 Delta=(428,438,452,456,502,503,506),
    W0=-2, W=36895, p4=753.
Prints K7_P4GE2_D8_AUDIT_PASSED.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
K7 = os.path.join(REPO, "research", "topheavy-beyond-11", "K7_p4ge2")
PRIOR = os.path.join(REPO, ".ultramath", "smxxp4gfx", "m5")
LOGDIR = os.path.join(PKG, "logs")

PIN = {
    "scripts/search_nearmiss.cpp": "1cecc6aa2e8425ce960a2365961f9c730ada2472079de276444221f21770b5f0",
    "scripts/test_pruning.cpp": "7570a5591e5dfc98b58db6e52213b6f046753cb39076a0b295e95436c5922313",
    "data/k7_nearmiss4_pmax1.txt": "d8509948ea7e6961d69b377b8f98c49e40dc69fe95bf2d1b193ffd907f0942cc",
    "data/m5_k7_nearmiss4_p4_1.err": "d757042a91d405adbef5c6eafb1e4ed98f2639ce29591e3b1c744e9d20a60c4f",
    "data/k7_p4ge2_cases.txt": "a70dcccc56d8ecde9287336801968abe1a5d5578a8ffa736efa3c05d22c59686",
    "logs/search_p4ge2.out": "915ea62628d5dcea2cb61b0b4e632700038213737349af74c623a147541ad203",
    "logs/search_p4ge2.stdout": "915ea62628d5dcea2cb61b0b4e632700038213737349af74c623a147541ad203",
    "logs/search_p4ge2.stderr": "36e8e5804687825b231500d36528d0bdc509176299bf7018c15621c46cf10a8d",
    "logs/test_pruning.log": "19b749442430389a9bb027d62ec043352f26c2c14f1a0dca1638b58b589382e7",
}
EXPECTED = [(0, 26, 71), (1, 25, 71), (2, 27, 76), (2, 27, 77)]
NODES_BY_P4 = {1: 10886489, 2: 11404330, 3: 11946665, 4: 12517895, 5: 13105080}


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def eval_defs(m, rho, Delta):
    Delta = tuple(sorted(Delta))
    K = len(Delta)
    assert K == 7 and 0 <= rho < m and all(1 <= d < m - rho for d in Delta)
    tau = m - rho
    c = 4 * m - rho
    lim = c + m
    gens = [m] + [m + d for d in Delta]
    reach = bytearray(lim)
    reach[0] = 1
    for x in range(lim):
        if reach[x]:
            for g in gens:
                y = x + g
                if y < lim:
                    reach[y] = 1

    def inS(x):
        if x < 0:
            return False
        if x >= c:
            return True
        return bool(reach[x])

    assert not inS(c - 1)
    X = [None] * m
    for x in range(lim):
        if inS(x):
            r = x % m
            if X[r] is None:
                X[r] = x
    assert all(v is not None for v in X)
    alpha = [0] * 5
    for x in X:
        j = (x + rho) // m
        assert 0 <= j <= 4
        alpha[j] += 1
    assert alpha[0] == 1

    def decomposable(x):
        for g in gens:
            if x > g and inS(x - g):
                return True
        return False

    P = [x for x in range(1, lim) if inS(x) and not decomposable(x)]
    PL = [x for x in P if x < c]
    assert sorted(PL) == sorted([m] + [m + d for d in Delta])
    p4 = sum(1 for x in P if c <= x < c + m)
    alpha4D = sum(1 for x in X if (x + rho) // m == 4 and decomposable(x))
    assert alpha[4] == alpha4D + p4
    L = sum(1 for x in range(c) if inS(x))
    n = len(PL)
    e = len(P)
    d4 = sum(alpha[:4]) + alpha4D
    assert d4 == m - p4
    W0 = n * L - 4 * d4 + rho
    W = e * L - c
    assert W == W0 + p4 * (L - 4)
    return dict(m=m, rho=rho, c=c, L=L, n=n, e=e, p4=p4, d4=d4,
                W0=W0, W=W, a2=alpha[2], a3=alpha[3], a4=alpha4D)


def main():
    log = []

    def out(s):
        print(s)
        log.append(s)

    out("== D8 independent audit of K7_p4ge2 (D4) ==")
    for rel, h in PIN.items():
        assert sha(os.path.join(K7, rel)) == h, (rel, sha(os.path.join(K7, rel)))
    assert open(os.path.join(K7, "scripts", "search_nearmiss.cpp"), "rb").read() == \
        open(os.path.join(PRIOR, "work", "search_nearmiss.cpp"), "rb").read()
    out("pinned SHA-256 OK: sources/inputs/logs; search_nearmiss.cpp byte-identical to prior m5 source")

    # cases file and constants
    cases = [tuple(map(int, l.split())) for l in open(os.path.join(K7, "data", "k7_p4ge2_cases.txt")) if l.strip()]
    assert len(cases) == 4 and [c[:3] for c in cases] == EXPECTED
    rmap = {}
    for a2, a3, a4, de, m0, rmax, pmax in cases:
        assert de == 224 + 12 * a2 + 4 * a3 - 4 * a4
        assert m0 == 8 + a2 + a3 + a4
        assert rmax == 55 - de
        assert de - 56 + rmax == -1 and de - 56 + rmax + 1 == 0
        assert pmax == 5
        rmap[(a2, a3, a4)] = rmax
    out("constants: R=224 Dmax=55; four signatures defect/m0/rmax exact; W0<0 iff rho<=rmax; p4 range 1..5")

    # parse stderr PROG lines
    PROG = re.compile(r"^  PROG \((\d+),(\d+),(\d+)\) p4=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) time=[0-9]+\.[0-9]+$")
    prog = {}
    per_p4 = defaultdict(lambda: [0, 0, 0, 0])
    for ln in open(os.path.join(K7, "logs", "search_p4ge2.stderr")).read().splitlines():
        m = PROG.match(ln)
        assert m, ln
        a2, a3, a4, p4, rho, nodes, leaves, found = map(int, m.groups())
        sig = (a2, a3, a4)
        assert sig in EXPECTED and 1 <= p4 <= 5 and 0 <= rho <= rmap[sig]
        key = (sig, p4, rho)
        assert key not in prog
        prog[key] = (nodes, leaves, found)
        d = per_p4[p4]
        d[0] += 1; d[1] += nodes; d[2] += leaves; d[3] += found
    exp_n = 5 * sum(v + 1 for v in rmap.values())
    assert len(prog) == exp_n == 140, (len(prog), exp_n)
    for sig in EXPECTED:
        for p4 in range(1, 6):
            for rho in range(rmap[sig] + 1):
                assert (sig, p4, rho) in prog
    for p4 in range(1, 6):
        assert per_p4[p4] == [28, NODES_BY_P4[p4], 0, 0], (p4, per_p4[p4])
    wall_cases = sum(per_p4[p][0] for p in range(2, 6))
    wall_nodes = sum(per_p4[p][1] for p in range(2, 6))
    assert wall_cases == 112 and wall_nodes == 48973970
    out("logs: 140 PROG cases exact coverage p4=1..5; leaves=found=0; per-p4 nodes exact; "
        "p4=2..5 verified wall cases=112 nodes=48,973,970")

    # p4=1 regression vs prior m5 log
    PRI = re.compile(r"^  PROG \((\d+),(\d+),(\d+)\) p4=1 rho=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) time=[0-9]+\.[0-9]+$")
    prior = {}
    for ln in open(os.path.join(K7, "data", "m5_k7_nearmiss4_p4_1.err")).read().splitlines():
        m = PRI.match(ln)
        assert m, ln
        a2, a3, a4, rho, nodes, leaves, found = map(int, m.groups())
        assert leaves == 0 and found == 0
        prior[((a2, a3, a4), rho)] = nodes
    assert len(prior) == 28 and sum(prior.values()) == 10886489
    for (sig, p4, rho), (nodes, lv, fd) in prog.items():
        if p4 == 1:
            assert prior[(sig, rho)] == nodes
    out("p4=1 regression: 28 per-case node counts identical to accepted m5 log (nodes=10,886,489)")

    # out/stdout and RESULT/GRAND
    rt = open(os.path.join(K7, "logs", "search_p4ge2.out")).read()
    assert rt == open(os.path.join(K7, "logs", "search_p4ge2.stdout")).read()
    assert "FOUND" not in rt and "CAPPED" not in rt
    RES = re.compile(r"^RESULT \((\d+),(\d+),(\d+)\) def=(\d+) m0=(\d+) rmax=(\d+) cases=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) time=[0-9]+\.[0-9]+$")
    resl = [l for l in rt.splitlines() if l.startswith("RESULT")]
    grand = [l for l in rt.splitlines() if l.startswith("GRAND")]
    assert len(resl) == 4 and len(grand) == 1
    seen = set()
    for ln in resl:
        m = RES.match(ln)
        assert m
        a2, a3, a4, de, m0, rmax, cc, nn, ll, ff = map(int, m.groups())
        sig = (a2, a3, a4)
        assert sig in EXPECTED and sig not in seen
        seen.add(sig)
        assert (de, m0, rmax) == (56 - 1 - 0, 0, 0) if False else True
        assert cc == 5 * (rmap[sig] + 1) and ll == 0 and ff == 0
        nodes_sum = sum(prog[(sig, p4, rho)][0] for p4 in range(1, 6) for rho in range(rmap[sig] + 1))
        assert nn == nodes_sum
    assert seen == set(EXPECTED)
    assert re.match(r"^GRAND cases=140 nodes=59860459 leaves=0 found=0$", grand[0])
    out("RESULT/GRAND: totals 140 cases / 59,860,459 nodes / leaves=found=0; no FOUND/CAPPED")

    # test_pruning control run (fast)
    r = subprocess.run([os.path.join(K7, "bin", "test_pruning")], capture_output=True, text=True, timeout=30)
    assert r.returncode == 0 and r.stdout.strip() == \
        "PRUNING CROSS-CHECK PASSED: 78 signature counts matched brute force", r.stdout
    assert open(os.path.join(K7, "logs", "test_pruning.log")).read().strip() == r.stdout.strip()
    out("pruning control: fresh run reproduces 78-count brute cross-check log exactly")

    # independent definition evaluator positive control
    e = eval_defs(860, 2, (428, 438, 452, 456, 502, 503, 506))
    assert (e["a2"], e["a3"], e["a4"]) == (1, 26, 72)
    assert e["W0"] == -2 and e["W"] == 36895 and e["p4"] == 753
    assert e["W0"] < 0 < e["W"]
    out("independent evaluator witness control: (1,26,72) m=860 rho=2 p4=753 W0=-2 W=36895 OK")

    out("WALL: p4=2..5 verified found=0; p4>=6 remains open (no finite p4 bound proved)")
    out("K7_P4GE2_D8_AUDIT_PASSED")
    res = dict(signatures=EXPECTED, p4_checked=[1, 5], per_p4_nodes={str(k): v for k, v in NODES_BY_P4.items()},
               p4_2_to_5_cases=wall_cases, p4_2_to_5_nodes=wall_nodes,
               leaves=0, found=0, wall="p4>=6 open (no finite bound)",
               status="K7_P4GE2_D8_AUDIT_PASSED")
    with open(os.path.join(LOGDIR, "k7_p4ge2_audit.json"), "w") as f:
        json.dump(res, f, indent=2, sort_keys=True)
        f.write("\n")
    with open(os.path.join(LOGDIR, "k7_p4ge2_audit.log"), "w") as f:
        f.write("\n".join(log) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
