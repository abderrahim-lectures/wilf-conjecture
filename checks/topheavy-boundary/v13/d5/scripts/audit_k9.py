#!/usr/bin/env python3
"""Independent exact audit of the K=9 concentrated depth-4 reduction.

Reads the accepted auxiliary enumeration sols_k9.txt (SHA-256 checked),
validates every one of the 2,655,082 solutions against the exact Theorem C /
Macaulay constraints, then recomputes from scratch:
  * all 941 signatures and the 403 forced-both signatures;
  * bound A partition (73 killed, 330 survivors);
  * sharp D3 bound partition (31 killed, 299 signatures / 4163 rho-cases p4=0);
  * p4=1 additional cases for the signatures with p_max=1;
  * canonical allowed/cases files for the exact search.
Exact Python integer arithmetic only.
"""
import os, sys, hashlib, pickle
from math import comb
from collections import defaultdict, Counter

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.dirname(os.path.dirname(os.path.dirname(PKG)))
DAT = os.path.join(PKG, "data")
SOLS = os.path.join(REPO, ".ultramath/smxxp4gfx/m5/work/sols_k9.txt")
SOLS_SHA = "27f3f975ef4834f973133ad142f2f8f664f305797fe75b9a57f2112b28b50631"

def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

assert sha(SOLS) == SOLS_SHA, "sols_k9.txt SHA mismatch"
print("[0] sols_k9.txt SHA-256 verified:", SOLS_SHA)

# ---- exact Macaulay tables used by the enumeration (recomputed independently) ----
def C(n, r):
    if n < r or r < 0 or n < 0:
        return 0
    s = 1
    for i in range(r):
        s = s * (n - i) // (i + 1)
    return s

def macc(h, d):
    """Macaulay d-th upper shadow cardinality (h^{<d>}), exact integers."""
    if h <= 0:
        return 0
    # Macaulay expansion h = sum_i C(k_i, i) with k_i strictly decreasing, k_i>=i.
    parts = []
    rem = h
    kd = 0
    while C(kd + 1, d) <= rem:
        kd += 1
    dd = d
    while rem > 0 and dd >= 1:
        while kd >= dd and C(kd, dd) > rem:
            kd -= 1
        if kd < dd:
            break
        rem -= C(kd, dd)
        parts.append((kd, dd))
        kd -= 1
        dd -= 1
    assert rem == 0
    return sum(C(k + 1, i + 1) for k, i in parts)

MA2 = [macc(h, 2) for h in range(0, 200)]
MA3 = [macc(h, 3) for h in range(0, 200)]

K = 9
MAXA = comb(K + 1, 2)       # 45
R = 3 * (K + 1) * K + comb(K + 1, 3)  # 390
DMAX = comb(K + 1, 3) - 1   # 119
assert (MAXA, R, DMAX) == (45, 390, 119)

# by[sig] = set of (g=a+U, V, W)
by = defaultdict(set)
nsol = 0
seen_lines = 0
with open(SOLS) as f:
    for line in f:
        p = line.split()
        if not p or p[0] != "SOL":
            continue
        seen_lines += 1
        v = list(map(int, p[1:]))
        assert len(v) == 15
        K0, a, a3, a4, de, U, V, W, o, r, q0, z, q, S2, S3 = v
        assert K0 == K
        assert 0 <= a and a + U <= MAXA
        assert 0 <= U and 0 <= V and 0 <= W
        assert 0 <= o <= min(U, V)
        assert r == V - o
        assert V + W <= MA2[a + U]
        assert r <= MA2[a]
        assert z <= MA3[V + W]
        assert q0 <= z and q == z - q0 and q <= W
        assert q0 <= MA3[r]
        assert a3 == U + r and a4 == W + q0
        assert S2 == R + (K - 3) * (a + U) - 4 * (V + W) and S2 >= 0
        assert S3 == (K + 1) * (a + r) - 4 * q0 and S3 >= 0
        assert de == S2 + S3 + 4 * o
        assert de == R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        assert 0 <= de <= DMAX
        by[(a, a3, a4)].add((a + U, V, W))
        nsol += 1
assert nsol == 2655082, nsol
assert len(by) == 941, len(by)
print(f"[1] audited {nsol} auxiliary solutions, {len(by)} signatures, all constraints pass")

# verify the 15-tuple payload uniqueness is not needed; check summary file enum_k9.txt against by
ENUM = os.path.join(REPO, ".ultramath/smxxp4gfx/m5/work/enum_k9.txt")
sigs_enum = {}
for line in open(ENUM):
    if line.startswith("SIG "):
        p = line.split()
        d = dict(x.split("=") for x in p if "=" in x)
        key = (int(p[2]), int(p[3]), int(p[4]))
        sigs_enum[key] = (int(d["def"]), int(d["cnt"]), int(d["minW"]), int(d["maxW"]),
                          int(d["minV"]), int(d["maxA2U"]), int(d["allA2Umax"]))
# count per signature lost when collapsing to triples; recompute full counts/summary by a second pass
cnt = Counter(); minW = {}; maxW = {}; minV = {}; maxA2U = {}; allA2Umax = {}
# only the distinct (g,V,W) set is insufficient for cnt/min etc? minW/maxW/minV/maxA2U
# are determined by the full solution list; recompute directly.
cnt = Counter(); minW = {}; maxW = {}; minV = {}; maxA2U = {}; allA2Umax = {}
gset = defaultdict(set)
with open(SOLS) as f:
    for line in f:
        p = line.split()
        if not p or p[0] != "SOL":
            continue
        v = list(map(int, p[1:]))
        K0, a, a3, a4, de, U, V, W, o, r, q0, z, q, S2, S3 = v
        sig = (a, a3, a4)
        cnt[sig] += 1
        if sig not in minW or W < minW[sig]: minW[sig] = W
        if sig not in maxW or W > maxW[sig]: maxW[sig] = W
        if sig not in minV or V < minV[sig]: minV[sig] = V
        if sig not in maxA2U or a + U > maxA2U[sig]: maxA2U[sig] = a + U
        if sig not in allA2Umax: allA2Umax[sig] = 1
        if a + U != MAXA: allA2Umax[sig] = 0
        gset[sig].add((a + U, V, W))
assert len(cnt) == 941
for sig, tup in sigs_enum.items():
    assert cnt[sig] == tup[1], (sig, cnt[sig], tup)
    assert minW[sig] == tup[2] and maxW[sig] == tup[3] and minV[sig] == tup[4]
    assert maxA2U[sig] == tup[5] and allA2Umax[sig] == tup[6]
print("[2] signature summaries agree with enum_k9.txt (941 signatures)")

# check k9_uvw.pkl if present (prior package cache)
PICK = os.path.join(REPO, ".ultramath/smxy17cya/m5/work/k9_uvw.pkl")
if os.path.exists(PICK):
    old = pickle.load(open(PICK, "rb"))
    assert set(old.keys()) == set(gset.keys())
    for k in old:
        assert sorted(old[k]) == sorted(gset[k])
    print("[3] k9_uvw.pkl matches recomputed distinct (a+U,V,W) sets")

# ---- forced-both and bound A ----
forced = []
nonforced = []
for sig in sorted(by):
    a = sig[0]
    if all(g == MAXA and V >= 1 for g, V, W in by[sig]):
        forced.append(sig)
    else:
        nonforced.append(sig)
assert len(forced) == 403 and len(nonforced) == 538
killA = []; bA_surv = []
for sig in forced:
    a, a3, a4 = sig
    de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
    rmax = DMAX - de
    minWs = min(W for g, V, W in by[sig] if g == MAXA)
    nA = K + 2 - a
    cA = comb(nA, 3) if nA >= 3 else 0
    bA = comb(K + 2, 3) - cA + max(0, rmax - 1)
    # note C(11-a,3) = comb(11-a,3)
    (killA if minWs > bA else bA_surv).append(sig)
assert len(killA) == 73 and len(bA_surv) == 330
print(f"[4] 403 forced-both: bound A kills 73, leaves {len(bA_surv)}; 538 nonforced")

# ---- exact D3 tables for m<=4 (local copies of accepted brute-force tables) ----
D = {}
d3_expected = {
    "d3_m1_60.txt": "e031c4b3a6c200ec78cd71c035c32872337efacf65c32d64d7d91a98f9c23517",
    "d3_m2_60.txt": "dcbadf52e8291ac9c863c7ef25cadf351b54c3a1f2bab5b9b219ad69e509f3e7",
    "d3_m3_60.txt": "2b58b3164cc34e9371b4a15643cbaa6575e06ca809a7aaf25547894ecd87e5b1",
    "d3_m4_60.txt": "308cef64a8f2d2509453bd615fac671edd5856c7b1ea8371b788598b692a20d0",
}
for m in range(1, 5):
    fn = os.path.join(DAT, "d3", f"d3_m{m}_60.txt")
    assert sha(fn) == d3_expected[f"d3_m{m}_60.txt"]
    for line in open(fn):
        mm, L, val = map(int, line.split())
        D[(mm, L)] = val
def d3ub(m, L):
    if L <= 0 or m <= 0:
        return 0
    if m > L:
        m = L
    if m <= 4:
        return D.get((m, L), {1: 1, 2: 4, 3: 10, 4: 20}[m])
    return min(comb(m + 2, 3), L)

# sanity check D3 tables: brute-force maxima for small m,L
# (independent recomputation for m<=4, L<=20; avoids trusting tables blindly)
def d3_bruteforce(m, L):
    if L <= 0 or m <= 0:
        return 0
    m = min(m, L)
    from itertools import combinations
    best = 0
    for Y in combinations(range(L), m):
        s = set()
        for i in range(m):
            for j in range(i, m):
                for k in range(j, m):
                    v = Y[i] + Y[j] + Y[k]
                    if v < L:
                        s.add(v)
        best = max(best, len(s))
    return best
for m in range(1, 5):
    for L in range(1, 13):
        assert d3_bruteforce(m, L) == D[(m, L)], (m, L, d3_bruteforce(m, L), D.get((m, L)))
    assert d3_bruteforce(m, 0) == 0
print("[5] exact D3 tables for m<=4 verified against independent brute force (L<=12)")

# ---- p_max and sharp D3 filter ----
pmax_of = {}
for sig in bA_surv:
    a, a3, a4 = sig
    de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
    Lm4 = 27 + 2 * a + a3
    pmax_of[sig] = (DMAX - de) // Lm4
pmax1 = sorted(s for s in bA_surv if pmax_of[s] >= 1)
assert len(pmax1) == 9, len(pmax1)
print("[6] 9 signatures have p_max=1:", pmax1)

# For p4=0: W = de-120+rho <0 <=> rho <= 119-de = rmax (since defect<=119)
# Determine sharp D3 surviving signatures/cases using exact d3ub.
surv_sig = []
cases0 = []
allowed = defaultdict(list)  # (sig, rho, p4) -> sorted (U,V,W)
for sig in sorted(bA_surv):
    a, a3, a4 = sig
    de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
    rmax = DMAX - de
    m0 = K + 1 + a + a3 + a4   # p4=0
    mup = max(0, K - a)
    Cm = comb(mup + 2, 3)
    anyfeas = False
    for rho in range(rmax + 1):
        tau = m0 - rho; T = 2 * tau + rho
        b0 = (2 * tau) // 3 + 1
        L = T - 3 * b0
        dd = d3ub(mup, max(0, L))
        tuples = []
        for g, V, W in sorted(by[sig]):
            if g != MAXA or V < 1:
                continue
            if W <= comb(K + 2, 3) - Cm - V + dd:
                tuples.append((g - a, V, W))
        if tuples:
            anyfeas = True
            cases0.append((a, a3, a4, de, rho, 0))
            allowed[(sig, rho, 0)] = tuples
    if anyfeas:
        surv_sig.append(sig)
killedD3 = len(bA_surv) - len(surv_sig)
assert len(surv_sig) == 299, len(surv_sig)
assert killedD3 == 31
p0_set = set((a, a3, a4, rho) for a, a3, a4, de, rho, p4 in cases0)
assert len(p0_set) == len(cases0)
print(f"[7] sharp D3 kills {killedD3} more; leaves {len(surv_sig)} signatures / {len(cases0)} p4=0 rho-cases")

# p4=1 cases for pmax=1 signatures (and p4>=1 for any pmax>=1)
cases1 = []
for sig in pmax1:
    a, a3, a4 = sig
    de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
    rmax = DMAX - de
    Lm4 = 27 + 2 * a + a3
    for p4 in range(1, pmax_of[sig] + 1):
        m0 = K + 1 + a + a3 + a4 + p4
        mup = max(0, K - a)
        Cm = comb(mup + 2, 3)
        for rho in range(0, DMAX - de - p4 * Lm4 + 1):
            tau = m0 - rho; T = 2 * tau + rho
            b0 = (2 * tau) // 3 + 1
            L = T - 3 * b0
            dd = d3ub(mup, max(0, L))
            tuples = []
            for g, V, W in sorted(by[sig]):
                if g != MAXA or V < 1:
                    continue
                if W <= comb(K + 2, 3) - Cm - V + dd:
                    tuples.append((g - a, V, W))
            if tuples:
                cases1.append((a, a3, a4, de, rho, p4))
                allowed[(sig, rho, p4)] = tuples
print(f"[8] p4>=1 additional cases for 9 pmax=1 signatures: {len(cases1)}")
# exact documentation of p4>=1 exclusion for the 9 pmax=1 signatures
minslacks = []
for sig in pmax1:
    a, a3, a4 = sig
    de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
    rmax = DMAX - de
    Lm4 = 27 + 2 * a + a3
    mup = max(0, K - a); Cm = comb(mup + 2, 3)
    best = None
    for p4 in range(1, pmax_of[sig] + 1):
        m0 = K + 1 + a + a3 + a4 + p4
        for rho in range(0, DMAX - de - p4 * Lm4 + 1):
            tau = m0 - rho; T = 2 * tau + rho
            b0 = (2 * tau) // 3 + 1; L = T - 3 * b0
            dd = d3ub(mup, max(0, L))
            for g, V, W in by[sig]:
                if g != MAXA or V < 1: continue
                slack = (W + V) - (comb(K + 2, 3) - Cm + dd)
                if best is None or slack < best: best = slack
    minslacks.append((sig, best))
assert all(b is not None and b > 0 for _, b in minslacks), minslacks
print("[8b] p4>=1 D3 inequality slack (min over tuples,rho,p4):", minslacks)

cases = cases0 + cases1
cases.sort(key=lambda x: (x[0], x[1], x[2], x[3], x[4], x[5]))
# assert no duplicate (a,a3,a4,rho,p4)
assert len(set((c[0], c[1], c[2], c[4], c[5]) for c in cases)) == len(cases)
# expected page counts: 4163 p4=0
print(f"[9] TOTAL search cases: {len(cases)} (p4=0: {len(cases0)}, p4>=1: {len(cases1)})")

# ---- write canonical data files ----
os.makedirs(DAT, exist_ok=True)
with open(os.path.join(DAT, "k9_signatures_all941.txt"), "w") as f:
    for sig in sorted(by):
        a, a3, a4 = sig
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        f.write(f"{a} {a3} {a4} {de}\n")
with open(os.path.join(DAT, "k9_forced403.txt"), "w") as f:
    for sig in forced:
        a, a3, a4 = sig
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        f.write(f"{a} {a3} {a4} {de}\n")
with open(os.path.join(DAT, "k9_boundA_survivors330.txt"), "w") as f:
    for sig in sorted(bA_surv):
        a, a3, a4 = sig
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        f.write(f"{a} {a3} {a4} {de} {pmax_of[sig]}\n")
with open(os.path.join(DAT, "k9_search_survivors299.txt"), "w") as f:
    for sig in sorted(surv_sig):
        a, a3, a4 = sig
        de = R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4
        f.write(f"{a} {a3} {a4} {de} {pmax_of[sig]}\n")
# allowed file format exactly as inherited search_k reads:
# a2 a3 a4 rho dd cat U V W
allow_lines = []
for (sig, rho, p4), tuples in sorted(allowed.items()):
    a, a3, a4 = sig
    for U, V, W in tuples:
        allow_lines.append(f"{a} {a3} {a4} {rho} {p4} forced {U} {V} {W}\n")
with open(os.path.join(DAT, "k9_allowed_full.txt"), "w") as f:
    f.writelines(allow_lines)
# cases file: cat a2 a3 a4 def rho p4 dmax count
case_lines = []
for (a, a3, a4, de, rho, p4) in cases:
    sig = (a, a3, a4)
    n = len(allowed[(sig, rho, p4)])
    # dmax = max allowed pair defect: forced-both signatures have g=45 so 45-(a+U)=0
    # For all surviving signatures every allowed tuple has g=45 -> dmax=0.
    assert all(g == MAXA for g, V, W in by[sig])
    case_lines.append(f"forced {a} {a3} {a4} {de} {rho} {p4} {n}\n")
with open(os.path.join(DAT, "k9_cases_full.txt"), "w") as f:
    f.writelines(case_lines)

# summaries
print("[10] counts by alpha2:", dict(sorted(Counter(s[0] for s in surv_sig).items())))
print("[11] cases per signature distribution:", dict(sorted(Counter(Counter((c[0],c[1],c[2]) for c in cases).values()).items())))
print("[12] pmax=1 signatures cases:", [(c, ) for c in cases if c[5] >= 1])
print("AUDIT K9 OK")
