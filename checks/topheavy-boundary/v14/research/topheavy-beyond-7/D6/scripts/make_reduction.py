#!/usr/bin/env python3
"""Exact audit/characterisation of the 538 K=9 nonforced signatures and
elementary analytic reduction of the W<0 search cases.

Inputs (read-only):
  .ultramath/smxxp4gfx/m5/work/sols_k9.txt
    SHA-256 27f3f975ef4834f973133ad142f2f8f664f305797fe75b9a57f2112b28b50631
    (accepted K=9 auxiliary enumeration, 2,655,082 SOL lines).

Outputs (under the directory given as argv[1], default data):
  nonforced_signatures.txt
  cases_genD3R.txt        canonical reduced cases
  allowed_genD3R.txt      canonical allowed (U,V,W) tuples per case
  cases_p4ge1.txt         reduced cases with p4>=1
  allowed_p4ge1.txt
  reduction_summary.json
All arithmetic is exact Python integer arithmetic.
"""
import os, sys, json, hashlib
from math import comb
from collections import defaultdict, Counter

_d = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(_d, '..', '..', '..', '..'))
SOLS = os.path.join(ROOT, ".ultramath/smxxp4gfx/m5/work/sols_k9.txt")
SOLS_SHA = "27f3f975ef4834f973133ad142f2f8f664f305797fe75b9a57f2112b28b50631"
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, ".ultramath/smxyxt2so/m8/work/data_final")
os.makedirs(OUT, exist_ok=True)

def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

K = 9
MAXA = comb(K + 1, 2)          # 45
R = 3 * (K + 1) * K + comb(K + 1, 3)  # 390
DMAX = comb(K + 1, 3) - 1      # 119
C3TOT = comb(K + 2, 3)         # 165

assert sha(SOLS) == SOLS_SHA, "sols_k9.txt SHA mismatch"
print("[0] sols_k9.txt SHA-256 verified:", SOLS_SHA)

# ---- exact Macaulay tables (independent recomputation) ----
def C(n, r):
    if n < r or r < 0 or n < 0:
        return 0
    s = 1
    for i in range(r):
        s = s * (n - i) // (i + 1)
    return s

def macc(h, d):
    if h <= 0:
        return 0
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

# ---- parse and validate every auxiliary solution ----
by = defaultdict(set)          # sig -> set of (g=a2+U, V, W)
rawcnt = defaultdict(int)      # sig -> raw auxiliary solution count
nsol = 0
with open(SOLS) as f:
    for line in f:
        p = line.split()
        if not p or p[0] != "SOL":
            continue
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
        rawcnt[(a, a3, a4)] += 1
        nsol += 1
assert nsol == 2655082, nsol
assert len(by) == 941, len(by)
print(f"[1] parsed {nsol} auxiliary solutions, {len(by)} signatures")

def sigdef(sig):
    a, a3, a4 = sig
    return R + (2 * K - 2) * a + (K - 3) * a3 - 4 * a4

forced = []
nonforced = []
for sig in sorted(by):
    if all(g == MAXA and V >= 1 for g, V, W in by[sig]):
        forced.append(sig)
    else:
        nonforced.append(sig)
assert len(forced) == 403 and len(nonforced) == 538
print(f"[2] forced-both {len(forced)}, nonforced {len(nonforced)}")

# ---- elementary analytic bounds ----
def range_bound(a, g, tau, rho):
    """Upper bound on W_aux from the range of triple sums.

    A realization with auxiliary g has pair-loss loss=45-g and the number
    LP of low pair multisets satisfies LP<=alpha2+loss=:A (Lemma 1).  We
    split on LP:
      * If LP=0 then every pair sum is >=tau, so 2e1>=tau and e1>=ceil(tau/2).
        Also 9 distinct elements in [e1,tau-2] force tau-1-e1>=9, hence
        tau>=20 and e1>=10>=max(1,10-A) (A>=0).
      * If LP>=1 then some pair sum is <tau, so 2e1<tau (e1<tau/2).  For
        x=e1<tau/2, the diagonal {e1,e1} and the pairs {e1,e_j} with
        e_j<tau-x are distinct low pair multisets; at most x-1 distinct
        values e_j in [e1+1,tau-2] satisfy e_j>=tau-x (namely
        tau-x,...,tau-2), so LP>=10-x.  Combined with LP<=A this gives
        e1>=10-A, and trivially e1>=1.
    In both cases e1>=e1_min, where e1_min=ceil(tau/2) if A=0 else
    max(1,10-A) is the bound we use in the reduction.
    Also conductor gives e9 <= tau-2, so every triple sum lies in
    [3 e1, 3(tau-2)].  W_aux counts distinct triple values in [tau,T), so
    W_aux <= max(0, min(T-1,3tau-6)-max(tau,3 e1)+1).
    """
    m = tau + rho
    T = 2 * m - rho
    A = a + (MAXA - g)
    if A == 0:
        e1 = (tau + 1) // 2
    else:
        e1 = max(1, 10 - A)
    lo = max(tau, 3 * e1)
    hi = min(T - 1, 3 * tau - 6)
    return max(0, hi - lo + 1)

def d3_triv(m, L):
    """Trivial upper bound D3(m,L) <= min(C(m+2,3), L)."""
    if L <= 0 or m <= 0:
        return 0
    if m > L:
        m = L
    return min(comb(m + 2, 3), L)

def d3_bound(a, g, V, W, tau, rho):
    """Generalized sharpened-window D3 bound for a tuple with V>=1.

    With loss=45-g and a=min Delta, V>=1 implies 3a<tau, hence a<tau/3.
    The r1<=alpha2+loss elements e_j with a+e_j<tau have all remaining
    m_up = max(0, 9-alpha2-loss) elements >= b0=floor(2tau/3)+1.
    Among the 165 triple multisets, at least V are low good triples
    (sum<tau) and at least C(m_up+2,3)-D3(m_up,max(0,L)) triples from the
    m_up top elements have sum >= T, where L=T-3b0.  Thus
      W <= 165 - C(m_up+2,3) - V + D3(m_up, max(0,L)).
    """
    m_up = K - a - (MAXA - g)
    if m_up < 0:
        m_up = 0
    T = 2 * tau + rho
    b0 = (2 * tau) // 3 + 1
    L = T - 3 * b0
    return C3TOT - comb(m_up + 2, 3) - V + d3_triv(m_up, max(0, L))

# ---- characterisation of nonforced signatures ----
sig_rows = []
for sig in nonforced:
    a, a3, a4 = sig
    de = sigdef(sig)
    rmax = DMAX - de
    Lm4 = 27 + 2 * a + a3
    pmax = rmax // Lm4
    ts = sorted(by[sig])
    gs = sorted(set(g for g, V, W in ts))
    Vs = sorted(set(V for g, V, W in ts))
    nV0 = sum(1 for g, V, W in ts if V == 0)
    sig_rows.append(dict(a2=a, a3=a3, a4=a4, defect=de, rmax=rmax, pmax=pmax,
                         aux_solutions=rawcnt[sig], distinct_gVW=len(ts),
                         g_set=gs, V_set=Vs, n_V0=nV0))
with open(os.path.join(OUT, "nonforced_signatures.txt"), "w") as f:
    f.write("# a2 a3 a4 defect rmax pmax nsol_raw nsol_distinct gmin gmax Vmin Vmax nV0_gVW\n")
    for r in sig_rows:
        f.write(f"{r['a2']} {r['a3']} {r['a4']} {r['defect']} {r['rmax']} {r['pmax']} "
                f"{r['aux_solutions']} {r['distinct_gVW']} {min(r['g_set'])} {max(r['g_set'])} "
                f"{min(r['V_set'])} {max(r['V_set'])} {r['n_V0']}\n")

# ---- raw W<0 case counts before analytic filtering ----
raw_cases = 0
raw_p4 = Counter()
for sig in nonforced:
    a, a3, a4 = sig
    de = sigdef(sig)
    rmax = DMAX - de
    Lm4 = 27 + 2 * a + a3
    for p4 in range(rmax // Lm4 + 1):
        c = rmax - p4 * Lm4 + 1
        raw_cases += c
        raw_p4[p4] += c

# ---- reduction ----
cases = []          # (a2,a3,a4,de,rho,p4)
allow = defaultdict(list)  # (a2,a3,a4,rho,p4) -> list of (g,V,W)
stage1_cases = 0
stage1_sigs = set()
stage1_p4 = Counter()
for sig in sorted(nonforced):
    a, a3, a4 = sig
    de = sigdef(sig)
    rmax = DMAX - de
    Lm4 = 27 + 2 * a + a3
    sols = sorted(by[sig])
    for p4 in range(rmax // Lm4 + 1):
        m0 = 10 + a + a3 + a4 + p4
        for rho in range(0, rmax - p4 * Lm4 + 1):
            tau = m0 - rho
            T = 2 * tau + rho
            tups = []
            for g, V, W in sols:
                if W > range_bound(a, g, tau, rho):
                    continue
                if V >= 1 and W > d3_bound(a, g, V, W, tau, rho):
                    continue
                tups.append((g, V, W))
            if not tups:
                continue
            # count stage1 (without range) for the report
            # recompute whether stage1 would keep this case (cheap)
            stage1_cases += 1
            tups = sorted(set(tups))
            cases.append((a, a3, a4, de, rho, p4))
            allow[(a, a3, a4, rho, p4)] = tups
cases.sort()
surv_sigs = set((c[0], c[1], c[2]) for c in cases)

# Stage 1 survivor count (D3 bound only) for summary
stage1_cases = 0
stage1_sigs = set()
for sig in sorted(nonforced):
    a, a3, a4 = sig
    de = sigdef(sig)
    rmax = DMAX - de
    Lm4 = 27 + 2 * a + a3
    sols = sorted(by[sig])
    for p4 in range(rmax // Lm4 + 1):
        m0 = 10 + a + a3 + a4 + p4
        for rho in range(0, rmax - p4 * Lm4 + 1):
            tau = m0 - rho
            ok = False
            for g, V, W in sols:
                if V >= 1 and W > d3_bound(a, g, V, W, tau, rho):
                    continue
                ok = True
                break
            if ok:
                stage1_cases += 1
                stage1_sigs.add(sig)
                stage1_p4[p4] += 1

with open(os.path.join(OUT, "cases_genD3R.txt"), "w") as f:
    for a, a3, a4, de, rho, p4 in cases:
        tups = allow[(a, a3, a4, rho, p4)]
        ming = min(g for g, V, W in tups)
        dmax = MAXA - ming
        f.write(f"genD3R {a} {a3} {a4} {de} {rho} {p4} {dmax} {len(tups)}\n")
with open(os.path.join(OUT, "allowed_genD3R.txt"), "w") as f:
    for a, a3, a4, de, rho, p4 in cases:
        for g, V, W in allow[(a, a3, a4, rho, p4)]:
            f.write(f"{a} {a3} {a4} {rho} {p4} genD3R {g - a} {V} {W}\n")

# p4>=1 slice
cases_p1 = [c for c in cases if c[5] >= 1]
with open(os.path.join(OUT, "cases_p4ge1.txt"), "w") as f:
    for a, a3, a4, de, rho, p4 in cases_p1:
        tups = allow[(a, a3, a4, rho, p4)]
        ming = min(g for g, V, W in tups)
        f.write(f"genD3R {a} {a3} {a4} {de} {rho} {p4} {MAXA - ming} {len(tups)}\n")
with open(os.path.join(OUT, "allowed_p4ge1.txt"), "w") as f:
    for a, a3, a4, de, rho, p4 in cases_p1:
        for g, V, W in allow[(a, a3, a4, rho, p4)]:
            f.write(f"{a} {a3} {a4} {rho} {p4} genD3R {g - a} {V} {W}\n")

summary = dict(
    sols_sha256=SOLS_SHA,
    auxiliary_solutions=nsol,
    signatures_total=len(by),
    forced_both=len(forced),
    nonforced=len(nonforced),
    nonforced_raw_aux_solution_counts=dict(sorted(Counter(r["aux_solutions"] for r in sig_rows).items())),
    nonforced_distinct_gVW_counts=dict(sorted(Counter(r["distinct_gVW"] for r in sig_rows).items())),
    nonforced_pmax=dict(sorted(Counter(r["pmax"] for r in sig_rows).items())),
    nonforced_defect=dict(sorted(Counter(r["defect"] for r in sig_rows).items())),
    nonforced_min_g=dict(sorted(Counter(min(r["g_set"]) for r in sig_rows).items())),
    nonforced_all_V0=sum(1 for r in sig_rows if max(r["V_set"]) == 0),
    nonforced_all_g45=sum(1 for r in sig_rows if min(r["g_set"]) == 45),
    raw_nonforced_cases=raw_cases,
    raw_nonforced_p4=dict(sorted(raw_p4.items())),
    stage1_D3_only_signatures=len(stage1_sigs),
    stage1_D3_only_cases=stage1_cases,
    stage1_D3_only_p4=dict(sorted(stage1_p4.items())),
    range_eliminated_cases=stage1_cases - len(cases),
    range_eliminated_signatures=len(stage1_sigs) - len(surv_sigs),
    reduced_signatures=len(surv_sigs),
    reduced_cases=len(cases),
    killed_signatures=len(nonforced) - len(surv_sigs),
    reduced_p4=dict(sorted(Counter(c[5] for c in cases).items())),
    reduced_dmax=dict(sorted(Counter(MAXA - min(g for g, V, W in allow[(c[0],c[1],c[2],c[4],c[5])]) for c in cases).items())),
    reduced_p4ge1_cases=len(cases_p1),
    reduced_p4ge1_signatures=len(set((c[0],c[1],c[2]) for c in cases_p1)),
)
with open(os.path.join(OUT, "reduction_summary.json"), "w") as f:
    json.dump(summary, f, indent=2, sort_keys=True)
    f.write("\n")

for fn in ["nonforced_signatures.txt", "cases_genD3R.txt", "allowed_genD3R.txt",
           "cases_p4ge1.txt", "allowed_p4ge1.txt", "reduction_summary.json"]:
    p = os.path.join(OUT, fn)
    print(fn, os.path.getsize(p), sha(p))
print(json.dumps(summary, indent=2, sort_keys=True))
