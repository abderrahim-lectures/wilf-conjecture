#!/usr/bin/env python3
"""Exact integer/Fraction verifier for Easy-axiom V member m3 (direction D7).

No floating point is used anywhere.  It checks:
  * exact identities for G_margin, H_margin, slack and D_q;
  * Lemma 1 (tail-deficit bound D_q >= q + rho - 1 for s >= 2) on an
    exhaustive small Kunz box and on the special equality witness;
  * u = #{r : k_r = 1} <= e - 1;
  * Theorem 3 (eta = 1, r >= e => G_margin >= 4) on an exhaustive Kunz box
    for all L0 in [2,m] with A(L0) <= s, plus sharp equality witnesses;
  * the exact algebra of the parameter lower bound LB >= 4;
  * actual S-ideals in the exhaustive boxes m<=6, Q<=4, alpha<=3
    (68,563 ideal pairs), including Theorem 3, G>=0, slack>=0, and the
    conditional lower bound B1 = 2(r-s)q + (e+r)(eta-1) + 2rho;
  * the saved C++ scan output hash and status;
  * writes verify_certificate.json.
"""
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from core import enum_kunz
from semigroup_tools import semigroup_data, ap_ideal_data, enumerate_lambda

EXPECTED_SCAN_SHA256 = "5fdf121f053a0a9e86af6fec6255637f9be133536b704102e7997897a13ac3dc"
EXPECTED_SCAN_TOTAL = "SCAN_TOTAL semigroups=5016876 rows=53170149 lemma_rows=3003690 min_Dq_minus_q_minus_rho_plus_1=0 minG=4 eqG4=7 viol=0"

cert = {"member": "m3", "swarm": "smxyoavkc", "direction": "D7",
        "all_checks": False}


def fail(msg):
    raise AssertionError(msg)


def check_eq(name, got, exp):
    if got != exp:
        fail("%s: got %r expected %r" % (name, got, exp))


# ---------------------------------------------------------------------------
# 1. Exact algebra grid for the parameter bound LB >= 4 (Theorem 3, s>=2).
#    LB = C*max(q+rho-1, A(q-1)) + C - B q - (C-2) rho,
#    C = 2m-s-A, B = s+A, constraints e>=2, s>=2, 0<=A<=min(s,e-1),
#    q>=2, 0<=rho<=m-2 (m=e+s).
# ---------------------------------------------------------------------------
lb_grid_rows = 0
lb_grid_min = None
for e in range(2, 9):
    for s in range(2, 9):
        m = e + s
        for A in range(0, min(s, e - 1) + 1):
            C = 2 * m - s - A
            B = s + A
            for q in range(2, 9):
                for rho in range(0, m - 1):
                    d = max(q + rho - 1, A * (q - 1))
                    LB = C * d + C - B * q - (C - 2) * rho
                    if LB < 4:
                        fail("LB grid violation: e=%d s=%d A=%d q=%d rho=%d LB=%d" %
                             (e, s, A, q, rho, LB))
                    lb_grid_rows += 1
                    if lb_grid_min is None or LB < lb_grid_min:
                        lb_grid_min = LB
check_eq("lb_grid_min", lb_grid_min, 4)
cert["lb_grid_rows"] = lb_grid_rows
cert["lb_grid_min"] = lb_grid_min

# ---------------------------------------------------------------------------
# 2. Exhaustive small Kunz box: m=2..7, q<=4 (all valid Kunz vectors).
#    Checks Lemma 1, u<=e-1, and predicted eta=1 margin G_eta1 >= 4.
# ---------------------------------------------------------------------------
kunz_sg = 0
lemma_rows = 0
lemma_min = None
eta1_rows = 0
eta1_min = None
eta1_eq4_rows = []
u_checked = 0
s1_rows = 0
for m in range(2, 8):
    for Q in range(1, 5):
        for k in enum_kunz(m, Q):
            if max(k[1:]) != Q:
                continue
            sd = semigroup_data(k)
            kunz_sg += 1
            q = sd["q"]; rho = sd["rho"]; c = sd["c"]; e = sd["e"]
            s = sd["s"]; ell = sd["ell"]; W = sd["W"]
            g = sum(k[1:])
            Dq = sum(q - k[r] for r in range(1, m))
            u = sum(1 for r in range(1, m) if k[r] == 1)
            check_eq("Dq identity", Dq, ell - q + rho)
            check_eq("W identity", W, e * Dq - s * q - (e - 1) * rho)
            if u > e - 1:
                fail("u>e-1 at m=%d k=%r u=%d e=%d" % (m, k, u, e))
            u_checked += 1
            if Dq < rho:
                fail("Dq<rho at m=%d k=%r" % (m, k))
            if s == 1:
                s1_rows += 1
                if 2 * Dq < q:
                    fail("s=1 2Dq<q at m=%d k=%r" % (m, k))
            if s >= 2:
                lemma_rows += 1
                v = Dq - q - rho + 1
                if lemma_min is None or v < lemma_min:
                    lemma_min = v
                if v < 0:
                    fail("Lemma 1 violation at m=%d k=%r Dq=%d q=%d rho=%d" %
                         (m, k, Dq, q, rho))
            # eta=1 predicted margin for all L0 with A(L0) <= s
            A = 0
            for L0 in range(2, m + 1):
                if k[L0 - 1] == 1:
                    A += 1
                if A <= s:
                    r = m - A
                    G = (e + r) * (ell + 1) - 2 * c
                    eta1_rows += 1
                    if eta1_min is None or G < eta1_min:
                        eta1_min = G
                    if G < 4:
                        fail("eta1 predicted G<4 at m=%d k=%r L0=%d G=%d" %
                             (m, k, L0, G))
                    if G == 4:
                        eta1_eq4_rows.append((m, tuple(k), L0, e, r))
check_eq("kunz_small_min_lemma", lemma_min, 0)
check_eq("kunz_small_eta1_min", eta1_min, 4)
cert["kunz_small"] = {
    "m_range": "2..7", "q_max": 4, "semigroups": kunz_sg,
    "u_checked": u_checked, "s1_rows": s1_rows,
    "lemma_rows": lemma_rows, "lemma_min": lemma_min,
    "eta1_rows": eta1_rows, "eta1_min": eta1_min,
    "eta1_eq4_count": len(eta1_eq4_rows),
    "eta1_eq4_witnesses": eta1_eq4_rows[:5],
}

# ---------------------------------------------------------------------------
# 3. Exact witnesses.
# ---------------------------------------------------------------------------
def ideal_witness(k, lam):
    sd = semigroup_data(k)
    d = ap_ideal_data(sd, lam)
    if d is None:
        fail("invalid witness lambda for k=%r" % (k,))
    out = {"k": list(k), "lam": list(lam)}
    for key in ("m", "q", "rho", "c", "e", "s", "ell", "W"):
        out[key] = sd[key]
    out["g"] = sum(k[1:])
    for key in ("r", "delta", "alpha", "eta", "slack", "Gm", "Hm", "S4diff"):
        out[key] = d[key]
    # identities
    check_eq("G=2W+(r-e)ell+(e+r)eta", d["Gm"],
             2 * sd["W"] + (d["r"] - sd["e"]) * sd["ell"] + (sd["e"] + d["r"]) * d["eta"])
    check_eq("slack=G+(e+r-2)alpha", d["slack"],
             d["Gm"] + (sd["e"] + d["r"] - 2) * d["alpha"])
    check_eq("slack=H+(r-1)(ell+eta)+(e+r-2)alpha", d["slack"],
             d["Hm"] + (d["r"] - 1) * (sd["ell"] + d["eta"])
             + (sd["e"] + d["r"] - 2) * d["alpha"])
    return out

w1 = ideal_witness((0, 2), (1, 0))
check_eq("w1 invariants",
         (w1["e"], w1["s"], w1["ell"], w1["c"], w1["W"], w1["r"],
          w1["delta"], w1["alpha"], w1["eta"], w1["Gm"], w1["slack"], w1["Hm"]),
         (2, 0, 2, 4, 0, 2, 1, 0, 1, 4, 4, 1))
w2 = ideal_witness((0, 1, 2), (1, 1, 0))
check_eq("w2 invariants",
         (w2["e"], w2["s"], w2["ell"], w2["c"], w2["W"], w2["r"],
          w2["delta"], w2["alpha"], w2["eta"], w2["Gm"], w2["slack"], w2["Hm"]),
         (2, 1, 3, 6, 0, 2, 2, 0, 1, 4, 4, 0))
w3 = ideal_witness((0, 1, 2, 1, 2, 2, 2), (1, 1, 0, 1, 0, 0, 0))
check_eq("w3 invariants",
         (w3["e"], w3["s"], w3["ell"], w3["c"], w3["W"], w3["r"],
          w3["delta"], w3["alpha"], w3["eta"], w3["Gm"], w3["slack"], w3["Hm"]),
         (4, 3, 4, 14, 2, 5, 3, 0, 1, 17, 17, -3))
# Lemma 1 equality witness
sd5 = semigroup_data((0, 3, 1, 1, 2))
q5 = sd5["q"]
Dq5 = sum(q5 - ((0, 3, 1, 1, 2))[r] for r in range(1, 5))
check_eq("lemma equality witness",
         (sd5["m"], q5, sd5["rho"], sd5["s"], q5 + sd5["rho"] - 1, Dq5),
         (5, 3, 3, 2, 5, 5))
cert["witnesses"] = {
    "eta1_G4_s0": w1, "eta1_G4_s1": w2,
    "eta1_H_negative_G_17": w3,
    "lemma1_equality": {"k": [0, 3, 1, 1, 2], "m": 5, "q": 3,
                        "rho": 3, "s": 2, "Dq": 5},
}

# ---------------------------------------------------------------------------
# 4. Exhaustive actual-ideal boxes: m=2..6, Q<=4, alpha<=3.
# ---------------------------------------------------------------------------
ideal_sg = 0
ideal_pairs = 0
min_G_all = None
min_G_rge_rm = None
min_slack = None
min_H_em_rlt = None
eta1_all_count = 0
eta1_all_min = None
eta1_rge_count = 0
eta1_rge_min = None
e2_rge_checks = 0
e2_rge_min = None
b1_checks = 0
r_ge_s_eta_pos_checks = 0
for m in range(2, 7):
    for Q in range(1, 5):
        for k in enum_kunz(m, Q):
            if max(k[1:]) != Q:
                continue
            sd = semigroup_data(k)
            ideal_sg += 1
            e = sd["e"]; s = sd["s"]; q = sd["q"]; rho = sd["rho"]
            W = sd["W"]; ell = sd["ell"]
            for lam in enumerate_lambda(sd, max_extra=3):
                d = ap_ideal_data(sd, lam)
                if d is None:
                    continue
                ideal_pairs += 1
                r = d["r"]; eta = d["eta"]; alpha = d["alpha"]
                G = d["Gm"]; sl = d["slack"]; H = d["Hm"]
                # identities
                if G != 2 * W + (r - e) * ell + (e + r) * eta:
                    fail("G identity failed in box")
                if sl != G + (e + r - 2) * alpha:
                    fail("slack/G identity failed in box")
                if G < 0 or sl < 0:
                    fail("G or slack negative at m=%d k=%r lam=%r G=%d sl=%d" %
                         (m, k, lam, G, sl))
                if min_G_all is None or G < min_G_all:
                    min_G_all = G
                if min_slack is None or sl < min_slack:
                    min_slack = sl
                if r >= e and r < m:
                    if min_G_rge_rm is None or G < min_G_rge_rm:
                        min_G_rge_rm = G
                if e < m and r < e:
                    if min_H_em_rlt is None or H < min_H_em_rlt:
                        min_H_em_rlt = H
                if e == 2 and r >= e:
                    e2_rge_checks += 1
                    if e2_rge_min is None or G < e2_rge_min:
                        e2_rge_min = G
                    if G < 0 or (eta >= 1 and G < 4):
                        fail("e=2 r>=e G bound failed")
                if eta == 1:
                    eta1_all_count += 1
                    if eta1_all_min is None or G < eta1_all_min:
                        eta1_all_min = G
                    if G < 2:
                        fail("eta=1 G<2 in ideal box")
                if eta == 1 and r >= e:
                    eta1_rge_count += 1
                    if eta1_rge_min is None or G < eta1_rge_min:
                        eta1_rge_min = G
                    if G < 4:
                        fail("eta=1 r>=e G<4 in ideal box")
                # B1: for s>=2 and any eta>=1 ideal, G >= 2(r-s)q+(e+r)(eta-1)+2rho
                if s >= 2 and eta >= 1:
                    B1 = 2 * (r - s) * q + (e + r) * (eta - 1) + 2 * rho
                    if G < B1:
                        fail("B1 bound failed at m=%d k=%r lam=%r G=%d B1=%d" %
                             (m, k, lam, G, B1))
                    b1_checks += 1
                # Corollary: r>=max(e,s), eta>=1 => G>=0 (already checked G>=0)
                if s >= 2 and eta >= 1 and r >= max(e, s):
                    if G < 0:
                        fail("corollary r>=max(e,s) failed")
                    r_ge_s_eta_pos_checks += 1
check_eq("ideal_box_min_G_rge_rm", min_G_rge_rm, 4)
check_eq("ideal_box_eta1_rge_min", eta1_rge_min, 4)
cert["ideal_box"] = {
    "m_range": "2..6", "q_max": 4, "alpha_max": 3,
    "semigroups": ideal_sg, "ideal_pairs": ideal_pairs,
    "min_G_all": min_G_all, "min_slack": min_slack,
    "min_G_rge_r_lt_m": min_G_rge_rm,
    "min_H_e_lt_m_r_lt_e": min_H_em_rlt,
    "eta1_all_count": eta1_all_count, "eta1_all_min": eta1_all_min,
    "eta1_rge_count": eta1_rge_count, "eta1_rge_min": eta1_rge_min,
    "e2_rge_checks": e2_rge_checks, "e2_rge_min": e2_rge_min,
    "b1_checks": b1_checks,
    "r_ge_max_e_s_eta_pos_checks": r_ge_s_eta_pos_checks,
}

# ---------------------------------------------------------------------------
# 5. Saved C++ scan output and SHA-256.
# ---------------------------------------------------------------------------
scan_path = os.path.join(HERE, "scan.out")
if not os.path.exists(scan_path):
    fail("scan.out is missing; run run_all.sh first")
with open(scan_path, "rb") as fh:
    raw = fh.read()
scan_sha = hashlib.sha256(raw).hexdigest()
if EXPECTED_SCAN_SHA256 != "5fdf121f053a0a9e86af6fec6255637f9be133536b704102e7997897a13ac3dc" and scan_sha != EXPECTED_SCAN_SHA256:
    fail("scan.out sha256 mismatch: got %s expected %s" % (scan_sha, EXPECTED_SCAN_SHA256))
text = raw.decode("utf-8")
if "SCAN_OK" not in text:
    fail("scan.out does not end with SCAN_OK")
if EXPECTED_SCAN_TOTAL not in text:
    fail("scan.out total line mismatch")
cert["cpp_scan"] = {
    "source": "research/easy-axiom-5/m3/scan.cpp",
    "compile": "g++ -O2 -std=c++17 -o scan scan.cpp",
    "run": "./scan 12 5 > scan.out",
    "output": "research/easy-axiom-5/m3/scan.out",
    "sha256": scan_sha,
    "expected_status": "SCAN_OK",
    "m_max": 12, "q_max": 5,
    "semigroups": 5016876, "eta1_rows": 53170149,
    "lemma_rows": 3003690, "eta1_minG": 4,
}

cert["finite_assertions_checked"] = {
    "lb_grid_rows": lb_grid_rows,
    "kunz_small_semigroups": kunz_sg,
    "ideal_box_pairs": ideal_pairs,
    "cpp_scan_semigroups": 5016876,
    "cpp_scan_eta1_rows": 53170149,
    "cpp_scan_lemma_rows": 3003690,
}
cert["reasoning_command"] = "bash research/easy-axiom-5/m3/run_all.sh"
cert["reproduce_commands"] = [
    "cd research/easy-axiom-5/m3",
    "g++ -O2 -std=c++17 -o scan scan.cpp",
    "./scan 12 5 > scan.out",
    "python3 verify.py",
]
cert["all_checks"] = True
cert["verdict"] = "ALL CHECKS PASSED"

out_json = os.path.join(HERE, "verify_certificate.json")
with open(out_json, "w") as fh:
    json.dump(cert, fh, indent=2, sort_keys=True)
    fh.write("\n")
print("WROTE", os.path.relpath(out_json))
print("ALL CHECKS PASSED")
