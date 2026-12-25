#!/usr/bin/env python3
"""Master exact verification for the 2D matching theorem and its corollaries.

All assertions use integers only.  Exact maximum matching numbers are computed
by networkx's integer-weight blossom algorithm (weights 1 or 2; max weight =
number of covered original vertices) and/or certified by explicitly constructed
matchings checked edge-by-edge against the definition of G(X).
"""
import json, sys, time, hashlib
from explore2d import partitions, points_from_part, exact_vm, colheights
from construct2d import (construct, check_matching, construct_G2_matching,
                         R_count, C_count, is_dil2, half_part, corners)
from verify_gamma import exact_gamma
import verify_even_cyl as ec

t0 = time.time()
cert = {}

# ---------------------------------------------------------------- Section A
# Theorem T certificates for all 2D downsets of size <= 26.
NMAX_A = 26
count = 0
min_slack = 10**9
min_slack_shape = None
dil_count = 0
classification_checked = 0
equality_shapes = []
eq_cap = 50
for n in range(1, NMAX_A + 1):
    for lam in partitions(n):
        pairs, loops = construct(lam)
        cov = check_matching(lam, pairs, loops)
        target = n // 2 - 1
        assert cov >= target, (lam, cov, target)
        if cov - target < min_slack:
            min_slack = cov - target
            min_slack_shape = lam
        count += 1
        # classification of row/column failure
        if len(lam) >= 2 and lam[0] >= 2:
            R = R_count(lam); C = C_count(lam)
            d = is_dil2(lam)
            if d:
                dil_count += 1
                Y = half_part(lam)
                # reconstruct D_2(Y)
                rec = []
                for w in Y:
                    rec += [2 * w, 2 * w]
                assert tuple(rec) == lam
            if not (2 * R >= n - 3 or 2 * C >= n - 3):
                assert d, (lam, R, C)
            classification_checked += 1
        if cov == target and len(equality_shapes) < eq_cap:
            equality_shapes.append(list(lam))
    print(f"[A] n={n} cumulative={count}", flush=True)
cert["A_theorem_T_constructed"] = {
    "NMAX": NMAX_A,
    "num_downsets": count,
    "min_slack_coverage_minus_floor_m2_minus1": min_slack,
    "min_slack_shape": list(min_slack_shape),
    "classification_checked_X1eq2": classification_checked,
    "dilation_shapes_in_range": dil_count,
    "equality_shapes_sample": equality_shapes,
    "assert": "explicit matching covers >= floor(m/2)-1 for every partition m<=26 and is valid in G(X)"
}

# ---------------------------------------------------------------- Section B
# Independent exact vm(G(X)) via integer-weight blossom, all 2D downsets <= 18.
NMAX_B = 18
vm_eq = []
vm_minmargin = 10**9
vm_count = 0
for n in range(1, NMAX_B + 1):
    for lam in partitions(n):
        vm = exact_vm(points_from_part(lam))
        assert vm >= n // 2 - 1, (lam, vm)
        slack = vm - (n // 2 - 1)
        if slack < vm_minmargin:
            vm_minmargin = slack
        if slack == 0 and len(vm_eq) < 30:
            vm_eq.append([list(lam), vm])
        vm_count += 1
    print(f"[B] n={n} exact_vm cumulative={vm_count}", flush=True)
cert["B_exact_vm"] = {
    "NMAX": NMAX_B,
    "num_downsets": vm_count,
    "min_slack_vm_minus_floor_m2_minus1": vm_minmargin,
    "equality_sample": vm_eq,
    "assert": "exact integer vm(G(X)) >= floor(m/2)-1 for all 2D downsets m<=18"
}

# ---------------------------------------------------------------- Section C
# L2 strengthening: exact gamma(G_2(Y)) >= floor(n/2)+1, min(2 gamma - n)=1.
NMAX_C = 18
gamma_count = 0
min_2g_n = 10**9
gamma_eq = []
gamma_eq1 = []
for n in range(1, NMAX_C + 1):
    for lam in partitions(n):
        g = exact_gamma(lam)
        assert g >= n // 2 + 1, (lam, g, n)
        v = 2 * g - n
        if v < min_2g_n:
            min_2g_n = v
        if v == 1 and len(gamma_eq1) < 20:
            gamma_eq1.append(list(lam))
        if g == n // 2 + 1 and len(gamma_eq) < 30:
            gamma_eq.append([list(lam), n, g])
        gamma_count += 1
    print(f"[C] n={n} gamma cumulative={gamma_count}", flush=True)
cert["C_exact_gamma_L2"] = {
    "NMAX": NMAX_C,
    "num_downsets": gamma_count,
    "min_2gamma_minus_n": min_2g_n,
    "equality_2gamma_minus_n_1": gamma_eq1,
    "equality_gamma_floor_n2_plus_1_sample": gamma_eq,
    "assert": "exact gamma(G_2(Y)) >= floor(n/2)+1 (strong L2) for all 2D downsets n<=18"
}

# ---------------------------------------------------------------- Section D
# Dilation lifting lemma certificate: explicit lifted+gadget matching for all Y
# with 2 <= |Y| <= 16; coverage = 4*vm(Y)+6 and valid in G(D_2(Y)).
NMAX_D = 16
dil_checked = 0
dil_exact_identity = True
dil_accepted = []
for n in range(2, NMAX_D + 1):
    for Y in partitions(n):
        # build D_2(Y) rows
        lam = []
        for w in Y:
            lam += [2 * w, 2 * w]
        lam = tuple(lam)
        # exact maximum matching of G(Y) via networkx
        pts = points_from_part(Y)
        import networkx as nx
        from explore2d import build_graph
        G = build_graph(pts)
        M = nx.algorithms.matching.max_weight_matching(G, maxcardinality=False)
        def isdum(z):
            return isinstance(z, tuple) and len(z) == 2 and isinstance(z[0], str)
        yp = []; yl = []; vmY = 0
        for u, v in M:
            if isdum(u): yl.append((v[0], v[1])); vmY += 1
            elif isdum(v): yl.append((u[0], u[1])); vmY += 1
            else:
                yp.append(((u[0], u[1]), (v[0], v[1]))); vmY += 2
        # lift
        pairs = []; loops = []
        for (u, v) in yp:
            pairs.append(((2*u[0]+1, 2*u[1]+1), (2*v[0], 2*v[1])))
            pairs.append(((2*u[0], 2*u[1]), (2*v[0]+1, 2*v[1]+1)))
            pairs.append(((2*u[0]+1, 2*u[1]), (2*v[0], 2*v[1]+1)))
            pairs.append(((2*u[0], 2*u[1]+1), (2*v[0]+1, 2*v[1])))
        for u in yl:
            pairs.append(((2*u[0]+1, 2*u[1]+1), (2*u[0], 2*u[1])))
            pairs.append(((2*u[0]+1, 2*u[1]), (2*u[0], 2*u[1]+1)))
        c = corners(Y)[0]
        pairs.append(((1, 0), (2*c[0], 2*c[1]+1)))
        pairs.append(((0, 1), (2*c[0]+1, 2*c[1])))
        pairs.append(((1, 1), (2*c[0], 2*c[1])))
        cov = check_matching(lam, pairs, loops)
        assert cov == 4 * vmY + 6, (Y, cov, vmY)
        # exact vm(D_2(Y)) and compare identity
        vmX = exact_vm(points_from_part(lam))
        if vmX != 4 * vmY + 6:
            dil_exact_identity = False
        assert vmX >= cov
        dil_checked += 1
        if vmX != cov and len(dil_accepted) < 10:
            dil_accepted.append([list(Y), vmY, vmX, cov])
    print(f"[D] n={n} dilation certificates cumulative={dil_checked}", flush=True)
cert["D_dilation_lift"] = {
    "NMAX": NMAX_D,
    "num_Y": dil_checked,
    "all_exact_identity_verified": dil_exact_identity,
    "nonidentity_examples": dil_accepted,
    "assert": "explicit block-lift + corner-gadget matching covers 4 vm(G(Y))+6 vertices in G(D_2(Y)), valid, for 2<=|Y|<=16"
}

# ---------------------------------------------------------------- Section E
# General t-dilation lower bound explicit certificates (t=2,3,4; |Y|<=8).
from verify_dil_t import verify as verify_dil_t
t_checked = 0
for t in [1, 2, 3, 4]:
    for n in range(2, 9):
        for Y in partitions(n):
            r = verify_dil_t(Y, t)
            if r is not None:
                t_checked += 1
    print(f"[E] t={t} done cumulative={t_checked}", flush=True)
cert["E_t_dilation"] = {
    "t_values": [1, 2, 3, 4],
    "NMAX_Y": 8,
    "num_certificates": t_checked,
    "assert": "explicit lifted+gadget matching covers t^2 vm(G(Y))+2t^2-2 vertices in G(D_t(Y))"
}

# ---------------------------------------------------------------- Section F
# Even cylinders exact table (Y with |Y_1|=2, n<=5, h=1,2).
from verify_even_cyl import beta_bipartite, gamma_exact, exact_vm_3d
cyl_checked = 0
cyl_rows = []
for n in range(3, 6):
    for lam in partitions(n):
        if len(lam) < 2 or lam[0] < 2:
            continue
        Ypts = [(i, j) for i, w in enumerate(lam) for j in range(w)]
        b = beta_bipartite(lam)
        g = gamma_exact(lam)
        for h in [1, 2]:
            if (2*h + 1) * n > 24:
                continue
            pts = [(i, j, k) for (i, j) in Ypts for k in range(2*h + 1)]
            vm = exact_vm_3d(pts)
            m = len(pts)
            layer_bound = 2*h*b - 2 + g
            improved_vm_bound = (2*h + 1)*(n//2 + 1) - 2
            margin = 4*vm - 2*(m - 4)
            pred_margin = 4*(2*h + 1) if n % 2 == 0 else 2*(2*h + 1)
            assert vm >= layer_bound
            assert vm >= improved_vm_bound
            assert margin >= pred_margin and margin > 0
            assert layer_bound >= improved_vm_bound
            cyl_rows.append({
                "Y": list(lam), "n": n, "h": h, "m": m,
                "beta": b, "gamma": g, "vm_exact": vm,
                "layer_bound": layer_bound, "improved_vm_bound": improved_vm_bound,
                "margin": margin, "predicted_margin_lower": pred_margin
            })
            cyl_checked += 1
cert["F_even_cylinders"] = {
    "num_examples": cyl_checked,
    "rows": cyl_rows,
    "assert": "exact vm(G(Y x [0,2h])) >= 2h beta-2+gamma >= (2h+1)(floor(n/2)+1)-2 and RIT margin >= 4(2h+1) (n even) or 2(2h+1) (n odd)"
}


# ---------------------------------------------------------------- Section G
# Exactness / naive-formula control at Y=(6,6,4,3), h=1 (c=2).
lam = (6, 6, 4, 3)
nY = sum(lam)
b = beta_bipartite(lam)
g = gamma_exact(lam)
Ypts = [(i, j) for i, w in enumerate(lam) for j in range(w)]
pts = [(i, j, k) for (i, j) in Ypts for k in range(3)]
vm = exact_vm_3d(pts)
mX = len(pts)
layer_bound = 2 * 1 * b - 2 + g
naive = 3 * b - 2
assert vm == layer_bound == 36
assert naive == 37 and naive > vm
assert 4 * vm - 2 * (mX - 4) > 0
cert["G_exactness_control"] = {
    "Y": list(lam), "n": nY, "h": 1, "c": 2, "m": mX,
    "beta": b, "gamma": g, "vm_exact": vm,
    "layer_bound_2hbeta_minus2_plus_gamma": layer_bound,
    "naive_cplus1_beta_minus2": naive,
    "assert": "layer bound exact here; naive (c+1)beta-2=37 is invalid (exact vm=36)"
}

# ---------------------------------------------------------------- summary
cert["runtime_seconds"] = round(time.time() - t0, 3)
cert["all_assertions_passed"] = True
with open("certificate.json", "w") as f:
    json.dump(cert, f, indent=1, sort_keys=True)
print("ALL CHECKS PASSED; wrote certificate.json")
for k in sorted(cert):
    if k.startswith(("A_", "B_", "C_", "D_", "E_", "F_", "G_")):
        print(k, "->", json.dumps(cert[k])[:400])
