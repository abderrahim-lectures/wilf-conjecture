#!/usr/bin/env python3
"""Exact verifier for member m6 (swarm smxyih9bx, direction d2).

Checks:
  1. Structural Lemma 1 and admissibility Lemma 2 against direct partition
     and admissibility enumeration for u=4..7 and 2u+1 <= t <= 2u+6.
  2. Exact symbolic profile elimination for u=4..7: for every structured
     (d,mu,regime), computes A and T_max (positive Hall) and asserts
     A <= 1+h-T whenever T <= T_max and 1+h-T >= 3.
  3. The u=8 structured profiles where A <= 1+h-T fails (recorded only;
     not used in any theorem).
  4. Exact C++ profile/Kunz enumeration (prof_check.cpp) on all 31 finite
     layers of table (4.1), asserting eq_std=0 and eq_nonstd=0.
  5. Writes certificate.json and prints ALL CHECKS PASSED.

All arithmetic is exact Python/C++ integer arithmetic; there is no
floating point in any assertion.
"""
from __future__ import annotations
import json
import os
import re
import subprocess
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------------------
# Exact partition and admissibility routines
# ---------------------------------------------------------------------------

def partitions(n: int, maxp: int):
    """All partitions of n with parts <= maxp, in nonincreasing order."""
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def admissible_direct(q: int, lam: tuple[int, ...], rho_zero: bool):
    """Direct definition (1.5), incl. both parents and target condition.
    Returns list of (a,b,tuple(sorted(vs))) for every admissible pair of
    part occurrences (indices i<=j); repeated occurrences are indexed."""
    h = len(lam)
    Cs = (q, q + 1) if rho_zero else (q - 1, q, q + 1)
    out = []
    for i in range(h):
        for j in range(i, h):
            a, b = lam[i], lam[j]
            vs = set()
            for C in Cs:
                v = a + b - C
                if v < 0 or v > q - 2:
                    continue
                if a < v + 1 or b < v + 1:
                    continue
                if v == 0 or v in lam:
                    vs.add(v)
            if vs:
                out.append((a, b, tuple(sorted(vs))))
    return out


def admissible_symbolic(u: int, d: int, mu: tuple[int, ...],
                        rho_zero: bool):
    """Lemma 2 formula (3.1)-(3.2). Returns list (mu_i, tuple(sorted(vs)))."""
    deltas = (1, 2) if rho_zero else (0, 1, 2)
    out = []
    for a in mu:
        vs = set()
        for delta in deltas:
            v = a - d - delta
            if v < 0:
                continue
            if v == 0 or (v > 0 and d + delta >= 1 and v in mu):
                vs.add(v)
        if vs:
            out.append((a, tuple(sorted(vs))))
    return out


def symbolic_shapes(u: int, t: int):
    """Structured shapes (2.2) as sorted tuples for this u,t."""
    shapes = set()
    for d in range(0, u // 2 + 1):
        for mu in partitions(u + d, u + d):
            if sum(1 for x in mu if x >= d) < 3:
                continue
            lam = (t - d,) + mu
            if lam[0] >= max(mu):
                shapes.add(lam)
    return shapes


def n_t_count(lam: tuple[int, ...], t: int) -> int:
    h = len(lam)
    return sum(1 for i in range(h) for j in range(i, h)
               if lam[i] + lam[j] >= t)


# ---------------------------------------------------------------------------
# 1. Brute-force check of Lemma 1 and Lemma 2
# ---------------------------------------------------------------------------

def check_structural_and_admissibility():
    rec = {}
    for u in (4, 5, 6, 7):
        checked_q = []
        # t = q-1 runs from 2u+1 to 2u+6 (q = 2u+2 .. 2u+7)
        for t in range(2 * u + 1, 2 * u + 7):
            q = t + 1
            D = t + u
            actual = set()
            for lam in partitions(D, q - 1):
                if n_t_count(lam, t) >= 4:
                    actual.add(lam)
                    d = t - lam[0]
                    mu = lam[1:]
                    hl = len(lam)
                    # check d range and at least three mu parts >= d
                    assert 0 <= d <= u // 2, (u, t, lam)
                    assert sum(1 for x in mu if x >= d) >= 3, (u, t, lam)
                    # check formula N_t = 1 + count(mu_i >= d)
                    assert n_t_count(lam, t) == 1 + sum(1 for x in mu if x >= d), (u, t, lam)
                    for rho_zero in (True, False):
                        direct = admissible_direct(q, lam, rho_zero)
                        sym = admissible_symbolic(u, d, mu, rho_zero)
                        # direct pairs are all cross pairs with a=lam[0];
                        # compare second parent values and target sets.
                        assert all(a == lam[0] for (a, b, vs) in direct), \
                            ("non-cross admissible pair", u, t, lam, rho_zero, direct)
                        dlist = sorted((b, vs) for (a, b, vs) in direct)
                        slist = sorted(sym)
                        assert dlist == slist, \
                            ("admissibility mismatch", u, t, lam, rho_zero, dlist, slist)
            pred = symbolic_shapes(u, t)
            assert actual == pred, ("shape mismatch", u, t, actual ^ pred)
            checked_q.append(q)
        rec[str(u)] = {"q_checked": checked_q, "all_match": True}
    return rec


# ---------------------------------------------------------------------------
# 2. Exact symbolic profile elimination
# ---------------------------------------------------------------------------

def compute_A_Tmax(u: int, d: int, mu: tuple[int, ...], rho_zero: bool):
    """Returns A, Tmax, h and the list of positive target values."""
    vsets = admissible_symbolic(u, d, mu, rho_zero)
    A = len(vsets)
    posvals = sorted(set(v for _, vs in vsets for v in vs if v > 0))
    mult = {v: mu.count(v) for v in posvals}
    h = 1 + len(mu)
    if not posvals:
        return A, 0, h, posvals
    # exact maximum of sum T_v under 0<=T_v<=mult[v], Tsum<=h-2, and
    # positive Hall inequalities (3.6).
    best = 0
    dem = {}

    def rec(idx: int, Tsum: int):
        nonlocal best
        if Tsum > h - 2:
            return
        if idx == len(posvals):
            for mask in range(1, 1 << len(posvals)):
                S = {posvals[k] for k in range(len(posvals)) if (mask >> k) & 1}
                cnt = sum(1 for _, vs in vsets if any(v in S for v in vs))
                if cnt < sum(dem.get(v, 0) for v in S):
                    return
            if Tsum > best:
                best = Tsum
            return
        v = posvals[idx]
        for tv in range(0, min(mult[v], h - 2 - Tsum) + 1):
            dem[v] = tv
            rec(idx + 1, Tsum + tv)
        dem.pop(v, None)

    rec(0, 0)
    return A, best, h, posvals


def symbolic_profile_stats(u: int):
    shapes = []
    profiles = 0
    maxA = 0
    maxTmax = 0
    min_n_minus_A = None
    total_T_checks = 0
    fails = []
    for d in range(0, u // 2 + 1):
        for mu in partitions(u + d, u + d):
            if sum(1 for x in mu if x >= d) < 3:
                continue
            shapes.append((d, mu))
            for rho_zero in (True, False):
                profiles += 1
                A, Tmax, h, posvals = compute_A_Tmax(u, d, mu, rho_zero)
                maxA = max(maxA, A)
                maxTmax = max(maxTmax, Tmax)
                for T in range(0, Tmax + 1):
                    n = 1 + h - T
                    if n < 3:
                        continue
                    total_T_checks += 1
                    diff = n - A
                    if min_n_minus_A is None or diff < min_n_minus_A:
                        min_n_minus_A = diff
                    if diff < 0:
                        fails.append({
                            "d": d, "mu": list(mu),
                            "rho_zero": rho_zero,
                            "h": h, "A": A, "Tmax": Tmax,
                            "T": T, "n": n,
                            "n_minus_A": diff,
                        })
    return {
        "u": u,
        "shapes": len(shapes),
        "profiles": profiles,
        "maxA": maxA,
        "maxTmax": maxTmax,
        "total_T_checks": total_T_checks,
        "min_n_minus_A": min_n_minus_A,
        "fails": fails,
    }


# ---------------------------------------------------------------------------
# 3. C++ exact finite profile/Kunz verifier
# ---------------------------------------------------------------------------

FINITE_LAYERS = []
for q in range(4, 10):          # u=4: Delta=q+3
    FINITE_LAYERS.append((4, q, q + 3))
for q in range(4, 12):          # u=5: Delta=q+4
    FINITE_LAYERS.append((5, q, q + 4))
for q in range(6, 14):          # u=6: Delta=q+5
    FINITE_LAYERS.append((6, q, q + 5))
for q in range(7, 16):          # u=7: Delta=q+6
    FINITE_LAYERS.append((7, q, q + 6))

OUT_RE = re.compile(
    r"q=(\d+) Delta=(\d+) candidates=(\d+) max_m=(\d+) "
    r"assignments=(\d+) kunz_valid=(\d+) eq_std=(\d+) eq_nonstd=(\d+)"
)


def compile_prof_check():
    build = os.path.join(HERE, "build")
    os.makedirs(build, exist_ok=True)
    exe = os.path.join(build, "prof_check")
    src = os.path.join(HERE, "prof_check.cpp")
    cmd = ["g++", "-O2", "-std=c++17", "-o", exe, src]
    subprocess.run(cmd, check=True)
    return exe


def run_finite_layers(exe: str):
    records = []
    for u, q, delta in FINITE_LAYERS:
        proc = subprocess.run([exe, str(q), str(delta)],
                              check=False,
                              capture_output=True, text=True)
        out = proc.stdout.strip()
        m = OUT_RE.search(out)
        if not m:
            raise RuntimeError(f"cannot parse prof_check output: {out!r} / {proc.stderr!r}")
        vals = [int(x) for x in m.groups()]
        rq, rd, cand, maxm, assigns, valid, eqstd, eqnonstd = vals
        if rq != q or rd != delta:
            raise RuntimeError(f"layer echo mismatch: {out}")
        if proc.returncode != 0:
            raise RuntimeError(f"prof_check nonzero exit on ({q},{delta}): {out}")
        if eqstd != 0 or eqnonstd != 0:
            raise RuntimeError(f"EQUALITY FOUND in ({q},{delta}): {out}")
        rec = {
            "u": u, "q": q, "Delta": delta,
            "candidates": cand, "max_m": maxm,
            "assignments": assigns, "kunz_valid": valid,
            "eq_std": eqstd, "eq_nonstd": eqnonstd,
        }
        records.append(rec)
        print(f"[finite] u={u} q={q} Delta={delta}: "
              f"candidates={cand} max_m={maxm} valid={valid} eq={eqstd+eqnonstd}")
    return records


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    cert = {"swarm": "smxyih9bx", "member": "m6", "direction": "d2"}

    print("[1] checking structural Lemma 1 and admissibility Lemma 2 ...")
    struct = check_structural_and_admissibility()
    cert["structural_admissibility_bruteforce"] = struct
    for u, rec in struct.items():
        print(f"    u={u}: q in {rec['q_checked']} all match: {rec['all_match']}")

    print("[2] exact symbolic profile elimination for u=4,5,6,7 ...")
    sym_stats = {}
    for u in (4, 5, 6, 7):
        st = symbolic_profile_stats(u)
        if st["fails"]:
            raise RuntimeError(f"symbolic profile elimination failed for u={u}: {st['fails']}")
        sym_stats[str(u)] = st
        print(f"    u={u}: shapes={st['shapes']} profiles={st['profiles']} "
              f"maxA={st['maxA']} maxTmax={st['maxTmax']} "
              f"T_checks={st['total_T_checks']} min(n-A)={st['min_n_minus_A']}")
    cert["symbolic_profile_elimination"] = sym_stats

    print("[3] recording u=8 structured profiles where A <= n fails ...")
    st8 = symbolic_profile_stats(8)
    # deterministic assertion: exactly the two profiles stated in report.md
    expected_fail = [
        {"d": 1, "mu": [3, 2, 2, 1, 1], "rho_zero": False},
        {"d": 1, "mu": [2, 2, 2, 1, 1, 1], "rho_zero": False},
    ]
    got_fail = [{"d": f["d"], "mu": f["mu"], "rho_zero": f["rho_zero"]}
                for f in st8["fails"]]
    if got_fail != expected_fail:
        raise RuntimeError(f"unexpected u=8 failure list: {got_fail}")
    cert["u8_profile_bound_failures"] = {
        "shapes": st8["shapes"], "profiles": st8["profiles"],
        "fails": st8["fails"],
    }
    print(f"    u=8: shapes={st8['shapes']} profiles={st8['profiles']} "
          f"fails={len(st8['fails'])} (recorded, not used in any theorem)")

    print("[4] compiling and running exact C++ finite profile/Kunz checks ...")
    exe = compile_prof_check()
    finite_records = run_finite_layers(exe)
    cert["finite_layers"] = finite_records
    cert["finite_layer_count"] = len(finite_records)
    cert["total_valid_kunz_vectors"] = sum(r["kunz_valid"] for r in finite_records)
    cert["all_finite_layers_zero_equality"] = True

    # Exact equality identities sanity on a small set (optional extra check).
    cert["checks_passed"] = [
        "Lemma1_Lemma2_bruteforce_u4_7",
        "symbolic_profile_elimination_u4_7",
        "finite_layers_31_zero_equality",
    ]

    outpath = os.path.join(HERE, "certificate.json")
    with open(outpath, "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print("[5] wrote", outpath)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
