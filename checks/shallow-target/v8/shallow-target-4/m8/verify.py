#!/usr/bin/env python3
"""Exact verifier for member m8 (swarm smxyo5fti).

Checks (exact integers only, no floating point in any assertion):
  1. Exact finite profile/layer search (layer_search.cpp, exhaustive over
     residue placements and exact decomposability counts T, alpha_q) on 19
     layers closing u=8 (Delta=q+7) for q=4..17 and the missing u=6,7
     boundary layers.  All must report profile_matches=0, hence no equality
     semigroup with n>=3 in those layers.
  2. Independent Python re-enumeration of the candidate profile lists for
     the four requested open layers (4,9),(5,10),(6,12),(7,14), matching the
     C++ candidate counts/max_m and checking the equality identities.
  3. Structural Lemma 1 / Lemma 2 brute checks for u=8 at t=17,18,19
     (q=18,19,20), and the exact u=8 symbolic profile statistics: 64 shapes,
     128 profiles, exactly the two recorded rho>0 failures.
  4. A supplementary exact run of the two u=8 failing profiles for
     q=29..60: profile matches exist but every one fails Kunz (eq=0), in
     agreement with the analytic Kunz obstruction in report.md.
  5. Writes certificate.json and prints ALL CHECKS PASSED.
"""
from __future__ import annotations
import json, os, re, subprocess, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------------------
# exact partitions / profile routines (mirroring m6's definitions, rewritten)
# ---------------------------------------------------------------------------
def partitions(n: int, maxp: int):
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest

def admissible_direct(q: int, lam: tuple, rho_zero: bool):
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

def admissible_symbolic(u: int, d: int, mu: tuple, rho_zero: bool):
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
    shapes = set()
    for d in range(0, u // 2 + 1):
        for mu in partitions(u + d, u + d):
            if sum(1 for x in mu if x >= d) < 3:
                continue
            lam = (t - d,) + mu
            if lam[0] >= max(mu):
                shapes.add(lam)
    return shapes

def n_t_count(lam: tuple, t: int) -> int:
    h = len(lam)
    return sum(1 for i in range(h) for j in range(i, h)
               if lam[i] + lam[j] >= t)

def compute_A_Tmax(u: int, d: int, mu: tuple, rho_zero: bool):
    vsets = admissible_symbolic(u, d, mu, rho_zero)
    A = len(vsets)
    posvals = sorted(set(v for _, vs in vsets for v in vs if v > 0))
    mult = {v: mu.count(v) for v in posvals}
    h = 1 + len(mu)
    if not posvals:
        return A, 0, h, posvals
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
    maxA = maxTmax = 0
    fails = []
    for d in range(0, u // 2 + 1):
        for mu in partitions(u + d, u + d):
            if sum(1 for x in mu if x >= d) < 3:
                continue
            shapes.append((d, mu))
            for rho_zero in (True, False):
                profiles += 1
                A, Tmax, h, posvals = compute_A_Tmax(u, d, mu, rho_zero)
                maxA = max(maxA, A); maxTmax = max(maxTmax, Tmax)
                for T in range(0, Tmax + 1):
                    n = 1 + h - T
                    if n < 3:
                        continue
                    if A > n:
                        fails.append({"d": d, "mu": list(mu),
                                      "rho_zero": rho_zero, "h": h,
                                      "A": A, "Tmax": Tmax, "T": T,
                                      "n": n, "A_minus_n": A - n})
    return {"shapes": len(shapes), "profiles": profiles,
            "maxA": maxA, "maxTmax": maxTmax, "fails": fails}

# ---------------------------------------------------------------------------
# independent Python candidate enumeration for the 4 requested layers
# ---------------------------------------------------------------------------
def py_candidates(Q: int, DEL: int):
    out = []
    for lam in partitions(DEL, Q - 1):
        h = len(lam)
        mult = Counter(lam)
        pairs = [(lam[i], lam[j]) for i in range(h) for j in range(i, h)]
        Ncnt = len(pairs)
        for rho_zero in (0, 1):
            Cs = (Q, Q + 1) if rho_zero else (Q - 1, Q, Q + 1)
            adm = []
            for a, b in pairs:
                mask = 0
                for Cdef in Cs:
                    v = a + b - Cdef
                    if v < 0 or v > Q - 2:
                        continue
                    if a < v + 1 or b < v + 1:
                        continue
                    if v == 0 or mult.get(v, 0) > 0:
                        mask |= 1 << v
                adm.append(mask)
            vkeys = sorted(v for v in mult if 1 <= v <= Q - 2)
            poss = [0] + vkeys
            nposs = len(poss)
            def cnt_for(sbits):
                return sum(1 for mm in adm if mm & sbits)
            def recT(idx, Tsum, Tv):
                if idx == len(vkeys):
                    for alpha in range(0, Ncnt + 1):
                        if Tsum + alpha == 0:
                            continue
                        n = 1 + h - Tsum
                        if n < 3:
                            continue
                        s = Tsum + alpha
                        demand = {0: alpha}
                        for k, v in enumerate(vkeys):
                            demand[v] = Tv[k]
                        ok = True
                        for mask in range(1, 1 << nposs):
                            Sbits = 0; dem = 0
                            for k in range(nposs):
                                if mask >> k & 1:
                                    Sbits |= 1 << poss[k]
                                    dem += demand[poss[k]]
                            if Sbits == 0:
                                continue
                            if cnt_for(Sbits) < dem:
                                ok = False; break
                        if not ok:
                            continue
                        rp = Q * s - n * DEL
                        if rp < 0:
                            continue
                        for rho in range(0, min(rp, 100000) + 1):
                            if (rho == 0) != (rho_zero == 1):
                                continue
                            pq = rp - rho
                            m = 1 + h + pq + alpha
                            if rho > m - 2:
                                continue
                            out.append({"m": m, "rho": rho, "h": h,
                                        "lam": list(lam), "T": Tsum,
                                        "alpha": alpha, "n": n, "s": s,
                                        "pq": pq})
                    return
                v = vkeys[idx]
                for t in range(0, mult[v] + 1):
                    if Tsum + t > h - 2:
                        break
                    Tv.append(t)
                    recT(idx + 1, Tsum + t, Tv)
                    Tv.pop()
            recT(0, 0, [])
    return out

# ---------------------------------------------------------------------------
# C++ build and runs
# ---------------------------------------------------------------------------
def compile_search():
    build = os.path.join(HERE, "build")
    os.makedirs(build, exist_ok=True)
    exe = os.path.join(build, "layer_search")
    src = os.path.join(HERE, "layer_search.cpp")
    subprocess.run(["g++", "-O3", "-std=c++17", "-o", exe, src], check=True)
    return exe

# 19 layers: u=6 missing (4,9),(5,10); u=7 missing (4,10),(5,11),(6,12);
# u=8 complete finite boundary q=4..17 (Delta=q+7).
FINITE_LAYERS = [
    (4, 9), (5, 10),
    (4, 10), (5, 11), (6, 12),
    (6, 13), (7, 14), (8, 15), (9, 16), (10, 17),
    (11, 18), (12, 19), (13, 20), (14, 21), (15, 22),
    (16, 23), (17, 24),
    (4, 11), (5, 12),  # heavy layers last
]

SUM_RE = re.compile(
    r"SUMMARY q=(\d+) Delta=(\d+) candidates=(\d+) max_m=(\d+) "
    r"groups=(\d+) leaves=(\d+) profile_matches=(\d+) kunz_valid=(\d+) eq=(\d+)"
)

def main():
    cert = {"swarm": "smxyo5fti", "member": "m8", "direction": "d1"}
    print("[1] compiling layer_search.cpp ...", flush=True)
    exe = compile_search()

    print("[2] exact finite layer searches (19 layers; heavy layers last) ...", flush=True)
    records = []
    for q, delta in FINITE_LAYERS:
        out = subprocess.run([exe, str(q), str(delta), "quiet"],
                             capture_output=True, text=True, check=True).stdout
        m = SUM_RE.search(out)
        if not m:
            raise RuntimeError(f"cannot parse output for ({q},{delta}): {out!r}")
        rec = {"q": q, "Delta": delta,
               "candidates": int(m.group(3)), "max_m": int(m.group(4)),
               "groups": int(m.group(5)), "leaves": int(m.group(6)),
               "profile_matches": int(m.group(7)),
               "kunz_valid": int(m.group(8)), "eq": int(m.group(9))}
        if rec["profile_matches"] != 0 or rec["eq"] != 0:
            raise RuntimeError(f"EQUALITY/PROFILE MATCH in layer ({q},{delta}): {rec}")
        records.append(rec)
        print(f"    ({q},{delta}): candidates={rec['candidates']} "
              f"max_m={rec['max_m']} groups={rec['groups']} "
              f"leaves={rec['leaves']} matches=0 eq=0", flush=True)
    cert["finite_layers"] = records
    cert["finite_layer_count"] = len(records)

    # known candidate counts from prior m6 report / consistency
    bykey = {(r["q"], r["Delta"]): r for r in records}
    if bykey[(4, 9)]["candidates"] != 323 or bykey[(4, 9)]["max_m"] != 42:
        raise RuntimeError("candidate mismatch for (4,9)")
    if bykey[(5, 10)]["candidates"] != 351 or bykey[(5, 10)]["max_m"] != 35:
        raise RuntimeError("candidate mismatch for (5,10)")

    print("[3] independent Python candidate enumeration on the 4 requested layers ...", flush=True)
    py_checks = {}
    for q, delta, exp_cand, exp_maxm in [(4, 9, 323, 42), (5, 10, 351, 35),
                                         (6, 12, None, None), (7, 14, None, None)]:
        cs = py_candidates(q, delta)
        maxm = max((c["m"] for c in cs), default=0)
        if len(cs) != bykey[(q, delta)]["candidates"] or maxm != bykey[(q, delta)]["max_m"]:
            raise RuntimeError(f"Python/C++ candidate mismatch ({q},{delta})")
        if exp_cand is not None and (len(cs) != exp_cand or maxm != exp_maxm):
            raise RuntimeError(f"prior candidate count mismatch ({q},{delta})")
        for c in cs:
            h = c["h"]
            if c["m"] != 1 + h + c["pq"] + c["alpha"]:
                raise RuntimeError("m identity failure")
            if c["n"] != 1 + h - c["T"] or c["s"] != c["T"] + c["alpha"]:
                raise RuntimeError("n/s identity failure")
            if q * c["s"] != c["n"] * delta + c["rho"] + c["pq"]:
                raise RuntimeError("equality identity failure")
            if c["rho"] > c["m"] - 2 or c["rho"] < 0 or c["pq"] < 0 or c["n"] < 3:
                raise RuntimeError("candidate range failure")
        py_checks[str((q, delta))] = {"candidates": len(cs), "max_m": maxm,
                                      "identities_ok": True}
        print(f"    ({q},{delta}): {len(cs)} candidates, max_m={maxm}, identities ok", flush=True)
    cert["python_candidate_crosscheck"] = py_checks

    print("[4] u=8 structural Lemma 1 / Lemma 2 brute checks (t=17,18,19) ...", flush=True)
    struct = {}
    for t in (17, 18, 19):
        u = 8; q = t + 1; D = t + u
        actual = set()
        for lam in partitions(D, q - 1):
            if n_t_count(lam, t) >= 4:
                actual.add(lam)
                d = t - lam[0]; mu = lam[1:]
                if not (0 <= d <= u // 2):
                    raise RuntimeError("Lemma1 d range failure")
                if sum(1 for x in mu if x >= d) < 3:
                    raise RuntimeError("Lemma1 count failure")
                if n_t_count(lam, t) != 1 + sum(1 for x in mu if x >= d):
                    raise RuntimeError("Lemma1 Nt formula failure")
                for rho_zero in (True, False):
                    direct = admissible_direct(q, lam, rho_zero)
                    sym = admissible_symbolic(u, d, mu, rho_zero)
                    if not all(a == lam[0] for a, b, vs in direct):
                        raise RuntimeError("non-cross admissible pair")
                    if sorted((b, vs) for a, b, vs in direct) != sorted(sym):
                        raise RuntimeError("Lemma2 admissibility mismatch")
        if actual != symbolic_shapes(u, t):
            raise RuntimeError(f"u=8 shape mismatch at t={t}")
        struct[str(t)] = {"q": q, "shapes": len(actual), "ok": True}
        print(f"    t={t} (q={q}): {len(actual)} structured shapes, Lemma1/2 ok", flush=True)
    cert["u8_structural_bruteforce"] = struct

    print("[5] u=8 symbolic profile statistics ...", flush=True)
    st8 = symbolic_profile_stats(8)
    if (st8["shapes"], st8["profiles"]) != (64, 128):
        raise RuntimeError("u=8 shape/profile count mismatch")
    expected_fail = [
        {"d": 1, "mu": [3, 2, 2, 1, 1], "rho_zero": False, "h": 6,
         "A": 5, "Tmax": 3, "T": 3, "n": 4, "A_minus_n": 1},
        {"d": 1, "mu": [2, 2, 2, 1, 1, 1], "rho_zero": False, "h": 7,
         "A": 6, "Tmax": 3, "T": 3, "n": 5, "A_minus_n": 1},
    ]
    if st8["fails"] != expected_fail:
        raise RuntimeError(f"unexpected u=8 fails: {st8['fails']}")
    cert["u8_symbolic_profiles"] = st8
    print(f"    shapes={st8['shapes']} profiles={st8['profiles']} "
          f"maxA={st8['maxA']} maxTmax={st8['maxTmax']} fails=2 (as expected)", flush=True)

    # forced target-value distributions for the two fail profiles
    forced = {}
    for f in expected_fail:
        d = f["d"]; mu = tuple(f["mu"]); rz = f["rho_zero"]
        vs = admissible_symbolic(8, d, mu, rz)
        allowed = [set(vs_i) for _, vs_i in vs]
        # multiplicity of positive values in lambda = mu
        mult = Counter(mu)
        valid_choices = []
        def rec(i, chosen):
            if i == len(allowed):
                pos = [v for v in chosen if v > 0]
                if len(pos) != 3:
                    return
                if any(pos.count(v) > mult[v] for v in set(pos)):
                    return
                valid_choices.append(tuple(chosen))
                return
            for v in sorted(allowed[i]):
                rec(i + 1, chosen + [v])
        rec(0, [])
        if len(valid_choices) != 1:
            raise RuntimeError(f"forced choice count != 1 for fail {f}: {valid_choices}")
        ch = valid_choices[0]
        # verify a - v - 2 = -1 on every forced positive/zero pair
        for (a, _vs), v in zip(vs, ch):
            if a - v - 2 != -1:
                raise RuntimeError("fail algebra identity mismatch")
        forced[str((d, mu))] = {"forced_choices": [list(ch)], "ok": True}
        print(f"    fail d={d} mu={mu}: forced pair targets {ch}", flush=True)
    cert["u8_fail_forced_targets"] = forced

    print("[6] supplementary u=8 fail-profile exact run q=29..60 ...", flush=True)
    out = subprocess.run([exe, "u8fail", "29", "60"],
                         capture_output=True, text=True, check=True).stdout
    m = re.search(r"U8FAIL qmin=(\d+) qmax=(\d+) groups=(\d+) leaves=(\d+) "
                  r"profile_matches=(\d+) kunz_valid=(\d+) eq=(\d+)", out)
    if not m:
        raise RuntimeError("cannot parse u8fail output")
    rec = {"qmin": int(m.group(1)), "qmax": int(m.group(2)),
           "groups": int(m.group(3)), "leaves": int(m.group(4)),
           "profile_matches": int(m.group(5)), "kunz_valid": int(m.group(6)),
           "eq": int(m.group(7))}
    if rec["eq"] != 0 or rec["kunz_valid"] != 0:
        raise RuntimeError(f"u8fail unexpected result: {rec}")
    cert["u8fail_supplement"] = rec
    print(f"    q=29..60: groups={rec['groups']} matches={rec['profile_matches']} "
          f"kunz_valid=0 eq=0 (supplementary)", flush=True)

    cert["checks_passed"] = [
        "19_finite_layers_zero_profile_matches",
        "4_requested_layers_independent_python_candidates",
        "u8_Lemma1_Lemma2_bruteforce_t17_19",
        "u8_symbolic_64_shapes_2_fails",
        "u8_fail_forced_targets",
        "u8fail_q29_60_all_kunz_invalid",
    ]
    outpath = os.path.join(HERE, "certificate.json")
    with open(outpath, "w") as fh:
        json.dump(cert, fh, indent=2, sort_keys=True)
    print("[7] wrote", outpath)
    print("ALL CHECKS PASSED")

if __name__ == "__main__":
    main()
