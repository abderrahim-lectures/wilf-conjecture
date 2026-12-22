#!/usr/bin/env python3
"""Independent re-run verifier for q9 LRAT certificate manifests.

For every manifest record:
  * locates the original sweep record (Delta, idx), checks the claimed rho had
    source status U (or E), and verifies alpha_q/bound/slack;
  * deterministically rebuilds the exact CNF from the level partition and
    record parameters, and checks its SHA-256 and dimensions;
  * verifies the saved proof file SHA-256/size and re-runs the standalone C++
    LRAT checker `lrat_check` from scratch;
  * optionally compares a saved CNF file byte-for-byte;
  * for VERIFIED_SAT, re-checks the decoded semigroup directly and re-solves
    the CNF with PySAT to confirm a model.
No floating point is used in any assertion.
"""
from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
import shutil
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import certlib as cl
import sat_realise as sr


def load_sources(pattern):
    by_key = {}
    conflicts = 0
    nrec = 0
    for fn in sorted(glob.glob(pattern)):
        with open(fn, "r", encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                r = json.loads(line)
                nrec += 1
                key = (int(r["Delta"]), int(r["idx"]))
                if key in by_key:
                    old = by_key[key]
                    # identical logical record allowed; conflicting content fails
                    if old["status"] != r["status"] or old["m"] != r["m"]:
                        conflicts += 1
                else:
                    by_key[key] = r
    return by_key, nrec, conflicts


def source_char(rec, rho):
    lo = int(rec["rho_lo"])
    k = int(rho) - lo
    if k < 0 or k >= len(rec["status"]):
        raise AssertionError(f"rho {rho} outside source rho range [{lo},{rec['rho_hi']}]")
    return rec["status"][k]


def verify_one(entry, src_by_key, manifest_dir, tmp_root):
    D = int(entry["Delta"])
    idx = int(entry["idx"])
    rho = int(entry["rho"])
    key = (D, idx, rho)
    rec = src_by_key.get((D, idx))
    if rec is None:
        raise AssertionError(f"missing source record Delta={D} idx={idx}")
    ch = source_char(rec, rho)
    aq = int(rec["alpha_q"])
    slack = int(rec["bound"][rho]) - aq
    if int(entry["alpha_q"]) != aq:
        raise AssertionError("alpha_q mismatch")
    if int(entry["slack"]) != slack:
        raise AssertionError(f"slack mismatch: manifest {entry['slack']} vs source {slack}")
    if int(entry["m"]) != int(rec["m"]) or int(entry["n"]) != int(rec["n"]):
        raise AssertionError("m/n mismatch")
    if entry["lam"] != {str(k): int(v) for k, v in sorted(cl.lam_from_record(rec).items())}:
        raise AssertionError("lambda mismatch")

    auto_mode = "slackk" if slack <= 4 else "exist"
    if entry["encoding"] != auto_mode:
        raise AssertionError(f"encoding mismatch: {entry['encoding']} vs auto {auto_mode}")

    built = cl.build_call_cnf(rec, rho, force_mode=entry["encoding"])
    if ch == "E":
        if built["built"] is not None:
            raise AssertionError("source E rebuilt nonempty")
        if entry["status"] != "EMPTY_PRESAT":
            raise AssertionError("source E but manifest status != EMPTY_PRESAT")
        return "EMPTY_PRESAT", 0
    if ch != "U" and not (ch == "S" and entry["status"] == "VERIFIED_SAT"):
        raise AssertionError(f"source status '{ch}' incompatible with manifest {entry['status']}")
    if built["built"] is None:
        raise AssertionError("source U/S rebuilt pre-SAT empty")

    if int(entry["nv"]) != int(built["nv"]) or int(entry["nclauses"]) != int(built["nclauses"]):
        raise AssertionError("CNF dimensions mismatch")
    order = entry.get("cnf_order", "canonical")
    if order not in ("canonical", "raw"):
        raise AssertionError(f"unknown cnf_order {order}")
    slug = cl.record_key(rec, rho)
    tmp_cnf = tmp_root / f"{slug}.cnf"
    cl.write_dimacs(built["cnfspec"], tmp_cnf, canonical=(order == "canonical"))
    cnf_sha = cl.sha256_file(tmp_cnf)
    if cnf_sha != entry["cnf_sha256"]:
        raise AssertionError(f"CNF sha mismatch: rebuilt {cnf_sha} manifest {entry['cnf_sha256']}")
    if entry.get("cnf_file"):
        saved = manifest_dir / entry["cnf_file"]
        if not saved.exists():
            raise AssertionError(f"saved CNF missing: {saved}")
        if cl.sha256_file(saved) != cnf_sha:
            raise AssertionError("saved CNF differs from rebuilt CNF")

    if entry["status"] == "VERIFIED_UNSAT":
        if ch != "U":
            raise AssertionError("UNSAT claim but source status not U")
        pf = manifest_dir / entry["proof_file"]
        if not pf.exists():
            raise AssertionError(f"proof file missing: {pf}")
        sz = pf.stat().st_size
        if int(entry["proof_bytes"]) != sz:
            raise AssertionError(f"proof size mismatch {sz} vs {entry['proof_bytes']}")
        if cl.sha256_file(pf) != entry["proof_sha256"]:
            raise AssertionError("proof sha mismatch")
        p = cl.run_checker(tmp_cnf, pf)
        if p.returncode != 0 or not p.stdout.startswith("VERIFIED_UNSAT"):
            raise AssertionError(f"lrat_check failed rc={p.returncode} out={p.stdout!r} err={p.stderr!r}")
        # Exact consistency of reported clause/addition counts.
        fields = {}
        for tok in p.stdout.strip().split()[1:]:
            if "=" in tok:
                k, v = tok.split("=", 1)
                fields[k] = int(v)
        if fields.get("nclauses") != int(entry["nclauses"]):
            raise AssertionError("checker nclauses mismatch")
        return "VERIFIED_UNSAT", sz

    if entry["status"] == "VERIFIED_SAT":
        wit = entry["witness"]
        lev = {i: int(v) for i, v in enumerate(wit["lev"])}
        m = int(rec["m"])
        chk = sr.check_semigroup(m, 9, rho, lev)
        p = chk["prim_by_level"]
        e = sum(p.values()) + 1
        ell = 9 + sum(9 - lev[r] for r in range(1, m))
        c = 9 * m - rho
        W = e * ell - c
        if e != int(wit["e"]) or ell != int(wit["ell"]) or W != int(wit["W"]):
            raise AssertionError("SAT witness derived invariants mismatch")
        if {str(k): int(v) for k, v in sorted(p.items())} != wit["p"]:
            raise AssertionError("SAT witness primitive profile mismatch")
        # Re-solve the rebuilt CNF with an independent PySAT solver.
        from pysat.solvers import Solver
        with Solver(name="cadical195", bootstrap_with=built["cnfspec"].clauses) as s:
            if not s.solve():
                raise AssertionError("manifest claims SAT but rebuilt CNF is UNSAT")
            model = s.get_model()
        model_pos = set(x for x in model if x > 0)
        lev2 = sr.decode(sorted(model_pos), built["built"][1], built["built"][2], m)
        if lev2 != lev:
            raise AssertionError("re-solved model level vector differs from witness")
        return "VERIFIED_SAT", 0

    if entry["status"] == "EMPTY_PRESAT":
        if ch != "E":
            raise AssertionError("EMPTY_PRESAT but source status not E")
        return "EMPTY_PRESAT", 0

    raise AssertionError(f"unknown manifest status {entry['status']}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--cert-glob", required=True)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()

    manifest_path = Path(args.manifest)
    if not manifest_path.is_absolute():
        manifest_path = HERE / manifest_path
    manifest_dir = manifest_path.parent
    src, nsrc, conflicts = load_sources(args.cert_glob)
    if conflicts:
        raise SystemExit(f"FAIL: {conflicts} conflicting duplicate source records")

    entries = []
    seen = set()
    with open(manifest_path, "r", encoding="utf-8") as f:
        for lineno, line in enumerate(f, 1):
            if not line.strip():
                continue
            e = json.loads(line)
            key = (int(e["Delta"]), int(e["idx"]), int(e["rho"]))
            if key in seen:
                raise SystemExit(f"FAIL: duplicate manifest key {key} at line {lineno}")
            seen.add(key)
            entries.append(e)

    tmp_root = HERE / ".scratch" / "verify_tmp"
    if tmp_root.exists():
        shutil.rmtree(tmp_root)
    tmp_root.mkdir(parents=True)

    counts = Counter()
    by_delta = Counter()
    by_m = Counter()
    total_bytes = 0
    failures = 0
    t0 = time.time()
    for n, e in enumerate(entries, 1):
        try:
            status, pbytes = verify_one(e, src, manifest_dir, tmp_root)
            counts[status] += 1
            by_delta[int(e["Delta"])] += 1
            by_m[int(e["m"])] += 1
            total_bytes += pbytes
        except Exception as ex:
            failures += 1
            print(f"FAIL {e.get('Delta')} idx={e.get('idx')} rho={e.get('rho')}: {ex}", flush=True)
        finally:
            slug = f"D{int(e['Delta'])}_idx{int(e['idx'])}_rho{int(e['rho'])}"
            p = tmp_root / f"{slug}.cnf"
            if p.exists():
                p.unlink()
        if n % 100 == 0 or n == len(entries):
            print(f"verified {n}/{len(entries)} counts={dict(counts)} failures={failures} "
                  f"bytes={total_bytes} elapsed={time.time()-t0:.2f}s", flush=True)

    summary = dict(
        manifest=str(manifest_path),
        entries=len(entries),
        source_records=nsrc,
        counts=dict(counts),
        failures=failures,
        by_delta={str(k): v for k, v in sorted(by_delta.items())},
        distinct_m=len(by_m),
        min_m=min(by_m) if by_m else None,
        max_m=max(by_m) if by_m else None,
        total_proof_bytes=total_bytes,
        elapsed_seconds=round(time.time() - t0, 3),
        result="ALL MANIFEST CERTIFICATES VERIFIED" if failures == 0 else "FAILED",
    )
    print(json.dumps(summary, sort_keys=True), flush=True)
    if args.out:
        Path(args.out).write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    if failures:
        sys.exit(1)


if __name__ == "__main__":
    main()
