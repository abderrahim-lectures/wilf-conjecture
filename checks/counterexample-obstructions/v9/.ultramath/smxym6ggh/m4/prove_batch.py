#!/usr/bin/env python3
"""Generate and independently verify LRAT proof certificates for q=9 calls.

Selects U-status calls from sweep JSONL certificates, deterministically rebuilds
the exact carry-form CNF, runs CaDiCaL 2.1.2 with LRAT proof output, verifies
the proof with the standalone exact C++ checker `lrat_check`, and appends a
hash-indexed manifest record.  SAT results are decoded and verified as actual
numerical semigroups instead of accepting the solver's word.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import glob
import json
import os
import shutil
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import certlib as cl

MANIFEST_SCHEMA = "q9-lrat-manifest-v1"


def iter_u_calls(records, include_e=False):
    for fn, rec in records:
        D = int(rec["Delta"])
        lo = int(rec["rho_lo"])
        st = rec["status"]
        for k, ch in enumerate(st):
            if ch == "U" or (include_e and ch == "E"):
                rho = lo + k
                yield fn, rec, rho, ch


def stratified_sample(calls, limit, seed=0):
    """Deterministic coverage across (Delta,m,slack), then idx/rho."""
    if limit <= 0 or limit >= len(calls):
        return list(calls)
    groups = defaultdict(list)
    for item in calls:
        fn, rec, rho, ch = item
        slack = cl.slack_for(rec, rho)
        groups[(int(rec["Delta"]), int(rec["m"]), slack, ch)].append(item)
    keys = sorted(groups)
    for k in keys:
        groups[k].sort(key=lambda z: (int(z[1]["idx"]), int(z[2])))
    # deterministic rotation by seed among groups
    if seed:
        keys = keys[seed % len(keys):] + keys[:seed % len(keys)]
    if limit <= len(keys):
        if limit == 1:
            idxs = [len(keys) // 2]
        else:
            idxs = [(i * (len(keys) - 1)) // (limit - 1) for i in range(limit)]
        return [groups[keys[i]][0] for i in idxs]
    out = []
    round_i = 0
    while len(out) < limit:
        added = False
        for k in keys:
            g = groups[k]
            if round_i < len(g):
                out.append(g[round_i])
                added = True
                if len(out) >= limit:
                    break
        if not added:
            break
        round_i += 1
    return out


def load_manifest_keys(path):
    done = {}
    if path and os.path.exists(path):
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                r = json.loads(line)
                key = (int(r["Delta"]), int(r["idx"]), int(r["rho"]))
                done[key] = r
    return done


def process_one(item, manifest_dir, proof_dir, cnf_dir, keep_cnf=False,
                raw_cnf=False, timeout=300.0, solver_extra=None, existing=None):
    fn, rec, rho, ch = item
    D = int(rec["Delta"])
    idx = int(rec["idx"])
    key = (D, idx, int(rho))
    if existing is not None and existing.get("status") in ("VERIFIED_UNSAT", "VERIFIED_SAT", "EMPTY_PRESAT"):
        pf = existing.get("proof_file")
        if existing["status"] != "VERIFIED_UNSAT" or (pf and (proof_dir / pf).exists()):
            return dict(skipped=True, record=existing)

    t0 = time.time()
    built_info = cl.build_call_cnf(rec, rho)
    if built_info["built"] is None:
        # A U status cannot rebuild empty unless caller changed encoding.
        if ch == "E":
            return dict(status="EMPTY_PRESAT", record=dict(
                schema=MANIFEST_SCHEMA, Delta=D, idx=idx, rho=int(rho),
                source_cert_file=Path(fn).name, source_status=ch,
                lam={str(k): int(v) for k, v in sorted(cl.lam_from_record(rec).items())},
                m=int(rec["m"]), n=int(rec["n"]), alpha_q=int(rec["alpha_q"]),
                slack=built_info["slack"], encoding=built_info["encoding"],
                status="EMPTY_PRESAT", checker="pre-SAT domain infeasible",
            ))
        raise RuntimeError(f"D{D} idx{idx} rho{rho} marked U but rebuild is empty")

    slug = cl.record_key(rec, rho)
    cnf_path = cnf_dir / f"{slug}.cnf"
    witness_path = cnf_dir / f"{slug}.witness"
    proof_rel = (Path("proofs") / f"d{D}" / f"{slug}.lrat")
    proof_path = proof_dir.parent / proof_rel
    proof_path.parent.mkdir(parents=True, exist_ok=True)
    cnf_dir.mkdir(parents=True, exist_ok=True)
    nclauses_written = cl.write_dimacs(built_info["cnfspec"], cnf_path, canonical=not raw_cnf)
    if nclauses_written != built_info["nclauses"]:
        raise RuntimeError("canonical clause count changed")
    cnf_sha = cl.sha256_file(cnf_path)

    try:
        try:
            p = cl.run_solver_lrat(cnf_path, proof_path, witness_path=witness_path,
                                   timeout=timeout, extra_args=solver_extra)
        except Exception as e:
            return dict(status="ERROR", key=key, error=f"solver exception: {e!r}")
    
        base = dict(
            schema=MANIFEST_SCHEMA,
            Delta=D, idx=idx, rho=int(rho),
            source_cert_file=Path(fn).name, source_status=ch,
            lam={str(k): int(v) for k, v in sorted(cl.lam_from_record(rec).items())},
            m=int(rec["m"]), n=int(rec["n"]), alpha_q=int(rec["alpha_q"]),
            slack=int(built_info["slack"]), encoding=built_info["encoding"],
            nv=int(built_info["nv"]), nclauses=int(built_info["nclauses"]),
            cnf_sha256=cnf_sha,
            cnf_order=("raw" if raw_cnf else "canonical"),
            solver=cl.SOLVER_VERSION,
            solver_cmd=[cl.SOLVER_BIN, "--lrat", "--no-binary", "--quiet", str(cnf_path.name), str(proof_path.name)],
            solver_exit=int(p.returncode),
        )
        if keep_cnf:
            saved_cnf = proof_path.with_suffix(".cnf")
            shutil.copyfile(cnf_path, saved_cnf)
            base["cnf_file"] = str(saved_cnf.relative_to(proof_dir.parent))
    
        if p.returncode == 20:
            try:
                checker_out = cl.verify_proof_only(cnf_path, proof_path)
            except Exception as e:
                return dict(status="ERROR", key=key, error=f"proof check failed: {e!r}",
                            solver_stderr=p.stderr[-2000:])
            proof_bytes = proof_path.stat().st_size
            proof_sha = cl.sha256_file(proof_path)
            rec_out = dict(base)
            rec_out.update(
                status="VERIFIED_UNSAT",
                proof_file=str(proof_rel),
                proof_bytes=int(proof_bytes),
                proof_sha256=proof_sha,
                checker="lrat_check",
                checker_output=checker_out,
                check_seconds=round(time.time() - t0, 6),
            )
            return dict(status="VERIFIED_UNSAT", record=rec_out, skipped=False)
        elif p.returncode == 10:
            model = cl.parse_witness_solution(witness_path)
            if not model:
                return dict(status="ERROR", key=key, error="SAT exit but no witness parsed")
            try:
                wit = cl.check_semigroup_from_model(built_info["built"], model, rec, rho)
            except Exception as e:
                return dict(status="ERROR", key=key, error=f"SAT model verification failed: {e!r}")
            # Remove any trivial/empty proof output; witness is the certificate.
            if proof_path.exists():
                proof_path.unlink()
            rec_out = dict(base)
            rec_out.update(
                status="VERIFIED_SAT",
                checker="exact semigroup decode + Kunz/carry check",
                witness=wit,
                check_seconds=round(time.time() - t0, 6),
            )
            return dict(status="VERIFIED_SAT", record=rec_out, skipped=False)
        else:
            return dict(status="ERROR", key=key,
                        error=f"unexpected solver exit {p.returncode}",
                        solver_stdout=p.stdout[-2000:], solver_stderr=p.stderr[-2000:])
    finally:
        if not keep_cnf and cnf_path.exists():
            cnf_path.unlink()
        if witness_path.exists():
            witness_path.unlink()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert-glob", required=True,
                    help="glob for sweep certificate JSONL files")
    ap.add_argument("--manifest", default="manifest.jsonl")
    ap.add_argument("--limit", type=int, default=0,
                    help="0 = all U calls; otherwise stratified sample size")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--timeout", type=float, default=300.0)
    ap.add_argument("--keep-cnf", action="store_true")
    ap.add_argument("--raw-cnf", action="store_true",
                    help="emit encoder clause order directly (faster, deterministic)")
    ap.add_argument("--include-e", action="store_true")
    ap.add_argument("--statuses", default=None,
                    help="comma-separated source statuses to process (default U; use U,E)")
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--solver-extra", default="")
    args = ap.parse_args()

    manifest_path = HERE / args.manifest if not os.path.isabs(args.manifest) else Path(args.manifest)
    proof_dir = manifest_path.parent / "proofs"
    cnf_dir = HERE / ".scratch" / "cnf_tmp"
    manifest_path.parent.mkdir(parents=True, exist_ok=True)
    cnf_dir.mkdir(parents=True, exist_ok=True)

    records = cl.load_records_from_glob(args.cert_glob)
    if args.statuses:
        wanted = set(x.strip() for x in args.statuses.split(",") if x.strip())
    else:
        wanted = {"U"} | ({"E"} if args.include_e else set())
    calls = [c for c in iter_u_calls(records, include_e=("E" in wanted))
             if c[3] in wanted]
    # Deterministic order then sample.
    calls.sort(key=lambda z: (int(z[1]["Delta"]), int(z[1]["idx"]), int(z[2]), z[0]))
    selected = stratified_sample(calls, args.limit, seed=args.seed)
    done = {} if args.force else load_manifest_keys(manifest_path)
    print(f"cert records={len(records)} U/E calls={len(calls)} selected={len(selected)} "
          f"already_manifest={len(done)} workers={args.workers}", flush=True)

    solver_extra = args.solver_extra.split() if args.solver_extra else None
    counts = Counter()
    t0 = time.time()
    with open(manifest_path, "a", encoding="utf-8", buffering=1) as out:
        if args.workers <= 1:
            for n, item in enumerate(selected, 1):
                rec = done.get((int(item[1]["Delta"]), int(item[1]["idx"]), int(item[2])))
                res = process_one(item, manifest_path.parent, proof_dir, cnf_dir,
                                  keep_cnf=args.keep_cnf, raw_cnf=args.raw_cnf,
                                  timeout=args.timeout,
                                  solver_extra=solver_extra, existing=rec)
                counts[res["status"]] += 1
                if res["status"] in ("VERIFIED_UNSAT", "VERIFIED_SAT", "EMPTY_PRESAT") and not res.get("skipped"):
                    out.write(json.dumps(res["record"], sort_keys=True) + "\n")
                    done[(res["record"]["Delta"], res["record"]["idx"], res["record"]["rho"])] = res["record"]
                elif res["status"] == "ERROR":
                    print("ERROR", res, flush=True)
                if n % 25 == 0 or n == len(selected):
                    dt = time.time() - t0
                    print(f"progress {n}/{len(selected)} counts={dict(counts)} elapsed={dt:.1f}s", flush=True)
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
                futs = []
                for item in selected:
                    rec = done.get((int(item[1]["Delta"]), int(item[1]["idx"]), int(item[2])))
                    futs.append(ex.submit(process_one, item, manifest_path.parent, proof_dir,
                                          cnf_dir, keep_cnf=args.keep_cnf,
                                          raw_cnf=args.raw_cnf, timeout=args.timeout,
                                          solver_extra=solver_extra, existing=rec))
                for n, fut in enumerate(concurrent.futures.as_completed(futs), 1):
                    try:
                        res = fut.result()
                    except Exception as e:
                        res = dict(status="ERROR", error=repr(e))
                    counts[res["status"]] += 1
                    if res["status"] in ("VERIFIED_UNSAT", "VERIFIED_SAT", "EMPTY_PRESAT") and not res.get("skipped"):
                        out.write(json.dumps(res["record"], sort_keys=True) + "\n")
                        done[(res["record"]["Delta"], res["record"]["idx"], res["record"]["rho"])] = res["record"]
                    elif res["status"] == "ERROR":
                        print("ERROR", res, flush=True)
                    if n % 25 == 0 or n == len(selected):
                        dt = time.time() - t0
                        print(f"progress {n}/{len(selected)} counts={dict(counts)} elapsed={dt:.1f}s", flush=True)
    dt = time.time() - t0
    print(f"SUMMARY selected={len(selected)} counts={dict(counts)} elapsed={dt:.1f}s manifest={manifest_path}", flush=True)
    if counts.get("ERROR"):
        sys.exit(1)


if __name__ == "__main__":
    main()
