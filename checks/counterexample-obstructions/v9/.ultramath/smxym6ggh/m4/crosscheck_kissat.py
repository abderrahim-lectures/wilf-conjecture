#!/usr/bin/env python3
"""Second-solver cross-check of every UNSAT entry in a proof manifest.

For every VERIFIED_UNSAT record, deterministically rebuild the exact CNF and
run PySAT's independent `kissat404` solver expecting UNSAT.  This is a
cross-check, not the primary certificate (the primary certificate is the
LRAT proof checked by lrat_check / lrat_check_ref).
"""
from __future__ import annotations

import argparse
import glob
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import certlib as cl
from pysat.solvers import Solver


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest", default="certs/manifest.jsonl")
    ap.add_argument("--cert-glob", required=True)
    ap.add_argument("--limit", type=int, default=0, help="0 = all")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    mp = Path(args.manifest)
    if not mp.is_absolute():
        mp = HERE / mp
    src = {}
    for fn in sorted(glob.glob(args.cert_glob)):
        with open(fn, "r", encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    r = json.loads(line)
                    src[(int(r["Delta"]), int(r["idx"]))] = r
    entries = []
    with open(mp, "r", encoding="utf-8") as f:
        for line in f:
            if line.strip():
                e = json.loads(line)
                if e["status"] in ("VERIFIED_UNSAT", "VERIFIED_SAT"):
                    entries.append(e)
    if args.limit and args.limit < len(entries):
        stride = (len(entries) - 1) / (args.limit - 1) if args.limit > 1 else 0
        entries = [entries[round(i * stride)] for i in range(args.limit)]
    counts = {}
    fails = 0
    t0 = time.time()
    for n, e in enumerate(entries, 1):
        rec = src[(int(e["Delta"]), int(e["idx"]))]
        b = cl.build_call_cnf(rec, int(e["rho"]), force_mode=e["encoding"])
        if b["built"] is None:
            print("FAIL rebuilt empty", e["Delta"], e["idx"], e["rho"])
            fails += 1
            continue
        with Solver(name="kissat404", bootstrap_with=b["built"][0].clauses) as s:
            sat = s.solve()
        if e["status"] == "VERIFIED_UNSAT":
            if sat:
                print("FAIL kissat SAT on alleged UNSAT", e["Delta"], e["idx"], e["rho"])
                fails += 1
            else:
                counts["KISSAT_UNSAT"] = counts.get("KISSAT_UNSAT", 0) + 1
        else:
            if not sat:
                print("FAIL kissat UNSAT on alleged SAT", e["Delta"], e["idx"], e["rho"])
                fails += 1
            else:
                counts["KISSAT_SAT"] = counts.get("KISSAT_SAT", 0) + 1
        if n % 50 == 0 or n == len(entries):
            print(f"kissat {n}/{len(entries)} counts={counts} fails={fails} "
                  f"elapsed={time.time()-t0:.1f}s", flush=True)
    msg = f"KISSAT CROSSCHECK: checked={len(entries)} counts={counts} fails={fails} elapsed={time.time()-t0:.2f}s\n"
    print(msg.strip())
    if args.out:
        Path(args.out).write_text(msg)
    if fails:
        sys.exit(1)


if __name__ == "__main__":
    main()
