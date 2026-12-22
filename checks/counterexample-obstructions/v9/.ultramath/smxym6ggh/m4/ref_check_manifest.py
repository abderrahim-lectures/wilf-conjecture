#!/usr/bin/env python3
"""Independent pure-Python RUP cross-check of manifest proofs."""
from __future__ import annotations

import argparse
import glob
import json
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import certlib as cl


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest", default="certs/manifest.jsonl")
    ap.add_argument("--cert-glob", required=True)
    ap.add_argument("--limit", type=int, default=0, help="0 = all UNSAT proofs")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    mp = Path(args.manifest)
    if not mp.is_absolute():
        mp = HERE / mp
    mdir = mp.parent
    src = {}
    for fn in sorted(glob.glob(args.cert_glob)):
        with open(fn, "r", encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    r = json.loads(line)
                    src[(int(r["Delta"]), int(r["idx"]))] = r
    uns = []
    with open(mp, "r", encoding="utf-8") as f:
        for line in f:
            if line.strip():
                e = json.loads(line)
                if e["status"] == "VERIFIED_UNSAT":
                    uns.append(e)
    if args.limit and args.limit < len(uns):
        if args.limit == 1:
            uns = [uns[len(uns) // 2]]
        else:
            step = (len(uns) - 1) / (args.limit - 1)
            uns = [uns[round(i * step)] for i in range(args.limit)]
    tmpdir = HERE / ".scratch" / "ref_tmp"
    tmpdir.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    fails = 0
    for i, e in enumerate(uns, 1):
        rec = src[(int(e["Delta"]), int(e["idx"]))]
        b = cl.build_call_cnf(rec, int(e["rho"]), force_mode=e["encoding"])
        cnf = tmpdir / cl.record_key(rec, e["rho"]).__add__(".cnf")
        cl.write_dimacs(b["cnfspec"], cnf, canonical=(e.get("cnf_order", "canonical") == "canonical"))
        pf = mdir / e["proof_file"]
        p = subprocess.run([sys.executable, str(HERE / "lrat_check_ref.py"), str(cnf), str(pf)],
                           capture_output=True, text=True)
        cnf.unlink(missing_ok=True)
        if p.returncode != 0:
            fails += 1
            print(f"FAIL D{e['Delta']} idx{e['idx']} rho{e['rho']}: {p.stderr[-300:]}", flush=True)
        if i % 50 == 0 or i == len(uns):
            print(f"python_ref {i}/{len(uns)} fails={fails} elapsed={time.time()-t0:.1f}s", flush=True)
    msg = (f"PYTHON_REF: checked={len(uns)} fails={fails} elapsed={time.time()-t0:.2f}s\n")
    print(msg.strip())
    if args.out:
        Path(args.out).write_text(msg)
    if fails:
        sys.exit(1)


if __name__ == "__main__":
    main()
