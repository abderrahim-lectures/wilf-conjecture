#!/usr/bin/env python3
"""Build a compact TSV index from a certificate manifest and check uniqueness."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest", default="certs/manifest.jsonl")
    ap.add_argument("--out", default="certs/manifest.idx.tsv")
    args = ap.parse_args()
    mp = Path(args.manifest)
    if not mp.is_absolute():
        mp = HERE / mp
    op = Path(args.out)
    if not op.is_absolute():
        op = HERE / op
    rows = {}
    with open(mp, "r", encoding="utf-8") as f:
        for line in f:
            if not line.strip():
                continue
            r = json.loads(line)
            key = (int(r["Delta"]), int(r["idx"]), int(r["rho"]))
            if key in rows:
                raise SystemExit(f"duplicate key {key}")
            rows[key] = r
    cols = ["Delta", "idx", "rho", "status", "encoding", "m", "n", "alpha_q",
            "slack", "proof_bytes", "cnf_sha256", "proof_sha256", "proof_file"]
    op.parent.mkdir(parents=True, exist_ok=True)
    with open(op, "w", encoding="utf-8", newline="\n") as w:
        w.write("\t".join(cols) + "\n")
        for key in sorted(rows):
            r = rows[key]
            vals = []
            for c in cols:
                v = r.get(c, "")
                vals.append(str(v) if v is not None else "")
            w.write("\t".join(vals) + "\n")
    print(f"wrote {len(rows)} rows to {op}")


if __name__ == "__main__":
    main()
