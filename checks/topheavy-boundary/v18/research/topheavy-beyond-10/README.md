# research/topheavy-beyond-10

Campaign package for `results/topheavy-beyond-10.md` (Top-heavy beyond X).
Each swarm direction writes its exact artifacts, verifier, certificates, logs
and report under its own subdirectory; `D8/` holds the integration verifier,
independent K11/K12 audit, cross-direction positive controls and manifest
builder. Prior packages under `research/topheavy-beyond-9/` and earlier are
read-only inputs (the D5 and D9 campaign verifiers/summary files explicitly
allowed by the task may be updated by their verifier/merge scripts only).

## Layout

- `D8/scripts/audit_k11_k12.py` — independent exact SHA/count/classification
  and Lemmas 1–3 nonforced-reduction audit of saved D10 K=11 and K=12 data
  (K=12 stream SHA is recorded only, never claimed re-enumerated).
- `D8/scripts/aggregate_runs.py` — independent exact parser/aggregator for D5
  `(5,38)` chunk logs and D9 `(10,37)` shard logs (manifest hashes, ROW/DONE
  consistency, row/node totals, canonical hashes, zero-result check).
- `D8/scripts/positive_controls.py` — live cross-direction controls: K=11
  engine rebuild byte-identity + brute-force agreement (92 realizations /
  6 groups, NONE and tight-tuple), D5 live 50-row sample `(58871,0,0,0)`, D9
  live 25-row genuine q=10 control `(25,8236,140,61,0)`.
- `D8/make_manifest.py` — regenerates the top-level `SHA256SUMS` (excludes
  `work/`, `tmp/`, `.scratch/`, `__pycache__/`, `*.tmp`, `*.pyc`).
- `run_all.sh` — single saved-only exact reproduction command; runs D10
  saved-only, the D8 audits/controls, the D5/D9/K9 prior verifiers and the
  available per-direction verifiers, then regenerates and checks
  `SHA256SUMS`. `--require-complete` additionally requires D5 929/929 chunks
  and D9 280/280 shards.
- Per-direction directories: `K9/`, `K11/`, `D5_38/`, `D9/`,
  `D5D9_verify/`, `engine_audit/`, `D5_reduce/` (plus any `K9_verify/`).

## Conventions

All verifier assertions use exact Python integers / `fractions.Fraction`,
exact C++ integers (`long long`/`__int128`) or SHA-256; no floating point.
Timing strings in logs are never converted to floats in assertions.
`results/topheavy-beyond-10.md` records only results backed by saved exact
verifiers, with exact walls where a heavy search did not finish.
