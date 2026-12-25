# Wilf e-tame RIT n=3 v2 checkers

Exact checkers and certificates for the new results of Paper 33 v2 (Section "Second campaign: corner bound, cylinders, equality family and RIT_m walls").

The package `research/etame-rit-n3b/` holds the member packages of the second campaign:

- `m1_corner/`: two-page corner bound, sharp families `P_r` and `P_r^+`, corner wall through size 30 and box controls.
- `m8_c45/`: two-box matching bound `LB2`, exhaustive `c=4,5` wall of 422,119 shapes, near-boundary data and refutations.
- `m2_cyl/`: 2D sum-graph matching, odd and even cylinder checks.
- `m4_equality/`: equality family `P_d`, residue injections and the exact `c=3` classifications.
- `m5_minimal/`: minimal-wild deletion lemma, 14 minimal orbits, wild certificates and 2D wall.
- `m7_ritm/`: RIT_m window reduction, simplices, `Y_d`, and the exhaustive wall through size 26.
- `m3_audit/`: independent audit and restored reproduction package (see its README).
- `m6_lean/`, `m1_lean_pr/`, `m2_lean_yd/`, `m3_lean_simplex_partial/`: Lean layers of the analytic results.

## One reproduction command

```sh
bash verify.sh
```

It prints `V2_VERIFY_PASSED`. It checks every shipped hash in `KEY_HASHES.sha256` and the main certificate files (`m4_equality/certificate.json`, `m5_minimal/minimal14.json`, `m2_cyl/cyl_census.json`, `m7_ritm/ritm_enum_m26_output.txt`, `m8_c45/`).

The full package command in the Open Math OS project is `bash research/etame-rit-n3b/run_all.sh`; `SKIP_AUDIT=1` skips the independent audit rerun.

## What is stored and what is not

This package is complete under 5 MB. Excluded from this repository: the OMM reports (`REPORT.md` files), chat transcripts, `.out`/`.err` logs, compiled binaries and `__pycache__`. Their data remain in the Open Math OS project.
