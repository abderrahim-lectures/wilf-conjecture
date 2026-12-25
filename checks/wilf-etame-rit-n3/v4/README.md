# Wilf e-tame RIT n=3 v4 checkers

Exact checkers and certificates for the fourth-campaign results of Paper 33 v4 (Section "Fourth campaign: equality classification, coprime-pair injection, box matching and the corner wall through forty"). The third-campaign packages (`m4_wall32`, `m6_2d_matching`, `m8_lb2_refutation`) remain in `checks/wilf-etame-rit-n3/v3/`.

The package `research/etame-rit-n3c/` holds the fourth-campaign packages:

- `m7_l2/`: row-reflection Lemma L2 on all 4,507 two-dimensional downsets of size at most 22, the margin identities, and the even-cylinder certificates.
- `m3_box_engine/`: sequential multi-box matching Lemma S; box-matching sufficiency on all 16,992 three-variable downsets of size at most 15 and all 1,596 two-dimensional downsets of size at most 18; the improved `m=107` certificate (64 covered vertices, margin 50); the combined inequality `|X| <= 4(|Y|+nu_U)` on 9,814 shapes.
- `m5_target4/`: the coprime-pair injection construction for `P_d`, the refuted earlier injection test at `p=(3,3,6)`, the seven exact non-injection certificates, the 35-triple exact grid, and the independent `c=3` equality wall through `m=80` (payload `c3_unresolved80.txt`).
- `m2_corner/`: the exact moment formulas and the boundary-simplex moment obstruction; the exact corner-bound wall through `m=40` (`corner_m40.txt`, 885,638,397 shapes, 3,833,050 high-corner shapes, none injective); the exact simplex-boundary records for `2 <= d <= 13` (`simplex_boundary_d13.txt`, 1,013 records).
- `m1_lean_partial/`: salvaged partial Lean 4 layer for the two-box matching inequality `LB2_bound` and the minimal-wild deletion lemma; all 16 `#print axioms` reports are standard and there is no `sorry`, `admit` or `native_decide`; the exact finite LB2 cross-check covers 360 shapes and 2,418 pairs.

The directory `research/etame-rit-n3/ritlib.py` is the shared exact integer helper used by the finite cross-check.

## One reproduction command

```sh
bash verify.sh
```

It checks `SHA256SUMS`, runs the exact verifiers on the shipped certificates, and prints `V4_VERIFY_PASSED`. Heavy reruns are optional:

```sh
RUN_M2_FULL=1 bash verify.sh    # rebuild and rerun the C++ corner wall and boundary scans
RUN_M5_FULL=1 bash verify.sh    # recompile search_P3 and rerun the full injection search (~4 min)
RUN_M1_LEAN=1 bash verify.sh    # rebuild the partial Lean layer with the system Lean
```

The package command in the Open Math OS project is `bash research/etame-rit-n3c/run_all.sh`.

## What is stored and what is not

`corner_m40.txt`, `simplex_boundary_d13.txt`, `moment_boundary.txt` and `c3_unresolved80.txt` are exact certificate data, not run logs; their hashes are pinned in `SHA256SUMS` and in the paper. Excluded from this repository: the OMM reports (`REPORT.md` files), chat transcripts, run logs, compiled binaries and `__pycache__`. Their data remain in the Open Math OS project.
