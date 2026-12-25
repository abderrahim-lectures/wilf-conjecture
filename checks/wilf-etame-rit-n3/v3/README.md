# Wilf e-tame RIT n=3 v3 checkers

Exact checkers and certificates for the new results of Paper 33 v3 (Section "Third campaign: 2D sum-graph matching, even cylinders, LB2-geo refutation and the size-32 wall").

The package `research/etame-rit-n3c/` holds the three accepted member packages of the third campaign:

- `m6_2d_matching/`: the 2D sum-graph matching theorem, the dilation lifting lemma, the strong middle-layer bound, the even-cylinder data and the two-variable RIT_m reduction.
- `m8_lb2_refutation/`: the `m=107` counterexample to LB2-geo and the exact even-dilation polynomial family.
- `m4_wall32/`: the exhaustive RIT and RIT_m wall through size 32 (37,801,061 downsets, 111,314 wild shapes) and containment of every wild shape in one of the 14 minimal wild patterns.

The directory `research/etame-rit-n3b/` holds the three pinned second-campaign inputs that `m4_wall32/verify_scan.py` cross-checks by SHA-256.

## One reproduction command

```sh
bash verify.sh
```

It checks `SHA256SUMS`, reruns the exact verifiers of the three packages on shipped certificates, and prints `V3_VERIFY_PASSED`. To recompile `rit_scan.cpp` and rerun the full exact scan of all 37,801,061 downsets (about three minutes), run:

```sh
RUN_M4_SCAN=1 bash verify.sh
```

The full package command in the Open Math OS project is `bash research/etame-rit-n3c/m4_wall32/run_all.sh` (and the matching `run_all.sh` in `m6_2d_matching` and `m8_lb2_refutation`).

## What is stored and what is not

This package is complete under 6 MB. Excluded from this repository: the OMM reports (`REPORT.md` files), chat transcripts, run logs, compiled binaries and `__pycache__`. Their data remain in the Open Math OS project. `research/etame-rit-n3b/m1_corner/corner_ext.out` is a pinned certificate dump checked by hash in `m4_wall32/verify_scan.py`, not a run log.
