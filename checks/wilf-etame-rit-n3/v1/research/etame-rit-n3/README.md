# research/etame-rit-n3

Exact package for RIT on 3-variable monomial downsets (`results/etame-rit-n3.md`).
See the end of this file for supplementary package commands (m2/m7 full runs are
separate; `run_all.sh` runs the core verifiers plus fast m5/m6/m8 checks).

Single reproduction command (from the repository root):

```bash
bash research/etame-rit-n3/run_all.sh
```

Files:
- `ritlib.py` — exact utilities: plane-partition enumeration, loopy graph `G(X)`,
  verified matching certificates, subset-DP `vm`, exact bitmask residue-injection test.
- `verify_partial.py` — univariate-chain and `n=2` controls for the reduction
  `|X1|<=2`.
- `verify_book.py` — infinite book family `B_r` (residue injection mod `r^2`,
  unbounded corners, Hall degree-matching lower bound, exact `vm` for `r<=10`).
- `verify_rect_books.py` — rectangular book family `R_{r1,r2,c}` (100 exact
  parameter triples: injection, explicit matching certificate, positive margin).
- `verify_walls.py` — `RIT_m` on all 320 wild shapes and the `m=19 -> m=20`
  completion wall.
- `verify_corner_bound.py` — finite check of `C <= floor(2 sqrt(m)-1)` up to
  `m=17`; refutation of the two-corner-slice claim at `m=14`.
- `verify_small_rit.py` — exhaustive verification for all 3-variable downsets
  of size `<=20`; asserts counts, wild hash, minimal wild orbit, and controls.
- `data/wild_m20.json` — canonical wild shapes (320 records), SHA-256
  `82d93c703763584b73eecd3d1ac8e268acf68e94da2441d5ec1c7f709c24ff63`.
- `add_axiom_nodes.py` — records the new axiom-path nodes idempotently.

Supplementary verified member packages (copied under this directory):
- `m5_cyclic/` — `python3 verify_cyclic.py` (fast) and `python3 verify_cyclic.py --full`
  (full 4x4x3 re-enumeration); `full_check.out` saved.
- `m8_d6/` — `python3 verify_d6.py`; T-section classification, book lifts, three-page unions.
- `m6_alg/` — `python3 verify_all.py`; infinite wild non-injective family `Y_d`,
  cycle-boundary carry inequality, moment checks.
- `m7_formal/` — `bash run_all.sh`; all degree<=4 downsets in Python and
  degree<=3 in Lean `native_decide` (`rerun.out` saved).
- `m2_e4/` — `bash run_all.sh`; realization criterion, e=4 book semigroup,
  size-14 non-realizable exceptions (`rerun_full.out` saved).
- `m3_slice/` — `python3 verify_package.py` (fast exact check of c<=3 theorem,
  books, wild files, 830 injective canonical shapes); full `bash run_all.sh`
  regenerates degree<=4 and box scans.
- `m4_match/` — `python3 src/verify_families.py` (fast exact formula,
  counterexample and data checks); full `bash run_all.sh` (~69 s).
