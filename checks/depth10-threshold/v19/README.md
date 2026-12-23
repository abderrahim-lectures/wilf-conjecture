# Depth-ten threshold v19 checkers

Exact checkers for the new results of Paper 12 v19: the complete depth-28
package (`lem:q28certs`, `thm:q28all`), the exact reduction audit, the
symmetry census and the Lean 4 certificate layer. Every assertion uses exact
Python `int` / `fractions.Fraction`, exact integer arithmetic or Lean 4.

Commands run from this directory (`checks/depth10-threshold/v19/`). First
decompress the large certificate files:

```sh
bash materialize.sh
```

## Depth 28 complete (Lemma `lem:q28certs`, Theorem `thm:q28all`)

```sh
cd research/corrected-depth-7/depth28_closure
bash verify.sh
```

`verify.sh` decompresses the merged v3 certificate, runs the fast coverage
check and then the full exact verifier. The verifier recomputes $J_{\min}(28,n)$
and the residual universe of 4,984 profiles from the diagonal-chain bound,
checks all 4,946 exact rational dual records on 2,651 certified profiles
(2,646 free records and 5 profiles with 460 Farey cells each; minimum exact
lower bound `52110783413/10000000000` at $n=14$ and $p=(5,9,0^{24})$), the
margin coverage of the 2,333 other residual profiles (2,282 by $J_{\min}$ and
51 by the profile cap; no uncovered profile), the 212 boundary records for 53
profiles and the coarse containment on 460 fine Farey cells. It prints
`DEPTH 28 FULL EXACT VERIFICATION PASSED (certified=2651 margin=2333 open=0)`.
The merged v3 certificate has SHA-256
`c35644802f5764333b8f0ed63ad0fc176aae1544c2379f32785d26298da11ed5` after
decompression; the boundary file has SHA-256
`d38ab1d8a01129d3529d47f51f928d3743e393ebd050014a8a9d5644313dc776`.

## Exact depth-28 reduction audit (Remark `rem:q28erratum`)

```sh
cd research/corrected-depth-7/audit_m5
bash verify.sh
```

It recomputes the $J_{\min}(28,n)$ table with two independent implementations
on 624 cells, all 4,984 margin values, the coverage accounting and the 212
boundary records, including the 35 restored legacy certificates of the earlier
partial package. It prints `ALL M5/D6 DEPTH-28 REDUCTION AUDIT CHECKS PASSED`.

## Symmetry and orbit census (Remark `rem:q28symmetry`)

```sh
cd research/corrected-depth-7/symmetry_m8
python3 verify_all.py
```

It verifies the 311 residual-slice orbits, the exact automorphism group
$S_{L-1}\times S_{26-L}$, the Ferrers conjugation census, the 4,448 Farey
cells for $4\le q\le28$, the reflection symmetry of the punctured cell list
and the exact counterexamples to reflection symmetry of the type-window
value. It runs in about 13 seconds and prints `ALL EXACT CHECKS PASSED`.

## Lean 4 certificate layer

```sh
cd research/corrected-depth-7/lean_vii
bash verify.sh
```

It checks the SHA-256 manifest, builds `CertCheck` and `PackageCheck` from
the published sources `lean/CertCheck.lean` and `lean/PackageCheck.lean` (or
uses the binaries when present), and checks: all 4,946 v3 records on every
variable (`records=4946 free=2646 cell=2300 distinct_profiles=2651 bad=0`),
the margin reduction (`q28_total=4984 expected_kept=2651 kept_records=2651
bad=0`), the boundary records and coarse containment
(`q28_coarse_fine_cells=460 q28_coarse_ok=true`), the exact Python coverage
and boundary minimum, and the v2 partial-coverage regression. The kernel
lemmas of `lean/DualSoundness.lean` prove the weak-duality bound and the
integrality step. The exact Python scripts are in `scripts/`.
