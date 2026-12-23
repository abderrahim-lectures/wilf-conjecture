# Depth-ten threshold v18 checkers

Exact checkers for the new finite results of Paper 12 v18: the depth-28
partial residual package (`lem:q28certs`, `thm:q28partial`), the six further
Farey exception profiles (`thm:fareyprogress`), and the Lean certificate layer.

The shared inputs copied from v17 are
`research/corrected-depth-4/audit_m6_chain_margin/out/cap_table_ext_17_200.jsonl`,
`research/corrected-depth-4/audit_m3_boolean/certificate.json`,
`research/corrected-depth-4/audit_m8_support_farey/{certs,scripts}`,
`research/corrected-q1112/verify_certs.py` and
`research/corrected-general-q10/q11_q12/models_Q.py`.

## Depth 28 residual package (Lemma `lem:q28certs`, Theorem `thm:q28partial`)

```sh
cd research/corrected-depth-6/depth28
python3 verify_depth28_v2.py
```

`verify_depth28_v2.py` recomputes the depth-28 cap table and residual universe
of 4,984 profiles, verifies the 4,092 exact dual records on 2,256 certified
profiles (minimum exact lower bound 30, SHA-256
`24b9272b...345290`), the margin coverage of 2,333 profiles, the 395 open
profiles (75 at $n=10$, 320 at $n=14$, SHA-256 `46c982ef...25e634ec9e`) and the
212 boundary records with coarse containment on 460 fine Farey cells.

## Farey exception profiles (Theorem `thm:fareyprogress`)

```sh
cd research/corrected-depth-6/farey_m1
sh run_verify.sh
```

It verifies the six new profiles (284 mixed dual cells and one 24-cell
branch-and-bound tree) together with the 41-profile package, checking
$W_0-\rho\ge H(q,n)$ for 82 of the 148 exception profiles and writing the
66-profile remaining list (SHA-256 `90a00044...07de819a`). It prints
`FAREY EXCEPTION VERIFICATION PASSED` and the manifest check passes.

## Lean certificate layer

The Lean sources are `research/corrected-depth-6/lean_m7/lean/`:
`DualSoundness.lean` (kernel proofs of the weak-duality bound and the
integrality step), `CertCheck.lean` (native checker of every depth-27 and
depth-28 record on all variables, no bad record) and `PackageCheck.lean`
(native checker of the depth-27 and depth-28 enumeration and margin
arithmetic). They are mirrored at the top-level path referenced by
`axiom-path.json` and built by the `lean-omm` Lake build.
