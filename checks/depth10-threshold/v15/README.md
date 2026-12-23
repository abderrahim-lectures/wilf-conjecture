# Depth-ten threshold v15 checkers

Two exact checks for Paper 12 v15 live under this directory.

## Depth 26 (Theorem `thm:q2325`, Lemma `lem:q2325certs`)

From this directory (`checks/depth10-threshold/v15/`):

```sh
cd research/corrected-depth-5/depth26_full
python3 verify_depth26.py
```

The verifier checks 2,916 residual profiles (2,911 free records and 5 cell-wise profiles on 400 Farey cells each, 4,911 records, minimum exact lower bound 26) and 49 boundary profiles (4 coarse cells each, 196 records). It checks the exact containment of each coarse cell over all 400 fine cells of order 26 and reads the cap table at `../../../.ultramath/smxxp7k8a/m6/out/cap_table.json`. It prints `DEPTH 26 FULL EXACT VERIFICATION PASSED` (about 7 minutes; local run 420.9 s). The certificate files are `certs/q26_residual.jsonl.gz` (SHA-256 `6a4053ff9cbb54439a18fb31af016978852a8811045d098f46c18a46ba4f5286`) and `certs/q26_boundary_fast.jsonl` (SHA-256 `f0416f3d82d197a8b68b68ead5c9f004134bcaa7f911cd98b3993492260cd374`).

## Fixed-n Boolean truncation threshold (Theorem `thm:boolthreshold`)

From the directory `research/corrected-depth-5/audit_m6_boolean_threshold/`:

```sh
python3 verify.py
```

The verifier checks 4,239 cells (algebraic identities, the binomial bound, the two maximiser formulas, direct values for `5 <= n <= 40`, `T <= q <= T+6` and `5 <= n <= 15`, `T <= q <= 200`, the observed pattern for `n = 5..20`, and the threshold table) and prints `ALL CHECKS PASSED` in about 1.3 s. It rewrites `certificate.json` (SHA-256 `9690ca02d689ddeae8b7f2dca4eabf03d92c90676f64eecc3dbd18b88799a6be`). `PROOF.md` holds the complete analytic proof. The OMM report file is not included.

The top-level `SHA256SUMS` covers every file in this directory.
