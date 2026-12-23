# Top-heavy boundary v17 checkers

Exact checkers for the new results of Paper 15 v17: the exclusion of the cell
`(q,|L|) = (5,38)`, which gives `|L| >= 39` at depth five. Packages keep the
Open Math OS layout under `research/topheavy-beyond-9/` and
`research/topheavy-beyond-10/`. Run commands from this directory
(`checks/topheavy-boundary/v17/`).

## One reproduction command

```sh
bash verify.sh
```

It compiles the four C++ tools from their committed sources, regenerates the
13,310,588-row list `cells/q5_L38/sigs_q5_L38.txt` (568 MB, SHA-256
`47fdf4772d3af4123d35e6c2b594cc1743ed12f5046d54b005cc2e6f841053ce`), runs the
package saved-only verifier and runs the independent `D8` D5 aggregation. It
takes about two minutes and prints `D5_Q5_L38_VERIFY_PASSED`,
`Q5_L38_AUDIT_PASSED SEARCH_COMPLETE`, `RUN_ALL_PASSED` and
`D8_AGGREGATE_OK complete_d5=True`. The exact audit line reports
`completed_chunks=929/929 rows=30425 nodes=4296202453 leaves=0 valid=0
found=0 residual_chunks=0 residual_rows=0`, canonical row SHA-256
`8797543cd4f419c8c099444a4f7ca21a9a3bd4e6b341d46f4dd0565c1b1eddaf` and merged
log SHA-256 `681e42777ebbaa073a5af50a9040ed636d258d753ca57949152e04dbd9bae7fe`.

The 568 MB row list and the four compiled binaries are not stored (the build
produce them and `.gitignore` excludes them). The saved-only verifier re-checks
all 164,475 LP Farkas certificates, 18,951 sharpened-window certificates and
9,433 width certificates in exact `fractions.Fraction` arithmetic, the exact
partition of the 56,258 surviving rows, and the 929 chunk outputs. It
regenerates the package `SHA256SUMS` for the files present (2,186 entries with
the build in place; the OMM package manifest has 2,188 entries and additionally
covers its `REPORT.md` and `PROVENANCE.txt`, which are not published here).

## Independent audit packages

`research/topheavy-beyond-10/` holds the independent verification packages of
the campaign: `D5_38/` (completion verifier over the 929 chunk hashes, rows,
node sums and manifest), `D5D9_verify/` (independent wall and aggregation
verifier), `D5_reduce/` (structural tests and live `chunk_000` rerun),
`engine_audit/` (fresh exact references against the production binaries),
`D8/` (K=11 and K=12 saved-data audit and aggregation), `K9/`, `K9_coord/` and
`K11/` (saved data and audit outputs). Their saved logs record the pass lines
of the full OMM package; the public copy omits compiled binaries and the large
D9/D10 row streams they also read, so only the D5 checks above run standalone
here. The `(10,37)` direct Kunz wall and the D9 data stay in the Open Math OS
project repository under `research/topheavy-beyond-9/D9/`.
