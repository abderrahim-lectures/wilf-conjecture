# Certificates and checkers for wilf-positioned-semigroups

Exact checkers and certificates for the paper "Positioned numerical semigroups, the second-type gap bound, and Wilf's conjecture" (v1). All assertions use exact integer arithmetic; two programs use exact rational arithmetic for comparisons. No reports, logs, binaries or Python caches are included.

All commands run from this directory (`checks/positioned-semigroups/`).

- `bash research/second-type-gaps/run_all.sh` runs the single reproduction command. It exits 0 with `SECOND_TYPE_GAPS_RUN_ALL_OK` and `MANIFEST_OK`. It covers:
  - the dictionary and source locators on 156 semigroups of genus at most 8, 6,964 through genus 15, 33,282 through genus 18 and 93,142 through genus 20;
  - the positioned theorem and the overlap counts on all 4,107 semigroups of genus at most 14 (2,093 positioned);
  - the minimal counterexample $O_5$, the failure counts of $d\le2\ell$ and the affine window exclusions at genus 13 and genus at most 17;
  - the SHA-256 manifest `research/second-type-gaps/SHA256SUMS` for the source text and the accepted verifier package.
- The subdirectories are `m1` (dictionary and source statements), `m4` (necessary conditions and named families), `m6` (hypothesis matrix and genus 20 enumeration), `d5` (affine bounds and sharp families) and `coordinator` (independent enumeration and the positioned theorem check). The `sources/` directory holds the two source texts used for the exact locator checks.

`SHA256SUMS` at this directory lists the checksum of every file in the directory. The original 21-file package manifest is `research/second-type-gaps/SHA256SUMS`.
