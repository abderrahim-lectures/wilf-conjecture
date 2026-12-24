# Monomial ideals and the cumulative Apéry quotient v1 checkers

Exact checkers for Paper 30 `wilf-monomial-apery` v1 (Theorem `thm:qw-length`, Corollary `cor:qw-dq`, Proposition `prop:colon-wall`, Proposition `prop:polynomial-cover`, Corollary `cor:cover-bound`, Proposition `prop:compressed-model`, Proposition `prop:d1-census`, Proposition `prop:lower-bound-walls`, Proposition `prop:census-walls`, Proposition `prop:formula-walls`).

## One reproduction command

```sh
bash verify.sh
```

It runs the 11 exact integer verifiers in `research/monomial-ideal-apery/` and prints `MONOMIAL_IDEAL_APERY_VERIFY_PASSED`. The verifiers regenerate the certificates in `research/monomial-ideal-apery/certificates/`; their record SHA-256 values are `bfe38ac9...` (S4 monomial), `3865fff1...` (two-sided box), `528a8ce4...` (d=1 genus 13), `91358688...` (Q_w length), `cee8294c...` (colon wall), `7446426e...` (band cover), `24260550...` (band algebra), `bca807c1...` (named families), `94366c10...` (candidates census), and the residual and lower-bound wall certificates.

## What is stored and what is not

The package keeps the Open Math OS relative layout under `research/` and `sources/`. The source text is `sources/generalized-wilf-gns-2019.txt`. The `research/bacher-farey/` helpers and the q=5, |L|=38 residual signature file are included because the named-family and residual verifiers read them. OMM reports, chat transcripts, compiled binaries and `__pycache__` are not stored. The `add_axiom_nodes.py` script is kept for provenance and is not run by `verify.sh`.
