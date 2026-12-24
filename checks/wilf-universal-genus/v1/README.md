# Universal genus bound v1 checkers

Exact checkers for Paper 31, "The universal genus bound $g\ge2m-e-1$:
redundancy on the negative locus and frontier measurements for Wilf's
conjecture" (`paper/wilf-universal-genus.tex`, v2).

## One reproduction command

```sh
bash verify.sh
```

It compiles the two exact C++ row tools, runs the exact-only audit, and then
runs the exact component checkers and the saved-log checks. It prints
`WILF_UNIVERSAL_GENUS_V1_VERIFY_PASSED`.

The verifier checks:

- **Universal counting bound (`thm:universal-counting`, `cor:series-form`)**:
  all $2\,413$ numerical semigroups of genus at most $13$ are enumerated by
  Kunz coordinates and checked in exact integers. It finds $468$ equality
  cases, the equality criterion in exactly those cases, minimum slack $1$ for
  $q\ge3$, and $1\,750$ semigroups with a minimal generator at least $2m$. The
  canonical record SHA-256 is `2e57802b...f57a9d`.
- **Source fractional bound (`prop:source-fractional-census`)**: the inequality
  $g\ge1+(m-2)e/(e-1)$ of Remark 4.2 holds for the $2\,400$ semigroups with
  $F>m$, fails for the $12$ with $F<m$ and $m\ge3$, and holds with equality
  only for $\langle2,3\rangle$.
- **Named and parametric families (`prop:named-families`,
  `prop:parametric-families`)**: $25$ named semigroups with minimum slack $3$,
  two large recorded rows, and $249$ instances of six parametric families.
- **Frontier cells (`prop:frontier-lists`)**: exact enumeration of the cells
  $(4,40)$, $(5,39)$, $(6,42)$ and $(7,43)$: $13\,221\,060$, $17\,931\,541$,
  $20\,073\,441$ and $14\,104\,928$ rows; $99\,576$, $209\,522$, $339\,768$ and
  $341\,239$ keys; every row passes the level and profile identities, has
  $W<0$, and has universal slack at least $35$, $67$, $92$ and $109$.
- **Pruning measurements (`prop:zero-pruning-cells`,
  `prop:k12-measurements`, `prop:completion-measurements`)**: zero rows and
  zero keys removed on the saved linear-program, sharpened-window and width
  survivor rows, on the $19\,250$ historical residual rows of $(5,38)$, on the
  $K=12$ cases ($116\,858$ forced-both, $348\,219$ non-forced; minimum slack
  $555$ and $535$), and on the $40\,930$ completion frontier lines (worst-case
  slack $356$). The frontier row at $q=26$, $p_q=1$ has slack between $404$ and
  $423$.
- **Linear-program integration (`prop:lp-integration`)**: the cut is the
  integer inequality $(q-2)m+e+1-\rho-L\ge0$ in the signature relaxation and a
  constant row in the row-level models, with the exact one-row Farkas
  certificate when violated. Negative and positive control rows have slack
  $-5$ and $35$.

## What is stored and what is not

The package keeps the Open Math OS relative layout under `research/` and
`sources/` so the verifier paths run from this directory. The exact code,
component certificates, saved log summaries, the source text, and the small
saved rows needed by the component checkers are stored here.

The bulk inputs are kept in the Open Math OS project and are pinned by SHA-256
in the logs and `SHA256SUMS`:

- the four new full signature lists for $(4,40)$, $(5,39)$, $(6,42)$, $(7,43)$
  (gzip files between 38 MB and 59 MB; decompressed SHA-256 values
  `af914bdd...`, `7734698c...`, `63140b37...`, `586f4dd0...`), reproduced by
  the published enumerator `research/universal-genus-bound/src/enum_signatures_fast.cpp`;
- the accepted full signature lists of $(4,39)$ and $(5,38)$ and the accepted
  full list of $(6,41)$ and $(7,42)$ used for the byte-for-byte validation.

The full six-list scan runs in the Open Math OS project with
`bash research/universal-genus-bound/run_all.sh --full`. Excluded from this
repository: OMM report files, chat transcripts, compiled binaries, and
`__pycache__`.
