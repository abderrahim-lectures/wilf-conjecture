# research/corrected-depth-6

Exact certificates and verifier programs for the finite results of Paper 12
v17. Every assertion uses Python `int`/`fractions.Fraction`, exact C++
integers or exact decimal-free arithmetic.

Packages:
* `depth27_full/` — full depth-27 package: 2,092 certified residual profiles
  in 4,630 records, 1,956 margin-covered profiles, 51 boundary profiles in 204
  coarse-cell records; exact verifier `verify_depth27_par.py`.
* `depth28_boundary/` — $q=28$ coarse four-cell boundary certificates
  (212 records, 53 profiles), verifier and coarse-containment check.
* `farey_m7/` — corrected Farey-exception certificates: 41 profiles closed,
  72 remaining, verifier, manifest files.
* `boolean/` — complete Boolean truncation-defect classification for
  $n\ge5$, all $q\ge4$, exact verifier and certificate.
* `support_m5_q4/` — $q=4$, $n=4$, profile $(3,1,0)$: window $m\ge51$,
  $0\le\rho\le7$ closed, global minimum 4; verifier.
* `support_m6_q9/` — $q=9$, profile $(1,2,0^6)$: all-$m$ minimum $-1$;
  verifier.
* `support_m8_q3/` — depth-3 support minima for $n=4,5,6$ and cell-wise
  $n=4$ duals; verifier.
* `logs/` — coordinator verification logs.

Single reproduction command:

```sh
bash research/corrected-depth-6/verify.sh
```

It needs the shared inputs copied at `research/corrected-depth-4/`,
`research/corrected-q1112/` and `research/corrected-general-q10/` next to
this directory.
