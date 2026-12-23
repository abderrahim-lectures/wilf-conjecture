# Corrected m7 Farey-exception certificates: 41 profiles closed, 72 remain

Coordinator package, `research/corrected-depth-6/farey_m7/`.
All arithmetic is Python `int` / `fractions.Fraction`; the LP solvers are not
used by the verifier.

Single reproduction command (fast, ~15 s):

```sh
python3 research/corrected-depth-6/farey_m7/verify_m7_extra.py
```

## Result

The 113 open non-concentrated exception profiles after corrected-depth-4
(`remaining_open_after_m8.json`, 113 entries) are reduced to **72** by
exact certificates produced by the corrected m7 analysis (swarm
`smxz9sn7u`, member m7, preserved here):

* **30 profiles** in `certs/` (auglp moment/shadow type-window duals:
  20 cell-free single-dual profiles and 10 full Farey-cell profiles,
  404+172+20 = 596 exact rational dual records).
* **9 profiles** in `certs_extra/indz_*` (individual active-multiset
  downward-closure LP duals: 6 cell-free and 3 full-cell, 6+108 = 114
  records).
* **2 profiles** in `certs_extra/bnb_*` (exact branch-and-bound on
  integer variables over all Farey cells: q=7 n=6 profile (1,5) with
  298 nodes / 97 dual leaves / 64 Farkas leaves, and q=7 n=4 profile
  (1,3) with 398 nodes / 178 dual leaves / 33 Farkas leaves; 48 cells
  total).

For every profile the verifier recomputes `H(q,n)` exactly by
`h_farey.H_cell`, checks membership and `H` in the 113 list, rebuilds the
model from definitions, checks every exact rational dual/Farkas
certificate and full cell coverage, and requires the certified bound
`lb > H(q,n) - 1`. Since `W_0 - rho` is an integer this proves
`W_0 - rho >= H(q,n)` for all 41 profiles.

Exact counts and minimum certified bound:

| part | profiles | exact records | min exact lb |
|---|---:|---:|---:|
| A auglp (`certs/`) | 30 | 596 | -15712517185/5490936 = -2861.537120... |
| B indz (`certs_extra/indz_*`) | 9 | 114 | (above is from A; all > H-1) |
| C Bnb (`certs_extra/bnb_*`) | 2 | 48 cells | all leaves > H-1 |
| total | **41** | **758** | -15712517185/5490936 |

The exact remaining open list after m7 is `remaining_open_after_m7.json`
(**72** profiles; SHA-256
`c9112c41f1b40967201d8b77bb7ee3869066bc1a3edf643202386298a4944a21`),
with per-$(q,n)$ counts
(7,5):1; (8,4):2; (8,5):2; (8,6):4; (8,7):4;
(9,4):3; (9,5):4; (9,6):5; (9,7):6; (9,8):7;
(10,4):3; (10,5):4; (11,4):5; (11,5):6;
(12,3):2; (12,4):6; (12,5):8.
Support-level counts: 61 profiles with max support level 2, 11 with max
support level 3 (63 support size 2, 9 support size 3). No profile outside
the 113-entry `remaining_open_after_m8.json` list was certified or added.

`verify_m7_extra.py` also emits `verified_m7_summary.json` and
`SHA256SUMS.txt` (manifest of certificates, code, verifier and output
lists).  Note: the certificates in `certs/` and `certs_extra/` are exact
records inherited from the corrected m7 analysis; their hashes are
unchanged and recorded in `SHA256SUMS.txt`.
