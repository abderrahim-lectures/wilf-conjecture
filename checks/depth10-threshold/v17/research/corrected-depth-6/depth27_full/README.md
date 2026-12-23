# Depth 27 full package (coordinator verified copy)

Certificates are the complete depth-27 residual set produced in the previous
session (swarm `smxz9sn7u`): `certs/q27_residual.jsonl` (4630 records,
2092 profiles: 2086 free + 6 profiles x 424 Farey cells) and the boundary
coarse-cell file `certs/q27_boundary_fast.jsonl` (204 records, 51 profiles,
inherited from corrected-depth-5 audit_m2_boundary_fast).

`verify_depth27_par.py` (patched from the interrupted session) recomputes
`J_min(27,n)`/`exp_residual` directly from the exact diagonal-chain bound
(`chain_cap.Jmin`, no stored table), verifies every exact rational dual
with the independent model builder `verify_certs.py`, checks the
full-cell/free coverage, verifies the 1956 margin-covered residual
profiles via exact `margin_J`, checks the 51 boundary profiles and the
coarse-cell containment for all 424 fine Farey cells of order 27.

Re-run (about 80 s on 4 workers):

```sh
cd research/corrected-depth-6/depth27_full && python3 verify_depth27_par.py
```
