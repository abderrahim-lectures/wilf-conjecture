# Certificates and verifiers for Paper 11 (wilf-strict-band-sparse)

Exact checks for the band-polytope minimum L_q(n), the strict bound and the tie classification.

All commands run from this directory (`checks/strict-band-sparse/`).

- `python3 research/homology-resolutions-3/m2_band_sharpness.py`: closed form of F_k(q,n) against direct Boolean optimization for q <= 14 and n <= 8; L_q(n) >= B_q(n) + 1 on 11,016 pairs; criterion B_q(n) = Phi_q(n); shifted-family rows; the sharpness witness. Certificate: `research/homology-resolutions-3/m2_band_sharpness_cert.json`.
- `cd research/corrected-general-q10/sharpness && bash verify.sh`: band sharpness checks, the small-cell minima at m <= 10, q <= 10 (`small_cell_min_m10_q10.out`), and the Lean files for the depth-five identities.
- The Lean checks of the semigroup-to-band-table passage and the depth-five identities are in `lean-omm/NumericalSemigroup/` (files `Depth5Concentrated.lean`, `Depth5Bands.lean`, `Q4Bands.lean`, `Q5Bands.lean`, `BandIdentity.lean`, `ValueBand.lean`, `HilbertBand.lean`).

`SHA256SUMS` lists the checksum of every file in this directory.
