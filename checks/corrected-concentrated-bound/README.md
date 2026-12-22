# Certificates and verifiers for Paper 6 (wilf-corrected-concentrated-bound)

Exact rational certificates for the depth-eight theorem W_0(S) >= Phi_8(n) for every profile: three independent packages of 61,524 profile-cell cases each (1,709 profiles x 36 cells), the independent audit, and the additive-constraint checks.

All commands run from this directory (`checks/corrected-concentrated-bound/`).

- Package m1 (LP duals and support trees): `python3 .ultramath/smxw5r45s/m1/scripts/verify_q8_all.py .ultramath/smxw5r45s/m1`
- Package m2 (linear-capacity inequalities): `python3 .ultramath/smxw5r45s/m2/verify_q8_all.py`
- Package m3 (scaling inequalities): `python3 .ultramath/smxw5r45s/m3/scripts/verify_q8_all_scaled.py .ultramath/smxw5r45s/m3`
- Independent audit: `python3 .ultramath/smxw5r45s/m6/verify/audit_d1_q8.py` and `python3 .ultramath/smxw5r45s/m6/verify/audit_d8_q8_scaled.py`
- Additive constraints (81,463 Kunz semigroups): `python3 .ultramath/smxw5r45s/m3/scripts/check_scaling_semigroups.py`
- Independent depth-eight package of 123,264 cases: `cd research/wilf-attack/m1 && python3 q8_verify.py q8_certs_3_4_5.json.gz q8_certs_6_7.json.gz q8_certs_8.json.gz`
- Bacher-family checks: `python3 research/closest-wall/verify_bacher_independent.py`

Some scripts read the certificate files by a path relative to the OMM project root; pass the matching path under `research/wilf-attack/` on the command line when the default path differs. `SHA256SUMS` lists the checksum of every file in this directory.
