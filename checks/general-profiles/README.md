# Certificates and verifiers for Paper 5 (wilf-general-profiles)

Exact rational dual certificates and Boolean truncation checks for "General-profile bounds at depths five, six and seven".

All commands run from this directory (`checks/general-profiles/`).

- `research/general-profiles/q6_lp_certs.json` (2,500 profile-cell cases): `python3 research/general-profiles/q6_lp_exact.py`
- `research/general-profiles/q7_n67_lp_certs.json` (8,064 profile-cell cases): `python3 research/general-profiles/q7_n67_lp_exact.py`
- `research/general-profiles/q7_small_lp_certs.json` (2,880 profile-cell cases): `python3 research/general-profiles/q7_small_lp_exact.py`
- Boolean arrays and general-profile identities: `python3 research/general-profiles/boolean_truncation_cert.py`, `python3 research/general-profiles/boolean_general_q.py`, `python3 research/general-profiles/boolean_allq_proof_check.py`, `python3 research/general-profiles/n2_allq_proof_check.py`, `python3 research/general-profiles/verify_general_identities.py`
- Depth-five checks: `research/depth5-phi5-general/` and `.ultramath/smxw0gphs/`, `smxw1fnxd`, `smxw4wkfx` (member scripts; see the scripts' own docstrings).

`SHA256SUMS` lists the checksum of every file in this directory.
