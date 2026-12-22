# Certificates and verifiers for Paper 8 (wilf-corrected-general-profiles)

Exact rational dual certificates for the depth-nine bound W_0(S) >= B_9(n), 150,656 profile-cell cases, with two independent checkers and the related depth-nine data.

All commands run from this directory (`checks/corrected-general-profiles/`).

- `python3 research/depth9-all-profiles/verify_all.py --procs 8`: checks all dual certificates with the model used to generate them.
- `python3 research/depth9-all-profiles/verify_independent.py --procs 8`: rebuilds the models from independent code and re-checks every dual certificate.
- `bash research/depth9-all-profiles/verify.sh`: single entry point that runs the verification commands.
- `lean research/depth9-all-profiles/lean/Depth9Certificates.lean`: native Lean check of the arithmetic.
- `research/closest-key-lemmas/q9_B9_certs_n3_8.jsonl.gz`: the depth-nine certificates of the key-lemma package; `.ultramath/smxwah4hz/` holds the member scripts.

`SHA256SUMS` lists the checksum of every file in this directory.
