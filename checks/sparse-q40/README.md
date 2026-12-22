# Certificates and verifiers for Paper 13 (wilf-sparse-q40)

Exact partition enumeration, the relaxation-failure check (29,959 failures for 26 <= q <= 40) and the all-q sparse verification scripts.

All commands run from this directory (`checks/sparse-q40/`).

- Partition enumeration and relaxation failures: `.ultramath/smxwhtr8z/m3/` (scripts and outputs; the enumeration finds 29,959 failures and the cycle verifier finds 14,997 partitions with no assignment and 14,962 feasible ones).
- All-q sparse theorem and completion frontier scripts: `bash research/completion-pq-gapj/run.sh` (core audit), `python3 research/completion-pq-gapj/verify_extensions.py` (extended frontier), `python3 research/completion-pq-gapj/verify_sparse_audit.py`.

`SHA256SUMS` lists the checksum of every file in this directory.
