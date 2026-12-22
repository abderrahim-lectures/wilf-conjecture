# Completion frontier v11 checkers

The directory `research/corrected-depth-4/audit_m1_completion/` holds the exact verifier sources, scan data, solver records and canonical outputs for the 73 completion layers of Paper 20 v11:

- `code/verify_all.py` re-runs every layer scan and checks exact residual equality, exact task coverage and all stored values.
- `certs/all_residuals.json` and the `solve_*.jsonl` records hold the residual data and solver outputs (19,569 residual pairs and 406,296 tasks: 401,811 UNSAT and 4,485 empty).
- `REPORT.md` is excluded; the theorem and proof are in the paper.

Reproduction command from this directory:

```sh
bash research/corrected-depth-4/audit_m1_completion/run.sh
```

The coordinator package with the rest of the corrected-depth-4 verification is stored in `checks/depth10-threshold/v14/`.
