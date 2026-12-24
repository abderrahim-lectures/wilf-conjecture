# research/universal-genus-bound

Exact package for `tasks/UNIVERSAL-GENUS-BOUND.md` (S6 Remark 4.2 universal
genus inequality $g\ge 2m-e-1$): source audit, genus-$\le13$ and named-family
verification, exact pruning measurements on every listed open cell/residual
data set, exact LP/ILP/signature integration, analytic consequences, and exact
walls.

Single reproduction command (from the project root):
```bash
bash research/universal-genus-bound/run_all.sh
```
`bash research/universal-genus-bound/run_all.sh` performs the exact check of
saved hashes/logs/certificates and recomputes all component certificates;
add `--full` to also re-scan every multi-million-row file from disk.  All verifier assertions use
Python integers, C++ integers, or SHA-256; no floating point occurs in any
certificate or assertion.  The full report is
`results/universal-genus-bound.md`; the consolidated certificate is
`certificates/universal_genus_certificate.json`.

Files:
- `verify_ugb.py` — main exact verifier (`--full` rescans full row files).
- `src/kunz_genus_check.py` — all genus $\le13$ semigroups via Kunz vectors.
- `src/semigroup_tools.py`, `src/named_families_check.py` — named families.
- `src/analytic_ug.py` — analytic-consequence finite checks.
- `src/completion_ug_check.py`, `src/k12_ug_check.py` — completion/K12 frontiers.
- `src/lp_ug_integration.py`, `src/ilp_ug_integration.py` — LP/ILP integration.
- `src/witness_check.py`, `src/controls_ug.py` — witnesses and positive/negative controls.
- `src/row_prune.cpp`, `src/row_verify.cpp` — exact C++ row checks.
- `src/enum_signatures_fast.cpp` — exact C++ signature enumerator (accepted D5
  source, byte-identical; reproduces accepted hashes for (4,39),(5,38),(6,41),(7,42)).
- `add_axiom_nodes.py` — updates `axiom-path/axiom-path.json` idempotently.
- `make_manifest.py` — regenerates `SHA256SUMS`.
