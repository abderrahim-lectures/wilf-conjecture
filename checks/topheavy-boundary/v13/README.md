# Top-heavy boundary v13 checkers

The subdirectories hold the exact verifier sources, small certificate files and scan outputs for the v13 results:

- `d1_q4_L30/` — exclusion of the cell `(q,|L|)=(4,30)`: exact enumerator, Farkas/sharp/width certificate verifiers, the 341 width-feasible rows, compressed certificates, search source and `run_all.sh`.
- `d2_q5_L36/` — exclusion of `(5,36)`: verifier scripts, compressed Farkas/sharp/width certificates, canonical search output and `run_all.sh`.
- `d3_q6_L38/` — exclusion of `(6,38)` and `(6,39)`: enumerators, row verifier, certificate verifiers, canonical search outputs and `run_all.sh`. The run script regenerates the large row lists from the included enumerators.
- `D4/` — exclusion of `(7,40)`: three enumerators, row verifier, controls, shard logs, `verify_all.py` and `run_all.sh`.
- `d5/` — forced-both `K=9` exclusion and `K=10` partial reduction: exact search sources, audit and cross-check scripts, small data tables, canonical output and `run_all.sh`.
- `D6/` — direct Kunz search at `m=34,35` and partial `m=36`: exact enumerators, row verifier, search sources, positive-control scripts, `verify.py` and `run_all.sh`. The large row lists and shard logs are not stored; `run_all.sh --full` regenerates them.
- `d7_constant_wneg/` — exact inequalities under actual `W<0` and true-`W` scans: scanner source, independent verifier, canonical scan outputs, `run.sh` and `SHA256SUMS`.
- `d8_audit/` — independent soundness audit scripts and logs.

Only sources, small certificate or summary files and canonical outputs are kept; large row lists, shard inputs, binaries and Python caches are excluded. Full reproduction commands are in each member's `run_all.sh` (or `run.sh` for `d7`). All assertions use exact integer or rational arithmetic.
