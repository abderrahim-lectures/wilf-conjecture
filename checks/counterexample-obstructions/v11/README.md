# Counterexample obstructions v11 checkers

Exact certificates and verifier programs for Paper 21 v11 (Theorem
`thm:sparse3q36` and Theorem `thm:q9L54`). All assertions use exact integers,
exact CNF SAT, LRAT checking or Lean 4.

## Sparse layer $t=36$ closure (Theorem `thm:sparse3q36`)

```sh
python3 research/counterexample-construction-7/scripts/verify_t36_dispatch.py
```

It verifies all branch counts, survivor rows, analytic kill criteria and the
uniform tail from the saved scans in
`research/counterexample-construction-7/certs/t36_raw/`, runs the uniform
large-$q$ verifier from `.ultramath/smxym6ggh/m3/` and prints
`ALL CC7 t=36 DISPATCH CHECKS PASSED: 1309388 exact checks`.

## The $q=9$ layers $\Delta=43$ and $\Delta=44$ (Theorem `thm:q9L54`)

The corrected sweep certificates are `research/counterexample-construction-7/certs_correct/`
(78 shards) and the retained unaffected records are in
`research/counterexample-construction-7/certs/`. The canonical checker is

```sh
uv run --with python-sat python3 research/counterexample-construction-7/scripts/verify_delta.py 43
uv run --with python-sat python3 research/counterexample-construction-7/scripts/verify_delta.py 44
```

It also reads the earlier census and filter inputs from
`research/counterexample-construction-6/{certs,delta44}` and the member
package `.ultramath/smxym6ggh/m2`; those inputs are part of the earlier
depth-ten and obstruction packages and are not duplicated here. `build_full.py`
rebuilds the canonical `certs/full_delta43.jsonl` and `certs/full_delta44.jsonl`
from the shards.

## Reflection fixed point erratum, model audit and Lean audit (Remarks `rem:cd7erratum`, `rem:cd7lean`)

The scripts `sweep_correct.py`, `verify_arith.cpp`, `filter_allocs.cpp` and
`build_full.py` in `research/counterexample-construction-7/scripts/`, together
with `lib/`, encode the corrected reflection clauses and the exact audits. The
Lean file `T36Audit.lean` of the $t=36$ closure arithmetic is in the
`.ultramath/smxzjopzd/m3/` package published with this version.
