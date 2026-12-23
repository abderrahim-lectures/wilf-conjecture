# Counterexample obstructions v10 checkers

Exact checkers for the sparse layer $t=35$ and the $q=9$ pre-SAT filter of Paper 21 v10. Commands run from this directory (`checks/counterexample-obstructions/v10/`).

## Sparse layer $t=35$ (Theorem `thm:sparse3q35`, Lemmas `lem:t35order3`--`lem:t35oddset`)

```sh
bash .ultramath/smxz9scs6/m5/run_all.sh
```

It compiles three exact C++ scanners, re-runs all branch scans for $t=35$, and runs `verify_all.py`. It prints `ALL m5 d6 t=35 CHECKS PASSED; summary written to ...` in about 5.5 s. The run creates `bin/` and `certs/raw/`; these outputs are not committed. The Lean audit files `T35Audit.lean` and `CheckT35.lean` are in `.ultramath/smxz9scs6/m6/`; `T35Audit.lean` is also in `lean-omm/NumericalSemigroup/T35Audit.lean`.

## $q=9$, $\Delta=43$ capacity and reflection filter (Lemma `lem:pq9filter43`)

```sh
bash .ultramath/smxz9scs6/m1/run_all.sh
```

It recompiles `filter_scan` and `verify_arith`, rebuilds `work/alive_input.tsv`, re-runs the scan on 152,280 calls and runs the exact verifier. It prints `ALL FILTER VERIFIER CHECKS PASSED` in about 17 s after compilation. The pysat-dependent $q=9$ Kunz enumeration is skipped when pysat is not installed. The script uses the earlier $q=9$ package through the symlink `.ultramath/smxym6ggh` and `v9/.ultramath/smxym6ggh/m2/work/delta43_afterAK.pkl`.

## Exact partition counts for $\Delta=43$ and $\Delta=44$

```sh
python3 .ultramath/smxz9scs6/m3/check_partition_count.py
python3 .ultramath/smxz9scs6/m2/scripts/check_delta44_partition_count.py
```

They print `PARTITION COUNT DP PASS: 14012 total - 4 top-heavy-inadmissible = 14008` and `PASS partition DP: partitions(44,parts<=8)=15765; kept(4<=h<=41)=15761; excluded=[(42, 2), (43, 1), (44, 1)]`.

## $\Delta=44$ pre-SAT census and filter (Lemma `lem:pq9filter44`)

```sh
cd .ultramath/smxz9scs6/m2
bash run_quick.sh
```

`run_quick.sh` checks the partition DP, extensions, sample and regional sample, about 8--12 minutes. `run_all.sh` additionally re-derives all 901,722 pre-SAT statuses, about 20--25 minutes.

## Ground-truth audit of the $\Delta=43$ census

```sh
cd .ultramath/smxz9scs6/m3
python3 verify_delta43_groundtruth.py
```

This re-enumerates partitions, hits and $B/K/A/R$ statuses from the definitions and checks the saved summary files. It needs the earlier package at `v9/.ultramath/smxym6ggh/m2` and its `work/delta43_afterAK.pkl`.

The exact CNF sweep of the 46,898 survivors at $\Delta=43$ is unfinished. No complete certificate for that sweep is published, and no closure of $\Delta=43$ is claimed. The `research/counterexample-construction-6/verification/` directory holds the partial shard logs and the $t=35$ summaries.

The top-level `SHA256SUMS` covers every published file in this directory.
