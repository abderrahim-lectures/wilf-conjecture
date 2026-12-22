# m7 (d8): Boolean truncation defect — Lean 4 archive and exact proof

Swarm `smxyigmus`, member `m7`, direction `d8`.

## What is proved/checked

Definitions (exact integers):
`B_q^(k)(n)=(q-k)(n^2-C(n+k-1,k))`, `B_q(n)=min_k B_q^(k)(n)`,
`Phi_q=n^2-C(n+q-2,q-1)`, `Delta_q=Phi_q-B_q`,
`Slack_q=Delta_q-Delta_{q-1}`,
`F_q^(k)=q C(n+k-2,k)-(n-1)C(n+k-2,k-1)-C(n+q-3,q-1)`,
`M_noB_q=-(n-1)n-C(n+q-3,q-1)`.

1. **Large `n` (all `q>=5`).**  For `q>=5` and `n>=q+1`,
   `max(max_k F_q^(k)(n), M_noB_q(n)) = 0 = Slack_q(n)`.
   Proved in `proof_truncation_theorem.md` (Theorem A) and kernel-checked
   in Lean without `native_decide` (`large_n_equality`, `large_n_holds`).
2. **`q=4` refutation.**  For `q=4` and every `n>=2`,
   `Slack_4(n)=-n(n-1)/2<0` while `max_k F_4^(k)(n)>=0`, so the
   unqualified “holds for all `n>=q+1`” statement is false at `q=4`
   (the existing `q<=60` record omitted this qualification).  Proved in
   the paper proof; finite witness/range checked in Lean (`q4_fails_2_65`)
   and Python.
3. **Middle interval (all `q>=17`).**  For `q>=17` and
   `ceil((q+2)/2) <= n <= q-2` (i.e. `(q+3)/2 <= n <= q-2`),
   `max(maxF, M_noB) = F_q^(q-2) = Slack_q(n) > 0`.
   Proved in `proof_truncation_theorem.md` (Theorem B) and kernel-checked
   in Lean (`middle_interval_equality`, `middle_interval_holds`).
   Finite `8<=q<=16` is checked by `native_decide` (`interval_8_16`);
   the only exceptions for `q<8` are `(q,n)=(6,4),(7,5)`.
4. **Boundary failures.**  `n=q-1` and `n=q` fail for all `q>=17`
   (paper proof, Section 5), and for `5<=q<=60` by exact native table
   (`boundary_5_60`).  At `n=q-1`, `maxF = S > S-n^2 = Slack`;
   at `n=q`, `Slack=0<maxF=F_q^(q-2)`.
5. **Exact `q<=60` table.**  The complete hold set
   `{(q,n):4<=q<=60, 2<=n<=q+5, max(maxF,M_noB)<=Slack}` is reproduced
   by `verify_truncation_theory.py` and independently kernel-checked
   against a literal table in Lean (`full_table_4_60`).
   Small counterexamples: `(17,3):64>52`, `(18,4):375>354`.

**Remaining open (not claimed).**  For `q>60`, the small-`n` range
`2<=n<ceil((q+2)/2)` is not covered by the theorems above; only the
exact `q<=60` table and the analytic large-`n`/interval/boundary ranges
are proved.

## Files

* `proof_truncation_theorem.md` — complete human-readable proofs of
  Theorems A, B, boundary failures, and the `q=4` refutation.
* `verify_truncation_theory.py` — exact Python integer verifier
  (`python3 verify_truncation_theory.py 80`).
* `lean/BoolTruncationArchive.lean` — Lean 4 definitions, analytic
  proofs (`large_n_equality`, `middle_interval_equality`, etc.) and
  native-checked finite table (`full_table_4_60`, `interval_8_16`,
  `boundary_5_60`, `q4_fails_2_65`).
* `lean/CheckAxioms.lean` — prints axiom dependencies.
* `certificate.json` — machine-readable claim list, axiom notes, and
  hashes.
* `logs_verify_80.txt`, `logs_lean_build.txt`, `logs_lean_axioms.txt` —
  saved run output.
* `run_all.sh` — one reproduction command.
* `SHA256SUMS.txt` — file hashes.

## Reproduction

```
bash run_all.sh
```

This runs the exact Python verifier, elaborates the Lean file, checks
axioms (`large_n_equality`, `middle_interval_equality`, `Bq_mid`,
`Slack_mid`, `maxF_mid` depend only on
`[propext, Classical.choice, Quot.sound]`; `full_table_4_60` uses the
standard `native_decide` trust primitive), and checks SHA-256 sums.
