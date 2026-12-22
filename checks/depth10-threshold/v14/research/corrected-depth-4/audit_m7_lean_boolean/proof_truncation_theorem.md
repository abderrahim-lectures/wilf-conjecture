# Boolean truncation defect: analytic theorems and exact table

**Author.** m7 (swarm `smxyigmus`, direction d8).
**Status.** Complete proofs below for the large-`n` theorem (`q >= 5`,
`n >= q+1`), the whole middle interval (`q >= 17`,
`ceil((q+2)/2) <= n <= q-2`), the boundary failures at `n = q-1, q`
(`q >= 17`), and the `q = 4` refutation for every `n >= 2`.  The remaining
finite range `q <= 60` (including sporadic small `n`) is certified by exact
integer computation in `verify_truncation_theory.py`, with the key finite
pieces also kernel-checked in Lean (`lean/BoolTruncationArchive.lean`).
All arithmetic in assertions is Python `int` / `math.comb` or Lean `Int`;
no floating point is used.

## 0. Definitions

For integers `q >= 2`, `n >= 1`:

```
B_q^(k)(n) = (q-k) * (n^2 - C(n+k-1,k)),      1 <= k <= q,
B_q(n)     = min_{1<=k<=q} B_q^(k)(n),
Phi_q(n)   = n^2 - C(n+q-2,q-1) = B_q^(q-1)(n),
Delta_q(n) = Phi_q(n) - B_q(n),
Slack_q(n) = Delta_q(n) - Delta_{q-1}(n),
F_q^(k)(n) = q*C(n+k-2,k) - (n-1)*C(n+k-2,k-1) - C(n+q-3,q-1),
             2 <= k <= q,
M_noB_q(n) = -(n-1)*n - C(n+q-3,q-1).
```

Here `C(a,b) = binom(a,b)` and `C(a,b)=0` if `b<0` or `b>a`; all indices
below lie in range.  The target inequality is

```
max( max_{2<=k<=q} F_q^(k)(n), M_noB_q(n) )  <=  Slack_q(n).        (0.1)
```

## 1. Simplification of `F`

**Lemma 1.** For `n >= 2` and `2 <= k <= q`,

```
F_q^(k)(n) = (q-k) * C(n+k-2,k) - C(n+q-3,q-1).                    (1.1)
```

In particular `F_q^(q)(n) = -C(n+q-3,q-1) < 0` and
`F_q^(q-1)(n) = 0`.

*Proof.* Put `N=n+k-2`.  Since
`C(N,k)/C(N,k-1) = (N-k+1)/k = (n-1)/k`, we have
`(n-1) C(N,k-1) = k C(N,k)`.  Hence
`q C(N,k) - (n-1) C(N,k-1) = (q-k) C(N,k)`.  ∎

## 2. Binomial lemmas

**Lemma 2a.** Let `q >= 5`, `ceil(q/2) <= n <= q-1`.  Then

```
C(n+q-3, q-2) >= n^2.                                              (2a)
```

*Proof.* Put `N=n+q-3`.  Then `N-(q-2)=n-1`, so
`C(N,q-2)=C(N,n-1)`.  Also `n >= 3`.
If `n=3`, then `N=q` and `C(q,2)=q(q-1)/2 >= 10 >= 9 = n^2` (since `q>=5`).
If `n >= 4`, then `3 <= n-1 <= N/2` (the last from `n <= q-1`), so
`C(N,n-1) >= C(N,3)`.  Since `q >= 5`, `N >= n+2`, so `C(N,3) >= C(n+2,3)`.
Finally
`C(n+2,3) - n^2 = n(n-1)(n-2)/6 >= 0`.  ∎

**Lemma 2b.** Let `q >= 16`, `n >= 10`, `ceil(q/2) <= n <= q-1`.  Then

```
S := C(n+q-3,q-2) - C(n+q-3,q-1) >= n^2.                           (2b)
```

*Proof.* Put `N=n+q-3`.  Since
`C(N,q-1)/C(N,q-2) = (N-q+2)/(q-1) = (n-1)/(q-1)`,

```
S = C(N,q-2) * (q-n)/(q-1) = C(N,n-1) * (q-n)/(q-1).               (2b')
```

For fixed `n`, `q -> (q-n)/(q-1)` is increasing.  Since `n <= q-1` and
`ceil(q/2) <= n`, the allowed `q` satisfy `max(16,n+1) <= q <= 2n`.
Also `4 <= n-1 <= N/2`, `N >= n+2`, hence
`C(N,n-1) >= C(N,4) >= C(n+2,4)`; similarly `C(N,n-1) >= C(n+2,5)`.

*Case `10 <= n <= 14`.*  Then `q >= 16`, so
`S >= C(n+2,4)*(16-n)/15`; the five exact integers
`C(n+2,4)*(16-n)` are `2970, 3575, 4004, 4095, 3640`, all at least
`15 n^2 = 1500,1815,2160,2535,2940`.

*Case `n >= 15`.*  Then `q >= n+1`, so `(q-n)/(q-1) >= 1/n` and
`S >= C(n+2,5)/n`.  We prove `C(n+2,5) >= n^3` for `n >= 15`: at
`n=15`, `C(17,5)=6188 >= 3375`; the difference
`C(n+3,5)-C(n+2,5) = C(n+2,4)` exceeds
`(n+1)^3-n^3 = 3n^2+3n+1` for `n >= 15`.  Hence `S >= n^2`.  ∎

**Lemma 2c.** Let `q >= 5`, `n >= ceil(q/2)` and `1 <= k <= q-3`.
Then

```
2*C(n+q-3,q-2) >= (q-k)*C(n+k-1,k).                                (2c)
```

*Proof.*  Define for `1 <= k <= q-3`

```
R_k = 2*C(n+q-3,q-2) / ( (q-k)*C(n+k-1,k) ) > 0.
```

Base `k=q-3`: using `C(N+1,r)/C(N,r-1)=(N+1)/r` with `N=n+q-4`,
`r=q-2`,

```
R_{q-3} = 2(n+q-3) / (3(q-2)) >= 1   <=>   2n >= q,
```

which holds.

Step from `k` to `k-1` (`1 <= k <= q-3`):

```
R_{k-1}/R_k = (q-k)/(q-k+1) * C(n+k-1,k)/C(n+k-2,k-1)
            = (q-k)(n+k-1) / ((q-k+1)k).
```

Using `n >= q/2`,

```
(q-k)(n+k-1) - k(q-k+1)
  >= (q-k)(q/2+k-1) - k(q-k+1)
   = (q-k)(q/2-1) - k.
```

The right side is decreasing in `k` (coefficient `-q/2` of `k`), and at
`k=q-3` equals `3(q/2-1)-(q-3) = q/2 >= 0`.  Hence `R_{k-1} >= R_k`
for all `1 <= k <= q-3`, so `R_k >= R_{q-3} >= 1`, proving (2c).  ∎

## 3. The large-`n` theorem

**Lemma 3 (B=Phi).** Let `q >= 4` and `n >= q`.  Then

```
B_q(n) = Phi_q(n) = n^2 - C(n+q-2,q-1).                            (3.1)
```

*Proof.*  The term `k=q-1` gives `B_q(n) <= Phi_q(n)`.
For `1 <= k <= q-1` let

```
G_k = C(n+q-2,q-1) / C(n+k-1,k) > 0.
```

`G_{q-1}=1`.  For `2 <= k <= q-1`,

```
G_{k-1} = G_k * (n+k-1)/k >= G_k * (q+k-1)/k.
```

If `G_k >= q-k`, then

```
G_{k-1} >= (q-k)(q+k-1)/k >= q-k+1,
```

because `(q-k)(q+k-1) - k(q-k+1) = q(q-1-k) >= 0`.  Backward induction
gives `G_k >= q-k` for all `1 <= k <= q-1`, hence
`C(n+q-2,q-1) >= (q-k) C(n+k-1,k)`.  Therefore

```
B_q^(k)(n) = (q-k)n^2 - (q-k)C(n+k-1,k)
           >= (q-k)n^2 - C(n+q-2,q-1)
            = Phi_q(n) + (q-k-1)n^2 >= Phi_q(n).
```

For `k=q`, `B_q^(q)(n)=0`, and `Phi_q(n) <= 0` because
`C(n+q-2,q-1) >= n^2` (using `q-1 >= 3`, `q-1 <= (n+q-2)/2` and
`n >= q`, as in Lemma 2a: `C(n+q-2,q-1) >= C(n+q-2,3) >= C(n+2,3) >= n^2`).
Thus `B_q(n)=Phi_q(n)`.  ∎

**Theorem A.** For every `q >= 5` and every `n >= q+1`, equality holds
in (0.1):

```
max( max_k F_q^(k)(n), M_noB_q(n) ) = 0 = Slack_q(n).
```

*Proof.*  Lemma 3 applied to `q` and to `q-1` (both `>=4`, and
`n >= q+1 >= q-1`) gives `Delta_q(n)=Delta_{q-1}(n)=0`, hence
`Slack_q(n)=0`.

For `2 <= k <= q-1` put

```
H_k = C(n+q-3,q-1) / ((q-k) C(n+k-2,k)) > 0.
```

`H_{q-1}=1`.  For `2 <= k <= q-1`,

```
H_{k-1}/H_k = (q-k)(n+k-2) / ((q-k+1)k)
            >= (q-k)(q+k-1) / ((q-k+1)k) >= 1.
```

Thus `H_k >= 1`, i.e. `C(n+q-3,q-1) >= (q-k) C(n+k-2,k)`.  By Lemma 1,
`F_q^(k)(n) <= 0`; and `F_q^(q-1)(n)=0`, `F_q^(q)(n) = -C(...) < 0`.
So `max_k F_q^(k)(n) = 0`.  Finally
`M_noB_q(n) = -(n-1)n - C(n+q-3,q-1) < 0`.  ∎

**Refutation at `q=4`.**  For `q=4` and every `n >= 2`,
`B_4(n)=Phi_4(n)` (check `k=1,2,4`: each `B_4^(k)(n) >= Phi_4(n)`),
while `B_3(n)=0` and `Phi_3(n)=n(n-1)/2`.  Hence
`Slack_4(n) = -n(n-1)/2 < 0`.  Since `F_4^(3)(n)=0`, the left side of
(0.1) is at least `0 > Slack_4(n)`.  So the unqualified statement
"`max_k F_q^(k) <= Slack_q` for all `n >= q+1`" is false at `q=4`
(and only there).  ∎

## 4. The middle interval

**Lemma 4 (attainment of `B_q`).**  Let `q >= 16`, `n >= 10`,
`ceil(q/2) <= n <= q-1`.  Then

```
B_q(n) = B_q^(q-2)(n) = 2*( n^2 - C(n+q-3,q-2) ).                  (4.1)
```

*Proof.*  Let `M=n+q-3`.  Compare `B_q^(k)` with `B_q^(q-2)`.

* `k=q-2`: equality.
* `k=q`: `B_q^(q)=0 >= B_q^(q-2)` by Lemma 2a (`C(M,q-2) >= n^2`).
* `k=q-1`: `B_q^(q-1)=Phi_q`; using
  `C(n+q-2,q-1)=C(M,q-1)+C(M,q-2)`,

  ```
  Phi_q - B_q^(q-2) = -n^2 + C(M,q-2)-C(M,q-1) = S - n^2 >= 0
  ```

  by Lemma 2b.
* `1 <= k <= q-3`: by Lemma 2c,
  `(q-k) C(n+k-1,k) <= 2 C(M,q-2)`, hence

  ```
  B_q^(k) = (q-k)n^2 - (q-k)C(n+k-1,k)
          >= (q-k)n^2 - 2C(M,q-2)
           = B_q^(q-2) + (q-k-2)n^2 >= B_q^(q-2).
  ```

∎

**Theorem B (middle interval).**  Let `q >= 17` and
`ceil((q+2)/2) <= n <= q-2`.  Then

```
max( max_k F_q^(k)(n), M_noB_q(n) ) = F_q^(q-2)(n) = Slack_q(n) > 0.
```

In particular (0.1) holds with equality.

*Proof.*  Put `M=n+q-3`.  Notice `n >= 10` and
`n >= ceil(q/2)`, `n <= q-2 < q-1`.

*Step 1 (`B_q`).*  Lemma 4 applies to `(q,n)`:
`B_q(n)=2(n^2-C(M,q-2))`.

*Step 2 (`B_{q-1}`).*  Lemma 4 applies to `(q-1,n)` because `q-1 >= 16`,
`ceil((q-1)/2) <= n` and `n <= q-2 = (q-1)-1`:
`B_{q-1}(n)=2(n^2-C(n+q-4,q-3))`.

*Step 3 (`Slack`).*  With `M=n+q-3` and `M'=n+q-4`,

```
Delta_q = Phi_q - B_q = -n^2 + C(M,q-2) - C(M,q-1),
Delta_{q-1} = -n^2 + C(M',q-3) - C(M',q-2).
```

Using Pascal's identity
`C(M,q-2)=C(M',q-3)+C(M',q-2)` and
`C(M,q-1)=C(M',q-2)+C(M',q-1)`, we get

```
Delta_q = -n^2 + C(M',q-3) - C(M',q-1),
Slack_q = Delta_q - Delta_{q-1}
        = C(M',q-2) - C(M',q-1).                                  (4.2)
```

On the other hand, by Lemma 1 and Pascal,

```
F_q^(q-2)(n) = 2 C(M',q-2) - C(M,q-1)
             = C(M',q-2) - C(M',q-1) = Slack_q(n).               (4.3)
```

The right side is positive because
`C(M',q-1)/C(M',q-2) = (n-2)/(q-1) < 1` (indeed `n <= q-2 < q+1`).

*Step 4 (`max_k F`).*  Write
`h_k = (q-k) C(n+k-2,k)` for `2 <= k <= q-1`, `h_q=0`.  By Lemma 1,
`F_q^(k)(n) = h_k - C(M,q-1)`.  For `2 <= k <= q-3`, put
`t=q-k-1 >= 2`.  Then

```
h_{k+1}/h_k = (q-k-1)(n+k-1)/((q-k)(k+1)) >= 1
  <=> (q-k-1)(n+k-1) - (q-k)(k+1) >= 0
  <=> t(n-1) - q >= 0.
```

Since `n >= ceil((q+2)/2) >= q/2+1` and `t >= 2`,
`t(n-1) >= t q/2 >= q`.  Hence `h_2 <= h_3 <= ... <= h_{q-2}`.
Next,

```
h_{q-1} = C(M,q-1),    h_{q-2} = 2 C(M',q-2),
h_{q-1}/h_{q-2} = (n+q-3)/(2(q-1)) <= 1
```

because `n <= q-2 < q+1`; and `h_q=0 <= h_{q-2}`.  Also
`h_{q-2} > h_{q-1}` (strict, `n<q+1`), so `h_{q-2} > C(M,q-1)`
and `F_q^(q-2)(n)>0`.  Therefore `max_{2<=k<=q} F_q^(k)(n) =
F_q^(q-2)(n) = Slack_q(n)`.

Finally `M_noB_q(n) = -(n-1)n - C(M,q-1) < 0 < Slack_q(n)`.  This proves
the theorem.  ∎

## 5. Boundary `n = q-1` and `n = q` (q >= 17)

Let `q >= 17`.

* **`n=q-1`.**  Lemma 4 applies to `(q,n)` (with `n>=10`), so
  `B_q(n)=2(n^2-C(M,q-2))`, `Delta_q=S-n^2` with
  `S=C(M,q-2)-C(M,q-1)`, `M=2q-4`.  Lemma 3 applies to `q-1` at
  `n=q-1=q-1` (`n>=q'`), so `B_{q-1}=Phi_{q-1}`, `Delta_{q-1}=0`;
  hence `Slack_q = Delta_q = S-n^2`.  The monotonicity argument of
  Theorem B still gives `max_k F = F_q^(q-2)`.  Since `n=q-1` makes
  `M'=n+q-4=2q-5` satisfy `q-2+q-3=2q-5`, symmetry
  `C(M',q-2)=C(M',q-3)` gives

  ```
  F_q^(q-2) = C(M',q-2)-C(M',q-1)
            = C(M',q-3)-C(M',q-1) = S.
  ```

  Thus `max_k F = S > S - n^2 = Slack_q`; (0.1) fails.

* **`n=q`.**  Lemma 3 applies to `q` and `q-1`, so
  `Delta_q=Delta_{q-1}=0`, `Slack_q=0`.  The same monotonicity gives
  `h_{q-2}>h_{q-1}=C(M,q-1)` (since `n=q<q+1`), so
  `max_k F = F_q^(q-2)>0 > Slack_q`; (0.1) fails.

## 6. Exact finite range

`verify_truncation_theory.py` evaluates (0.1) and all supporting
identities in exact integers.  With argument `80` it is `PASS` for:

* Lemma 1 identity for `4 <= q <= 60`, `2 <= n <= q+5`;
* Theorem A for `5 <= q <= 80`, `q+1 <= n <= q+25`;
* `q=4` failure for `2 <= n <= 65` with `Slack_4=-n(n-1)/2`;
* Theorem B for all `8 <= q <= 80`, `ceil((q+2)/2) <= n <= q-2`
  (the analytic proof above covers `q >= 17`; `8 <= q <= 16` is finite);
* the exact `q <= 60` hold table for `2 <= n <= q+5`; interval
  property for `17 <= q <= 60`; failures at `n=q-1,q`; the counterexamples
  `(17,3)` (`64>52`) and `(18,4)` (`375>354`);
* the only failures of (0.1) inside `ceil((q+2)/2) <= n <= q-2` for
  `q<8` are `(q,n)=(6,4),(7,5)`.

Sporadic small-`n` holds for `4<=q<=30` are printed by the verifier
(e.g. `q=12: [5]`, `q=17: [7]`, `q=20: [6,8,9]`); the complete exact
table is regenerated by every run.

**Remaining open for `q>60`.**  Only the small-`n` range
`2 <= n < ceil((q+2)/2)` remains outside the theorems above; its exact
threshold/asymptotic behaviour is the subject of the other directions,
not claimed here.

## 7. Lean 4 kernel-checked development

`lean/BoolTruncationArchive.lean` defines all functions above as
computable exact-integer Lean functions and proves, without `sorry` or
extra axioms (only `propext`, `Classical.choice`, `Quot.sound`; see
`lean/CheckAxioms.lean` and `logs_lean_axioms.txt`):

* `large_n_equality` / `large_n_holds`: Theorem A for all `q >= 5`,
  `n >= q+1` (in fact `maxF = 0`, `Slack = 0`).
* `Bq_mid`, `Slack_mid`, `maxF_mid`, `middle_interval_equality` /
  `middle_interval_holds`: Theorem B for all `q >= 17`,
  `(q+3)/2 = ceil((q+2)/2) <= n <= q-2`, with equality
  `maxF = Slack = F_q^(q-2) > 0`.
* `full_table_4_60`: the complete exact hold table for `4 <= q <= 60`,
  `2 <= n <= q+5`, checked by `native_decide` (trust primitive
  `Lean.ofReduceBool`, recorded in `CheckAxioms.lean`).
* `interval_8_16` (finite middle interval for `8 <= q <= 16`),
  `boundary_5_60` (failure at `n=q-1,q` for `5 <= q <= 60`), and
  `q4_fails_2_65` (failure at `q=4`, `2 <= n <= 65`).

The analytic proofs of `Bq_mid` and the middle-interval binomial lemmas
follow the argument in Sections 2--4 above.  The finite table is
independent of the Python computation and is re-checked by Lean's
kernel/native evaluator.

## 8. Reproduction

```
python3 verify_truncation_theory.py 80
```

For the Lean kernel-checked part see `lean/BoolTruncationArchive.lean`
and the commands in `README.md` (`bash run_all.sh` runs both).

