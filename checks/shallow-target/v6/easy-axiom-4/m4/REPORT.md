# Member m4 report — swarm `smxyihfw5` (Easy-axiom IV), direction d2

**Direction.** Node 1 (`conj_deficit_rho_free_inequality`): combinatorial
strengthening of the witness-pair counting bound in terms of `D_q`, `e` and
`q`, and consequences for the open regime `e < s`.

**Proved outcome.**  For every proper numerical semigroup with `q >= 4` and
`s = m-e >= 2`:

1. **Lemma (improved threshold-pair bound).**
   `8 (q-1) s <= (2 D_q + 1)^2`.
2. **Theorem (new rational quadratic range).**
   `8 (q-1) s e^2 > (2 s q + e - 2)^2  ==>  e D_q >= s q`.
3. **Corollary A (clean range, strictly containing the old quadratic range).**
   `e^2 >= s (q-1)  ==>  e D_q >= s q`.
   This replaces the Easy-axiom III sufficient condition
   `e^2 >= s (2q+3)` by `e^2 >= s (q-1)`.
4. **Corollary B (strict form on the subrange `e^2 >= s q`).**
   `e^2 >= s q  ==>  e D_q > s q`.
5. **Equality restriction.**  If `q >= 4`, `s >= 2` and `e D_q = s q`,
   then `e^2 < s q`.  (In particular any residual trichotomy case (iii)
   equality `e > 2, s > e` satisfies `e^2 < s q`.)

All proofs use exact integer/rational arithmetic; no floating point occurs
in any assertion, certificate or verifier.  Files are in this member
directory (intended for `research/easy-axiom-4/m4/`).

---

## 1. Notation and witness pairs

Let `S != N` be a proper numerical semigroup, `m` its multiplicity, `c` its
conductor, `q = ceil(c/m)`, `rho = q m - c` (`0 <= rho <= m-2`),
`w_r = k_r m + r` (`1 <= r <= m-1`) the Apéry elements (`k_r >= 1`),
`q = max_r k_r`, and
```
delta_r := q - k_r >= 0,      D_q := sum_{r=1}^{m-1} delta_r = Delta + rho.
```
Let
```
R := { r in {1,...,m-1} : exists a,b in {1,...,m-1}, w_r = w_a + w_b }.
```
Then `|R| = s = m - e`.  Indeed, the non-decomposable nonzero Apéry
elements are exactly the minimal generators of `S` different from `m`
(there are `e-1` of them), and there are `m-1` nonzero Apéry elements.

**Lemma 1 (witness pairs).** If `r in R`, `w_r = w_a + w_b` with
`a,b in {1,...,m-1}`, and `a+b = r + eps m`, `eps in {0,1}`, then
```
k_r = k_a + k_b + eps,        delta_a + delta_b = q + delta_r + eps >= q.
```

*Proof.* Write `w_r = u+v` with `u,v in S\{0}`.  By Apéry division,
`u = w_a + alpha m`, `v = w_b + beta m` with `a,b in {0,...,m-1}`,
`alpha,beta >= 0`.  If `a=0`, then `u=alpha m >= m` and `v=w_r-u<w_r`
has residue `r`, contradicting the minimality of `w_r` in its residue
class; hence `a,b != 0`.  Then `w_a+w_b in S` has residue `r`, so
`w_r <= w_a+w_b <= u+v = w_r`.  Thus equality holds, `alpha=beta=0`, and
`w_r=w_a+w_b`.  Comparing `w_a+w_b=(k_a+k_b+eps)m+r` gives
`k_r=k_a+k_b+eps`; substituting `k_x=q-delta_x` gives
`delta_a+delta_b=q+delta_r+eps`. ∎

For each `r in R` choose one witness pair `{a_r,b_r}`.  Since the unordered
pair determines `a_r+b_r mod m = r`, the `s` chosen unordered pairs are
pairwise distinct, and each satisfies `delta_a+delta_b >= q`.

---

## 2. Improved pair-counting lemma

**Lemma 2.** Let `q >= 2`, `D = sum_{x=1}^{m-1} delta_x`, and let `delta_x`
be nonnegative integers.  Assume `s` distinct unordered pairs (loops
allowed) from `{1,...,m-1}` satisfy `delta_a + delta_b >= q` for each pair.
Then
```
8 (q-1) s <= (2 D + 1)^2.
```

*Proof.* Set
```
H = { x : delta_x >= q/2 },        h = |H|,
L = { x : 0 < delta_x < q/2 }.
```
A pair with neither endpoint in `H` cannot satisfy `delta_a+delta_b >= q`:
if one endpoint has weight `0`, the other has weight `<= q-1`; if both lie
in `L`, their sum is `< q`.  Hence every pair meets `H`.  At most
`h(h+1)/2` pairs lie completely inside `H` (loops included), and at most
`h|L|` pairs have one endpoint in `H` and one in `L`.  Thus
```
s <= h(h+1)/2 + h|L|.
```
Now `sum_{x in H} delta_x >= h q/2`, and every `x in L` has integer
weight `>= 1`, so `|L| <= sum_{x in L} delta_x <= D - h q/2`.  Therefore
```
s <= f(h) := h(h+1)/2 + h(D - h q/2)
          = -((q-1)/2) h^2 + (D + 1/2) h.
```
As a concave quadratic in real `h`, `f` is maximized at
`h = (D+1/2)/(q-1)`, where
```
f(h) = (D+1/2)^2 / (2(q-1)) = (2D+1)^2 / (8(q-1)).
```
Hence `8(q-1)s <= (2D+1)^2`. ∎

Compared with Easy-axiom III's `s <= 2D^2/q + 2D^2/q^2 + D/q`, this
removes the lossy `2D^2/q` term by bounding `sum_{x in H} delta_x` below.

---

## 3. New analytic range for node 1

Node 1 is `e D_q >= s q`, equivalently `W(S) + (e-1) rho >= 0`.

**Theorem 3 (rational criterion).** Let `q >= 4`, `s = m-e >= 2`.  If
```
8 (q-1) s e^2 > (2 s q + e - 2)^2,
```
then `e D_q >= s q`.

*Proof.* Suppose `e D_q < s q`.  Since `D_q` and `sq` are integers,
`e D_q <= s q - 1`, hence
```
2 D_q + 1 <= 2(sq-1)/e + 1 = (2 s q + e - 2)/e.
```
By Lemma 2, `8(q-1)s <= (2D_q+1)^2`.  Multiplying by `e^2 > 0`:
```
8(q-1) s e^2 <= (2D_q+1)^2 e^2 <= (2 s q + e - 2)^2,
```
contradiction. ∎

**Corollary A (clean range).** Let `q >= 4`, `s >= 2`.  If
`e^2 >= s (q-1)`, then `e D_q >= s q`.

*Proof.* Put `R = s(q-1)`.  Then `R >= 6`, and `e^2 >= R` gives `e >= 3`.
Also
```
2 s q = 2R + 2s = 2R + 2R/(q-1) = 2 R q/(q-1).
```
Define `lambda = R/e^2 in (0,1]` and `delta = (e-2)/e^2 >= 0`.  Then
`2sq + e - 2 = e^2 (2 lambda q/(q-1) + delta)`.  Put
`A = 2 lambda q/(q-1)`.  We bound:
* `q/(q-1) <= 4/3` (as `q >= 4`), so
  `A^2 <= 4 lambda^2 * (16/9) <= (64/9) lambda` (using `lambda <= 1`).
* `delta <= 1/8` (equivalent to `e^2 >= 8(e-2)`, i.e. `(e-4)^2 >= 0`),
  and `A <= (8/3) lambda`, so
  `2 A delta <= 2 * (8/3) lambda * (1/8) = (6/9) lambda`.
* `delta^2 < (2/9) lambda`: indeed `9(e-2)^2 < 9e^2 < 12e^2 <= 2 R e^2`
  because `e >= 3` and `R >= 6`; dividing by `9e^4` gives
  `delta^2 < 2R/(9e^2) = (2/9) lambda`.

Adding:
```
(A + delta)^2 = A^2 + 2A delta + delta^2
              < (64/9 + 6/9 + 2/9) lambda = 8 lambda.
```
Equivalently `(2sq+e-2)^2 < 8(q-1)s e^2`.  Theorem 3 gives
`e D_q >= s q`. ∎

**Corollary B (strict subrange).**  If `q >= 4`, `s >= 2` and
`e^2 >= s q`, then `e D_q > s q`.

*Proof.* First, `sq >= 8` gives `e >= 3`; moreover `sq <= e^2` and
`e <= e^2/3`.  Hence
```
(2sq+e)^2 = 4(sq)^2 + 4sqe + e^2
          <= 4sq e^2 + (4/3) sq e^2 + e^2
           = e^2 ((16/3)sq + 1).
```
Now `(16/3)sq + 1 < 8(q-1)s`: dividing by `s > 0` this is
`(16/3)q + 1/s < 8(q-1)`, and `s >= 2` makes the left side at most
`(16/3)q + 1/2`, while
```
8(q-1) - (16/3)q - 1/2 = (16q-51)/6 >= 13/6 > 0   (q >= 4).
```
Thus `(2sq+e)^2 < 8(q-1) s e^2`.  Therefore the rational criterion holds
(since `(2sq+e-2)^2 < (2sq+e)^2`), so `e D_q >= s q` by Theorem 3.

If `e D_q = s q`, then `2D_q+1 = (2sq+e)/e`, and Lemma 2 gives
`(2sq+e)^2 = (2D_q+1)^2 e^2 >= 8(q-1) s e^2`, contradicting the strict
inequality above.  Hence `e D_q > s q`. ∎

**Equality restriction.**  If `q >= 4`, `s >= 2` and `e D_q = s q`, then
Corollary B gives `e^2 < s q`.  Consequently, in the residual trichotomy
case (iii) with `q >= 4` (`e > 2`, `s > e`, `D_q = sq/e > q`,
`W = -(e-1)rho`), every equality must satisfy `e^2 < s q`.  (No counterexample or classification is
claimed beyond this restriction.)

**Comparison.**  For all `q >= 4`, `s(q-1) < s(2q+3)`, so Corollary A
strictly contains the Easy-axiom III quadratic range `e^2 >= s(2q+3)`.
For `q <= 3`, node 1 already holds because Wilf's conjecture is known for
depth at most 3 (Eliahou 2018) and `W >= 0 => node 1`.

---

## 4. Explicit new-range witnesses (exact)

Two valid Kunz vectors `k=(k_1,...,k_{m-1})` (with `k_0=0`) lying in the
new range and outside the old `e^2 >= s(2q+3)` range:

1. `m=11`, `k=(3,3,3,4,1,4,1,4,2,2)`:
```
q=4, rho=2, c=42, ell=15, W=33, e=5, s=6, D_q=13,
e D_q - s q = 41,
e^2 = 25 >= 18 = s(q-1),    e^2 = 25 < 66 = s(2q+3).
```
2. `m=13`, `k=(1,2,3,3,4,2,3,1,2,3,4,3)`:
```
q=4, rho=1, c=51, ell=20, W=69, e=6, s=7, D_q=17,
e D_q - s q = 74,
e^2 = 36 >= 21 = s(q-1),    e^2 = 36 < 77 = s(2q+3).
```
Both satisfy Lemma 2, the rational criterion, Corollary A and the exact
identities `eD_q-sq = W+(e-1)rho` and `D_q = ell-q+rho`; they are checked
with exact integer arithmetic in `verify.py`.

---

## 5. Exact verification package

Files in this directory:

* `verify.cpp` — exhaustive Kunz-box verifier (64-bit integers only).
* `verify.py` — exact Python verifier for the witnesses and exact-rational
  sanity checks; writes `certificate.json`.
* `run_all.sh` — single reproduction command.
* `box_verify.out`, `run_all.out` — saved outputs.
* `certificate.json` — witness certificate.

Reproduce with:
```sh
bash run_all.sh
```

Key outputs:
```
WITNESS m=11: {'m': 11, 'q': 4, 'rho': 2, 'c': 42, 'ell': 15, 'W': 33,
               'e': 5, 's': 6, 'D': 13, 'slack': 41}
WITNESS m=13: {'m': 13, 'q': 4, 'rho': 1, 'c': 51, 'ell': 20, 'W': 69,
               'e': 6, 's': 7, 'D': 17, 'slack': 74}
grid_sanity_cases = 4212
PYTHON VERIFY OK

# Box 2 <= m <= 12, 1 <= k_r <= 6:
TOTAL total=23126155 ident_fail=0 lemma_checked=12073611 lemma_fail=0
      node_viol=0 node_eq(q>=4,s>=2)=4
RATIONAL rat_rows=11987304 rat_viol=0
CLEAN_minus1 rows=11972871 viol=0 STRICT_q viol=0 EQ_RESTRICT_viol=0
OLD old_rows=10880556 NEW_not_OLD=1092315
VERIFY_OK

# New disjoint box m = 13, 1 <= k_r <= 6:
TOTAL total=68909201 ident_fail=0 lemma_checked=40214817 lemma_fail=0
      node_viol=0 node_eq(q>=4,s>=2)=0
RATIONAL rat_rows=40066441 rat_viol=0
CLEAN_minus1 rows=40066441 viol=0 STRICT_q viol=0 EQ_RESTRICT_viol=0
OLD old_rows=36094508 NEW_not_OLD=3971933
VERIFY_OK
```

The exhaustive verifier checks for every valid Kunz vector in the boxes
(combined 92,035,356 rows):

* Kunz validity and the exact identities
  `eD_q - sq = W + (e-1)rho`, `D_q = ell-q+rho`,
  `W = e(ell-q)-sq+rho` (`ident_fail=0`);
* Lemma 2 (`8(q-1)s <= (2D_q+1)^2`) for all `s>=2,q>=2`
  (`lemma_fail=0` on 52,288,428 rows);
* Theorem 3's rational criterion (`rat_viol=0` on 52,053,745 rows);
* Corollary A (`e^2 >= s(q-1)` => `eD_q >= sq`): `viol=0` on 52,039,312 rows;
* Corollary B strictness (`e^2 >= sq` => `eD_q > sq`): `viol=0`;
* equality restriction (`eD_q=sq` => `e^2 < sq`): `viol=0`;
* node 1 for all `q>=4,s>=2`: `node_viol=0`;
* the new range contains 5,064,248 box rows outside the old range
  `e^2 >= s(2q+3)`.

The box `m=13, 1<=k_r<=6` is genuinely new (Easy-axiom II covered
`m<=10,k<=8`, `11<=m<=14,k<=5`, `m=15,k<=4`; Easy-axiom III m6 covered
`m<=10,k<=6` and `11<=m<=12,k<=6`).  The `m<=12,k<=6` box is included only
to re-verify the new lemma/corollaries on known ground truth, not as a new
scan claim.

---

## 6. Remaining gaps

* Node 1 remains open in the open regime `e < s` when `e^2 < s(q-1)`.
  Any counterexample must satisfy `q >= 4`, `s >= 2`, `e < s`,
  `e^2 < s(q-1)`, and `8(q-1)se^2 <= (2sq+e-2)^2`.
* Strictness of `eD_q > sq` on the enlarged range `s(q-1) <= e^2 < sq` is
  not claimed by the proof (the box verifier observes it on all box rows,
  but the algebraic lemma alone does not exclude equality there).
* No counterexample to node 1 or to Wilf's conjecture was found.
