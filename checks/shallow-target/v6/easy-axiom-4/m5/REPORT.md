# Easy-axiom IV — member m5 (swarm `smxyihfw5`, direction d6)

**Direction.** Node 3 for large ideal-generator number without assuming
`W(S) >= 0`: the maximal case `r = m`, via Kunz / boundary-vector
identities. Exact integer arithmetic only.

## 0. Outcome

1. **Exact reduction for `r = m` (Theorem 1).** For every proper numerical
   semigroup `S` and every proper non-empty `S`-ideal `E` with the maximal
   possible number `r = m` of minimal ideal generators,
   \[
     \operatorname{slack}
       = C(S) + (m+e)\,\eta + (m+e-2)\,\alpha,
     \qquad C(S):=(m+e)\ell-2c .
   \]
   Hence, for a fixed `S`,
   \[
     \bigl(\text{node 3 holds for every proper }S\text{-ideal with }r=m\bigr)
     \iff C(S)\ge0.
   \]
   (The forward implication uses the ideal `E=[c,∞)`, which has `r=m`,
   `alpha=eta=0`.)  Moreover, whenever `C(S)` is proved below, equality in
   node 3 for an `r=m` ideal occurs **iff**
   \[
     S=T_{m,q}:=\{0,m,\ldots,(q-1)m\}\cup[qm,\infty)
     \quad\text{and}\quad E=[c,\infty)=[qm,\infty).
   \]

2. **New exact range for the conductor inequality `C(S): 2c <= (m+e)ell`
   (Theorem 2).** `C(S)` holds, with equality iff `S=T_{m,q}`, under any
   of the following conditions on `S`:
   - `q <= 2` (self-contained proof below, including all `q=2` semigroups);
   - `q = 3` (Eliahou's known range `c <= 3m` gives `W>=0`);
   - `e = 2` (two-generated, `W=0`);
   - `s = m-e = 0` (MED; this is the maximal-embedding-dimension case);
   - `s = 1`;
   - `s >= 2` and `2 e q >= (m+e-2) rho`
     (**small-rho band; in particular `rho = 0` with no restriction on
     `e,s`**, hence covering the open Wilf regime `e < s`, `rho=0`);
   - `s >= 2` and `Delta := ell-q = D_q-rho >= q`;
   - `s >= 2`, `Delta >= 1`, and `(2e-s+2) Delta >= 2(s-2)`.

   In particular, the last condition holds whenever `3s <= 2e+6`, and the
   small-rho condition is genuinely new in the open regime `e<s`
   (`m>2e`), where Wilf's inequality `W>=0` is not known in general.
   Consequently, node 3 holds unconditionally for all `r=m` ideals in all
   these cases.

3. **Exact finite verification.** `verify_m5.py` (standalone, integer-only)
   checks the identity of Theorem 1 on 38,418 ideals (3,595 with `r=m`) in
   a new small box, the `q<=2` proof on all 4,083 non-trivial `q=2` Kunz
   vectors with `m<=12` (0 failures, equality exactly the 11 `T_{m,2}` rows),
   the `T_{m,q}` family, and the witness bound `q <= 2*Delta+2`.  All checks
   pass (`CERTIFICATE.json`).

## 1. Notation and accepted inputs

We use the exact conventions of the task / `results/easy-axiom-3.md`:
`m,c,e,P,L,ell,q,rho`; Kunz coordinates `k_r` (`1<=r<=m-1`),
`q=max_r k_r`, `w_r=m k_r+r`, `b_r=q` for `r<=m-1-rho` and `b_r=q-1`
otherwise, `d_r=b_r-k_r>=0`,
\[
  \Delta:=\ell-q=\sum_{r=1}^{m-1}d_r,\qquad
  D_q:=\sum_{r=1}^{m-1}(q-k_r)=\Delta+\rho,\qquad
  s:=m-e .
\]
The general node-3 identities (accepted from `research/easy-axiom-3`)
\[
 \operatorname{slack}=2r\ell+2(e+r-1)\alpha+2W-(e+r)\delta
 =(e+r)(\ell+\eta)-2c+(e+r-2)\alpha,
\]
with `eta=ell+alpha-delta`, are used.  The accepted deficit-sum bounds of
Easy-axiom II (`results/easy-axiom-2.md`, m3) are:
\[
 s=1\Rightarrow 2D_q\ge q,\qquad s\ge2\Rightarrow D_q\ge q. \tag{1}
\]
We also use the known result `W(S)>=0` when `c<=3m` (Eliahou; quoted in
`results/easy-axiom-2.md` and `sources/marashdeh-2026.txt`, l.144), and
the accepted boundary theorem at `D_q=q` (`results/easy-axiom-3.md`,
Theorem 2.1): if `s>=2` and `D_q=q`, then `s in {2,3}`.

## 2. Proof of Theorem 1 (`r=m` reduction)

Put `r=m` in the second general identity:
\[
 \operatorname{slack}
 =(e+m)(\ell+\eta)-2c+(e+m-2)\alpha
 =\underbrace{(e+m)\ell-2c}_{C(S)}+(e+m)\eta+(e+m-2)\alpha .
\]
All coefficients are positive integers (`m,e>=2`), `alpha>=0`, `eta>=0`
(`eta=|E∩[0,c(T))|`), so `C(S)>=0` implies `slack>=0`.
If `r=m`, then `E` can be `[c,∞)`: its boundary vector is
`c_i=min{x>=c:x≡i mod m}`, it has `r=m`, `delta=|L|=ell`, `alpha=0`,
`eta=0`, hence `slack=C(S)`.  Thus `C(S)>=0` is necessary and sufficient
for node 3 on all `r=m` ideals of `S`.

If `C(S)=0`, equality `slack=0` forces `alpha=eta=0`; by Lemma 1.1(2)
of `research/easy-axiom-3/m4/REPORT.md`, `alpha=eta=0` iff `E=[c,∞)`.
In all cases of Theorem 2, `C(S)=0` forces `S=T_{m,q}`; conversely for
`S=T_{m,q}` one has `e=m`, `ell=q`, `c=qm`, so `C(S)=2m q-2qm=0`, and
`E=[c,∞)` gives `r=m`, `alpha=eta=0`, `slack=0`.  This proves the
equality classification.

## 3. Proof of Theorem 2 (conductor inequality)

Write
\[
 C(S)=(m+e)\ell-2c=(m+e)\Delta+2\rho-sq. \tag{2}
\]
Indeed `ell=q+Delta`, `c=qm-rho`, `m-e=s`, so
`(m+e)(q+Delta)-2(qm-rho)=(m+e)Delta+(e-m)q+2rho`.

### 3.1 Elementary facts

**Lemma 3.1.** If `s>0` then `Delta>=1`.

*Proof.* Suppose `Delta=0`. Then `ell=q`. Since `m in S`, the `q`
integers `0,m,2m,...,(q-1)m` all lie in `S∩[0,c)` (as `(q-1)m<c` by
`q=ceil(c/m)`); hence `L={0,m,...,(q-1)m}`.  Every nonzero Apéry element
`w_r` is the smallest integer `>=c` in its residue class.  If
`w_r=w_a+w_b` with nonzero `a,b`, then both summands are `>=c`, so
`w_r>=2c>c+m` whenever `q>=2` (`c>(q-1)m>=m`), contradicting
`w_r<c+m`.  For `q=1` one has `c=m` and the same conclusion is immediate.
Thus every nonzero Apéry element is primitive, `e=m`, `s=0`. ∎

**Lemma 3.2.** If `s>0` and `Delta>=1`, then `q<=2 Delta+2`.

*Proof.* Choose a decomposable residue `r` and a witness pair `a,b` with
`w_r=w_a+w_b`.  Put `h_x=q-k_x>=0`.  Comparing `m k_r+r` with
`m(k_a+k_b)+a+b` gives `k_r=k_a+k_b+sigma` with `sigma in {0,1}` (the
carry of `a+b`), hence
\[
 h_a+h_b=q+\sigma+h_r\ge q. \tag{3}
\]
For every residue `x`, `d_x=b_x-k_x>=0` and `sum_x d_x=Delta`.  If
`x>m-1-rho` then `b_x=q-1` and `h_x=d_x+1<=Delta+1`; otherwise
`b_x=q` and `h_x=d_x<=Delta`.  Thus `h_x<=Delta+1` always, and (3)
gives `q<=h_a+h_b<=2(Delta+1)`. ∎

### 3.2 The cases `q<=2`

`q=1`: then `k_r=1` for all `r`, `w_r=m+r`, `c=m`, `ell=1`, `e=m`, so
`C(S)=2m-2m=0` and `S=T_{m,1}`.

`q=2`: every `k_r` lies in `{1,2}` and at least one equals `2`.  Let
`B={r in [1,m-1]: k_r=1}` and `r_max=max{r: k_r=2}`.  Then
`M=max_r w_r=2m+r_max`, `c=m+r_max+1`, and `rho=m-1-r_max`; hence
`r>r_max` iff `r>m-1-rho`, and all such `r` lie in `B`.  Therefore
`|B|=Delta+rho` (where `Delta=sum_{r<=r_max} d_r` counts the `r<=r_max`
in `B`) and every `r>r_max` belongs to `B`.

A residue `r` is decomposable only from a pair `a,b in B` with `a+b=r<m`
and `r not in B`: this gives `w_a+w_b=2m+r=w_r`; conversely any
decomposition has `k_a+k_b+sigma=2`, forcing `k_a=k_b=1`, `sigma=0`,
`a,b in B` and `r=a+b<m`, `r not in B` (if `r in B`, then
`w_a+w_b=w_r+m`, not `w_r`).  In particular, writing `s=|R|`, one has
\[
 s\le m-1-|B|=m-1-Delta-rho. \tag{4}
\]
Also `Delta=0` implies `s=0` (then `B={r>r_max}`, and sums of two elements
of `B` are `>=2(m-rho)`; if `<m` then `rho>m/2`, but the sum lies in
`[2(m-rho),m)` which consists of elements `>r_max` if any, hence in `B`;
so no decomposition; the same argument as in Lemma 3.1 also gives `s=0`).
We prove `C(S)=(2m-s)Delta+2rho-2s>=0` by cases.

* `Delta=1`.  Then `B={b_0}∪{r_max+1,...,m-1}` for one
  `b_0 in [1,r_max]`, and `|B|=rho+1`.
  - If `rho<=m/2`: sums of two large elements `h,h'>=m-rho` are `>=m`;
    only `2b_0` and `b_0+h` can give residues `<m`, at most `rho+1`
    residues in total, so `s<=rho+1`.  Hence
    `C(S)=2m+2rho-3s >= 2m+2rho-3(rho+1)=2m-rho-3>=m-1>0` (using
    `rho<=m-2`).
  - If `rho>m/2`: by (4), `s<=m-2-rho`, so
    `C(S)>=2m+2rho-3(m-2-rho)=5rho-m+6>0`.
* `Delta>=2`.  By (4), `s<=m-1-Delta`.  Dropping `2rho>=0`,
  \[
    C(S)\ge (2m-s)\Delta-2s
      \ge 2m\Delta-(m-1-\Delta)(\Delta+2)
      =(\Delta-2)m+(\Delta+1)(\Delta+2)>0 .
  \]
Thus `C(S)>=0`, with equality only in the already treated `q=1` case
`T_{m,1}` and the `Delta=0,s=0` case; there `C(S)=2rho`, so equality
forces `rho=0`, hence `k_r=2` for all `r` (i.e. `T_{m,2}`).  This proves Theorem 2 for `q<=2`.

### 3.3 Case `q=3` and `e=2`

For `q=3` (`c<=3m`), Eliahou's theorem gives `W>=0`. By the identity
`C(S)=2W+s ell` (because `(m+e)ell-2c=2(e ell-c)+(m-e)ell`), one has
`C(S)>=0`; equality requires `W=0` and `s=0` (if `s>0`, `s ell>0`).
When `s=0`, `W=m Delta+rho` (from the exact identity `W=e Delta-sq+rho`
with `e=m`), so `W=0` iff `Delta=rho=0`, i.e. all `d_r=0` and `rho=0`;
then `k_r=q` for all `r`, giving `S=T_{m,q}`.

For `e=2`, two-generated numerical semigroups are symmetric and have
`W=0`. Hence `C(S)=s ell>=0`; if `s>0` this is `>0` (as `ell>=1`), and
if `s=0` then `m=e=2` and `S=T_{2,q}` for some `q` (`S=<2,2q+1>`).

### 3.4 Case `s=0`

Then `e=m` and `C(S)=2W=2(m Delta+rho)>=0`; equality iff
`Delta=rho=0`, iff `T_{m,q}` (as above).

### 3.5 Case `s=1`

By (1), `D_q=Delta+rho>=q/2`.  Using (2) with `s=1`,
\[
 C(S)=(m+e)\Delta+2\rho-q.
\]
If `rho>=q/2`, then `C(S)>=2rho-q>=0`, with equality impossible because
if `rho=q/2` then `C(S)=(m+e)Delta>0` (`Delta>=1` by Lemma 3.1).
If `rho<q/2`, then `Delta=D_q-rho>=q/2-rho`, and
\[
 C(S)\ge (m+e)(q/2-\rho)+2\rho-q
 =(m+e-2)(q/2-\rho)>0.
\]
Thus `C(S)>0` for all `s=1`.

### 3.6 Case `s>=2`: small rho

Assume `s>=2`. By (1), `D_q=Delta+rho>=q`.  From (2),
\[
 C(S)=(m+e)D_q-(m+e-2)\rho-sq
 \ge (m+e)q-(m+e-2)\rho-sq
 =2e q-(m+e-2)\rho. \tag{5}
\]
Hence `2e q>=(m+e-2)rho` gives `C(S)>=0`.  If equality `C(S)=0`
occurred, both inequalities would be equalities: `D_q=q` and
`2e q=(m+e-2)rho`.  By the accepted boundary theorem, `D_q=q` and
`s>=2` force `s in {2,3}`.
- `s=2`: `e=m-2`, so `2(m-2)q=2(m-2)rho`, hence `q=rho`; then
  `Delta=D_q-rho=0`, contradicting Lemma 3.1.
- `s=3`: `e=m-3`, so `2(m-3)q=(2m-5)rho`.  Since
  `gcd(2m-5,2(m-3))=1`, `2m-5` divides `q`, hence `q>=2m-5` and
  `rho>=2(m-3)>m-2>=rho` for `m>=5` (and `s=3,e>=2` gives `m>=5`), a
  contradiction (`m=5` gives `rho>=4>3`).
Thus `C(S)>0` for `s>=2` in the small-rho range.

**In particular `rho=0` is always in this range**, so node 3 holds for
all `r=m` ideals of every semigroup with `rho=0`, including the open
Wilf regime `e<s`.

### 3.7 Case `s>=2`, `Delta>=q`

By (1) and (2), `C(S)=(m+e)Delta+2rho-sq >=(m+e)q-sq=2e q>0`.

### 3.8 Case `s>=2`, `Delta<q`, and `(2e-s+2)Delta>=2(s-2)`

By Lemma 3.1 `Delta>=1`, and by Lemma 3.2 `q<=2Delta+2`.  Since
`D_q>=q`, we have `rho=D_q-Delta>=q-Delta`, so
\[
 C(S)=(m+e)\Delta+2\rho-sq
 \ge (2e+s)\Delta+2(q-\Delta)-sq
 =(2e+s-2)\Delta-(s-2)q.
\]
Using `q<=2Delta+2`,
\[
 C(S)\ge (2e+s-2)\Delta-(s-2)(2\Delta+2)
 =(2e-s+2)\Delta-2(s-2)\ge0.
\]
If equality `C(S)=0` held, all intermediate inequalities would be
equalities: `D_q=q`, `q=2Delta+2`, and `(2e-s+2)Delta=2(s-2)`.
The boundary theorem again gives `s in {2,3}`:
- `s=2`: `(2e)Delta=0`, impossible since `e>=2, Delta>=1`;
- `s=3`: `(2e-1)Delta=2`, impossible since `e>=2,Delta>=1` gives
  `(2e-1)Delta>=3`.
Thus `C(S)>0`.  In particular the condition holds whenever
`3s<=2e+6` (take `Delta>=1`).

This completes the proof of Theorem 2.

## 4. Exact verifier and reproduction

Run from the repository root:
```sh
python3 .ultramath/smxyihfw5/m5/verify_m5.py
```
It writes `CERTIFICATE.json` and prints (exact output):
```
ALL_CHECKS_PASS: true
T_mq_family_m_le_12_q_le_6: 66 rows, 0 failures
box m<=6, k<=3 (lambda in 0..3 for m<=5, 0..2 for m=6):
  264 semigroups; 38418 ideals; 3595 with r=m;
  identity failures 0; negative slack 0;
  equality with r=m: 14 (= T_{m,q} and E=[c,inf)), 0 non-trivial;
  semigroups satisfying the proved conditions: 264;
  condition Cmargin negative: 0; condition Cmargin zero non-T: 0;
  witness bound q<=2Delta+2 failures: 0
q2 exhaustive m<=12: 4083 rows, 0 failures, 11 equality rows (=T_{m,2})
q1 family m<=50: 49 rows, 0 failures
```
All verifier arithmetic is Python integer arithmetic; no floating point
occurs in any assertion.

## 5. Remaining open points / what was not done

- The conductor inequality `2c <= (m+e)ell` in the complementary region
  (`s>=2`, `q>=4`, `Delta<q`, `2eq<(m+e-2)rho`,
  `(2e-s+2)Delta<2(s-2)`) remains open here; by Theorem 1 this is exactly
  the remaining obstruction for node 3 on `r=m` ideals.
- No counterexample to `C(S)`, node 3, `G`, restricted `H` or `slack>=4(e-1)`
  was found; no new boxes beyond the exact verifier's small identity box
  are claimed.
- `r=m-1`, `r=e`, and general `r>=e` without `W>=0` were not settled
  beyond what follows from Theorem 1 and existing reductions.
