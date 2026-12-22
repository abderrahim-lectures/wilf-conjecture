# Member m4 report — target `(T)` via weighted witness degrees: the boundary `D = q-3`, the slice `T=0, rho=0`, and parameter inequalities

**Swarm.** `smxyo5fti`, member `m4` (direction `d3`).  
**Package files.** `report.md`, `verify.py`, `certificate.json`, `verify.out`.

**Single exact reproduction command** (from this directory):
```bash
python3 verify.py
```
It exits with status 0 in about 15 seconds, prints `STATUS PASS`, checks 149,078
valid Kunz vectors in two exhaustive boxes, and writes `certificate.json` and
`verify.out`. All arithmetic in the proof and verifier is exact Python/integer
arithmetic; no floating point occurs in any assertion or certificate field.

---

## 0. Notation and outcome

Let `S != N` be a numerical semigroup with the notation of the task:
multiplicity `m`, conductor `c`, `q = ceil(c/m) >= 2`,
`rho = qm-c in [0,m-2]`, Apéry set `w_r = r + m k_r` (`1 <= r <= m-1`),
`b_r = q` for `r <= m-1-rho` and `b_r = q-1` otherwise,
`d_r = b_r-k_r >= 0`, `Delta = sum_r d_r`,
`H = {r : d_r > 0}`, `h = |H|`,
`D := Delta - h = sum_{r in H}(d_r-1)`,
`s = m-e`, `n=|P cap L|`, `p_q=|P cap I_q|`,
and `T` (respectively `alpha_q`) the number of decomposable nonzero Apéry
elements of positive deficit (respectively zero deficit). Recall the exact
identities
\[
 s=T+\alpha_q,\qquad n=1+h-T,\qquad m=1+h+p_q+\alpha_q,\qquad
 W_0+p_q=n\Delta-qs+\rho+p_q . \tag{0.1}
\]
The target is
\[
 \mathrm{(T)}:\qquad W_0(S)+p_q(S)\ge 0
 \quad\Longleftrightarrow\quad
 qs\le n\Delta+\rho+p_q. \tag{0.2}
\]
In this report `y_i := d_i-1 >= 0` for `i in H`; thus
\[
 D=\sum_{i\in H} y_i. \tag{0.3}
\]

The main new analytic results are:

* **Lemma A (weighted witness-degree inequality, §1).** With
  `delta := 1` if `rho=0` and `delta := 0` otherwise,
  \[
   \boxed{\ s(q-3+\delta)+V_T\le \sum_{i\in H}\deg_i\,y_i\le (h+1)D,\ }
   \tag{0.4}
  \]
  where `V_T := sum_{r in H, w_r decomposable} d_r` and `deg_i` counts
  endpoints of one chosen witness pair per decomposable target, loops twice.
  Equivalently,
  \[
   \boxed{\ (n-\alpha_q)D+s\,[D-(q-3)]\ge T+\delta s.\ }
   \tag{0.5}
  \]

* **Theorem B (the boundary `D=q-3`, §2).** Let `q>=4`, `s>=2`, `n>=3`.
  Then **no** such semigroup (with `n<s`) can satisfy `D=q-3`; combined with
  the accepted small-`s` / `n>=s` theorem of `research/shallow-target-3/m1`
  this gives
  \[
   \boxed{\ q\ge4,\ s\ge2,\ n\ge3,\ D=q-3
   \ \Longrightarrow\ W_0(S)+p_q(S)>0.\ }
   \tag{0.6}
  \]
  This is a new infinite parameter range (arbitrary `h`), not a finite layer.

* **Theorem C (the slice `T=0, rho=0`, §3).** For every semigroup with
  `T=0` and `rho=0` (in particular `q>=4`, `n>=3`),
  \[
   \boxed{\ W_0(S)+p_q(S)=(h+1)\Delta-q s+p_q\ge p_q\ge 0.\ }
   \tag{0.7}
  \]
  Thus target `(T)` holds throughout the whole `T=0, rho=0` slice,
  independently of `n<s`.

All remaining open regions are stated honestly in §5. No counterexample to
`(T)`, `(E)` or Wilf's conjecture is claimed.

---

## 1. Strict-parent lemma and the weighted witness-degree bound

### 1.1 Strict-parent lemma (recalled and proved)

For `r in {1,...,m-1}` put
\[
 \ell_r:=\left\lfloor\frac{w_r+\rho}{m}\right\rfloor,\qquad d_r=q-\ell_r .
 \tag{1.1}
\]
Indeed, if `r <= m-1-rho`, then `1 <= r+rho <= m-1`, so `ell_r=k_r` and
`d_r=q-k_r`; if `r > m-1-rho`, then `m <= r+rho <= 2m-2-rho`, so
`ell_r=k_r+1` and `d_r=(q-1)-k_r=q-ell_r`.

**Lemma 1.1 (strict-parent).** If `w_r=w_i+w_j` with `i,j in {1,...,m-1}`,
then
\[
 d_i,d_j\ge d_r+1,\qquad
 d_i+d_j-d_r\in\{q-1,q,q+1\}
 \quad(\{q,q+1\}\text{ if }\rho=0). \tag{1.2}
\]

*Proof.* Write `w_t+rho = ell_t m + u_t` with `0 <= u_t < m`. Then
\[
 w_r+\rho=(w_i+\rho)+(w_j+\rho)-\rho
 =(\ell_i+\ell_j)m+(u_i+u_j-\rho).
\]
Since `0 <= u_i,u_j < m` and `0 <= rho <= m-2`, one has
`-rho <= u_i+u_j-rho < 2m`, hence
\[
 \ell_r=\ell_i+\ell_j+\kappa,\qquad
 \kappa:=\left\lfloor\frac{u_i+u_j-\rho}{m}\right\rfloor\in\{-1,0,1\}.
\]
Therefore `d_i+d_j-d_r=q-(ell_i+ell_j-ell_r)=q+\kappa in {q-1,q,q+1}`.
If `rho=0`, then `u_i,u_j>=0`, so `kappa in {0,1}` and
`q+kappa in {q,q+1}`.

Every nonzero Apéry element is at least `m` (as `k_t>=1`), so
`w_r=w_i+w_j >= w_i+m`; comparing level intervals
`[ell m-rho,(ell+1)m-rho)` of length `m` gives
`ell_r >= ell_i+1` and `d_i=q-ell_i >= q-(ell_r-1)=d_r+1`; similarly
`d_j>=d_r+1`. ∎

Consequently every parent residue of a decomposable element lies in `H`.
For a target of deficit `v=d_r>=0` and a witness pair `{a,b}`, (1.2) gives,
in the variables `y_t=d_t-1`,
\[
 y_a+y_b=d_a+d_b-2\ge q-3+\delta+v, \tag{1.3}
\]
where `delta=1` if `rho=0` and `delta=0` otherwise: for `v=0` this is
`d_a+d_b >= q-1+delta`; for `v>0` it is
`d_a+d_b >= q-1+delta+v`.

Distinct decomposable targets have distinct unordered witness pairs of
residues: if `{a,b}={a',b'}`, then `w_r=w_a+w_b=w_{a'}+w_{b'}=w_{r'}`,
hence `r=r'` because the nonzero Apéry elements have distinct residue classes
modulo `m`. Loops `{a,a}` are allowed.

### 1.2 Lemma A (weighted witness-degree inequality)

Choose, for each decomposable nonzero Apéry element `w_r`, one witness pair
`{a_r,b_r}` (with `a_r=b_r` allowed). Let `s=T+alpha_q` be the number of
decomposable elements, and for `i in H` let `deg_i` be the number of chosen
pair endpoints equal to `i`, counting a loop twice (`deg_a` gains 2 if
`a_r=b_r=a`).

> **Lemma A.** With `y_i=d_i-1`, `D=sum_{i in H} y_i`, and
> `V_T=sum_{r: d_r>0, w_r decomposable} d_r`, one has
> \[
>  s(q-3+\delta)+V_T
>  \le \sum_{i\in H}\deg_i\,y_i
>  \le (h+1)D. \tag{1.4}
> \]
> Equivalently, since `h+1-s = n-alpha_q` and `q-3 = D-e0` with
> `e0:=D-(q-3)`,
> \[
>  (n-\alpha_q)D+s\,e0\ \ge\ T+\delta s. \tag{1.5}
> \]

*Proof.* Summing (1.3) over all `s` chosen witness pairs gives
\[
 \sum_{r\text{ decomposable}}(y_{a_r}+y_{b_r})
 \ge \sum_{r\text{ decomposable}}(q-3+\delta+d_r)
 =s(q-3+\delta)+V_T,
\]
where `d_r=0` for zero-deficit targets and `V_T` collects the positive ones.
By definition of `deg_i`, the left side equals `sum_{i in H} deg_i y_i`.

For each fixed `i in H`, the chosen pairs form distinct unordered pairs among
the `h` elements of `H`. Vertex `i` can occur in at most `h-1` cross pairs
and at most one loop pair `{i,i}`; counting a loop twice gives
`deg_i <= (h-1)+2=h+1`. Since `y_i>=0`,
\[
 \sum_{i\in H}\deg_i y_i\le (h+1)\sum_{i\in H}y_i=(h+1)D.
\]
This proves (1.4). Finally `V_T>=T` (every positive target has `d_r>=1`),
`h+1-s=(n+T-1)+1-(T+\alpha_q)=n-\alpha_q`, and
`q-3+delta = D-e0+delta`. Substituting into (1.4),
\[
 s(D-e0+\delta)+V_T\le(h+1)D
 \Longleftrightarrow
 (h+1-s)D+s e0\ge V_T+\delta s,
\]
which is (1.5). ∎

---

## 2. Theorem B: the boundary `D=q-3` (`e0=0`)

Recall from Lemma 2 of `research/shallow-target-3/m1/report.md` (the deficit
support bound) that for `s>=2` one has `q<=D+3`, i.e. `e0=D-(q-3)>=0`.
Here we treat the boundary `e0=0`.

> **Theorem B.** Let `S` be a numerical semigroup with `q>=4`, `s>=2`,
> `n>=3` and `D=q-3`. Then `W_0(S)+p_q(S)>0`.

*Proof.* By `research/shallow-target-3/m1` Theorem 2 and its Corollary
(`results/shallow-target-3.md` Theorem 3.4 and Corollary 3.5), target `(T)`
holds for every `s>=2` with `n>=s`, and for `n>=3` the inequality is strict:
for `n>=s+1` this is immediate; for `n=s>=3` the cases `s>=4` are strict
(and `s=4` uses the `E_0` bound), while `s=3,n=3` was settled there; the only
equality case `(s,n)=(2,2)` has `n<3`. Thus it remains to show that
`n<s` is impossible when `D=q-3`.

Assume `n<s`, and write `delta=1` if `rho=0`, else `0`.

**Case `T=0`.** Then `V_T=0` and `n=h+1`. Lemma A yields
\[
 s(q-3+\delta)\le(h+1)(q-3).
\]
Since `q>=4`, `q-3>=1`. If `delta=0`, this gives `s<=h+1=n`; if
`delta=1`, it gives `s(q-2)<= (h+1)(q-3)<(h+1)(q-2)`, hence `s<h+1=n`.
Both contradict `n<s`.

**Case `T>0`.** Pick a decomposable `r in H` with `v=d_r>=1`, and choose a
witness pair `{a,b}`. By (1.3),
\[
 y_a+y_b\ge q-3+\delta+v \ge D+1 \qquad(D=q-3,\ v\ge1).
\]
If `a != b`, then since all `y_i` are nonnegative,
`y_a+y_b <= sum_{i in H} y_i=D`, a contradiction. Hence every positive
target must have a loop witness pair `{a,a}` with
`2y_a>=D+1`, i.e. `y_a>D/2`.

There is at most one vertex `a in H` with `y_a>D/2`, because two such
vertices would have total `y` greater than `D`. Since witness pairs of
distinct targets are distinct unordered pairs, all positive targets must use
the same pair `{a,a}`. Therefore `T<=1`; so `T=1`.

Now Lemma A (with `V_T>=T=1` and `delta>=0`) gives
\[
 sD+T\le s(q-3+\delta)+V_T\le(h+1)D,
\]
hence `s<=h` (as `D>=1`). On the other hand `n<s`, `n=1+h-T=h` (since
`T=1`), and integrality give `s>=h+1`, contradiction. ∎

**Remark.** The proof only uses the strict-parent lemma, the distinct-pair
injection, and degree counting. The excluded boundary `D=q-3` is not a finite
layer: `h` and `n` are arbitrary.

---

## 3. Theorem C: the whole slice `T=0, rho=0`

> **Theorem C.** Every numerical semigroup with `q>=2` (in particular
> `q>=4`), `T=0` and `rho=0` satisfies
> \[
>  W_0(S)+p_q(S)=(h+1)\Delta-qs+p_q\ge p_q\ge0.
> \tag{3.1}
> \]
> In particular target `(T)` holds in the entire slice `T=0, rho=0`.

*Proof.* Here `T=0`, so `n=1+h`, `s=\alpha_q`, and `V_T=0`. Since `rho=0`
we have `delta=1`. Lemma A gives
\[
 s(q-2)\le(h+1)D. \tag{3.2}
\]
Every zero-deficit decomposable target has a distinct unordered witness pair
of `H`; there are `h(h+1)/2` such pairs in total, so
\[
 s\le \frac{h(h+1)}{2},\qquad\text{i.e.}\qquad 2s\le h(h+1). \tag{3.3}
\]
Adding `2s` to the left of (3.2) and using (3.3),
\[
 qs=(q-2)s+2s\le(h+1)D+h(h+1)=(h+1)(h+D).
\]
Because `T=0`, `n=h+1` and `h+D=Delta`; hence
`qs<=(h+1)Delta=nDelta`. Therefore, by (0.1)–(0.2),
\[
 W_0+p_q=n\Delta-qs+\rho+p_q
 =n\Delta-qs+p_q\ge p_q\ge0.
\]
∎

The additive split `q=(q-2)+2` is exactly matched by the universal pair-count
bound `2s<=h(h+1)`; this is why the `rho=0` slice is clean. For `rho>0`
the analogous strict-parent threshold is `q-1` in deficits (`q-3` in `y`),
giving only `q=(q-3)+3` and no matching universal bound on `3s`.

---

## 4. Exact verification

`verify.py` is self-contained (it does not import any other package) and uses
Python integer arithmetic throughout.

1. **Exhaustive valid Kunz boxes.** It enumerates
   * `2 <= m <= 9`, `1 <= k_r <= 5`: **91,021** valid Kunz vectors;
   * `m = 10`, `1 <= k_r <= 4`: **58,057** valid Kunz vectors;
   total **149,078** vectors. For each vector it recomputes from the
   Apéry set `w_r=r+mk_r` the conductor, `q`, `rho`, all levels, deficits,
   primitive/decomposable status, `e,s,n,p_q,\ell,W_0,W,Delta,H,h,T,alpha_q,D`
   and checks the identities (0.1).

2. **Strict-parent checks.** Every witness pair `(a,b)` of every decomposable
   target is checked against (1.2). Totals: **143,146** pairs in box 1 and
   **134,900** pairs in box 2, with **0** failures. Distinct-target pair
   injectivity also has **0** failures.

3. **Lemma A checks.** For each row one witness pair per decomposable target
   is selected; the verifier checks
   `sum deg_i*y_i = sum_pair(y_a+y_b) <= (h+1)D` and checks
   `s(q-3+delta)+V_T <= (h+1)D`. It also checks the equivalent parameter
   inequality
   `(n-alpha_q)*D + s*(D-(q-3)) >= T + delta*s`.
   Failures: **0** in both boxes.

4. **Theorem B rows.** Rows with `q>=4`, `s>=2`, `n>=3`, `D=q-3` number
   **1,730** in box 1 and **1,400** in box 2; all have
   `W_0+p_q>0` (0 failures).

5. **Theorem C rows.** Rows with `T=0`, `rho=0` number **15,060** in box 1
   and **10,098** in box 2; the verifier checks
   `q*s <= (h+1)*(h+D)` and `W_0+p_q >= p_q`; 0 failures.

6. **Target check in the boxes.** Across all 149,078 vectors there are
   **0** target violations `W_0+p_q<0`. Box 1 has the 9 known equality rows
   (all standard two-generated semigroups with `e=2,p_q=0,n=2`); box 2 has
   no equality row and minimum slack `3`.

Saved output is in `verify.out`; exact counts are in `certificate.json`.

---

## 5. Scope, gaps, and remaining open ranges

Proved in this package:

* the exact parameter inequality (0.5), valid for every numerical semigroup;
* strict target `(T)` on `q>=4, s>=2, n>=3, D=q-3` (Theorem B);
* target `(T)` on the entire slice `T=0, rho=0` (Theorem C);
* exact finite verification of all stated lemmas and both theorems on
  149,078 valid Kunz vectors.

Not proved here (remaining open for target `(T)`):

* `n>=3`, `s>n`, `D>=q-2` (`e0>=1`) with `T>0` or `rho>0` (Theorem B only
  covers `e0=0`; Theorem C only covers `T=0,rho=0`);
* in the `T=0, rho>0` slice, the relaxed strict-parent inequalities admit
  configurations with `qs>n\Delta` when `D` is large and deficits are
  concentrated near `q/2`; ruling them out requires Kunz/residue or additional
  additive information beyond the witness-degree count (the `rho+p_q`
  compensation is not bounded by Lemma A);
* the equality layers `W_0=-p_q` at `q=4,5,6,7` and the general equality
  conjecture `(E)` (other board directions);
* general Wilf's conjecture.

No counterexample to target `(T)`, equality `(E)`, or Wilf's conjecture was
found. The finite boxes are exact finite evidence and are recorded as such,
not extrapolated to general statements.
