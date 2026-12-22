# m4 (direction d5): clean-room independent audit and corrections

**Member.** m4, swarm `smxy1oera`, direction `d5`.
**Arithmetic.** Every assertion in the audit code uses Python integers or
`fractions.Fraction` only; no floating point is used in any check.  No
prior verifier/model module is imported: `clean_model.py` re-derives the
support-window LP models from the definitions of `results/corrected-q1112.md`
§3, and `audit_theory.py` re-derives the semigroup invariants from the
definitions (Apéry set, primitive set, levels, Decomposition counts).

**Single reproduction command** (from the repository root; ~490 s,
single-threaded, deterministic):

```sh
python3 .ultramath/smxy1oera/m4/audit_all.py
# writes logs/audit_all.log and out/summary.json; last line:
# ALL CLEAN-ROOM AUDIT CHECKS PASSED; elapsed 488.5s
```

## 1. What was independently re-verified

### 1.1 q=17 profile dual records (5442 records, 195 profiles)

Re-implemented from `corrected-q1112.md` §3.1–3.3:

* types $\tau$ (multisets of $r\ge2$ levels from $b_1=p_1-1$, $b_u=p_u$),
  type capacities $c_\tau$, degree caps $B_r$, condensed Macaulay rows
  $r h_r^{(w)}\le(h_1^{(w)}+r-1)h_{r-1}^{(w)}$;
* free window (3.5) and cell windows (3.4a/b) over the Farey partition of
  order $q-1=16$ (160 cells);
* free objective $L_0$ and cell objective (3.11) including the open-cell
  rounding term;
* **full all-variable** dual feasibility $A^Ty\le c$ (not only dual-support
  columns), $y\le0$, exact lower bound $>-1$, stored `lb` consistency.

Results (exact, integers/`Fraction`):

* **5442/5442 records pass** (`new_q17.jsonl.gz` + `new_q17_extra.jsonl.gz`).
* **195 profiles** = 164 residual at $n=9$ (all compositions of 9 into 4
  parts with $p_1\ge1$ except $(9,0,0,0)$) + 15 at $n=16$ + 16 at $n=17$
  (support-$\{1,2\}$ with $p_2\ge1$), exact coverage, no missing/extra.
  `162` profiles are certified freely; `33` profiles have the complete
  set of 160 cell records ($33\cdot160=5280$, plus 162 free = 5442).
* **minimum exact lower bound = 9** (over all 5442 records).
* The LP model derivation itself was re-checked: the window lemma
  $x+b$ level bounds, the identity
  $G_q(S)\ge L_0(x)$ using $G_q=K_q(n)+\rho-nL_p+\sum_j(n(q-j)-q)b_j$,
  and the cell rounding bound using $m\ge n+D_0$ (verified directly as
  $D_0=d_q-n=m-p_q-n$, hence $m\ge n+D_0$).

### 1.2 Cap certificates q=17..26 (175 records)

Re-implemented the cap polytope $\mathcal C(q,n,J)$ from
`corrected-q1112-2.md` §7.1 (7.1)–(7.2) and the linear objective
$F_q(n;\lambda)$ (7.4) from scratch.

* **175/175 records pass**, exactly one per $(q,n)$, $17\le q\le26$,
  $3\le n\le q-2$; every dual vector $\mu\ge0$ satisfies $A^T\mu\ge c$
  on every variable and $\mu^Tb+\text{const}\le\mathrm{Slack}_q(n)$.
* `cap_table.json` is consistent with the records: every `Jmin`,
  `bound`, `slack` matches; the §7.2 residual-profile totals are
  reproduced exactly:
  `q=17:913, 18:892, 19:1264, 20:1095, 21:1779, 22:1774, 23:2204,
  24:2642, 25:3608, 26:2916`.
* At $q=17$: $J_{\min}=2$ with bound $=$ slack for
  $n\in\{7,10,11,12,13,14,15\}$; $J_{\min}>2$ for
  $n\in\{3,4,5,6,8\}$; $n=9$ has $J_{\min}=5$, bound
  $77843<95931=\mathrm{Slack}_{17}(9)$; boundary count $2q-3=31$.
  The case split of Theorem 7.1 is therefore exhaustive (given the
  cited depth-16/17 inputs), and the 164+31 records cover exactly the
  cases left by the cap/boundary/concentrated arguments.

### 1.3 All-depth strict-gap theorem (Theorem 2.1) ingredients

Independent exact checks of every load-bearing finite/algebraic step of
`corrected-q1112-2.md` §2:

* Tie classification: direct argmin check for $7\le q\le120$,
  $2\le n\le q-1$ gives only $(q,n)=(11,3)\to\{7,8\}$ and
  $(25,3)\to\{16,17\}$ (all minimizers in $[3,q-2]$); finite
  divisibility box $\{(3,4,15,3),(3,7,36,2),(3,16,153,1)\}$ and all
  boundary inequalities verified.
* Hockey-stick identity (3) and profile identity (2.2)/(1.1) checked
  symbolically/on 11,488 small $\beta$ patterns; suffix-length
  combinatorial lemma $t_{r+1}\le\max(t_r-1,0)$ checked exhaustively
  for all 0/1 monotone arrays $q\le6$.
* Lemmas A/B: exact rational interval propagation (with the coupled
  variable $v=\alpha-A$ / $w=\alpha-(A-1)$) confirms contradiction for
  all $q=k+A\ge7$, $3\le k\le q-2$, $A\ge2$; the two tie cases have
  $(k-2)(A-2)=10,98\ge4$.
* $\Phi_q(n)-B_q(n)\ge2$ for $q=8..150$, $2\le n\le q-1$; equality
  $\Phi_7(2)-B_7(2)=1$; boundary proof values and recurrence checked.
* Concentrated band-polytope closed form: $L_q(n)=\min_k F_k(q,n)$
  checked against direct feasible Boolean suffix optimization for
  $q\le8$, $2\le n\le q$; for all **11,016** pairs $7\le q\le150$,
  $2\le n\le q-1$, $L_q(n)\ge B_q(n)+1$ with unique equality $(7,2)$.
* Witnesses from the definitions: $\langle9,11,59,61\rangle_{58}$ has
  $q=7,n=2,\rho=5,W_0=2,W_0-\rho=-3=B_7(2)+1$;
  $\langle31,36,37\rangle_{160}$ has $q=6,n=3,p=(1,2,0,0,0),L_p=2$,
  $W_0-\rho+nL_p=-12=B_6(3)$;
  $\langle101,160,240\rangle_{960}$ has $q=10,n=3,\rho=50,W_0-\rho=44$
  and free full-multiset chamber value $9$ ($44-9=35$);
  11 further listed witnesses ($88,91,98$; $106,112,117$; $126,133,138$;
  $21,23$; $23,39,40$; $26,44,45$; $23,36,38$; $19,30,31$; $19,26,27$;
  $32,50,51$; $14,36,37$) match their stated invariants exactly.

### 1.4 Exhaustive small-conductor numerical semigroup scan

All numerical semigroups with multiplicity $m\le13$ and conductor
$c\le C_{\max}(m)$ for
$(m,C_{\max})=(2,120),(3,120),(4,120),(5,100),(6,80),(7,70),(8,60),
(9,45),(10,40),(11,36),(12,30),(13,28)$ were enumerated by exact Kunz
DFS (DFS cross-checked against brute-force box enumeration for small
cases): **624,937 semigroups**, all invariants computed from the
definitions.

Checks on these semigroups (0 failures):

* Eliahou identities $d_q=\sum_{i=0}^q\alpha_i$ (for $q\ge2$),
  $|L|=\sum_{i=0}^{q-1}(q-i)\alpha_i$, $b_j$ profile expansion (1.1),
  $D_0=m-e=d_q-n$, $e=n+p_q$, $m\ge n+D_0$.
* Lemma 1.3 truncation identity $G_q(S)=G_{q-1}(T)+R_q$, identity (4.2)
  for $\alpha_q$ and $C$, and the linear cap objective (7.4) $= -R_q$:
  **195,291** records checked.
* Depth $\le17$ general bound $W_0\ge B_q(n)$ (all $n\ge1$), strict gap
  $W_0-\rho+nL_p\ge B_q(n)+1$ for $q\ge7$, $2\le n\le q-1$ (minimum
  slack $1$, attained at $(7,2)$ per witness), concentrated strict
  non-attainment, all-depth $n=2$ bound $W_0\ge0$.
* No non-concentrated equality $W_0=B_q(n)$ ($q\ge7$, $2\le n\le q-1$)
  was found (open case remains open).
* **25,998** semigroups with $q\ge18$, $2\le n\le q-1$: no failure of
  $W_0\ge B_q(n)$; minimum slack $56$.
* Wilf: no $W<0$ among the scan ($\min W=0$); no $W_0<0$ in this
  conductor box (this does **not** settle $m\le13$ minimal
  multiplicity, since known $W_0<0$ examples have conductor $\ge90$).
* Conjecture $W_0-\rho\ge H(q,n)$ of `corrected-q1112.md` §9: tested on
  **172,306** semigroups with $10\le q\le30$, $2\le n\le12$; no
  counterexample; minimum margin $(W_0-\rho)-H(q,n)=4$.

### 1.5 Farey table $H(q,n)$

Independent recomputation of $G_\beta(q,n)$ (9.2) over all exact
breakpoints and midpoints of the Farey partition:

* all **231** cells $10\le q\le30$, $2\le n\le12$ match
  `.ultramath/smxxp7k8a/m4/H_ext.json` exactly (values, optimal
  intervals, unit-fraction flags);
* the 11 non-unit-fraction optimum cells and exact optimal intervals are
  confirmed: $(22,3),(22,4),(22,5)$ on $(2/13,3/19)$ and
  $(28,3),\ldots,(28,10)$ on $(2/17,3/25)$;
* the lower bound $H(q,n)\ge B_q(n)+1-n(n-1)$ for $2\le n\le q-1$ and
  equality $H=B_q(n)-n(n-1)$ for $n\ge q$ hold throughout the table.

### 1.6 Cross-check of the q=18 residual duals (member m5, direction d1)

The q=18 certificate file produced under direction d1
(`.ultramath/smxy1oera/m5/certs/new_q18.jsonl.gz`, SHA-256
`50d70f100424b36b382ea6d5c31ef4bd05b6dcbf58d80423bcf0f792aaa3ea54`)
was re-checked independently with our clean model (no import of m5 code):

* **5891/5891 records pass** full all-variable dual feasibility, exact
  bound $>-1$, stored `lb` consistency;
* coverage: **925 profiles** = 892 residual profiles at
  $n=3,4,5,6,9$ (counts 104,164,209,251,164) + 33 boundary
  support-$\{1,2\}$ profiles at $n=17,18$; `899` free profiles and `26`
  cell-wise profiles with the complete set of 192 Farey cells each
  ($899+26\cdot192=5891$); no missing/extra;
* minimum exact lower bound **9** (at $n=9$), all $>-1$.

This independently confirms the reported q=18 data and (with the
audited cap certificates and the depth-17 theorem) the depth-18
closure $W_0\ge B_{18}(n)$.  The q=19 file was still incomplete at
audit time (gzip end-of-stream missing) and was not checked.

## 2. Corrections / audit findings

1. **§7.1 cap-polytope hypothesis is misstated (text only; proof
   application unaffected).**  `corrected-q1112-2.md` §7.1 says
   "consider profiles with $p_j=0$ for $j\ge J$" and then claims
   $P_w\le n-1$ for $w<J$.  This is false as stated: if $p_j=0$ for
   $j\ge J$ then $P_{J-1}=n$.  Exact witness: $q=17$, $n=9$, $J=5$,
   profile $(1,0,0,8,0^{11})$ has $P_4=9>8=n-1$; indeed every one of
   the 164 residual $n=9$ profiles has $P_4=9$.  The correct hypothesis
   for $C(q,n,J)$ is the complement $J_{\max}:=\max\{j:p_j>0\}\ge J$
   (some $p_j>0$ for $j\ge J$); then $P_w\le n-1$ for $w<J$ and
   $P_w\le n$ for $w\ge J$.  The actual proof in §7.3 item 4 uses this
   correct complement ($J_{\max}\ge5$ vs residual $J_{\max}\le4$), and
   `audit_q17.py` checks the resulting case split; no theorem value
   changes.  Recommend restating §7.1.
2. **The Farey table has 231 cells, not 360.**  For
   $10\le q\le30$, $2\le n\le\min(12,q+2)$, the number of $(q,n)$ cells
   is $21\cdot11=231$ (and `H_ext.json` contains 231 entries), not
   360 as printed in `corrected-q1112-2.md` §0 item 3 and the prior m4
   report.  All 231 values and the 11-cell classification are correct.
3. No mathematical claim or certificate was refuted; all tested
   conjectures/bounds held on the checked finite ranges.

## 3. Checked / not checked / open

**Checked exactly (this package).**  5442 q=17 profile dual records;
175 cap certificates q=17..26; cap table/residual totals; strict-gap
theorem finite/algebraic ingredients and witnesses; 624,937
small-conductor semigroups with all identity/truncation/formula checks;
231 Farey cells; 11 known witnesses from generators.

**Not re-checked here (out of scope / cited inputs).**  The large
`m1` q=13..17 base LP certificate files from `homology-resolutions-3`
(millions of records), the m5/m8 completion-layer certificates, Lean
formalizations, and general completion/Wilf.  The audit relies on the
cited depths $\le16$ and q=17 cases in `homology-resolutions-3` only
for the logical case split, which was checked separately.

**Open.**  Wilf's conjecture; general-profile $W_0\ge B_q(n)$ at
$q\ge18$ (cap table reduces to residual dual lists); analytic all-$q$
truncation-defect inequality; non-concentrated profile constant and
equality $W_0=B_q(n)$; minimal multiplicity for $W_0<0$ (examples have
conductor $\ge90$, not reached by the small-conductor scan).

## 4. Files and SHA-256

Own files (all under `.ultramath/smxy1oera/m4/`):
`clean_model.py`, `audit_q17.py`, `audit_theory.py`, `audit_farey.py`,
`audit_crosscheck.py`, `audit_all.py`, `report.md`,
`logs/audit_all.log`, `logs/crosscheck_q18.log`, `out/summary.json`.
Inputs audited (SHA-256):

```
b5411835caff175430667f48dcc6cf131532b5b3da201c900c68ab7a1bbd0966  .ultramath/smxxp7k8a/m6/certs/cap_certs.jsonl
59073fe16dce68b535a78c0fe11a2d9447e65ee758745e132b930bfd4ac1de2b  .ultramath/smxxp7k8a/m6/certs/new_q17.jsonl.gz
a0c8009e6b48dcf45c346789a07c3df437801eeda6d11170fcb0fecbbacb632b  .ultramath/smxxp7k8a/m6/certs/new_q17_extra.jsonl.gz
213569aeb36e43c1c2c502992783b36434a0a31255fc6ee8fc6a2bb3357928d1  .ultramath/smxxp7k8a/m6/out/cap_table.json
dee98c71820aecd57e476e3d17039e60533d8ec6419fc6f3c7ce215b1646263d  .ultramath/smxxp7k8a/m4/H_ext.json
50d70f100424b36b382ea6d5c31ef4bd05b6dcbf58d80423bcf0f792aaa3ea54  .ultramath/smxy1oera/m5/certs/new_q18.jsonl.gz
```
