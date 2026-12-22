# Non-concentrated profile bounds: exact proof for q<=6, partial q=7..12, and extended Farey minima

**Member.** m6 (direction d3, swarm `smxy1oera`).
**Status.** Exact rational dual certificates (159 records) prove the
non-concentrated Farey-minimum conjecture
$$W_0(S)-\rho(S)\ge H(q,n)$$
for **every** non-concentrated profile at depths $q\in\{4,5,6\}$ and
$2\le n\le q-1$, with equality attained by Family A.  At $q=7,\dots,12$ (in the grids $q=7..9$ all $n<q$, and $q=10,11,12$
$n\le5$) exact duals certify all but 157 explicit profiles (11\,658 records;
148 exceptions at $n\ge3$, 9 at $n=2$ covered by the $n=2$ theorem).  The exact Farey table $H(q,n)$ is extended from $q\le30$ to
$q\le150$, $n\le12$ (1551 cells; 961 non-unit-fraction optimum cells), with
independent exact re-verification of the prior 360 cells and of
$q=10,\ldots,60$ plus sample cells in $q=101,\ldots,150$.  The equality
condition in the direction statement is corrected: for $W_0=B_q(n)$ the
strict band gap gives $\rho\le nL_p-1$, not necessarily
$\rho=nL_p-1$; the latter is exactly equality in the strict band gap, and an
explicit non-concentrated equality $W_0=B_q(n)$ outside the strict range is
$S=\langle5,12\rangle\cup[20,\infty)$.  All arithmetic in every certificate
assertion is `int`/`fractions.Fraction`; float LP (scipy/HiGHS) is used only
as an oracle for duals, which are then verified exactly.

**Single reproduction command.**
```sh
bash .ultramath/smxy1oera/m6/verify.sh
```
(runs the 159+11658 exact dual checks, the exact search, 8 Family-A witnesses
and the 231-cell Farey verification; ~55 s.  Full 561-cell Farey
verification log is `logs/verify_h_farey_60.txt`; sampled
$q=101,115,130,145,150$ log is `logs/verify_h_sample.txt`.)

---

## 1. Setup and cited inputs

For a numerical semigroup $S$, let $m$ be its multiplicity, $c$ its
conductor, $q=\lceil c/m\rceil$, $\rho=qm-c\in[0,m-1]$, $P$ the primitive
set, $n=|P\cap L|$ with $L=S\cap[0,c)$, $L_p=\sum_{j=1}^{q-1}(j-1)p_j$,
and $B=(P\cap L)\setminus\{m\}$.  *Non-concentrated* means $L_p\ge1$.
We use the profile expansion and the type-window bound $C_T(p)$ of
`results/corrected-q1112.md` Theorem 9.1 and `.ultramath/smxwy35aq/m4/`
(Proof: choose one minimal representation by $B$ of each decomposable
Apéry element; this gives nonnegative integer variables $x_{\tau,j}$,
distinct multisets, type capacities $c_\tau$, degree caps $B_r$, condensed
Macaulay bands and the exact level window
$j\in[\max(r,S_\tau+\min(0,c_1),2),\min(q,S_\tau+r-1)]$.  Every
certificate below is a nonnegative-rational dual vector
$y\le0$ with $A^Ty\le c$ on every variable and
$\kappa+b^Ty\ge H(q,n)$, where
$\kappa=n(n-1)(q-1)-nL_p$; exact weak duality gives
$W_0(S)-\rho(S)\ge C_T(p)\ge\kappa+b^Ty$.)

* **Family A / Family B($\beta$)** (m5, `results/corrected-q1112.md`
  Theorem 9.4/9.6; accepted): for every $q\ge4$, $n\ge2$ and rational
  $\beta\in[0,1)$ there is a profile-$p^*=(1,n-1,0^{q-3})$ non-concentrated
  semigroup with $W_0-\rho=G_\beta(q,n)$; for $\beta=0$ (Family A)
  $G_0(q,n)=\Phi_q(n)-n(n-1)$.
  The exact Farey minimum is
  $$H(q,n)=\min_{\beta\in[0,1)\cap\mathbb Q}G_\beta(q,n),\qquad
    j(r)=1+\lfloor(1+\beta)r\rfloor .$$
* **Criterion** (`results/closest-key-lemmas.md` Lemma 1.2):
  $B_q(n)=\Phi_q(n)$ if $q\le6$, or $n=1$, or $n\ge q$.
* **Exact $n=2$ theorem** (m7, `results/corrected-q1112.md` Theorem 9.5,
  `.ultramath/smxx1gps0/m7/report.md` Theorem 5.1):
  for every $q\ge3$ and non-concentrated $n=2$ profile,
  $W_0-\rho\ge -(q-2)=H(q,2)$, attained by
  $\langle2q-3,2q-1\rangle\cup[(q-1)(2q-3)+2,\infty)$.

---

## 2. Theorem A: the conjecture holds at $q=4,5,6$, $2\le n\le q-1$

**Theorem A.**  Let $q\in\{4,5,6\}$ and $2\le n\le q-1$.  For every
numerical semigroup $S$ with $q(S)=q$, $|P\cap L|=n$, and
non-concentrated profile,
$$W_0(S)-\rho(S)\ \ge\ H(q,n),$$
and the minimum over all such semigroups equals
$H(q,n)=\Phi_q(n)-n(n-1)$, attained by Family A (profile
$p^*=(1,n-1,0,\dots,0)$).

*Proof.*  For $2\le n\le q-1$: by the criterion $B_q(n)=\Phi_q(n)$, so
Family A attains $G_0=\Phi_q(n)-n(n-1)$ and hence $H(q,n)\le\Phi_q(n)-n(n-1)$.
Conversely, every Family B($\beta$) semigroup has profile $p^*$ with
$L_p=n-1$, so the universal profile-corrected band bound
$W_0-\rho+nL_p\ge B_q(n)$ (`results/closest-key-lemmas.md` Theorem 1.1)
gives $G_\beta(q,n)\ge B_q(n)-n(n-1)=\Phi_q(n)-n(n-1)$ for every $\beta$;
therefore $H(q,n)=\Phi_q(n)-n(n-1)$ and Family A attains it.

The lower bound for every non-concentrated profile is the exact content of
the 159 certificates in `certs/q456_certs.jsonl.gz`: for every $(q,n)$ and
every profile $p$ with $p_1\ge1$, $\sum p_j=n$, $L_p\ge1$ the stored dual
is exactly feasible with lower bound $\ge H(q,n)=B_q(n)-n(n-1)$.  Counts:
$q=4$: $n=2,3$ (2+5 profiles); $q=5$: $n=2,3,4$ (3+9+19); $q=6$:
$n=2,3,4,5$ (4+14+34+69); total **159**.  The exact verifier
`scripts/verify_q456_certs.py` rebuilds each model in `Fraction`, checks
$y\le0$, $A^Ty\le c$ on every variable, exact equality of the bound, full
coverage, and prints the minimum exact margin above $H$ (it is $0$, at
$p^*$).  The nine Family-A cells $q=4,5,6$, $2\le n\le q-1$ are also
reconstructed from generators (`work/verify_familyA.py`; the full run
including $n=5$ with $m=34319$ passed, log `logs/familyA_full.log`). $\square$

**Remarks.**  (i) For $n\ge q$ at $q=4,5,6$ the bound is checked on all
profiles only for small $n$ (e.g. $q=6$, $n=6,7,8$: 125,209,329 profiles,
all $C_T\ge H$); its general proof is not claimed here (open in this
report).  (ii) The old strict-band-gap proof alone gives only
$B_q(n)-nL_p< H$ for $q\le6$, $n<q$; the certified type-window LP is
strictly stronger and closes these cells.

---

## 3. Partial certification at $q=7,\dots,12$ (exact reduction to 157 profiles)

`scripts/gen_partial_7_12.py` generated exact rational duals for **all**
non-concentrated profiles in the ranges
$q=7$ ($n=2,\dots,6$), $q=8$ ($n=2,\dots,7$), $q=9$ ($n=2,\dots,8$),
$q=10,11,12$ ($n=2,\dots,5$): **11\,658 records** in
`certs/q7_12_partial_certs.jsonl.gz`.  Using integrality,
$W_0-\rho\in\mathbb Z$ and $C_T(p)\ge\ell$ with rational $\ell>H(q,n)-1$
implies $W_0-\rho\ge H(q,n)$.  The exact verifier
`scripts/verify_partial_7_12.py` checks every dual and returns:

* proved by the dual + integrality: **11\,501** profiles (906 would already
  follow from $\ell\ge H$ without integrality);
* exceptions with certified bound $\ell\le H(q,n)-1$: **157** profiles
  (9 with $n=2$, 148 with $n\ge3$); the 9 $n=2$ exceptions are covered by
  the exact $n=2$ theorem (m7 Theorem 5.1).

Exception counts by $(q,n)$:
$q=7$: 1,1,2,3,1 at $n=2,3,4,5,6$;
$q=8$: 1,3,5,6,5,5 at $n=2,\dots,7$;
$q=9$: 2,4,6,8,9,8,7 at $n=2,\dots,8$;
$q=10$: 1,4,8,8 at $n=2,\dots,5$;
$q=11$: 2,6,9,8 at $n=2,\dots,5$;
$q=12$: 2,6,11,15 at $n=2,\dots,5$.
The full list with exact certified bounds is in
`logs/verify_partial_7_12.txt` (generator output `logs/gen_partial_7_12.txt`);
comparison with the earlier `certs/q789_partial_certs.jsonl.gz` (942 records,
35 exceptions) is consistent.  In particular all $q=7$ exceptions are
support-$\{1,2\}$ profiles; across all $q=7..12$ the 157 exceptions have
support in levels $\le4$ (86 in $\{1,2\}$, 60 in $\{1,2,3\}$, 11 in
$\{1,2,3,4\}$), and the $q=10,11,12$, $n\le5$ counts reproduce exactly
the m4 grid exceptions.

---

## 4. Extended exact Farey minima $H(q,n)$

`scripts/h_farey.py` computes $H(q,n)$ in integer arithmetic over the open
Farey intervals of order $q$ (with $j(r)=1+\lfloor(1+\beta)r\rfloor$ and
the binomial coefficient formula for $G_\beta$), and records the winning
interval and whether it contains a unit fraction $1/k$, $k\le q+1$.
Files: `certs/H_ext_10_30.json`, `H_ext_31_60.json`,
`H_ext_61_100.json`, `H_ext_101_150.json` (n<=12; total **1551 cells**).
The prior 360-cell table of m4 (`q=10..30`) is reproduced **cell by cell**
(identical values and the same 11 non-unit-fraction cells:
$(22,3),(22,4),(22,5)$ on $(2/13,3/19)$ and $(28,3),\dots,(28,10)$ on
$(2/17,3/25)$).  New non-unit-fraction optimum counts: 192 in
$q=31..60$, 312 in $q=61..100$, 446 in $q=101..150$ (total 961 cells).
Independent verification by a different implementation
(`scripts/verify_h_farey.py`, using `fractions.Fraction` and evaluating
also all breakpoints) passed for all 561 cells $q=10..60$, $n\le12$
(`logs/verify_h_farey_60.txt`); the sample $q=101,115,130,145,150$,
55 cells, passed (`logs/verify_h_sample.txt`).  The remaining
$q=101..150$ values are generated by the exact integer script, not
independently re-run in full.

Observation (exact from the tables, $q\le24$, $2\le n<q$): $H(q,n)>B_q(n)$
for all $q\ge8$, $n<q$; for $q\le7$ the sign varies (e.g.
$H(7,3)-B_7(3)=-1$), and for $n\ge q$ one has $H(q,n)=F(q,n)=
\Phi_q(n)-n(n-1)=B_q(n)-n(n-1)<B_q(n)$.

---

## 5. Equality $W_0=B_q(n)$ for non-concentrated profiles

**Proposition (necessary condition and correction).**  Let $q\ge7$,
$2\le n\le q-1$ and $W_0(S)=B_q(n)$.  Then the strict band gap
(Theorem 2.1 of `results/corrected-q1112-2.md`) gives
$$B_q(n)- \rho+nL_p = W_0-\rho+nL_p\ \ge\ B_q(n)+1,
\quad\text{hence}\quad
\rho\le nL_p-1.$$
If in addition equality holds in the strict band gap, i.e.
$W_0-\rho+nL_p=B_q(n)+1$, then necessarily $\rho=nL_p-1$.  Thus
$\rho=nL_p-1$ is not a consequence of $W_0=B_q(n)$ alone; the correct
necessary condition is $\rho\le nL_p-1$.

**Explicit non-concentrated equality outside the strict range.**
$S=\langle5,12\rangle\cup[20,\infty)$ has $q=4$, $\rho=0$, $m=5$,
$P\cap L=\{5,12\}$, $B=\{12\}$, $p=(1,1,0)$, $L_p=1$, $|L|=6$,
$d_q=3$, $p_q=2$, $W_0=2\cdot6-4\cdot3=0=B_4(2)$, while
$nL_p-1=1\ne\rho=0$.  So non-concentrated equality $W_0=B_q(n)$ exists,
but not with $\rho=nL_p-1$ (and outside $q\ge7$).

**Search for strict-range equalities.**  A deterministic search
(`scripts/search_counterexamples.py`, `logs/search_counterexamples.txt`)
over 2845 random conductor-valid semigroups (all $q=4..12$, $n=2,3,4$,
$m\le35$) found 0 violations of $W_0-\rho\ge H(q,n)$ and exactly the one
equality $W_0=B_q(n)$ above ($q=4,n=2$).  A targeted search over 1\,127\,208
semigroups with $q=7..10$, $n=2,3$, $\rho<8$ (all small $m\le34$, levels
$1..3$) found no strict-range $W_0=B_q(n)$ equality.  Under the conjecture
$W_0-\rho\ge H(q,n)$, equality $W_0=B_q(n)$ is impossible whenever
$H(q,n)>B_q(n)$ (verified for $q\ge8$, $2\le n<q$, $q\le24$, and in the
$n\le12$ table); a complete unconditional classification remains open.

---

## 6. Verifier, files, hashes

Files (all under `.ultramath/smxy1oera/m6/`):
* `scripts/typewindow.py` — exact type-window model (verbatim copy of
  `.ultramath/smxwy35aq/m4/typewindow.py`, sha256
  `384ece09934123f193cf9571793546256239989b1cb882bde8e4d65f32b585ec`).
* `scripts/gen_q456_certs.py`, `scripts/verify_q456_certs.py`,
  `certs/q456_certs.jsonl.gz` (~159 records; sha256
  `5aeb70646c23911484b50d1f90ece9b2365233cbf33896e4951eb76d5ee4e32b`).
* `scripts/gen_partial_789.py`, `scripts/verify_partial789.py`,
  `certs/q789_partial_certs.jsonl.gz` (942 records; sha256
  `69b5946f89c0414892513e91f285bbf9a738fe020b2e51c6f32fc0897a3cd377`)
  and `certs/q7_12_partial_certs.jsonl.gz` (11\,658 records; see
  `SHA256SUMS.txt`).
* `scripts/h_farey.py`, `scripts/verify_h_farey.py`,
  `scripts/verify_h_sample.py`, `certs/H_ext_*.json`.
* `work/fastsg.py`, `work/gencheck.py`, `work/verify_familyA.py`,
  `scripts/search_counterexamples.py`.
* `SHA256SUMS.txt`; logs in `logs/`.

`verify.sh` re-runs: the 159 duals, the 11\,658 partial duals + exception
counts, the 8 Family-A witnesses ($n\le4$), the 2845-semigroup search and
the exact Fraction check of all 231 cells $q=10..30$.

---

## 7. Proved / checked / refuted / open

**Proved (unconditional).**
1. Theorem A: the non-concentrated minimum conjecture
   $\min(W_0-\rho)=H(q,n)=\Phi_q(n)-n(n-1)$ holds for every profile at
   $q=4,5,6$ with $2\le n\le q-1$ (159 exact duals + Family A
   attainment + band bound).
2. $n=2$: $W_0-\rho\ge2-q=H(q,2)$ for all $q\ge3$
   (m7 Theorem 5.1, cited and its Family-A/n=2 witness values checked).
3. Proposition of §5: $W_0=B_q(n)$ in the strict range forces
   $\rho\le nL_p-1$; equality in the strict band gap forces
   $\rho=nL_p-1$; explicit non-concentrated equality
   $S=\langle5,12\rangle_{20}$ at $q=4,n=2$.
4. Partial reduction at $q=7,\dots,12$: exact duals prove all non-concentrated
   profiles in the listed grids except 157 explicit profiles (148 at $n\ge3$;
   9 at $n=2$ covered by the $n=2$ theorem).

**Checked exactly (finite).**
* 159 q456 dual certificates (minimum margin 0 above $H$; full coverage).
* 11\,658 q7--12 partial dual certificates (11\,501 proved, 157
  exceptions; 148 at $n\ge3$ and 9 at $n=2$ covered by the $n=2$ theorem)
  in `Fraction` arithmetic; the subset 942-record q7--9 file gives 907
  proved and 35 exceptions.
* 561-cell exact Farey re-verification $q=10..60$ (203 non-unit cells),
  full cell-by-cell agreement with m4's 360-cell table, and 55 sampled
  cells at $q=101,115,130,145,150$.
* 8 Family-A witnesses reconstructed from generators (plus the $q=6,n=5$
  witness $m=34319$ in the earlier run), all giving
  $W_0-\rho=\Phi_q(n)-n(n-1)$.

**Refuted / corrected.**
* The parenthetical "only possible when $\rho=nL_p-1$" for
  non-concentrated $W_0=B_q(n)$ is corrected to $\rho\le nL_p-1$; an
  explicit $W_0=B_q(n)$ with $\rho=0<nL_p-1$ is given at $q=4,n=2$
  (outside strict range).  No strict-range equality was found.

**Open (in this direction).**
* The conjecture $W_0-\rho\ge H(q,n)$ for $7\le q$, $3\le n\le q-1$
  beyond the certified profiles: in the certified grids only the explicit
  148 $n\ge3$ profiles above remain; for general $q,n$ no proof.
* Global non-concentrated minimum for $n\ge q$ at $q=4,5,6$ (small $n$
  checked, general proof open) and for general $q$.
* Complete equality classification $W_0=B_q(n)$ for non-concentrated
  profiles in the strict range (existence open; conditional exclusion
  when $H>B$).
