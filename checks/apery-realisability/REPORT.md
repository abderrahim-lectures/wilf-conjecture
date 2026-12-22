# Corrected depth bounds III: support-$\{1,2\}$ exact minima at $q=4..7$, clean-room audit and errata

**Date.** 2026-12-22. **Swarm.** `smxy1oera` (members m1--m8).
**Status.** This note continues `results/corrected-q1112-2.md` (kept
unchanged) and `results/corrected-q1112.md`.  Every claim marked proved is
either proved completely below/in an accepted member report or is a finite
statement with a saved exact verifier that the coordinator re-ran in a
separate copy; every certificate assertion uses Python integers /
`fractions.Fraction`, exact C++ integers or Lean 4 only (no floating point
in any certificate assertion; LP oracles only propose rational duals that
are checked exactly).

## 0. Headline results (accepted/verified so far)

1. **Exact support-$\{1,2\}$, $n=3$ minima at $q=4,5,6,7$ over all
   multiplicities** (m2, d2, accepted).  For support-$\{1,2\}$ numerical
   semigroups with $n=|P\cap L|=3$ and profile
   $(a+1,b,0^{q-3})$, $a+b=2$, the exact minima of $W_0$ over all $m\ge2$
   and all conductors are, for $a=2,1,0$,
   $$q=4:\ (-1,2,0),\qquad q=5:\ (-1,3,0),\qquad
     q=6:\ (-3,2,-1),\qquad q=7:\ (-3,5,-1).$$
   The global minima over support-$\{1,2\}$ with $n=3$ are therefore
   $-1,-1,-3,-3$ at $q=4,5,6,7$, all $\ge B_q(3)$ with equality only at
   $q=4$; the $q=6$ values reproduce Theorem 3.1 of
   `results/corrected-q1112-2.md`.  The $n=2$ profiles at these depths
   have exact minimum $0$.
2. **Clean-room independent audit** (m4, d5, accepted).
   All 5442 $q=17$ profile dual records (195 profiles), all 175 cap
   certificates and residual totals, the strict-gap theorem's finite
   ingredients, 624\,937 small-conductor semigroups, and the 231-cell
   Farey table were re-derived from the definitions and re-checked
   exactly; 0 failures.  An independent check of the $q=18$ dual file of
   m5 (5891 records, 925 profiles, min exact lower bound 9) also passed.
   Two textual errata in `results/corrected-q1112-2.md` are confirmed:

   * **Erratum E1 (§7.1 support hypothesis).**  The cap polytope
     $\mathcal C(q,n,J)$ applies to profiles with $J_{\max}:=\max\{j:p_j>0\}\ge J$,
     not to profiles supported in $\{1,\dots,J-1\}$ (for the latter
     $P_{J-1}=n$).  Concretely, at $q=17,n=9,J=5$ the profile
     $(1,0,0,8,0^{11})$ has $P_4=9>8=n-1$.  The proof of Theorem 7.1
     already uses the correct complementary split ($J_{\max}\ge5$ versus
     the 164 residual profiles with $J_{\max}\le4$); no theorem value
     changes.
   * **Erratum E2 (Farey cell count).**  The box $10\le q\le30$,
     $2\le n\le\min(12,q+2)$ contains $21\cdot 11=231$ pairs $(q,n)$,
     not 360; `H_ext.json` contains 231 entries and all 231 values and
     the 11 non-unit-fraction optimal cells are correct.
3. **Depth 18 complete** (m5, d1, in progress / partially verified).
   The $q=18$ residual list (892 residual profiles at $n=3,4,5,6,9$ plus
   33 boundary support-$\{1,2\}$ profiles at $n=17,18$) is certified by
   5891 exact dual records (899 free, 4992 cell-wise; min exact lower
   bound 9); independently cross-checked by m4's clean-room model.  A
   separate m5 verifier run is pending coordinator re-run.

---

## 1. Notation

$S\subseteq\mathbb N$ numerical semigroup, multiplicity $m$, conductor
$c$, primitive set $P$, $e=|P|$, $L=S\cap[0,c)$, $n=|P\cap L|$,
$q=\lceil c/m\rceil$, $\rho=qm-c$, levels
$I_j=[jm-\rho,(j+1)m-\rho)$, $P_j=P\cap I_j$, $p_j=|P_j|$,
$X=\operatorname{Ap}(S,m)$, $X_j=X\cap I_j$, $\alpha_0=1$,
$\alpha_j=|X_j|$ ($1\le j\le q-1$), $\alpha_q=|X_q\setminus P|$,
$d_q=\sum_{i=0}^q\alpha_i=m-p_q$,
$|L|=\sum_{i=0}^{q-1}(q-i)\alpha_i$,
$$W_0=n|L|-q d_q+\rho,\qquad W=e|L|-c=W_0+p_q(|L|-q),$$
$L_p=\sum_{j=1}^{q-1}(j-1)p_j$,
$B_q^{(k)}(n)=(q-k)(n^2-\binom{n+k-1}{k})$,
$B_q(n)=\min_{1\le k\le q}B_q^{(k)}(n)$,
$\Phi_q(n)=B_q^{(q-1)}(n)$,
$\Delta_q(n)=\Phi_q(n)-B_q(n)$,
$\mathrm{Slack}_q(n)=\Delta_q(n)-\Delta_{q-1}(n)$.
The profile expansion is
$$W_0-\rho=n(n-1)(q-1)-nL_p+\sum_{j=2}^q\bigl(n(q-j)-q\bigr)b_j ,\tag{1.1}$$
with $b_j$ the number of residue classes whose minimal-level multiset of
size $\ge2$ over $B=P\cap L\setminus\{m\}$ has level $j$.

---

## 2. Theorem A (m2): exact support-$\{1,2\}$, $n=3$ minima at $q=4,5,6,7$

Reference package `.ultramath/smxy1oera/m2/` (`report.md`,
`run_all.sh`; coordinator rerun in a copy
`research/corrected-q1112-3/audit_m2_copy/`, log
`research/corrected-q1112-3/logs/coordinator_rerun_m2.txt`, exit 0,
`ALL M2 VERIFICATIONS PASSED`).

**Theorem A.1.**  Let $S$ be a support-$\{1,2\}$ numerical semigroup
($p_j=0$ for $3\le j\le q-1$) with $n=|P\cap L|=3$ and $q\in\{4,5,6,7\}$.
Write $a=p_1-1$, $b=p_2$, so $(a,b)\in\{(2,0),(1,1),(0,2)\}$.  The exact
minimum of $W_0(S)$ over all multiplicities $m\ge2$ and conductors is

| $q$ | $(a,b)=(2,0)$ | $(1,1)$ | $(0,2)$ | witnesses $(m,\rho;b_1,b_2)$ (ordered $a=2,1,0$) |
|---:|---:|---:|---:|---|
| 4 | $-1$ | $2$ | $0$ | $(14,0;22,23)$, $(13,0;21,32)$, $(7,0;15,17)$ |
| 5 | $-1$ | $3$ | $0$ | $(19,5;26,27)$, $(13,2;22,25)$, $(13,8;22,23)$ |
| 6 | $-3$ | $2$ | $-1$ | $(23,0;39,40)$, $(23,8;36,38)$, $(19,8;30,31)$ |
| 7 | $-3$ | $5$ | $-1$ | $(32,0;50,51)$, $(20,3;26,51)$, $(14,0;36,37)$ |

Here a witness $(m,\rho;b_1,b_2)$ means
$S=\langle m,b_1,b_2\rangle\cup[c,\infty)$ with $c=qm-\rho$.

**Proof.**  Fix $q\in\{4,5,6,7\}$ and a profile $(a,b)$.  With
$\alpha=\rho/m$, $x_i=u_i/m$ ($b_i=\ell_i m+u_i$,
$\ell_1,\ell_2\in\{1,2\}$ depending on the profile), and
$C:=W_0-\rho$, the profile identity (1.1) becomes
$$C=3\bigl((q-1)a+(q-2)b\bigr)+\sum_{j=2}^{q}
\bigl(3(q-j)-q\bigr)\eta_j, \tag{2.1}$$
where
$$L(c_1,c_2)=c_1\ell_1+c_2\ell_2+
   \lfloor c_1x_1+c_2x_2+\alpha\rfloor \tag{2.2}$$
is the level of a multiset with $c_1$ copies of $b_1$ and $c_2$ copies of
$b_2$, its residue class is $c_1x_1+c_2x_2\pmod1$, and only multisets
with $c_1+c_2\le q$ contribute.  $\eta_j$ counts residue classes whose
minimum-level multiset has size $\ge2$ and level $j$.
The closure offset polytopes are
$$(2,0):\ 0\le x_1\le x_2,\ x_2+\alpha\le1;\qquad
(1,1):\ x_1\ge0,\ x_1+\alpha\le1,\ -\alpha\le x_2\le1-\alpha;$$
$$(0,2):\ -\alpha\le x_1,x_2\le1-\alpha . \tag{2.3}$$

*Step 1 (cell-free LP duals).*  The cell-free relaxation of
`results/corrected-q1112.md` §3 (types of multisets of size $r\ge2$,
level windows, degree caps $B_r=\binom{n+r-2}{r}$ and condensed
Macaulay bands) is valid at every depth and profile.  Solving its LP
exactly and converting rational duals to integer certificates gives 12
dual records in `code/support_lp_certs.json`, checked by
`code/verify_lp.py` with `Fraction` on every variable:
$$C\ \ge\ \mathrm{LB}(q,a),$$
with the table

| $q$ | $a=0$ | $a=1$ | $a=2$ |
|---:|---:|---:|---:|
| 4 | $-7$ | $-4$ | $-1$ |
| 5 | $-12$ | $-9$ | $-6$ |
| 6 | $-18$ | $-15$ | $-12$ |
| 7 | $-30$ | $-76/3$ | $-19$ |

*Step 2 (exact CAD for $0\le\alpha\le1/3$).*
`code/cad_support.py` builds the exact planar line arrangement of the
polytope facets (2.3), the level hyperplanes
$c_1x_1+c_2x_2+\alpha=k$ (for all candidate multisets that can reach
level $\le q$) and the collision hyperplanes
$(c_1-c_1')x_1+(c_2-c_2')x_2=k$; it decomposes the planar polygon into
vertices, edges and faces (asserting the Euler relation $V-E+F=1$), then
sweeps all critical $\alpha$-values and open intervals.  On each
relatively open cell $(x_1,x_2,\alpha)$ the vector
$(\eta_2,\dots,\eta_q)$ is constant, and it is evaluated in exact
integer arithmetic from (2.2).  For each case $(q,a)$ the verifier
`code/verify_cad_q57.py` checks, with $M$ the Step 3 bound,
$M_p$ the claimed minimum and $R_{\max}=\lfloor M_p-1-\mathrm{LB}\rfloor$,
that for every integer $0\le\rho\le R_{\max}$
$$\min\{C:\ \alpha\le \rho/(M+1)\}+\rho\ \ge\ M_p . \tag{2.4}$$
The verified global minima on the closure and query tables are

| $q$ | $a$ | $M$ | $M_p$ | LB | $R_{\max}$ | $\min C$ on $\alpha\le1/3$ | cells | samples |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0 | 18 | $-1$ | $-1$ | $-1$ | LP-only | 0 | 0 |
| 4 | 1 | 18 | $2$ | $-4$ | 5 | $1$ | 1423 | 6153 |
| 4 | 2 | 18 | $0$ | $-7$ | 6 | $0$ | 437 | 1419 |
| 5 | 0 | 49 | $-1$ | $-6$ | 4 | $-6$ | 8757 | 73781 |
| 5 | 1 | 49 | $3$ | $-9$ | 11 | $-1$ | 5565 | 29929 |
| 5 | 2 | 49 | $0$ | $-12$ | 11 | $-8$ | 1873 | 7701 |
| 6 | 0 | 47 | $-3$ | $-12$ | 8 | $-3$ | 17649 | 186287 |
| 6 | 1 | 47 | $2$ | $-15$ | 16 | $0$ | 9733 | 63363 |
| 6 | 2 | 47 | $-1$ | $-18$ | 16 | $0$ | 2255 | 10345 |
| 7 | 0 | 90 | $-3$ | $-19$ | 15 | $-10$ | 49257 | 637809 |
| 7 | 1 | 90 | $5$ | $-76/3$ | 29 | $-2$ | 28149 | 222255 |
| 7 | 2 | 90 | $-1$ | $-30$ | 28 | $-15$ | 8469 | 47559 |

*Step 3 (exact finite enumeration for $m\le M$).*
`code/finite_support.cpp` enumerates, for each $m\le M$, each
$\rho\in[0,m)$ and each admissible offset pair for the three profiles,
the semigroup $S=\langle m,b_1,b_2\rangle\cup[qm-\rho,\infty)$; it
recomputes the Apéry minimal values from sums of $b_1,b_2$ of size
$\le q$, rejects non-primitive generators and wrong conductors, checks
the profile identity (2.1), and minimizes $W_0$ exactly.  Output:

| $q$ | $M$ | counts for $a=2,1,0$ | minima $W_0$ |
|---:|---:|---|---|
| 4 | 18 | $1\,895;\ 6\,681;\ 8\,100$ | $-1,2,0$ |
| 5 | 49 | $162\,590;\ 533\,214;\ 573\,548$ | $-1,3,0$ |
| 6 | 47 | $120\,209;\ 410\,849;\ 456\,445$ | $-3,2,-1$ |
| 7 | 90 | $1\,949\,580;\ 6\,395\,615;\ 6\,809\,693$ | $-3,5,-1$ |

*Assembly.*  Let $S$ be any support-$\{1,2\}$, $n=3$ semigroup of depth
$q$ and profile $p$, with $C=W_0-\rho$.  If $m\le M$, Step 3 gives
$W_0\ge M_p$.  If $m\ge M+1$ and $\rho\ge R_{\max}+1$, Step 1 gives
$W_0=C+\rho\ge\mathrm{LB}+\rho>M_p-1$, so $W_0\ge M_p$.  If $m\ge M+1$
and $0\le\rho\le R_{\max}$, then $M+1\ge3R_{\max}$ (checked for all
cases in the table) implies
$\alpha=\rho/m\le\rho/(M+1)\le1/3$, and Step 2 gives
$W_0=C+\rho\ge c_{q,p}(\rho/(M+1))+\rho\ge M_p$ by (2.4).  These cases
are exhaustive; `code/assembly_check.py` rechecks every inequality
exactly.  The witnesses of the theorem attain $M_p$ and were
independently re-derived from their generators by Dijkstra/Apéry
computation in `code/witness_check_q57.py`.  $\square$

**Corollary A.2 (global minima and band comparison).**  Over
support-$\{1,2\}$ semigroups with $n=3$,
$\min W_0=-1,-1,-3,-3$ at $q=4,5,6,7$, while
$B_q(3)=-1,-6,-12,-24$; thus $W_0\ge B_q(3)$ throughout, with equality
only at $q=4$ (profile $(3,0,0)$).

**Corollary A.3 ($n=2$).**  At $q=4,5,6,7$ both profiles
$(2,0,\dots)$ and $(1,1,0,\dots)$ have exact minimum $0$; $W_0\ge0$ at
all depths is the all-depth $n=2$ theorem.  The listed witnesses are
$$(5,0;6),(3,0;7);\ (5,1;7),(4,2;7);\ (7,0;8),(4,0;9);\
  (7,0;11),(5,0;13).$$

**Supplementary finite checks (not all depths).**  Exact Kunz scans at
$q=5$ (14\,971\,163 semigroups) and $q=6$ (74\,501\,713 semigroups) for
all $m\le13$ give $\min W_0=0$; together with $q=4$ (prior audit) and
the support-$\{1,2\}$ scans above, no $W_0<0$ occurs with $m\le13$ in
the checked ranges.  The global minimal multiplicity for $W_0<0$
remains open at $m\le13$ (known examples start at $m=14$).

---

## 3. Theorem B (m4): clean-room audit and errata

Reference package `.ultramath/smxy1oera/m4/` (`report.md`,
`audit_all.py`; single command `python3 .ultramath/smxy1oera/m4/audit_all.py`,
about 490--640 s single-threaded; coordinator rerun in
`research/corrected-q1112-3/audit_m4_copy/`, log
`research/corrected-q1112-3/logs/coordinator_rerun_m4_audit.txt`, exit
0, `ALL CLEAN-ROOM AUDIT CHECKS PASSED`).  Every assertion uses
`int`/`Fraction`; no prior verifier module is imported.

**Re-verified independently from the definitions.**
(1) q=17 profile duals: 5442/5442 records, exactly 195 profiles
(164 residual at $n=9$ plus 15 at $n=16$ and 16 at $n=17$), 162 free and
33 cell-wise with the complete 160-cell Farey list, full all-variable
dual feasibility and exact coverage, minimum exact lower bound 9.
(2) Cap certificates: 175/175 records, one per $(q,n)$ with
$17\le q\le26$, $3\le n\le q-2$, dual-feasible and bounded by
$\mathrm{Slack}_q(n)$; `cap_table.json` consistent and residual totals
$913,892,1264,1095,1779,1774,2204,2642,3608,2916$.
(3) Strict-gap ingredients: tie classification for $7\le q\le120$,
finite divisibility box, hockey-stick/profile checks (11\,488 patterns),
suffix lemma, exclusion lemmas A/B, $\Phi_q(n)-B_q(n)\ge2$ for
$q=8..150$, concentrated band-polytope closed form over 11\,016 pairs
with unique equality $(7,2)$, and 11 listed witnesses.
(4) 624\,937 numerical semigroups with $m\le13$ and bounded conductor
(Kunz DFS): all identities, the truncation formula (195\,291 records),
depth-$\le17$ bounds, strict gap (min slack 1), no $W<0$; 25\,998
semigroups with $q\ge18$ checked with no failure of $W_0\ge B_q(n)$
(min slack 56); 172\,306 tests of $W_0-\rho\ge H(q,n)$ with min margin
4.
(5) Farey $H(q,n)$: all 231 cells $10\le q\le30$, $2\le n\le12$
recomputed and matching `H_ext.json`; 11 non-unit-fraction optimal
cells confirmed.
(6) Independent cross-check of m5's $q=18$ dual file
(SHA-256 `50d70f10...3ea54`): 5891/5891 records, 925 profiles
(892 residual + 33 boundary), 899 free and 26 cell-wise with 192 cells
each, min exact lower bound 9.

**Confirmed errata.**  E1 and E2 as stated in §0.2 above.  No
mathematical claim or certificate in the audited files was refuted.

---

## 4. Theorem C (m7): level-3 witness-capacity inequality and sharpness on the frontier

Reference package `.ultramath/smxy1oera/m7/` (`report.md`,
`scripts/verify_level3_bound.py`; single command
`python3 .ultramath/smxy1oera/m7/scripts/verify_level3_bound.py`, exit 0,
all integer arithmetic).

**Theorem C.1.**  Let $S$ be a numerical semigroup of depth $q\ge4$ with
Kunz coordinates $x_i\ge1$ ($1\le i<m$), $\ell_i$ the level of the
Apéry element $w_i=x_i m+i$ (so $x_i=\ell_i-\mathbf 1_{i\ge m-\rho}$),
and $p_3=0$.  Put
$$X_1=\{i\ge1:x_i=1\},\quad n_1=|X_1|,\quad
  A_2=\{i<m-\rho:x_i=2\}.$$
Then
$$\alpha_3\ \le\ \binom{n_1+1}{2}+n_1\,|A_2|. \tag{4.1}$$
Equivalently, writing
$b_1=|\{i\ge m-\rho:x_i=1\}|$ (so $n_1=\alpha_1+b_1$,
$|A_2|=\alpha_2-b_1$, $0\le b_1\le\min(\alpha_2,p_2,\rho)$),
$$\alpha_3\ \le\
 \binom{\alpha_1+b_1+1}{2}+(\alpha_1+b_1)(\alpha_2-b_1). \tag{4.2}$$

**Proof.**  Every element of $X_3$ is decomposable (since $p_3=0$), so
$w_i=w_a+w_b$ for some $a,b\ge1$.  In Kunz coordinates the equality is
$x_i=x_a+x_b+\delta$ with $\delta=\mathbf 1_{a+b\ge m}$; the residue of
the sum is $i\equiv a+b\pmod m$ (with $i=a+b-m$ when $\delta=1$).
A level-3 Apéry element has either $i<m-\rho$ and $x_i=3$, or
$i\ge m-\rho$ and $x_i=2$.  With $x_a,x_b\ge1$ the possibilities are:

* $(x_a,x_b)=(1,1)$ with $\delta\in\{0,1\}$: both summands lie in $X_1$;
  there are at most $\binom{n_1+1}{2}$ unordered pairs with repetition;
* $\{x_a,x_b\}=\{1,2\}$ with $\delta=0$: the $x=2$ summand satisfies
  $a<m-\rho$ (if $a\ge m-\rho$ and $b\ge1$ then $a+b\ge m-\rho+1>
  a\ge m-\rho$ forces the target $i=a+b\ge m-\rho$ and $x_i=3$ gives
  level $4$, not $3$), so it lies in $A_2$; there are $n_1|A_2|$
  unordered pairs (the two sets are disjoint).

Each unordered pair has a single sum residue modulo $m$, hence can
contribute to at most one element of $X_3$; summing the two capacities
gives (4.1), and the substitution $n_1=\alpha_1+b_1$,
$|A_2|=\alpha_2-b_1$ gives (4.2).  (For $i\ge m-\rho$ with $x_i=1$ the
elements are primitive, so $b_1\le p_2$; also $b_1\le\alpha_2,\rho$.)
$\square$

**Checked consequences.**  `verify_level3_bound.py` verifies (4.1) on
all 39 depth-4 Kunz vectors with $p_3=0$ and $m\le5$ (0 violations) and
applies the maximized form (4.2) to the m4 residual rows:
`final_n12.txt` 32 rows (min slack 0, max 36),
`final_n13.txt` 280 rows (min slack 0, max 78),
`final_n14.txt` 957 rows (min slack 0, max 126): **0 rows killed**.
The inequality is therefore sharp on the current type-I frontier and
does not by itself improve the residual exclusions.  Exact DIMACS CNF
realisability encodings for $q=4$ signatures and a from-definitions
verifier `verify_model` are included in the package; no new
non-realisability statement is claimed (the hybrid CNFs remain open).

---

## 5. Theorem D (m6): non-concentrated Farey minima at $q=4,5,6$, partial $q=7..12$, extended table

Reference package `.ultramath/smxy1oera/m6/` (`report.md`, `verify.sh`,
`certs/q456_certs.jsonl.gz`, `certs/q7_12_partial_certs.jsonl.gz`,
`certs/H_ext_*.json`; single command
`bash .ultramath/smxy1oera/m6/verify.sh`, about 55 s; coordinator rerun
in `research/corrected-q1112-3/audit_m6_copy/`, log
`research/corrected-q1112-3/logs/coordinator_rerun_m6.txt`, exit 0).
The type-window model `scripts/typewindow.py` is byte-identical to the
audited `.ultramath/smxwy35aq/m4/typewindow.py` (SHA-256
`384ece09...b585ec`); every certificate assertion is `int`/`Fraction`.

**Theorem D.1.**  Let $q\in\{4,5,6\}$ and $2\le n\le q-1$.  For every
numerical semigroup $S$ with $q(S)=q$, $|P\cap L|=n$ and
non-concentrated profile ($L_p\ge1$),
$$W_0(S)-\rho(S)\ \ge\ H(q,n)\ =\ \Phi_q(n)-n(n-1),$$
and the minimum is attained by the Family-A profile
$p^*=(1,n-1,0,\dots,0)$ (Theorem 9.4 of `results/corrected-q1112.md`).

**Proof.**  For $q\le6$ and $2\le n\le q-1$ one has
$B_q(n)=\Phi_q(n)$ by the criterion of `results/closest-key-lemmas.md`
Lemma 1.2, so Family A attains $\Phi_q(n)-n(n-1)$ and
$H(q,n)\le\Phi_q(n)-n(n-1)$ (Theorem 9.4).  Conversely the type-window
relaxation $C_T(p)$ of `results/corrected-q1112.md` §9 lowers $W_0-\rho$
for every profile $p$, and 159 exact rational dual certificates
(`certs/q456_certs.jsonl.gz`, checked by
`scripts/verify_q456_certs.py` on every variable, with full coverage of
all non-concentrated profiles: $q=4$: 2+5 profiles; $q=5$: 3+9+19;
$q=6$: 4+14+34+69) satisfy
$\kappa+b^Ty\ge H(q,n)=B_q(n)-n(n-1)$ for each profile.  Exact weak
duality gives the bound; the minimum margin over all 159 certificates is
0 (at $p^*$).  Eight Family-A witnesses ($n\le4$) are reconstructed
from generators by `work/verify_familyA.py` and give
$W_0-\rho=\Phi_q(n)-n(n-1)$.  $\square$

**Partial certification at $q=7,\dots,12$.**
`certs/q7_12_partial_certs.jsonl.gz` contains 11,658 exact dual records
for all non-concentrated profiles in the grids $q=7..9$ with $n<q$ and
$q=10,11,12$ with $2\le n\le5$.  `scripts/verify_partial_7_12.py`
re-checks every dual and reports 11,501 profiles with certified bound
$\ell>H(q,n)-1$ (hence $W_0-\rho\ge H(q,n)$ by integrality) and 157
exceptions with $\ell\le H(q,n)-1$: 9 at $n=2$ (covered by the all-$q$
$n=2$ theorem $W_0-\rho\ge2-q=H(q,2)$) and 148 at $n\ge3$ (explicitly
listed by $(q,n)$ in the report: $q=7$: 1 at $n=3$, 1 at $n=4$, 2 at
$n=5$, 1 at $n=6$; etc., total 148 during the coordinator check).  The
subset of 942 records at $q=7..9$ has 35 exceptions, all
support-$\{1,2\}$ profiles.

**Extended exact Farey table.**  `scripts/h_farey.py` computes
$H(q,n)$ exactly in integer arithmetic over the open Farey intervals;
the files `certs/H_ext_10_30.json`, `H_ext_31_60.json`,
`H_ext_61_100.json`, `H_ext_101_150.json` cover 1551 cells
($4\le q\le150$ restricted to $10\le q\le150$, $n\le12$); the 231-cell
$q=10..30$ table is reproduced cell by cell (11 non-unit-fraction
optimal cells: $(22,3),(22,4),(22,5)$ on $(2/13,3/19)$ and
$(28,3),\dots,(28,10)$ on $(2/17,3/25)$).  New counts of
non-unit-fraction optimal cells: 192 in $q=31..60$, 312 in
$q=61..100$, 446 in $q=101..150$ (961 total).  Independent Fraction
verification `scripts/verify_h_farey.py` passes for all 561 cells
$q=10..60$, and the sample $q=101,115,130,145,150$ passes; the remaining
$q=101..150$ entries are generated by the exact integer script but not
independently re-run in full.

**Correction (equality $W_0=B_q(n)$).**  For $q\ge7$, $2\le n\le q-1$
and $W_0(S)=B_q(n)$, the strict gap
$W_0-\rho+nL_p\ge B_q(n)+1$ gives only
$\rho\le nL_p-1$ (not $\rho=nL_p-1$); equality in the strict gap forces
$\rho=nL_p-1$.  The parenthetical in `results/corrected-q1112-2.md`
§10 item 4 is corrected accordingly.  An explicit non-concentrated
equality outside the strict range is
$S=\langle5,12\rangle\cup[20,\infty)$: $q=4$, $m=5$, $\rho=0$,
$P\cap L=\{5,12\}$, $n=2$, $L_p=1$, $|L|=6$, $d_4=3$,
$W_0=0=B_4(2)$, while $\rho=0\ne nL_p-1=1$.  A search over 2845
random conductor-valid semigroups found this single equality and no
violation of $W_0-\rho\ge H(q,n)$; a targeted 1,127,208-semigroup
search at $q=7..10$, $n=2,3$, $\rho<8$ found no strict-range equality.

**Open in this direction.**  $W_0-\rho\ge H(q,n)$ for $q\ge7$,
$3\le n\le q-1$ beyond the certified profiles (148 explicit profiles
at $q=7..12$ in the checked grids); $n\ge q$ at $q=4,5,6$; complete
strict-range equality classification.
