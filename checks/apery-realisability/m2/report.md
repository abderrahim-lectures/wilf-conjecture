# Exact fixed-$(q,n)$ support-$\{1,2\}$ minima beyond $(6,3)$: $n=3$ at $q=4,5,6,7$, and $n=2$

**Member.** m2 (swarm `smxy1oera`, direction d2).
**Date.** 2026-12-22.
**Arithmetic.** Every assertion in every verifier and certificate below is
exact Python `int` / `fractions.Fraction` or exact C++ 64-bit integer
arithmetic.  `sympy` is used only for exact rational $3\times3$ linear
solves in the CAD setup; no floating point occurs in any certificate
assertion.  The single reproduction command is
`bash .ultramath/smxy1oera/m2/run_all.sh` (about 5.5 minutes, one thread).

## 0. Results

Let $S$ be a support-$\{1,2\}$ numerical semigroup (its primitive elements
below the conductor lie on levels $1,2$, i.e. $p_j=0$ for $3\le j\le q-1$)
with $q=q(S)$ and $n=|P\cap L|=3$.  Write $a=p_1-1$, $b=p_2$, so
$(a,b)\in\{(2,0),(1,1),(0,2)\}$ and the profile is
$p=(a+1,b,0,\ldots,0)$ of length $q-1$.  For $q=4,5,6,7$ we determine the
exact minimum of $W_0$ over **all multiplicities $m\ge2$ and all
conductors** (i.e. all valid offset triples).

**Theorem 1 (exact fixed-$(q,3)$ minima for $q=4,5,6,7$).**

| $q$ | profile $p$ | $\min W_0$ | attaining $(m,\rho;b_1,b_2)$ | $B_q(3)$ |
|---:|---|---:|---|---:|
| 4 | $(3,0,0)$ | $-1$ | $(14,0;22,23)$ | $-1$ |
| 4 | $(2,1,0)$ | $2$ | $(13,0;21,32)$ | $-1$ |
| 4 | $(1,2,0)$ | $0$ | $(7,0;15,17)$ | $-1$ |
| 5 | $(3,0,0,0)$ | $-1$ | $(19,5;26,27)$ | $-6$ |
| 5 | $(2,1,0,0)$ | $3$ | $(13,2;22,25)$ | $-6$ |
| 5 | $(1,2,0,0)$ | $0$ | $(13,8;22,23)$ | $-6$ |
| 6 | $(3,0,0,0,0)$ | $-3$ | $(23,0;39,40)$ and $(26,0;44,45)$ | $-12$ |
| 6 | $(2,1,0,0,0)$ | $2$ | $(23,8;36,38)$ | $-12$ |
| 6 | $(1,2,0,0,0)$ | $-1$ | $(19,8;30,31)$ | $-12$ |
| 7 | $(3,0,0,0,0,0)$ | $-3$ | $(32,0;50,51)$ | $-24$ |
| 7 | $(2,1,0,0,0,0)$ | $5$ | $(20,3;26,51)$ | $-24$ |
| 7 | $(1,2,0,0,0,0)$ | $-1$ | $(14,0;36,37)$ | $-24$ |

Here the witness means $S=\langle m,b_1,b_2\rangle\cup[c,\infty)$ with
$c=qm-\rho$ (so $b_i=\ell_i m+u_i$ with levels $\ell_i\in\{1,2\}$); the
witness invariants $|L|,d_q,p_q,\eta$ are recomputed from the definitions
by `witness_check_q57.py` (exact Dijkstra/Apéry and min-plus).  The $q=6$
line re-derives the prior result of `results/corrected-q1112-2.md`
Theorem 3.1 by the same pipeline; the new cases are $q=4,5,7$.

**Corollary (the three global minima and the band comparison).**
$$\begin{array}{c|cccc}
q&4&5&6&7\\ \hline
\min W_0\ \text{over support-}\{1,2\},\,n=3&-1&-1&-3&-3\\
B_q(3)&-1&-6&-12&-24
\end{array}$$
In particular $W_0\ge B_q(3)$ on all these classes, with equality only at
$q=4$ (profile $(3,0,0)$); at $q=5,6,7$ the exact minimum is strictly
larger than $B_q(3)$.

**Corollary (support-$\{1,2\}$, $n=2$).**  At $q=4,5,6,7$ both profiles
$(2,0,\ldots,0)$ and $(1,1,0,\ldots,0)$ have exact minimum
$$\min W_0=0,$$
attained respectively at
$$\begin{array}{c|cc}
q&\text{profile }(2,0,\ldots)&\text{profile }(1,1,0,\ldots)\\ \hline
4&(5,0;6)&(3,0;7)\\
5&(5,1;7)&(4,2;7)\\
6&(7,0;8)&(4,0;9)\\
7&(7,0;11)&(5,0;13)
\end{array}$$
The lower bound $W_0\ge0$ for all $n=2$ semigroups at all depths is the
proved all-depth $n=2$ theorem of `results/wilf-completion.md` Theorem
2.1; the listed witnesses show sharpness.  (The finite checks are
`finite_n2` and are supplementary.)

## 1. Setup of the exact proof

Let $S$ be support-$\{1,2\}$ with $n=3$ and depth $q\ge4$.  Then
$P\cap L=\{m,b_1,b_2\}$ with $b_i=\ell_i m+u_i$, $\ell_i\in\{1,2\}$;
put $\alpha=\rho/m$ and $x_i=u_i/m$.  The profile expansion
(`results/general-profiles.md` Lemma 1.1) is
$$C:=W_0-\rho
 =3\bigl((q-1)a+(q-2)b\bigr)+\sum_{j=2}^{q}\bigl(3(q-j)-q\bigr)\eta_j,
\tag{1.1}$$
where $\eta_j=|\{\text{residue classes whose minimal-level multiset over
}B=\{b_1,b_2\}\text{ has size }\ge2\text{ and level }j\}|$.  The level of
a multiset with $c_1$ copies of $b_1$ and $c_2$ copies of $b_2$ is
$L(c_1,c_2)=c_1\ell_1+c_2\ell_2+\lfloor c_1x_1+c_2x_2+\alpha\rfloor$,
and only multisets of size $\le q$ can contribute to
$\eta_2,\dots,\eta_q$ (because $L\ge c_1+c_2$).  The closure offset
polytopes for the three profiles are exactly the ones of
`results/corrected-q1112-2.md` §3.1:
$$(a,b)=(2,0):\ 0\le x_1\le x_2,\ x_2+\alpha\le1;$$
$$(1,1):\ x_1\ge0,\ x_1+\alpha\le1,\ -\alpha\le x_2\le1-\alpha;$$
$$(0,2):\ -\alpha\le x_i\le1-\alpha\quad(i=1,2).$$

For a fixed $q$ and profile we prove $W_0\ge M_p$ in three exact steps.

**(A) Exact cell-free LP dual bound $C\ge\mathrm{LB}$.**
`code/lp_model.py` rebuilds the cell-free relaxation of
`results/corrected-q1112.md` §3; `code/support_lp_certs.json` contains
12 exact rational dual records (3 profiles at each $q=4,5,6,7$);
`code/verify_lp.py` checks with Python `Fraction` that every dual
coefficient is $\le0$, checks $A^Ty\le D c$ on **every** variable
(including zero dual columns), checks the exact dual objective and
records $C\ge\mathrm{LB}$.  The verified bounds are:

| $q$ | $a=0$ | $a=1$ | $a=2$ |
|---:|---:|---:|---:|
| 4 | $-7$ | $-4$ | $-1$ |
| 5 | $-12$ | $-9$ | $-6$ |
| 6 | $-18$ | $-15$ | $-12$ |
| 7 | $-30$ | $-76/3$ | $-19$ |

**(B) Exact CAD decomposition for $0\le\alpha\le1/3$.**
`code/cad_support.py` is the optimized exact cylindrical decomposition
of the arrangement (facets, level hyperplanes, collision hyperplanes,
projections and pairwise intersections of alpha-hyperplanes) with
Euler check $V-E+F=1$; every sample is evaluated in integer arithmetic
after clearing denominators.  `code/verify_cad_q57.py` runs the
decomposition and checks, for each case,
$$c_{q,p}(t):=\min\{C\text{ on closure cells with }\alpha\le t\},
\qquad c_{q,p}\!\left(\frac{\rho}{M+1}\right)+\rho\ \ge\ M_p
\quad(0\le\rho\le R_{\max}),$$
where $R_{\max}=\lfloor M_p-1-\mathrm{LB}\rfloor$ and $M$ is the finite
enumeration bound below.  The verified summary is:

| $q$ | prof | $M$ | $M_p$ | LB | $R_{\max}$ | global $\min C$ on $\alpha\le1/3$ | cells | samples |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0 | 18 | $-1$ | $-1$ | $-1$ | LP-only (no CAD needed) | 0 | 0 |
| 4 | 1 | 18 | $2$ | $-4$ | 5 | 1 | 1423 | 6153 |
| 4 | 2 | 18 | $0$ | $-7$ | 6 | 0 | 437 | 1419 |
| 5 | 0 | 49 | $-1$ | $-6$ | 4 | $-6$ | 8757 | 73781 |
| 5 | 1 | 49 | $3$ | $-9$ | 11 | $-1$ | 5565 | 29929 |
| 5 | 2 | 49 | $0$ | $-12$ | 11 | $-8$ | 1873 | 7701 |
| 6 | 0 | 47 | $-3$ | $-12$ | 8 | $-3$ | 17649 | 186287 |
| 6 | 1 | 47 | $2$ | $-15$ | 16 | 0 | 9733 | 63363 |
| 6 | 2 | 47 | $-1$ | $-18$ | 16 | 0 | 2255 | 10345 |
| 7 | 0 | 90 | $-3$ | $-19$ | 15 | $-10$ | 49257 | 637809 |
| 7 | 1 | 90 | $5$ | $-76/3$ | 29 | $-2$ | 28149 | 222255 |
| 7 | 2 | 90 | $-1$ | $-30$ | 28 | $-15$ | 8469 | 47559 |

All query inequalities and the global minima are asserted in
`verify_cad_q57.py`; the complete query tables are written to
`code/cad_q57_cert.json`.

**(C) Exact finite enumeration for $m\le M$.**
`code/finite_support.cpp` enumerates every valid support-$\{1,2\}$,
$n=3$ semigroup with $m\le M$ by looping over $\rho$ and admissible
offset pairs for the three profiles, reconstructing the Apéry set from
multisets of size $\le q$, rejecting wrong conductors/non-primitive
generators, checking the profile expansion identity for every valid
configuration, and computing $W_0$ exactly.  Verified outputs:

| $q$ | $M$ | counts for profiles 0,1,2 | minima $W_0$ |
|---:|---:|---|---|
| 4 | 18 | 1\,895; 6\,681; 8\,100 | $-1,2,0$ |
| 5 | 49 | 162\,590; 533\,214; 573\,548 | $-1,3,0$ |
| 6 | 47 | 120\,209; 410\,849; 456\,445 | $-3,2,-1$ |
| 7 | 90 | 1\,949\,580; 6\,395\,615; 6\,809\,693 | $-3,5,-1$ |

(The $q=6$ counts reproduce `results/corrected-q1112-2.md` §3.4.)

**Assembly.**  Fix a case $(q,p)$ with finite minimum $M_p$, LP bound
LB and table entry $M$.  Let $S$ be any support-$\{1,2\}$ semigroup of
depth $q$ and profile $p$, with $W_0=W_0(S)$, $\rho=\rho(S)$, and
$C=W_0-\rho$.

* If $m\le M$, Step (C) gives $W_0\ge M_p$.
* If $m\ge M+1$ and $\rho\ge R_{\max}+1$, then Step (A) gives
  $W_0=C+\rho\ge \mathrm{LB}+\rho>\mathrm{LB}+M_p-1-\mathrm{LB}=M_p-1$;
  as $W_0\in\mathbb Z$, $W_0\ge M_p$.
* If $m\ge M+1$ and $0\le\rho\le R_{\max}$, then
  $M+1\ge 3R_{\max}$ gives
  $0\le\alpha=\rho/m\le \rho/(M+1)\le 1/3$; Step (B) gives
  $W_0=C+\rho\ge c_{q,p}(\rho/(M+1))+\rho\ge M_p$.

The witnesses in the first table attain $M_p$, so the minima are exact.
`code/assembly_check.py` mechanically rechecks these inequalities and
the $R_{\max}$/sign conditions from `code/cad_q57_cert.json`.  $\square$

## 2. Supplementary exact checks: minimal multiplicity $m\le13$

We did not settle the all-$q$ minimal-multiplicity question for $m\le13$;
the following exact finite checks are recorded (not a complete proof for
all depths).

* $q=5$, all $m\le13$: exact enumeration of every valid Kunz vector
  (`code/scan_kunz_q.cpp`) gives 14\,971\,163 semigroups, minimum
  $W_0=0$, zero with $W_0<0$; log `logs/scan_kunz_q5_m2_13.log`.
* $q=6$, all $m\le13$: 74\,501\,713 semigroups, minimum $W_0=0$, zero
  with $W_0<0$; log `logs/scan_kunz_q6_m2_13.log`.
* $q=4$, all $m\le13$: zero with $W_0<0$ (already in
  `results/audit-general-q4.md`, 2\,324\,288 semigroups).
* Support-$\{1,2\}$, $n=3$ finite scans at $q=4,5,6,7$ (Step (C), and
  the $q=7$ witness at $m=14$) produce no $W_0<0$ with $m\le13$ except
  the known $m=14$ witnesses at $q=4,7$.

The first negative $W_0$ remains at $m=14$ (e.g.
$\langle14,22,23\rangle\cup[56,\infty)$ at $q=4$ and
$\langle14,36,37\rangle\cup[98,\infty)$ at $q=7$, both $W_0=-1$).
Whether $m\le13$ allows $W_0<0$ at some depth or profile remains open.

## 3. Proved / checked / refuted / open

* **Proved (modulo the exact verifiers in this directory).**
  Theorem 1: exact fixed-$(q,3)$ minima over all multiplicities for
  support-$\{1,2\}$ at $q=4,5,6,7$ (table above), and the $n=2$
  minimum-$0$ corollary for $q=4,5,6,7$.
* **Checked exactly.** 12 rational LP dual certificates; 4 finite
  enumeration runs (all valid support-$\{1,2\}$ $n=3$ configurations up
  to the stated $M$); exact CAD decompositions (12 cases; Euler checks
  $V-E+F=1$; 133\,567 base cells and 1\,286\,601 samples in total);
  from-definitions Dijkstra/Apéry verification of all 21 listed
  witnesses (13 for $n=3$, 8 for $n=2$); assembly arithmetic; and the
  supplementary Kunz scans $q=5,6$, $m\le13$.
* **Refuted.** Nothing new; the prior $q=6$ result is reproduced and
  the prior LP lower bounds are confirmed (not sharp at $q=4..7$).
* **Open.** Exact fixed-$(q,3)$ minima for $q\ge8$; support-$\{1,2\}$
  minima for $n\ge4$; global minimal multiplicity for $W_0<0$ (only
  $q\le6$, $m\le13$ is exhaustively checked here); general-profile
  $W_0\ge B_q(n)$ at $q\ge18$ and the analytic truncation-defect
  inequality (other board directions).

## 4. Files and reproduction

From the repository root:
```sh
bash .ultramath/smxy1oera/m2/run_all.sh
```
This reruns `code/verify_lp.py`, compiles and runs
`code/finite_support.cpp` and `code/finite_n2.cpp`,
`code/witness_check_q57.py`, `code/verify_cad_q57.py`, and
`code/assembly_check.py`, writing logs under
`.ultramath/smxy1oera/m2/logs/`.  Key files:
`report.md`, `run_all.sh`, `code/support_lp_certs.json`,
`code/cad_q57_cert.json`, `code/lp_model.py`, `code/verify_lp.py`,
`code/cad_support.py`, `code/verify_cad_q57.py`,
`code/finite_support.cpp`, `code/finite_n2.cpp`,
`code/witness_eval.py`, `code/witness_check_q57.py`,
`code/assembly_check.py`, `code/scan_kunz_q.cpp`; saved logs in `logs/`.
SHA-256 of the full reproduction log (`logs/run_all_full.log`) and key
artifacts are in `logs/sha256.txt`.
