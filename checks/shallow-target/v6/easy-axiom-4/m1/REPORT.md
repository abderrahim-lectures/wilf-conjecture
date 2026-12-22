# Easy-axiom IV — member m1 (direction d8): Node 3 for almost symmetric numerical semigroups

**Swarm:** `smxyihfw5`. **Member:** m1. **Direction:** d8.
**Date:** 2026-12-22.
**Files in this package:** `REPORT.md`, `verify_as_node3.py`,
`certificate_as_node3.json` (written by the verifier).
All assertions use exact Python integer arithmetic; no floating point occurs
in any certificate assertion. Run from this directory:

```sh
python3 verify_as_node3.py
```

It exits 0, prints `ALL AS NODE3 CHECKS PASSED`, and writes
`certificate_as_node3.json`.

---

## 0. Statement of the new theorem

Let $S\ne\mathbb N$ be a **proper almost symmetric numerical semigroup**,
i.e. $2g(S)=F(S)+t(S)$ with $t(S)=|\mathrm{PF}(S)|$; equivalently
$2\ell+t=c+1$, where $m$ is the multiplicity, $c$ the conductor,
$L=S\cap[0,c)$, $\ell=|L|$, $P$ the minimal generators, $e=|P|$, and
$t=t(S)$ the type. Let $E=B+S\subsetneq S$ be a proper nonempty $S$-ideal,
$r=|B|$ for $B$ minimal, $D_0=S\setminus E$, $\delta=|D_0|$,
$\alpha=\max(0,\max D_0-F(S))$, $\eta=\ell+\alpha-\delta$, and
$$
 \operatorname{slack}:=2r\ell+2(e+r-1)\alpha+2W(S)-(e+r)\delta,
 \qquad W(S)=e\ell-c .
$$

**Theorem 1 (Node 3 on all almost symmetric semigroups).**
For every proper almost symmetric numerical semigroup $S$ and every proper
nonempty $S$-ideal $E$,
$$
 \operatorname{slack}
 =(e+r-4)\ell+(e+r-2)\alpha+(e+r)\eta-2(t-1)\ \ge 0,
$$
with equality **iff** either
* $m=2$ and $S=\langle 2,s\rangle$ with $s\ge3$ odd, and $E=[c,\infty)$
  (then $e=r=2$), or
* $m\ge3$ and $S=\{0\}\cup[m,\infty)$, and $E=[c,\infty)=[m,\infty)$
  (then $e=r=m$).

In particular, node 3 (`conj_m6_downset_inequality`) holds on the entire
almost symmetric class, for every $r$ and every $q$, without assuming
$W(S)\ge0$.

**Theorem 2 (sharper $G$ form on almost symmetric $S$).**
In the same setting,
$$
 G:=(e+r)(\ell+\eta)-2c
 =(e+r-4)\ell+(e+r)\eta-2(t-1)\ \ge0,
$$
and $\operatorname{slack}=G+(e+r-2)\alpha$. Equality $G=0$ holds **iff**
either
* $S=\{0\}\cup[m,\infty)$ ($m\ge2$) and $E=[b,\infty)$ for some $b\ge m$, or
* $m=2$, $S=\langle2,s\rangle$ with $s\ge5$ odd, and $E=[b,\infty)$ for
  some $b\ge s-1$.

Consequently the surviving strengthening $G$ holds on the whole almost
symmetric class (with equality exactly on those tails), and node 3 follows
from $G$ because $(e+r-2)\alpha\ge0$.

**Auxiliary type–$W$ lemma (used in the proof).** If $S$ is almost symmetric
with $q=\lceil c/m\rceil\ge2$ and $t\ge3$, then $e\ge4$ and
$$
 W(S)=(e-2)\ell-(t-1)\ \ge\ t-1,
$$
equivalently $(e-2)\ell\ge2(t-1)$. Equality can occur (e.g.
$m=4,k=(2,1,1)$ has $t=3,\ell=2,W=2=t-1$).

---

## 1. Notation and exact project identities

We use the notation of `results/easy-axiom-3.md` §0:
$q=\lceil c/m\rceil$, $\rho=qm-c$ ($0\le\rho\le m-2$),
$I_j=[jm-\rho,(j+1)m-\rho)$, $P_j=P\cap I_j$, $p_j=|P_j|$,
$n=|P\cap L|$, $X=\operatorname{Ap}(S,m)$, $X_j=X\cap I_j$ ($j<q$),
$\alpha_0=1$, $\alpha_j=|X_j|$ ($1\le j\le q-1$),
$\alpha_q=|X_q\setminus P|$, $p_q=|P_q|$, $d_q=m-p_q$,
$W=W_0+p_q(\ell-q)$,
$$
 \Sigma=\sum_{i=1}^{q-1}\alpha_i,\qquad
 D_{\mathrm{prof}}=\sum_{i=1}^{q-2}(q-1-i)\alpha_i,
$$
and the exact identities
$$
 \ell=q+\Sigma+D_{\mathrm{prof}},\qquad
 W=e\ell-c=(e-2)\ell-(t-1)\quad\text{(almost symmetric)}. \tag{1.1}
$$
The almost-symmetric identity $c=2\ell+t-1$ follows from $2g=F+t$ and
$g=c-\ell$, $F=c-1$. These give
$$
\begin{aligned}
\operatorname{slack}
 &=2r\ell+2(e+r-1)\alpha+2(e-2)\ell-2(t-1)-(e+r)(\ell+\alpha-\eta)\\
 &=(e+r-4)\ell+(e+r-2)\alpha+(e+r)\eta-2(t-1), \tag{1.2}
\end{aligned}
$$
using $\delta=\ell+\alpha-\eta$. Likewise
$$
G=(e+r)(\ell+\eta)-2c=(e+r-4)\ell+(e+r)\eta-2(t-1). \tag{1.3}
$$

### Lemma 1.1 (ideal invariants; reproduced from m4 of Easy-axiom III)

For a proper nonempty $S$-ideal $E=B+S$ with $r=|B|$ minimal,
$D_0=S\setminus E$, $\delta=|D_0|$, $\alpha=\max(0,\max D_0-F)$,
$\eta=\ell+\alpha-\delta$:

1. $F(E)=\max(F,\max D_0)=F+\alpha$ and
   $\eta=|E\cap[0,F(E)]|$;
2. $\eta=0$ iff $E=[b,\infty)$ for some $b\ge c$; in that case $r=m$;
3. $\eta=\alpha=0$ iff $E=[c,\infty)$; in that case $r=m$;
4. if $r=1$ then $E=b+S$ for some $b>0$ and $\delta=b$, $\alpha=b$,
   $\eta=\ell$;
5. always $r\le m$.

*Proof.* (1) is immediate from
$\mathbb N\setminus E=(\mathbb N\setminus S)\cup D_0$. (2),(3),(4) are
Lemma 1.1 of `research/easy-axiom-3/m4/REPORT.md` (the standard Apéry
cancelling identity proves (4)). (5) Two distinct minimal ideal generators
cannot lie in the same residue class modulo $m$: if $b_1<b_2$ and
$m\mid b_2-b_1$, then $b_2-b_1\in m\mathbb N\subseteq S$ is positive, so
$b_2\in b_1+S$ and $b_2$ is not minimal. Thus $r\le m$. $\square$

### Lemma 1.2 (type bound for almost symmetric $S$)

Let $S$ be almost symmetric with $q\ge2$. Then
$$
 t\ \le\ e-1+\ell-q. \tag{1.4}
$$

*Proof.* We use two proved project facts.
(a) Graph-type Proposition 8(3) (`results/graph-type.md`, also
`results/counterexample-construction-3.md` §6.2): with
$\mu_j=|(\mathrm{PF}(S)+m)\cap I_j|$,
$$
 t=|X_q|+\sum_{j=1}^{q-1}\mu_j,\qquad \mu_j\le|X_j|=\alpha_j
 \quad(1\le j\le q-1).
$$
(b) m8 Theorem 6.3 (`results/counterexample-construction-3.md`): for almost
symmetric $S$ with $q\ge2$,
$$
 |X_q|=p_q+\alpha_q=|\mathrm{PF}(S)\cap[c-m,c-1]|
 =|\mathrm{PF}(S)\cap[1,m-1]|+1\ \le\ e-1.
$$
(The last inequality is m8 Theorem 6.2:
$|\mathrm{PF}(S)\cap[1,m-1]|\le e-2$.)
Hence
$$
 t\le |X_q|+\sum_{j=1}^{q-1}\alpha_j
 \le e-1+\Sigma
 \le e-1+\ell-q,
$$
where the last step is $\ell=q+\Sigma+D_{\mathrm{prof}}$ and
$D_{\mathrm{prof}}\ge0$. $\square$

### Lemma 1.3 (type–$W$ bound)

If $S$ is almost symmetric with $q\ge2$ and $t\ge3$, then $e\ge4$ and
$(e-2)\ell\ge2(t-1)$, i.e. $W(S)=(e-2)\ell-(t-1)\ge t-1$.

*Proof.* Every numerical semigroup of embedding dimension $e\le3$ has
$t\le2$ (Fröberg–Gottlieb–Häggkvist; e.g.
`sources/delgado-2020-survey.txt` lines 358–360: $e=2$ is symmetric with
$t=1$, $e=3$ has $t\le2$). Hence $t\ge3$ forces $e\ge4$. By (1.4),
$t-1\le e-2+\ell-q$, so
$$
\begin{aligned}
(e-2)\ell-2(t-1)
 &\ge (e-2)\ell-2(e-2+\ell-q)\\
 &=(e-4)(\ell-q)+(e-2)(q-2)\ \ge0,
\end{aligned}
$$
because $e\ge4$, $q\ge2$ and $\ell\ge q$. $\square$

---

## 2. Proof of Theorem 1

We split according to $q$ and $t$.

### 2.1 The case $q=1$

If $q=\lceil c/m\rceil=1$, then $c\le m$; since $c\in S$ and $m$ is the
least positive element of $S$, $c=m$ and
$S=\{0\}\cup[m,\infty)$. Then $e=m$, $\ell=1$, $t=m-1$,
$W=m\cdot1-m=0$. Formula (1.2) becomes
$$
 \operatorname{slack}=r-m+(m+r-2)\alpha+(m+r)\eta. \tag{2.1}
$$
By Lemma 1.1(5), $r\le m$.
* If $\eta=0$, then $E=[b,\infty)$ with $b\ge c=m$ and $r=m$, so
  $\operatorname{slack}=(2m-2)\alpha\ge0$, with equality iff $\alpha=0$,
  which by Lemma 1.1(3) is $E=[c,\infty)$.
* If $\eta\ge1$, then
  $\operatorname{slack}\ge r-m+(m+r)=2r\ge2>0$ (using
  $\alpha\ge0$).
Thus node 3 holds for $q=1$, and equality occurs exactly for
$E=[c,\infty)$ (with $r=m$). This proves the $m\ge3$ equality family of
Theorem 1 and also covers $m=2$, $S=\langle2,3\rangle$.

### 2.2 The cases $t=1$ and $t=2$ with $q\ge2$

These are the symmetric and pseudo-symmetric classes. The next two
identities are formula (1.2) with $t=1$ and $t=2$; the nonnegativity and
equality statements are exactly Theorems 3.1 and 4.1 of
`results/easy-axiom-3.md` (m4, accepted), which we recall:

* If $t=1$ (symmetric), then $c=2\ell$, $W=(e-2)\ell$, and
  $$
   \operatorname{slack}=(e+r-4)\ell+(e+r-2)\alpha+(e+r)\eta\ge0,
  $$
  with equality iff $m=2$ and $E=[c,\infty)$.
* If $t=2$ (pseudo-symmetric), then $c=2\ell+1$, $e\ge3$, and
  $$
   \operatorname{slack}=(e+r-4)\ell+(e+r-2)\alpha+(e+r)\eta-2\ge0,
  $$
  with equality iff $S=\langle3,4,5\rangle$ and $E=[3,\infty)=[c,\infty)$.

For completeness, here is the short verification of the equality
statements. In the symmetric case $e+r\ge3$; if $e+r\ge5$,
$\operatorname{slack}\ge\ell>0$; if $e+r=4$, then
$(e,r)=(3,1)$ or $(2,2)$; in the first $r=1$ gives $\eta=\ell$ and
$\operatorname{slack}=2\ell+2\alpha>0$, while in the second
$\operatorname{slack}=2\alpha+4\eta\ge0$, equality iff
$\alpha=\eta=0$, which by Lemma 1.1(3) means $E=[c,\infty)$ and
$r=m=2$, hence $m=2$; if $e+r=3$, then $(e,r)=(2,1)$ and
$\operatorname{slack}=2\ell+\alpha>0$. In the pseudo-symmetric case
$e+r\ge4$. If $e+r=4$, $(e,r)=(3,1)$ and
$\operatorname{slack}=4\ell+2\alpha-2>0$ ($\alpha>0$ for a principal
ideal). If $e+r\ge5$ and $\ell\ge2$, then
$(e+r-4)\ell-2\ge0$, with equality only if $e+r=5$ and
$\alpha=\eta=0$; the latter forces $E=[c,\infty)$ and $r=m$, so
$e+m=5$, impossible for $e,m\ge3$. If $\ell=1$, pseudo-symmetry gives
$c=3$ and $S=\langle3,4,5\rangle$, $e=m=3$; then $r=1,2,3$, and (1.2)
is $4\ell+2\alpha-2=2+2\alpha$, $5\eta+3\alpha-1$, and
$6\eta+4\alpha-2$ respectively. The first is always positive; the
second is positive because $\alpha=\eta=0$ would force $r=m=3$ while
$r=2$; the third is $\ge0$ with equality iff $\alpha=\eta=0$, i.e.
$E=[c,\infty)$. Thus equality holds exactly as stated.

### 2.3 The case $t\ge3$ and $q\ge2$

By Lemma 1.3, $e\ge4$ and $W\ge t-1$.

**Subcase $r=1$.** By Lemma 1.1(4), $\eta=\ell$, so (1.2) gives
$$
 \operatorname{slack}=2(e-1)\ell+(e-1)\alpha-2(t-1)
 =2W+2\ell+(e-1)\alpha>0,
$$
since $\ell\ge1$, $W\ge t-1\ge2$ and $\alpha\ge0$. Thus the inequality is
strict.

**Subcase $r\ge2$.** Since $e\ge4$, $e+r\ge6$, so the coefficients
$e+r-4$, $e+r-2$, $e+r$ are positive. From (1.2) and $\alpha,\eta\ge0$,
$$
\begin{aligned}
\operatorname{slack}
 &=(e+r-4)\ell+(e+r-2)\alpha+(e+r)\eta-2(t-1)\\
 &\ge (e+r-4)\ell-2(t-1)\\
 &\ge (e-2)\ell-2(t-1)\\
 &\ge (e-4)(\ell-q)+(e-2)(q-2)\ \ge0,
\end{aligned}
\tag{2.2}
$$
where the third inequality is Lemma 1.3 and the last one uses
$e\ge4$, $q\ge2$, $\ell\ge q$.

It remains to exclude equality. Suppose $\operatorname{slack}=0$. All
inequalities in (2.2) must be equalities; in particular
$\alpha=\eta=0$ (the coefficients $e+r-2,e+r$ are positive). By
Lemma 1.1(3), $E=[c,\infty)$ and $r=m$. Since $r\ge2$ and $e\ge4$, we
have $m=r\ge e\ge4$, so $e+r-4=e+m-4\ge e$, and
$\operatorname{slack}=(e+m-4)\ell-2(t-1)\ge(e-2)\ell+2\ell-2(t-1)$.
But $(e-2)\ell-2(t-1)\ge0$ by Lemma 1.3 and $2\ell>0$, a contradiction.
Thus $\operatorname{slack}>0$ whenever $t\ge3$.

This proves Theorem 1 for $q\ge2,t\ge3$ as well. Combining §§2.1–2.3 gives
all cases and the equality classification (noting that the $t=2$ case
$\langle3,4,5\rangle$ has $q=1$, hence is contained in the second family
of Theorem 1). $\square$

---

## 3. Proof of Theorem 2

Formula (1.3) is already exact. We check $G\ge0$ and equality.

* $q=1$: from (1.2)/(1.3),
  $G=r-m+(m+r)\eta\ge r-m+(m+r)=2r>0$ if $\eta\ge1$; if $\eta=0$,
  Lemma 1.1(2) gives $E=[b,\infty)$ with $b\ge c$ and $r=m$, so $G=0$.
  Thus $G\ge0$, equality iff $E$ is a tail $[b,\infty)$, $b\ge c=m$.
* $q\ge2,t=1$: by m4 Corollary 3.3 (`results/easy-axiom-3.md`),
  $G\ge0$ with equality iff $m=2$ and $E=[b,\infty)$ for some $b\ge c$.
  For $m=2$, $q\ge2$ means $S=\langle2,s\rangle$ with $s\ge5$ odd
  (since $c=s-1$).
* $q\ge2,t=2$: by m4 Corollary 4.2, $G\ge0$ with equality iff
  $S=\langle3,4,5\rangle$ and $E=[b,\infty)$, which has $q=1$, so no
  $q\ge2$ equality occurs.
* $q\ge2,t\ge3$: if $r=1$, then $\eta=\ell$ and
  $$
   G=2(e-1)\ell-2(t-1)=2W+2\ell>0.
  $$
  If $r\ge2$, the chain (2.2) without the $\alpha$ term gives
  $G\ge(e-2)\ell-2(t-1)\ge0$; equality would force $r=2$ and $\eta=0$,
  whence $E$ is a tail with $r=m$, contradicting $m\ge e\ge4$ and
  $r=2$. Thus $G>0$.
* $q=1$ equality tails were described above; together with the symmetric
  $m=2$ tails this gives exactly the equality statement of Theorem 2.
  Conversely every listed tail has $\eta=0$ and $r=m$, so $G=0$:
  for $q=1$, $G=r-m+(m+r)\eta=0$; for $m=2$, $q\ge2$ symmetric,
  $c=2\ell$ and $m=e=r=2,\eta=0$ give $G=4\ell-2c=0$.
  $\square$

Finally $\operatorname{slack}=G+(e+r-2)\alpha\ge G\ge0$ follows from
(1.2)–(1.3), so Theorem 2 implies Theorem 1 (we proved Theorem 1 directly
above to display its sharp equality classification).

---

## 4. Exact verification and reproduction

The standalone exact verifier `verify_as_node3.py` performs the following
checks with Python integer arithmetic only.
The ideal-boundary generator `gen_lambdas` checks **every** S-ideal closure
constraint $c_a+w_b\ge c_{(a+b)\bmod m}$ whose source and target are assigned
at each DFS node (all constraints are checked once $i=m-1$), and
`ideal_stats` independently rechecks the full closure before counting any
pair. A regression cross-check compares `gen_lambdas` against brute-force
full-closure enumeration for all 212 semigroups with $2\le m\le5$,
$\max k_i\le4$, gap $\le3$: all 9,537 valid boundary vectors agree, with
no invalid vector yielded and none missed. (After correcting the generator,
all ideal counts below are unchanged: `ideal_stats` had always filtered any
non-closed candidate, and the corrected generator now also excludes them at
generation time.)

1. **Semigroup box A:** all valid Kunz vectors with
   $2\le m\le8$, $\max k_i\le7$ (155,253 rows; 5,541 almost symmetric,
   5,534 with $q\ge2$: 915 of type 1, 313 of type 2, 4,306 of type $\ge3$).
   For every almost symmetric row it verifies the identities
   $c=2\ell+t-1$, $W=(e-2)\ell-(t-1)$, the type bound (1.4), the type–$W$
   bound of Lemma 1.3 (minimum margin $0$, attained at $k=(2,1,1),m=4$),
   and $e\ge4$ when $t\ge3$.
2. **Exhaustive ideal box B1 (new):** all proper $S$-ideals of all almost
   symmetric $S$ with $2\le m\le8$, $q\le4$, and boundary gap
   $\max c_i-\max w_i\le4$: 856 semigroups, 770,495 ideal pairs. It
   verifies $\operatorname{slack}\ge0$, $G\ge0$, the identities (1.2),
   (1.3), and the equality classifications (both directions); records
   $\min\operatorname{slack}=\min G=0$ on equality tails and
   $\min\operatorname{slack}=\min G=4$ among $t\ge3,q\ge2$ (no equalities
   there).
3. **Exhaustive ideal box B2 (new):** $2\le m\le7$, $q\le6$, boundary gap
   $\le5$: 1,010 semigroups, 1,562,302 ideal pairs; same checks pass,
   $\min\operatorname{slack}=\min G=0$ on tails, min $4$ on $t\ge3,q\ge2$,
   no equality there.
4. **Equality families:** for $m=3,\dots,40$,
   $S=\{0\}\cup[m,\infty)$, $k=(1,\dots,1)$, $E=[c,\infty)$, verifies
   $q=1,e=m,\ell=1,t=m-1,W=0,r=m$ and $\operatorname{slack}=G=0$; a
   nonminimal tail $E=[m+1,\infty)$ has $G=0$ and $\operatorname{slack}>0$.
   For $b=3,5,\dots,41$, $S=\langle2,b\rangle$ with $k=((b-1)/2)$ and
   $E=[c,\infty)=[b-1,\infty)$, verifies $m=e=r=2$, $\alpha=\eta=0$,
   $\operatorname{slack}=G=0$. It also verifies the pseudo-symmetric
   witness $S=\langle3,4,5\rangle$, $E=[3,\infty)$ ($t=2,c=3,\ell=1,
   r=3,\operatorname{slack}=G=0$).
5. **Auxiliary sharpness witness:** $m=4$, $k=(2,1,1)$ has $t=3$,
   $W=2=t-1$ (equality in Lemma 1.3).
6. The verifier also records, only as a checked box fact (not used as a
   theorem), that the minimum restricted-$H$ margin on almost symmetric
   $e<m,r<e$ ideals in boxes B1/B2 is $2$, attained at
   $m=4,k=(1,2,1)$ (pseudo-symmetric $S=\langle4,5,7\rangle$) with
   $\lambda=(1,1,0,1)$.

**Reproduction output** (from the last run of
`python3 verify_as_node3.py`, exit 0):

```
gen_lambdas brute-force cross-check: {'m_range': [2, 5], 'qmax': 4, 'gap': 3, 'semigroups_checked': 212, 'valid_lambdas_compared': 9537, 'exact': True}
Box A (all semigroups m<=8, q<=7): {'m_range': [2, 8], 'qmax': 7, 'rows': 155253, 'almost': 5541, 'almost_q_ge_2': 5534, 'almost_t1': 915, 'almost_t2': 313, 'almost_t_ge_3': 4306, 'node1_fail': 0, 'type_bound_fail': 0, 'W_bound_fail': 0, 'min_type_margin': 0, 'min_W_t_margin': 0}
Box B1 (almost symmetric ideals m<=8,q<=4,gap<=4): {'m_range': [2, 8], 'qmax': 4, 'gap': 4, 'semigroups_almost': 856, 'ideals': 770495, 'node3_fail': 0, 'G_fail': 0, 'min_slack': 0, 'min_G': 0, 'slack_eq': 10, 'G_eq': 50, 'H_res_checked': 418951, 'min_H_res': 2, 'h_res_min_witness': {'m': 4, 'k': [1, 2, 1], 'lam': [1, 1, 0, 1], 't': 2, 'q': 2, 'e': 3, 'ell': 3, 'r': 2, 'H': 2}, 'min_slack_t_ge_3_q_ge_2': 4, 'min_G_t_ge_3_q_ge_2': 4, 'eq_slack_t_ge_3_q_ge_2': 0, 'eq_G_t_ge_3_q_ge_2': 0}
Box B2 (almost symmetric ideals m<=7,q<=6,gap<=5): {'m_range': [2, 7], 'qmax': 6, 'gap': 5, 'semigroups_almost': 1010, 'ideals': 1562302, 'node3_fail': 0, 'G_fail': 0, 'min_slack': 0, 'min_G': 0, 'slack_eq': 11, 'G_eq': 66, 'H_res_checked': 536596, 'min_H_res': 2, 'h_res_min_witness': {'m': 4, 'k': [1, 2, 1], 'lam': [1, 1, 0, 1], 't': 2, 'q': 2, 'e': 3, 'ell': 3, 'r': 2, 'H': 2}, 'min_slack_t_ge_3_q_ge_2': 4, 'min_G_t_ge_3_q_ge_2': 4, 'eq_slack_t_ge_3_q_ge_2': 0, 'eq_G_t_ge_3_q_ge_2': 0}
certificate written: .../certificate_as_node3.json
ALL AS NODE3 CHECKS PASSED
```

The boxes are recorded explicitly here so they are not repeated:
* all semigroups $2\le m\le8$, $\max k_i\le7$;
* all proper ideals of almost symmetric $S$ in
  $(m_{\max},q_{\max},\text{gap})=(8,4,4)$ and $(7,6,5)$.

The earlier Easy-axiom III m4 ideal box was $2\le m\le6$, $q\le5$,
gap $6$ (plus separate spec boxes); the boxes above are distinct and
larger in $m$ / $q$.

---

## 5. What is new, what is not claimed

**New in this package.**
* Complete proof of node 3 for **all** almost symmetric semigroups
  (including type $t\ge3$, all $r$, all $q$), with exact equality
  classification (Theorem 1).
* Complete proof of the stronger $G$ inequality on the same class, with
  exact equality classification (Theorem 2); this extends the
  symmetric/pseudo-symmetric $G$ results of Easy-axiom III and confirms
  that the surviving $G$ strengthening does not fail on almost symmetric
  semigroups.
* The type–$W$ inequality $W\ge t-1$ for almost symmetric $S$ with
  $q\ge2,t\ge3$ (Lemma 1.3), derived from the project type bound
  $t\le e-1+\ell-q$.
* New exact ideal boxes $(8,4,4)$ and $(7,6,5)$ with 2,332,797 ideal pairs
  verified with zero failures for node 3 and $G$, and with sharp equality
  checks.

**Not claimed / remains open.**
* Node 3 for general (not necessarily almost symmetric) numerical
  semigroups with $2\le r\le e-1$ remains open; this package only settles
  the almost symmetric class (together with the previously known
  symmetric/pseudo-symmetric, MED, gluing and small-eye cases).
* The restricted $H$ inequality $2c\le(e+1)(\ell+\eta)$ (and its sharp
  constant $2$) is **not** proved here globally; our boxes only record
  the checked fact that on almost symmetric ideals with $e<m,r<e$ its
  minimum is $2$ (example $S=\langle4,5,7\rangle$).
* No counterexample to node 1, node 3, $G$, $H_{\rm res}$ or Wilf's
  conjecture is produced; no claim is made about general $W_0\ge-p_q$.
