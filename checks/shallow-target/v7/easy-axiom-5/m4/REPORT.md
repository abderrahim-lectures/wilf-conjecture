# Easy-axiom V — member `m4` (swarm `smxyoavkc`): unconditional $C(S)\ge0$ and node 3 for $r=m$

**Member.** `m4` (direction `d6`).
**Date.** 2026-12-22.
**Status.** Complete proofs of:
1. the deficit-localization lemma for Kunz vectors (Lemma 1.1 below);
2. the conductor inequality
   $C(S):=(m+e)\ell-2c\ge 0$ for **every** proper numerical semigroup, with
   equality iff $S=T_{m,q}=\{0,m,\ldots,(q-1)m\}\cup[qm,\infty)$ (Theorem 1.4);
3. node 3 ($\operatorname{slack}\ge0$) for **every** proper $S$-ideal
   with $r=m$ minimal ideal generators, unconditionally, with equality
   classified (Theorem 1.5); and
4. the vanishing of the residual region left open by Theorem 2.4 of
   `results/easy-axiom-4.md` for the conductor inequality (Corollary 1.6).

All arithmetic in proofs, verifier and certificate is exact integer; no
floating point occurs in any certificate assertion.

---

## 0. Notation and exact identities

Let $S\ne\mathbb N$ be a proper numerical semigroup with multiplicity $m\ge2$,
conductor $c$, minimal generating set $P$, $e=|P|$, $L=S\cap[0,c)$,
$\ell=|L|$, $q=\lceil c/m\rceil$, $\rho=qm-c\in[0,m-2]$, $g=c-\ell$,
$s=m-e$. For a proper numerical semigroup $S\ne\mathbb N$ one has $m\ge2$
and $e\ge2$ (if $e=1$, then $P=\{m\}$ and $S=m\mathbb N$ is not cofinite
for $m\ge2$).

In Kunz coordinates $k_r\ge1$, $w_r=k_rm+r$ ($1\le r\le m-1$),
$q=\max_r k_r$. Put
$$r_{\max}:=\max\{r\in\{1,\ldots,m-1\}:k_r=q\},\qquad
 \rho=m-1-r_{\max};$$
indeed $c=\max_r w_r-m+1=qm+r_{\max}-m+1=qm-(m-1-r_{\max})$, so
$\rho=m-1-r_{\max}$. Define
$$b_r:=\begin{cases}q,&r\le r_{\max},\\ q-1,&r>r_{\max},\end{cases}
 \qquad d_r:=b_r-k_r\ge0,\qquad
 \varepsilon_r:=\begin{cases}0,&r\le r_{\max},\\1,&r>r_{\max},\end{cases}$$
$$\delta_r:=q-k_r=d_r+\varepsilon_r .
$$
The exact identity from `results/easy-axiom-4.md` §0 (and elementary count
of $S\cap[0,c)$ by residues) is
$$q=\max\nolimits_r k_r,\qquad
 D_q:=\sum_{r=1}^{m-1}(q-k_r)=\Delta+\rho,\qquad
 \Delta:=\ell-q=\sum_{r=1}^{m-1}d_r, \tag{0.1}
$$
and
$$W=e\ell-c=e\Delta-sq+\rho=eD_q-sq-(e-1)\rho,\qquad s=m-e. \tag{0.2}$$
For $R=\{r\in\{1,\ldots,m-1\}:\exists a,b\in\{1,\ldots,m-1\},\ w_r=w_a+w_b\}$
we have $|R|=s=m-e$. If $r\in R$ and $w_r=w_a+w_b$, write
$a+b=r+\sigma m$ with $\sigma\in\{0,1\}$ (the case $a+b=m$ gives $r=0$,
impossible). Comparing coefficients of $m$ gives
$$k_r=k_a+k_b+\sigma,\qquad
 \delta_a+\delta_b=q+\delta_r+\sigma. \tag{0.3}$$
We also use
$$C(S):=(m+e)\ell-2c=(m+e)\Delta+2\rho-sq=2W+s\ell. \tag{0.4}$$
For a proper nonempty $S$-ideal $E=B+S$ with $r=|B|$ minimal, $D_0=S\setminus E$,
$\delta=|D_0|$, $\alpha=\max(0,\max D_0-F(S))$, $\eta=\ell+\alpha-\delta$,
the exact slack identity recalled in `results/easy-axiom-4.md` §0 is
$$\operatorname{slack}
 =(e+r)(\ell+\eta)-2c+(e+r-2)\alpha. \tag{0.5}$$
Moreover $\eta=|E\cap[0,c+\alpha)|$: because
$D_0\subseteq[0,c+\alpha)$ (if $\alpha>0$, $\max D_0=F(S)+\alpha=c+\alpha-1$;
if $\alpha=0$, $\max D_0\le F(S)=c-1$),
$$|E\cap[0,c+\alpha)|
 =|L\setminus D_0|+\bigl|[c,c+\alpha)\setminus D_0\bigr|
 =\ell+\alpha-\delta=\eta, \tag{0.6}$$
hence $\eta\ge0$. We also have $\eta=0\iff E=[c+\alpha,\infty)$: the
forward implication follows since $E\cap[0,c+\alpha)=\varnothing$ and every
integer $t\ge c+\alpha$ lies in $S$ and is larger than $M:=\max D_0$
(note $M\le c+\alpha-1$; if $E$ were not proper, $E$ is proper by
assumption, so $D_0\ne\varnothing$ because $0\notin E$), hence $t\in E$;
the converse is immediate.

---

## 1. Deficit localization and the conductor inequality

### Lemma 1.1 (deficit localization)

With the notation of §0:

1. For every decomposition $r\in R$ with witness $w_r=w_a+w_b$
   ($a,b\in\{1,\ldots,m-1\}$), one has $r\notin\{a,b\}$ and
   $$d_a+d_b-d_r=q+\sigma-\varepsilon_a-\varepsilon_b+\varepsilon_r\ \ge\ q-1. \tag{1.1}$$
2. If $\Delta\le q-2$, then $s\le1$ (in particular every witness pair is a
   loop $a=b$ and there is at most one loop endpoint).
3. If $\Delta=q-1$, then $s\le3$.
4. Consequently, if $s\ge2$ and $\Delta<q$, then
   $$\Delta=q-1\qquad\text{and}\qquad s\le3. \tag{1.2}$$

#### Proof

(1) From (0.3), if $r=a$ then $k_r=k_r+k_b+\sigma$, impossible because
$k_b\ge1,\sigma\ge0$; similarly $r\ne b$. Rewrite (0.3) using
$k_r=q-\delta_r=q-d_r-\varepsilon_r$:
$$q-d_r-\varepsilon_r
 =(q-d_a-\varepsilon_a)+(q-d_b-\varepsilon_b)+\sigma,$$
which rearranges to
$$d_a+d_b-d_r=q+\sigma-\varepsilon_a-\varepsilon_b+\varepsilon_r. \tag{1.3}$$
Put $\tau:=\sigma-\varepsilon_a-\varepsilon_b+\varepsilon_r$. Since
$\sigma\in\{0,1\}$ and $\varepsilon_x\in\{0,1\}$, we have $\tau\ge-2$.
If $\tau=-2$, then necessarily $\sigma=0$, $\varepsilon_a=\varepsilon_b=1$,
$\varepsilon_r=0$. Then $a,b>r_{\max}$ and $\sigma=0$ means $a+b=r<m$;
hence $r=a+b\ge2(r_{\max}+1)>r_{\max}$, contradicting
$\varepsilon_r=0$ (which means $r\le r_{\max}$). Thus $\tau\ge-1$, which
gives (1.1). (This argument also covers the loop case $a=b$.)

(2) Assume $\Delta\le q-2$.
If a witness had $a\ne b$, then, since $r\notin\{a,b\}$ and $d_r\ge0$,
$$d_a+d_b-d_r\le d_a+d_b\le\sum_x d_x=\Delta\le q-2,$$
contradicting (1.1). Hence every witness is a loop $a=b$. For a loop,
(1.3) reads
$$2d_a-d_r=q+\tau\ge q-1\ge\Delta+1>0,$$
so $d_a\ge\lceil(q-1)/2\rceil$ (also $d_a>0$). If there were two distinct
loop endpoints $a\ne b$, then
$$\Delta\ge d_a+d_b\ge 2\Bigl\lceil\frac{q-1}{2}\Bigr\rceil>q-2,$$
a contradiction. Thus at most one loop endpoint exists, and a loop endpoint
$a$ determines the residue $2a\bmod m$; hence $s\le1$.

(3) Assume $\Delta=q-1$. If $q=1$, then $k_r=1$ for all $r$, so
$c=m$ and every nonzero Apéry element is $\ge c=m$, while the largest
Apéry element is $2m-1<2m$; no two nonzero Apéry elements sum to an Apéry
element, so $s=0\le3$. Assume henceforth $q\ge2$, so $\Delta=q-1>0$. Let
$H:=\{x\in\{1,\ldots,m-1\}:d_x>0\}$; then $|H|\ge1$ and
$\sum_{x\in H}d_x=\Delta=q-1$.

*Non-loop witnesses.* If $a\ne b$ is a witness, (1.1) gives
$q-1=\Delta\ge d_a+d_b-d_r\ge q+\tau\ge q-1$. Hence equality holds
throughout: $\tau=-1$, $d_a+d_b=\Delta$, $d_r=0$. Thus $H\subseteq\{a,b\}$.

*Loop witnesses.* If $a=b$ is a witness, (1.3) gives
$2d_a-d_r=q+\tau\ge q-1=\Delta$, so $2d_a\ge\Delta$ (as $d_r\ge0$) and
$d_a\ge\lceil\Delta/2\rceil\ge1$, in particular $a\in H$. Since
$3\lceil\Delta/2\rceil>\Delta$ for every integer $\Delta\ge1$, at most
two distinct loop endpoints exist; hence loops produce at most two
decomposable residues.

Now count loops and non-loops according to $|H|$:
* If $|H|\ge3$, no non-loop witness exists (it would need
  $H\subseteq\{a,b\}$), so $s\le2$.
* If $|H|=2$, any non-loop witness pair must be exactly $H$, giving at most
  one non-loop residue; loops give at most two residues; hence $s\le3$.
* If $|H|=1$, say $H=\{a\}$, there are no non-loop witnesses. Indeed, if
  $a\ne c$ were a non-loop witness, then the equality above gives
  $d_a=\Delta=q-1$, $d_c=0$, $d_r=0$, $\tau=-1$. Since
  $\delta_a=q-k_a\le q-1$ (because $k_a\ge1$) and
  $\delta_a=d_a+\varepsilon_a=q-1+\varepsilon_a\ge q-1$, we must have
  $\varepsilon_a=0$ and $\delta_a=q-1$. Rewriting (0.3) as
  $\delta_a+\delta_c=q+\delta_r+\sigma$, we get
  $\delta_c=1+\delta_r+\sigma$. But $d_c=0$ gives
  $\delta_c=\varepsilon_c\in\{0,1\}$, so $\delta_c=1$,
  $\varepsilon_c=1$ ($c>r_{\max}$), $\delta_r=0$, and $\sigma=0$.
  From $\delta_r=0$ we have $k_r=q$, hence $r\le r_{\max}$; from
  $\sigma=0$ we have $r=a+c>c>r_{\max}$, a contradiction. Thus only the
  loop at $a$ can occur, and $s\le1$.
In all cases $s\le3$.

(4) If $s\ge2$ and $\Delta<q$, then $\Delta\le q-1$. If $\Delta\le q-2$,
part (2) gives $s\le1$, contradiction. Hence $\Delta=q-1$, and part (3)
gives $s\le3$. $\square$

### Lemma 1.2 (zero deficit means no decompositions)

If $\Delta=0$, then $s=0$.

#### Proof

$\Delta=\sum_r d_r=0$ forces $d_r=0$ for all $r$, hence $k_r=b_r$.
For $r\le r_{\max}$, $w_r=qm+r\ge qm-\rho=c$; for $r>r_{\max}$,
$w_r=(q-1)m+r$ and
$c=qm-(m-1-r_{\max})=(q-1)m+r_{\max}+1$, so $w_r\ge c$. Thus every
nonzero Apéry element is at least $c$. Since $c\ge m$ (all $1,\ldots,m-1$
are gaps), for any two nonzero Apéry elements $w_a,w_b$ we have
$w_a+w_b\ge2c>c+m-1=\max_r w_r$, so $w_r=w_a+w_b$ is impossible. Hence
$R=\varnothing$ and $s=0$. $\square$

### Lemma 1.3 ($s=1$ forces positive $C$)

If $s=1$, then $\Delta\ge1$ and $C(S)>0$.

#### Proof

$\Delta\ge1$ follows from Lemma 1.2. Let $r$ be the unique decomposable
residue and let $a,b$ be a witness. Then $\delta_a+\delta_b\ge q$ by
(0.3). If $a\ne b$, then
$D_q=\sum_x\delta_x\ge\delta_a+\delta_b\ge q$; if $a=b$, then
$2\delta_a\ge q$ and $D_q\ge\delta_a\ge q/2$. Thus in both cases
$q\le2D_q=2(\Delta+\rho)$. Here $e=m-1$, and $e\ge2$ gives $m\ge3$.
Using (0.4),
$$C(S)=(2m-1)\Delta+2\rho-q
 \ge(2m-1)\Delta-2\Delta=(2m-3)\Delta>0. \quad\square$$

### Theorem 1.4 (unconditional conductor inequality)

For every proper numerical semigroup $S$,
$$C(S)=(m+e)\ell-2c\ \ge\ 0, \tag{1.4}$$
with equality if and only if
$S=T_{m,q}:=\{0,m,2m,\ldots,(q-1)m\}\cup[qm,\infty)$.

#### Proof

Use (0.4), $C=(m+e)\Delta+2\rho-sq$, and split by $s$.

* $s=0$. Then $e=m$, so $C=2m\Delta+2\rho\ge0$, with equality iff
  $\Delta=0$ and $\rho=0$. If $\Delta=0$, then $d_r=0$ for all $r$, and
  $\rho=0$ means $r_{\max}=m-1$; therefore $b_r=q$ for every $r$ and
  $k_r=q$ for every $r$. This is exactly the Kunz vector of
  $T_{m,q}$ (whose Apéry elements are $qm+r$, $1\le r\le m-1$), and
  conversely $T_{m,q}$ has $k_r=q$, $\Delta=0$, $\rho=0$, $C=0$.

* $s=1$. Lemma 1.3 gives $C>0$.

* $s\ge2$. If $\Delta\ge q$, then, using $m+e=2e+s$,
  $$C=(m+e)\Delta+2\rho-sq
   \ge(m+e)q-sq+2\rho=2eq+2\rho>0.$$
  If $\Delta<q$, Lemma 1.1(4) gives $\Delta=q-1$ and $s\le3$. Since
  $\Delta\ge1$ (if $\Delta=0$, Lemma 1.2 gives $s=0$), we have $q\ge2$.
  Then
  $$C=(2e+s)(q-1)+2\rho-sq=2e(q-1)-s+2\rho
   \ge 4-3=1>0,$$
  because $e\ge2$, $s\le3$, $\rho\ge0$.

Thus $C\ge0$ always, and equality occurs only in the $s=0$ case, with
$\Delta=\rho=0$, i.e. exactly for $S=T_{m,q}$. $\square$

### Corollary 1.5 (node 3 for $r=m$)

Let $E$ be a proper nonempty $S$-ideal with $r=m$ minimal ideal generators.
Then
$$\operatorname{slack}
 =C(S)+(m+e)\eta+(m+e-2)\alpha\ \ge\ 0. \tag{1.5}$$
Equality holds if and only if $S=T_{m,q}$ and $E=[c,\infty)$.

#### Proof

Formula (0.5) with $r=m$ gives
$\operatorname{slack}=(e+m)(\ell+\eta)-2c+(e+m-2)\alpha
=C(S)+(m+e)\eta+(m+e-2)\alpha$.
By Theorem 1.4, $C(S)\ge0$; by (0.6), $\eta\ge0$; and
$\alpha\ge0$, $m+e-2\ge2>0$. Hence $\operatorname{slack}\ge0$.

For equality, all three nonnegative terms must vanish:
$C(S)=0$, $\eta=0$, and $\alpha=0$ (since $m+e-2>0$). By Theorem 1.4,
$C(S)=0$ iff $S=T_{m,q}$. By the equality case of (0.6),
$\eta=0$ iff $E=[c+\alpha,\infty)$; together with $\alpha=0$ this gives
$E=[c,\infty)$. Conversely, for $S=T_{m,q}$ and $E=[c,\infty)$ one has
$\alpha=\eta=0$ and $C(S)=0$, so $\operatorname{slack}=0$. $\square$

### Corollary 1.6 (the residual open region of Easy-axiom IV is empty)

There is no proper numerical semigroup satisfying all the residual
conditions left open after cases 1--8 of Theorem 2.4 in
`results/easy-axiom-4.md`, namely
$$s\ge2,\qquad \Delta<q,\qquad 2eq<(m+e-2)\rho,$$
and
$$\bigl(\Delta=0\bigr)\ \ \text{or}\ \ (2e-s+2)\Delta<2(s-2).$$

#### Proof

If $s\ge2$ and $\Delta<q$, Lemma 1.1(4) gives $\Delta=q-1$ and
$s\le3$; in particular $\Delta\ge1$ (since $\Delta=0$ would give $s=0$ by
Lemma 1.2). Since $e\ge2$ and $s\le3$,
$$2e-s+2\ge4-3+2=3>0,$$
so
$$(2e-s+2)\Delta\ge3\cdot1=3>2\ge2(s-2).$$
Thus neither alternative of the last condition can hold. $\square$

---

## 2. Exact verification

All verifications use exact integer arithmetic only (no floating point).

### 2.1 Python verifier `verify_m4.py`

`verify_m4.py` checks, independently of the C++ scan:

* all valid Kunz vectors with $3\le m\le8$ and $1\le k_r\le6$:
  **66,487 rows**. For each row it recomputes $q,r_{\max},\rho,c,w,R,s,e,\ell,g$,
  checks (0.1), (0.2), (0.4), the node-1 identity
  $eD_q-sq=W+(e-1)\rho$, Lemma 1.1 and $C(S)\ge0$. It finds
  **108** rows with $\Delta<q$ and $s\ge2$, all with $\Delta=q-1$ and
  $s\le3$, and **36** rows with $C(S)=0$, all of them $T_{m,q}$
  ($m=3,\ldots,8$, $q=1,\ldots,6$).
* a structured deficit scan for all valid Kunz vectors with
  $3\le m\le7$, $1\le q\le10$ and $\Delta<q$: **35,869 rows**; again
  **121** rows have $s\ge2$, all with $\Delta=q-1$ and $s\le3$; all
  satisfy Lemma 1.1 and $C\ge0$.
* sharpness witnesses (exact invariants):
  * $\Delta=q-2$, $s=1$: $m=4$, $k=(0,3,3,1)$: $q=3,\rho=1,\Delta=1,s=1,C=6$;
  * $\Delta=q-1$, $s=2$: $m=5$, $k=(0,3,1,1,2)$: $q=3,\rho=3,\Delta=2,s=2,C=16$;
  * $\Delta=q-1$, $s=3$: $m=7$, $k=(0,3,1,1,2,2,2)$:
    $q=3,\rho=5,\Delta=2,s=3,C=23$;
  * larger $q$: $m=5$, $k=(0,6,3,5,2)$: $q=6,\rho=3,\Delta=5,s=2,C=34$.
* the equality family $T_{m,q}$ for $2\le m\le12$, $1\le q\le6$
  (**66 rows**), verifying $C=0$ and $\operatorname{slack}([c,\infty))=0$;
* the node-3 formula (1.5) on **2,463** interval $r=m$ ideals
  $E=[b,\infty)$ ($b=c,c+1,c+2$) for all semigroups in small boxes
  $3\le m\le7$, $Q\in\{2,3\}$;
* consistency with the deterministic C++ output `scan_m4.out`
  (counts below) and its SHA-256.

The verifier writes `m4_certificate.json` and prints
`ALL CHECKS PASSED`.

### 2.2 Deterministic C++ scan `scan_m4.cpp`

Compiled with `g++ -O2 -std=c++17 scan_m4.cpp -o scan_m4`, run as
`./scan_m4 3 12 6 > scan_m4.out`. It enumerates all **23,126,149** valid
Kunz vectors with $3\le m\le12$, $1\le k_r\le6$ and checks all Kunz
inequalities, identities (0.1), (0.2), (0.4), Lemma 1.1 and $C(S)\ge0$.
Output summary (`SCAN_M4_OK`):

* `rows=23126149`, `ident_fail=0`;
* `lemma_checked=105276`, `lemma_fail=0`
  (with `lemma_a_checked=38420`, `lemma_a_fail=0`,
  `lemma_b_checked=66856`, `lemma_b_fail=0`);
* `delta_lt_q_s2=760`, and all 760 have $\Delta=q-1$ and $s\le3$;
* `Cneg=0`, `Czero=60`, `Czero_T=60`, `Czero_nontriv=0`
  (exactly 6 equality rows $T_{m,q}$ for each $m=3,\ldots,12$).

Saved SHA-256:
* `scan_m4.out`: `d56517d0b61dc54be4bd47245ed954e9ee29e20fec250ff6a008cdff5091ac35`
* `scan_m4.cpp`: `85941b41635be295ca97789c5964fc7132cde84e52f955aaa02329e3d6699539`

### 2.3 Reproduction

From the repository root:
```sh
bash research/easy-axiom-5/m4/run_all.sh
```
It compiles and runs `scan_m4.cpp`, regenerates `scan_m4.out`, runs
`verify_m4.py`, and exits $0$ iff all checks pass.

---

## 3. What is proved, what remains open

**Proved in this package.**

* Lemma 1.1: for every proper numerical semigroup,
  $\Delta\le q-2\Rightarrow s\le1$; $\Delta=q-1\Rightarrow s\le3$;
  hence $s\ge2,\Delta<q\Rightarrow \Delta=q-1,s\le3$.
* Theorem 1.4: $C(S)=(m+e)\ell-2c\ge0$ for every proper numerical
  semigroup, with equality if and only if $S=T_{m,q}$.
* Corollary 1.5: node 3 ($\operatorname{slack}\ge0$) holds for every
  proper $S$-ideal with $r=m$ minimal generators, unconditionally, with
  equality iff $S=T_{m,q}$ and $E=[c,\infty)$.
* Corollary 1.6: the residual open region for $C(S)$ in Easy-axiom IV is
  empty.

**Remains open (outside this direction).**

* Node 3 for general $2\le r\le m-1$ without the $r=m$ restriction, and
  $r\ge e$ without $W\ge0$.
* Restricted $H$ with $\eta\ge2$ for $q\ge3$ or $q=2,u\le s$; $S4$ for
  general $r<e$.
* Node 1 in the residual box. No counterexample to Wilf's conjecture, node
  1 or node 3 was found.

---

## 4. File list

* `REPORT.md` — this report.
* `verify_m4.py` — exact Python verifier, writes `m4_certificate.json`.
* `m4_certificate.json` — exact certificate of all checked finite data.
* `scan_m4.cpp` — deterministic C++ Kunz-box scanner (source).
* `scan_m4.out` — deterministic C++ scan output (SHA-256 above).
* `scan_m4.sha256` — SHA-256 hashes of `scan_m4.out` and `scan_m4.cpp`.
* `run_all.sh` — one-command reproduction script.
