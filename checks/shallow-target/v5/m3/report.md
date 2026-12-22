# Shallow target III — member m3: strict Wilf inequality outside the four-generated conductor-free case

**Swarm.** `smxyih9bx`, member `m3` (direction `d6`).
**Date.** 2026-12-22.
**Files in this package.** `report.md`, `verify.py`, `certificate.json`.
**Single reproduction command (from the repository root).**
```bash
cd research/shallow-target-3/m3 && python3 verify.py
```
All arithmetic in the proof and verifier is exact integer or exact `Fraction`
arithmetic; no floating point occurs in any certificate assertion.

---

## 1. Main theorem

Let $S\ne\mathbb N$ be a numerical semigroup with multiplicity $m$, conductor
$c$, minimal generating set $P$, embedding dimension $e=|P|$,
$L=S\cap[0,c)$, $\ell=|L|$, $n=|P\cap L|$,
$q=\lceil c/m\rceil$, $\rho=qm-c\in[0,m-2]$, $p_q=|P\cap[c,c+m)|$, and
\[
 W(S)=e\ell-c .
\]
Recall the Wilf-equality set of Svoray (Theorem A(2), `sources/svoray-2026.txt`
lines 100–121)
\[
 E_0=\{S:\ 4\le e(S)<m(S),\ W(S)=0\}.
\]

**Theorem 1 (m3).** Let $S\ne\mathbb N$ be a numerical semigroup with
$4\le e(S)<m(S)$.

1. If $n(S)\le 3$, or if $p_q(S)>0$, then $W(S)\ge 1$ (strictly positive).
2. If $W(S)=0$, then
   \[
   e(S)=4,\qquad n(S)=4,\qquad p_q(S)=0 .
   \]
3. Equivalently,
   \[
   \boxed{\ E_0=\{S:\ e(S)=4,\ m(S)>4,\ p_q(S)=0,\ W(S)=0\},\ }
   \]
   i.e. every Wilf-equality semigroup with $4\le e<m$ is four-generated and
   has all four minimal generators below the conductor.

The proof is an equality analysis of Svoray's Apéry-diagram inequality
(`sources/svoray-2026.txt` eq. (4.8) and the proof of Theorem A(3), lines
1264–1277 and 1468–1487).  The only external classification invoked is the
already established $q\le3$ equality list: for $q=2$, $W=0$ iff
$S=T_{m,2}$ or $S=\langle3,4\rangle$; for $q=3$, $W=0$ occurs only for
$T_{m,3}$ or the two-generated $\langle3,5\rangle,\langle4,5\rangle$ (Eliahou
2018, Corollary 6.5 and Remark 6.6; recorded in
`research/shallow-target-2/m5/report.md` §2.2 and `results/easy-axiom-1.md`).
In all these cases $e=2$ or $e=m$.

---

## 2. Corollaries

**Corollary 2 (strict Wilf for $e\ge5$ below the multiplicity).** If
$5\le e(S)<m(S)$, then $W(S)\ge 1$.  In particular Svoray's finite
exceptional set $E=E_-\cup E_0$ has no element with $e\ge5$ on its
$E_0$ part; every $W=0$ semigroup with $e<m$ is four-generated.

**Corollary 3 (no target-$\ell=q$ equality with $p_q>0$).** If
$4\le e<m$ and $p_q>0$, then $W\ge1$, so in particular the equality
$W=0$ never occurs in the $p_q>0$ slice.

**Corollary 4 (necessary conditions for the surviving four-generated case).**
If $W(S)=0$ and $4\le e(S)<m(S)$, then in addition to $e=n=4$ and
$p_q=0$, one has
\[
 q\ge4,\qquad \Delta:=\ell-q\ge q+3,\qquad
 s:=m-e\ge5,\qquad m\ge9,\qquad t(S)\ge4 .
\]
*Proof.*  The cases $q\le3$ are excluded by the same $q\le3$ equality list
(all its equality semigroups have $e=2$ or $e=m$).  For $q\ge4$, the theorem
of `results/shallow-target-2.md` (3.1) proves
$W_0+p_q\ge1$ when $n\ge3$ and $\Delta\le q+2$; but $p_q=0$ and $W=0$
give $W_0=W=0$, contradiction.  Hence $\Delta\ge q+3$.  From $W=0$,
$W=e\Delta-qs+\rho$ gives $qs=4\Delta+\rho\ge4(q+3)>4q$, so $s\ge5$ and
$m=e+s\ge9$.  Finally, if $t(S)\le3$ then $e=4\ge t+1$, and Marashdeh's
equality classification (Theorem 6.4, as recorded in
`research/atlas-2/m5/report.md` Theorem 1) forces $e=2$ or $S=T_{m,k}$,
impossible for $e=4<m$; hence $t\ge4$. $\square$

**Corollary 5 (consequence for Goal 1, $p_q=0$ slice).** If
$W_0(S)=-p_q(S)$ with $p_q(S)=0$ and $e(S)\ge4$, then $W(S)=W_0(S)=0$,
so by Theorem 1 $S$ is four-generated, $n=4$, $p_q=0$, $q\ge4$,
$\Delta\ge q+3$, $s\ge5$, $m\ge9$.  Thus any nonstandard equality
$W_0=-p_q$ in the $p_q=0$ slice is a four-generated Wilf-equality semigroup
in the surviving class.

---

## 3. Proof of Theorem 1

We use the Apéry-diagram notation of Svoray 2026, §2.1 and §4.3.  Put
$d=e-1$ and denote the non-$m$ minimal generators by $p_1,\dots,p_d$.  For
$x\in\mathbb N^d$, let $w(x)=\sum_i x_i p_i$, $\operatorname{supp}x=\{i:x_i>0\}$,
\[
 M=\max\operatorname{Ap}(S,m)=c+m-1,\qquad
 D_x=\Big\lfloor\frac{M-w(x)}{m}\Big\rfloor .
\]
Let $I\subset\mathbb N^d$ be the Apéry diagram (a down-set of size $m$ mapping
bijectively onto $\operatorname{Ap}(S,m)$; Svoray Lemma 2.3).  For $x\in I$
put
\[
 r_j(x)=[x_jp_j]_m,\qquad
 \kappa(x)=\Big\lfloor\frac{\sum_{j=1}^d r_j(x)}m\Big\rfloor .
\]
Svoray eq. (4.8) states
\[
 W=\sum_{x\in I}\Big(\sum_{j=1}^d C_j(x)-\kappa(x)\Big),
 \qquad C_j(x)\ge0, \tag{3.1}
\]
where $C_j(x)=\lfloor(M-w(T_j(x))+r_j(x))/m\rfloor$ and $T_j(x)$ is the
top of the $j$-line through $x$.  In particular, if $x_j=0$ and the
$j$-line through $x$ consists only of $x$, then $T_j(x)=x$,
$r_j(x)=0$, and
\[
 C_j(x)=D_x. \tag{3.2}
\]

Let
\[
 B=\{j\in\{1,\dots,d\}:p_j<c\},\qquad s:=|B|=n-1,
\]
\[
 A=\{j\in\{1,\dots,d\}:p_j\ge c\},\qquad a:=|A|=p_q=e-n .
\]
(Here $e<m$ implies $c>m$, so $m$ itself is one of the $n$ primitive
generators below $c$, whence $|B|=n-1$ and $|A|=e-n=p_q$; every minimal
generator above $c$ lies in $[c,c+m)$ since $p\ge c+m$ would decompose as
$m+(p-m)$.)

**Step 1 (support restriction).**  Every $x\in I$ with $|\operatorname{supp}x|\ge2$
has $\operatorname{supp}x\subseteq B$.  Indeed, if $j\in A$ and $x$ has
another nonzero coordinate $i$, then $w(x)\ge p_j+p_i\ge c+(m+1)>M=c+m-1$,
impossible since $w(x)\le M$.  Also a word using $j\in A$ can only be $e_j$:
$2p_j\ge2c>M$.  For $j\in A$, $p_j\in\operatorname{Ap}(S,m)$ and
$D_{e_j}=\lfloor(M-p_j)/m\rfloor=0$.

**Step 2 (the basic lower bound).**  For every nonzero $y\in I$ with
$\operatorname{supp}y\subseteq B$ and every $j\in A$, we have $y_j=0$ and
$w(y)+p_j\ge(m+1)+c>M$, so the $j$-line through $y$ is the singleton
$\{y\}$.  By (3.2), $C_j(y)=D_y$.  Selecting these terms in (3.1) and
using $C_j(x)\ge0$ for all other terms gives
\[
 W\ge a\sum_{\substack{y\in I\setminus\{0\}\\ \operatorname{supp}y\subseteq B}} D_y
   -\sum_{x\in I}\kappa(x). \tag{3.3}
\]
Now $\kappa(x)=0$ if $|\operatorname{supp}x|\le1$ (one residue is $<m$).
If $|\operatorname{supp}x|=r+1\ge2$, then $\operatorname{supp}x\subseteq B$
by Step 1, and $\kappa(x)\le r$ because it is the floor of a sum of $r+1$
residues each $<m$.  Distribute $\kappa(x)$ equally among the $r+1$ words
$y\in I$ obtained by setting one positive coordinate of $x$ to zero.  For a
fixed nonzero $y$ with $r_y=|\operatorname{supp}y|\ge1$, a word $x$ assigning a
share to $y$ has the form $x=y+t e_i$ with $i\in B\setminus\operatorname{supp}y$
and $t\ge1$.  Since $w(x)\le M$ and $p_i>m$,
\[
 t\le \Big\lfloor\frac{M-w(y)}{p_i}\Big\rfloor
   \le \Big\lfloor\frac{M-w(y)}m\Big\rfloor=D_y .
\]
There are at most $s-r_y$ possible directions $i$, so the total assigned to
$y$ is at most
\[
 (s-r_y)D_y\cdot\frac{r_y}{r_y+1}
 =\frac{r_y(s-r_y)}{r_y+1}\,D_y .
\]
Let $\operatorname{assigned}(y)$ be the total share received by $y$.  Then
$\sum_y\operatorname{assigned}(y)=\sum_x\kappa(x)$, and (3.3) gives the exact
form
\[
 \boxed{\ 
 W\ge\sum_{\substack{y\in I\setminus\{0\}\\ \operatorname{supp}y\subseteq B}}
 \Big(a-\frac{r_y(s-r_y)}{r_y+1}\Big)D_y .
 \ } \tag{3.4}
\]
All terms on the right are nonnegative whenever $a\ge\max_{1\le r\le s-1}
r(s-r)/(r+1)$; for $s\le3$ this maximum is $1$.

**Step 3 (small $s$).**  If $e<m$, then $s\ge1$: if $s=0$ all $p_i\ge c$,
so $I=\{0,e_1,\dots,e_d\}$ has size $e$, contradicting $|I|=m>e$.
For $i\in B$, $w(e_i)=p_i<c$ gives $M-p_i\ge c+m-1-(c-1)=m$, so
\[
 D_{e_i}\ge1 . \tag{3.5}
\]

* $s=1$ ($n=2$).  Then $r_y=1$ only and $r(1-r)/(r+1)=0$; (3.4) and (3.5)
  give $W\ge aD_{e_1}\ge a\ge1$ (indeed $a=e-2\ge2$).
* $s=2$ ($n=3$).  The coefficients in (3.4) are $a-\frac12\ge\frac12$
  for $r_y=1$ (as $a=e-3\ge1$) and $a$ for $r_y=2$.  Applying (3.5) to
  $y=e_1,e_2$ gives $W\ge\frac12+\frac12=1$.
* $s=3$ ($n=4$).  The coefficients are
  \[
  r=1:\ a-1,\qquad r=2:\ a-\frac23,\qquad r=3:\ a .
  \]
  If $a\ge2$, then the terms $y=e_1,e_2,e_3$ give
  $W\ge3(a-1)\ge3>0$.  Thus it remains to rule out $W=0$ when $a=1$
  (which forces $e=n+a=5$).

**Step 4 (exclusion of $s=3$, $a=1$).**  Assume $s=3$, $a=1$ and $W=0$.
The coefficients in (3.4) are $0,\frac13,1$ for $r=1,2,3$.  Since every term
in the derivation is nonnegative and $W=0$, all of them vanish:

(i) $D_y=0$ for every $y\in I\setminus\{0\}$ with $\operatorname{supp}y\subseteq B$
and $r_y\ge2$;

(ii) $\operatorname{assigned}(y)=D_y$ for every $y$ with
$\operatorname{supp}y\subseteq B$ and $r_y=1$ (because $a=1$ and
$\operatorname{assigned}(y)\le\frac{r(s-r)}{r+1}D_y=D_y$).

Apply (ii) to $y=e_i$, $i\in B=\{1,2,3\}$.  By (3.5), $D_i:=D_{e_i}\ge1$.
The words $x=y+t e_j$ contributing to $e_i$ lie in the two directions
$j\in B\setminus\{i\}$ and satisfy $t\le\lfloor(M-p_i)/p_j\rfloor\le D_i$.
Each contributes at most $1/2$.  Hence equality
$\operatorname{assigned}(e_i)=D_i$ forces, for both $j\ne i$, the maximal
count:
\[
 \Big\lfloor\frac{M-p_i}{p_j}\Big\rfloor=D_i,
 \qquad\text{so}\qquad
 D_i p_j\le M-p_i . \tag{3.6}
\]
Moreover all $t=1,\dots,D_i$ extend legally; in particular
\[
 e_i+e_j\in I\qquad\text{and}\qquad e_i+D_i e_j\in I . \tag{3.7}
\]
By (i), $D_{e_i+e_j}=0$ from (3.7).

Write $M-p_i=mD_i+r_i$ with $0\le r_i<m$.  Since $p_j>m$, put
$u_j:=p_j-m\in\mathbb Z_{\ge1}$.  From (3.6),
$D_i(m+u_j)\le mD_i+r_i$, i.e. $D_i u_j\le r_i$.  If $D_i\ge2$, then
$0<u_j\le r_i/D_i<r_i<m$, and
\[
 M-p_i-p_j=m(D_i-1)+(r_i-u_j),\qquad 0<r_i-u_j<m,
\]
so $D_{e_i+e_j}=D_i-1\ge1$, contradicting $D_{e_i+e_j}=0$.  Therefore
\[
 D_i=1\qquad\text{for all }i=1,2,3. \tag{3.8}
\]
Now $M-p_i=m+r_i$ gives $r_i=c-1-p_i\in[0,m-1]$, i.e.
\[
 c-m\le p_i\le c-1 \qquad(i=1,2,3). \tag{3.9}
\]
Also (3.6) with $D_i=1$ and $r_i<m$ gives, for $j\ne i$,
$p_j\le m+r_i<2m$.  Choosing an $i\ne j$ for each $j$, we get $p_j<2m$
for all $j=1,2,3$.  Together with $p_j\ge c-m$ from (3.9), this yields
\[
 c<3m . \tag{3.10}
\]
Because $e<m$ and $e=5$, we have $m\ge6$ and $2\le q=\lceil c/m\rceil\le3$.
For $q=2$ (i.e. $c\le2m$), the established classification gives
$W=0\Rightarrow S=T_{m,2}$ or $S=\langle3,4\rangle$; for $q=3$ ($2m<c\le3m$)
it gives $W=0\Rightarrow S=T_{m,3}$ or $S\in\{\langle3,5\rangle,\langle4,5\rangle\}$.
All these have $e=2$ or $e=m$, while our $S$ has $e=5<m$, contradiction.
This excludes $s=3,a=1$.

Thus $W\ge1$ whenever $4\le e<m$ and either $n\le3$ or $p_q>0$; and the only
remaining possibility for $W=0$ is $n=4$, $a=p_q=0$, $e=n+a=4$.  This proves
Theorem 1 and (3). $\square$

---

## 4. Exact verification

The package verifier `verify.py` performs the following exact checks (all
using Python integers / `fractions.Fraction`):

* It enumerates **every** valid Kunz vector with $2\le m\le7$ and
  $1\le k_r\le8$: **54,508 rows** (`m=2..7`: 8, 43, 289, 1,380, 9,350,
  43,438).  For every row all invariants ($c,q,\rho,\ell,e,n,p_q,W,W_0$) are
  recomputed from the Apéry set and the exact identities
  $W=W_0+p_q(\ell-q)=e\Delta-qs+\rho$ and $e=n+p_q$ are checked.
* In that box there are **68** rows with $W=0$; all have $e=2$ or $e=m$, none
  lies in the surviving class $(e,n,p_q)=(4,4,0)$.
* The strict theorem is checked on **14,565 rows** with $4\le e<m$ and
  $(n\le3$ or $p_q>0)$: every one has $W\ge1$ (zero violations).
* The Apéry-diagram inequality (3.4) is checked directly on **9,404 rows**
  with $n\le4$, $e<m$, $p_q\ge1$ by constructing the lexicographically
  minimal Apéry diagram $I$ (Svoray Lemma 2.3), verifying its down-set
  property and testing the exact `Fraction` inequality; **2,995** of these
  rows are the critical $n=4,p_q=1$ configuration (all with $W\ge11$ in the
  box).  Zero violations.
* Explicit generator checks:
  * the surviving-class witness $\langle9,10,12,13\rangle$ has
    $m=9,c=18,q=2,\rho=0,\ell=5,e=4,n=4,p_q=0,W=W_0=2$;
  * $\langle5,6,13,14\rangle$ has $e=4,n=2,p_q=2,W=2$;
  * the classical equality cases $\langle3,4\rangle$ ($e=2,W=0$) and
    $T_{5,3}=\langle5,16,17,18,19\rangle$ ($e=m=5,W=0$);
  * 86 coprime two-generated rows $\langle m,a\rangle$ ($3\le m\le14$)
    and 72 $T_{m,k}$ rows ($2\le m\le10$, $1\le k\le8$) satisfy
    $e=2$, resp. $e=m$, and $W=0$.

The exact certificate is written to `certificate.json`; the last line of the
run is `"conclusion": "ALL EXACT CHECKS PASSED"`.

---

## 5. What is proved and what is not

**Proved (analytic).**
* Theorem 1 and Corollaries 2–5 above, in particular
  $E_0=\{S:4\le e<m,\ W=0\}=\{S:e=4,\ m>4,\ p_q=0,\ W=0\}$.
* Consequently, the Moscariello–Sammaritano equality question
  $W(S)=0$ with $e<m$ reduces exactly to the open four-generated case
  $e=4,p_q=0$; and any counterexample to Marashdeh's Conjecture 7.6
  ($W=0\Rightarrow e=t+1$) or to the $p_q=0$ slice of Target (E) must lie in
  that same class, with $q\ge4$, $\Delta\ge q+3$, $s\ge5$, $m\ge9$, $t\ge4$.

**Not proved.**
* The remaining four-generated case $e=4$, $m>4$, $p_q=0$, $W=0$ is not
  excluded.  No such semigroup is known (all prior censuses through genus
  35 and the boxes checked here have none); the verifier exhibits the
  smallest simple member of the class with $W>0$:
  $\langle9,10,12,13\rangle$, $W=2$.
* No counterexample to Wilf's conjecture, no general completion inequality,
  and no full equality classification beyond the reduction above is claimed.
* The finite $q\le3$ equality classification and the $\Delta\le q+2$ target
  theorem are cited from the existing record, not reproved here.
