# Shallow target III — member m1: Target (T) for small $s=m-e$ and for $n\ge s$

**Swarm.** `smxyih9bx`, member `m1` (direction `d7`).  
**Files in this package.** `report.md`, `verify.py`, `certificate.json`, `verify.out`.  
**Single exact reproduction command** (from the repository root):
```bash
cd research/shallow-target-3/m1 && python3 verify.py
```
It exits 0 in about 13 s, prints `STATUS PASS`, and writes `certificate.json`.  All
arithmetic in the verifier and the certificate is exact Python integer
arithmetic; no floating point is used.

---

## 0. Outcome

Let $S\ne\mathbb N$ be a numerical semigroup, $s=s(S):=m-e$ (the number of
decomposable nonzero Apéry elements with respect to $m$), $n=|P\cap L|$,
and $T$ the number of decomposable nonzero Apéry elements of positive Kunz
deficit ($d_r>0$).  Recall the target
\[
 \mathrm{(T)}:\qquad W_0(S)+p_q(S)\ge 0 .
\]

We prove:

* **Lemma 1 (strict-parent lemma).** If a decomposable nonzero Apéry element
  $w_r=w_a+w_b$ ($a,b\in\{1,\dots,m-1\}$), then
  \[
   d_a,d_b\ge d_r+1,\qquad d_a+d_b-d_r\in\{q-1,q,q+1\}
   \quad(\{q,q+1\}\text{ if }\rho=0).
  \]
* **Lemma 2 (new deficit-support bound).** If $s\ge2$, then
  \[
   q\le D+3,\qquad D:=\Delta-h=\sum_{v\in H}(d_v-1),
  \]
  where $H=\{v:d_v>0\}$ and $h=|H|$.  In particular $q\le\Delta-h+3$;
  this is stronger than the previously known $\Delta-h\ge\lfloor q/2\rfloor-1$.
* **Theorem 1 ($s\le1$).**
  * $s=0\Rightarrow W_0+p_q>0$.
  * $s=1\Rightarrow W_0+p_q\ge0$, with equality iff $S=\langle3,a\rangle$
    for some $a\ge4$ with $3\nmid a$.
* **Theorem 2 ($s\ge2$, $n\ge s$).**
  * If $n\ge s+1$, then $W_0+p_q>0$.
  * If $n=s$, then
    \[
      W_0+p_q=s(s+T-4+e_0)+\rho+p_q,\qquad e_0:=D+3-q\ge0 .
    \]
    Consequently:
    - $s\ge5$: $W_0+p_q>0$;
    - $s=4$: $W_0+p_q>0$ (equality would force
      $T=e_0=\rho=p_q=0$, hence $m=8,e=4,q=\Delta,W=0$, an element
      of $E_0$; m3's accepted Corollary 4
      (`research/shallow-target-3/m3/report.md`) proves every element
      of $E_0$ has $s\ge5$ and $m\ge9$, contradiction);
    - $s=3$, $n=3$: $W_0+p_q>0$ (uses Svoray's strict inequality
      $W>0$ for $e=3<m$, plus the boundary configuration $T=e_0=0$);
    - $s=2$, $n=2$: this is the previously established $n\le2$ range;
      $W_0\ge0$, and target equality holds iff $S=\langle4,a\rangle$
      with $a\ge5$ odd.
* **Corollary ($s\le2$).** For every numerical semigroup with $s\le1$, or
  with $s=2$ (using the prior $n\le2$ theorem for $n=2$ and Theorem 2 for
  $n\ge3$), the target holds.  Equality occurs iff
  \[
    S=\langle3,a\rangle\ (a\ge4,\ 3\nmid a)\qquad\text{or}\qquad
    S=\langle4,a\rangle\ (a\ge5\text{ odd}).
  \]
  In both cases $e=2$ and $p_q=0$, consistent with Conjecture (E).  More
  generally, for every $s\ge2$, the target holds whenever $n\ge s$, and
  the only equality there is the prior case $s=2,n=2$.

**Scope and honest gaps.** No counterexample to (T) or (E) is found.  The
cases $s\ge2$ with $n<s$ remain open here (for $s=2$ this is only the
already-proved $n\le2$ range).  For $s\ge2$ and $n\ge s$ the target is
proved with equality only in the prior two-generated case $(s,n)=(2,2)$,
$S=\langle4,a\rangle$ ($a\ge5$ odd).  No claim is made about Wilf's
conjecture in general.

---

## 1. Notation and exact identities

For $S\ne\mathbb N$: multiplicity $m$, conductor $c$, primitive set $P$,
$e=|P|$, $L=S\cap[0,c)$, $\ell=|L|$, $n=|P\cap L|$,
$q=\lceil c/m\rceil$, $\rho=qm-c\in[0,m-2]$, $X=\operatorname{Ap}(S,m)$,
$p_q=|P\cap I_q|$, $d_q=m-p_q$, $W_0=n\ell-qd_q+\rho$,
$W=e\ell-c$.  Write the Apéry elements as $w_r=r+mk_r$
($1\le r\le m-1$), $k_r\ge1$, $q=\max_r k_r$, and
\[
 b_r=\begin{cases}q,&r\le m-1-\rho,\\ q-1,&r>m-1-\rho,\end{cases}
 \qquad d_r:=b_r-k_r\ge0,\qquad
 \Delta:=\ell-q=\sum_{r=1}^{m-1}d_r .
\]
Let level $\lambda_r:=\lfloor(w_r+\rho)/m\rfloor$ (so $w_r\in I_{\lambda_r}$).
We record:
\[
 d_r=q-\lambda_r\quad(1\le r\le m-1).
\tag{1.1}
\]
Indeed, if $r\le m-1-\rho$ then $w_r+\rho=r+mk_r+\rho$ with
$1\le r+\rho\le m-1$, so $\lambda_r=k_r$ and $d_r=q-k_r$; if
$r>m-1-\rho$ then $r+\rho\ge m$, so $\lambda_r=k_r+1$ and
$d_r=(q-1)-k_r=q-\lambda_r$.

Let
\[
 H:=\{r\in\{1,\dots,m-1\}:d_r>0\},\qquad h:=|H|,\qquad
 D:=D_{\rm prof}=\Delta-h=\sum_{v\in H}(d_v-1).
\]
A nonzero Apéry element $w_r$ is **decomposable** if
$w_r=w_a+w_b$ for some $a,b\in\{1,\dots,m-1\}$.  The standard
primitive/Apéry correspondence gives
\[
 e=1+\#\{\text{primitive nonzero Apéry elements}\},\qquad
 s=m-e=\#\{\text{decomposable nonzero Apéry elements}\}.
\]
Let $T$ be the number of decomposable $w_r$ with $d_r>0$ (i.e. $r\in H$)
and $\alpha_q$ the number with $d_r=0$ (then $\lambda_r=q$, hence
$w_r\in I_q$).  Since $d_r=0\iff\lambda_r=q$, the nonzero Apéry elements
partition into the $h$ elements of $H$ and the $m-1-h$ zero-deficit
elements, the latter being the $p_q$ primitive elements in $I_q$ and the
$\alpha_q$ decomposable ones.  Hence
\[
 s=T+\alpha_q,\qquad n=1+h-T,\qquad m=1+h+p_q+\alpha_q .
\tag{1.2}
\]
Moreover every $d_v\ge1$ for $v\in H$, so
\[
 \Delta=\sum_{v\in H}d_v=h+D\ge h.
\tag{1.3}
\]
The target quantity is the standard exact identity
\[
 W_0+p_q=n\Delta-qs+\rho+p_q .
\tag{1.4}
\]
(From $W_0=n\ell-qd_q+\rho$, $\ell=q+\Delta$ and
$d_q=m-p_q=(n+p_q+s)-p_q=n+s$.)

---

## 2. Lemma 1: strict parent inequalities

Let $w_r=w_a+w_b$ with $a,b\in\{1,\dots,m-1\}$.  Put
$u_t:=w_t+\rho-\lambda_t m\in[0,m)$ for each nonzero Apéry element.  Then
\[
 w_r+\rho=(w_a+\rho)+(w_b+\rho)-\rho
 =(\lambda_a+\lambda_b)m+(u_a+u_b-\rho),
\]
so
\[
 \lambda_r=\lambda_a+\lambda_b+\kappa,\qquad
 \kappa:=\Big\lfloor\frac{u_a+u_b-\rho}{m}\Big\rfloor\in\{-1,0,1\}.
\tag{2.1}
\]
Every nonzero Apéry element is at least $m$, hence $\lambda_a,\lambda_b\ge1$.
Since $w_r=w_a+w_b\ge w_a+m$ and each level interval has length $m$,
$\lambda_r\ge\lambda_a+1$ and similarly $\lambda_r\ge\lambda_b+1$.  By
(1.1), $d_a=q-\lambda_a\ge q-(\lambda_r-1)=d_r+1$, and likewise
$d_b\ge d_r+1$.  Also
\[
 d_a+d_b-d_r=q-(\lambda_a+\lambda_b-\lambda_r)=q+\kappa\in\{q-1,q,q+1\}.
\]
If $\rho=0$ then $u_a,u_b\ge0$, so $\kappa\in\{0,1\}$ and
$d_a+d_b-d_r\in\{q,q+1\}$. This proves Lemma 1. $\square$

In particular, for every witness pair $\{a,b\}$ of a decomposable $w_r$,
both $a,b\in H$ (since $d_a,d_b\ge d_r+1\ge1$) and
\[
 d_a+d_b\ge q-1+d_r\ge q-1,\qquad
 d_a+d_b\ge q\quad\text{if }d_r\ge1.
\tag{2.2}
\]

---

## 3. Lemma 2: the bound $q\le D+3$ for $s\ge2$

Assume $s\ge2$.  Choose two distinct decomposable Apéry residues
$r_1\ne r_2$ and witness pairs
$P_1=\{a_1,b_1\}$, $P_2=\{a_2,b_2\}$ for $w_{r_1},w_{r_2}$.  The
unordered pairs are distinct: if $P_1=P_2$, then
$w_{r_1}=w_{a_1}+w_{b_1}=w_{r_2}$, hence $r_1=r_2$ because distinct
Apéry elements are distinct modulo $m$ (and lie in distinct nonzero
residue classes).

For a non-loop pair $P_t=\{a,b\}$ ($a\ne b$), (2.2) gives
\[
 (d_a-1)+(d_b-1)=d_a+d_b-2\ge q-3.
\tag{3.1}
\]
For a loop $P_t=\{a,a\}$, Lemma 1 gives
$2d_a-d_r=C\in\{q-1,q,q+1\}$, so $2d_a\ge q-1$ and
\[
 d_a-1\ge \Big\lceil\frac{q-1}{2}\Big\rceil-1 .
\tag{3.2}
\]
Now $D=\sum_{v\in H}(d_v-1)$.

* If one of $P_1,P_2$ is non-loop, (3.1) already gives $D\ge q-3$.
* If both are loops, they are loops at two distinct vertices (the pairs
  are distinct); adding the two inequalities (3.2) gives
  \[
   D\ge 2\Big(\Big\lceil\frac{q-1}{2}\Big\rceil-1\Big)\ge q-3
  \]
  (trivial for $q\le3$; for $q\ge4$, check $q=2r$: $2(r-1)=q-2\ge q-3$,
  and $q=2r+1$: $2(r-1)=q-3$).

Thus always $D\ge q-3$, i.e. $q\le D+3$.  Also $h\ge2$ (on one vertex
there is only one loop pair, contradicting $s\ge2$), so
$D+3=\Delta-h+3\le\Delta+1$; in particular $q\le\Delta+1$.  $\square$

---

## 4. Theorem 1: the cases $s\le1$

### 4.1 $s=0$

Here $T=\alpha_q=0$ and (1.2) gives $n=1+h$, $m=1+h+p_q=e$.
Using (1.4),
\[
 W_0+p_q=n\Delta+\rho+p_q\ge0 .
\]
If equality held, then $n\Delta=\rho=p_q=0$; hence $\Delta=0$ (as $n\ge1$).
Then $\ell=q$ and all $d_r=0$, so
$S=\{0,m,\dots,(q-1)m\}\cup[qm-\rho,\infty)$ with $\rho=0$.  For this
semigroup $P\cap I_q=I_q\setminus\{qm\}$ has size $p_q=m-1\ge1$,
contradicting $p_q=0$.  Hence $W_0+p_q>0$.

### 4.2 $s=1$

Let $r$ be the unique decomposable nonzero Apéry residue, with witness
pair $\{a,b\}$.  By Lemma 1, $a,b\in H$,
$d_a,d_b\ge d_r+1$, and
$C:=d_a+d_b-d_r\in\{q-1,q,q+1\}$ ($\{q,q+1\}$ if $\rho=0$).  Put
$\sigma:=W_0+p_q$.

**Case 1: $d_r>0$.**
Then $T=1$, $\alpha_q=0$, $n=h\ge2$ (both $a,b$ and $r$ belong to $H$,
and $a,b\ne r$ since $d_a,d_b\ge d_r+1$).  Also $s=1$ gives
\[
 \sigma=h\Delta-q+\rho+p_q .
\]

* If $a\ne b$, then $H$ contains the three distinct residues $a,b,r$, and
  \[
   \Delta\ge d_a+d_b+d_r=C+2d_r\ge q-1+2=q+1.
  \]
  Hence $\sigma\ge3(q+1)-q>0$ (as $h\ge3$).
* If $a=b$, then $H$ contains $a$ and $r$ (distinct), so $h\ge2$ and
  \[
   \Delta\ge d_a+d_r=\frac{C+d_r}{2}+d_r\ge\frac{q-1+3d_r}{2}\ge\frac{q+2}{2}.
  \]
  Thus $q\le2\Delta-2$, and
  $\sigma\ge2\Delta-q\ge2$ (using $h\ge2$).

So in Case 1 always $\sigma>0$.

**Case 2: $d_r=0$.**
Then $T=0$, $\alpha_q=1$, $n=1+h$, and
\[
 \sigma=(1+h)\Delta-q+\rho+p_q .
\]

* If $a\ne b$, then $h\ge2$ and $\Delta\ge d_a+d_b=C\ge q-1$, so
  $q\le\Delta+1$.  Thus
  \[
   \sigma\ge(1+h)\Delta-(\Delta+1)=h\Delta-1\ge h^2-1\ge3>0 .
  \]
* If $a=b$, then $h\ge1$, $C=2d_a$, and $\Delta\ge d_a$.
  - If $h\ge2$, then $\Delta\ge d_a+1$, so
    $q\le C+1=2d_a+1\le2\Delta-1$ and
    \[
     \sigma\ge(1+h)\Delta-(2\Delta-1)=(h-1)\Delta+1\ge\Delta+1>0 .
    \]
  - If $h=1$, then $\Delta=d_a$ and $C=2\Delta\in\{q-1,q,q+1\}$
    (with $2\Delta\in\{q,q+1\}$ if $\rho=0$).  Thus
    $q\in\{2\Delta-1,2\Delta,2\Delta+1\}$, and
    $\sigma=2\Delta-q+\rho+p_q$.  We get:
    * $q=2\Delta-1$: $\sigma=1+\rho+p_q>0$;
    * $q=2\Delta$: $\sigma=\rho+p_q\ge0$, with equality iff $\rho=p_q=0$;
    * $q=2\Delta+1$: here $C=q-1$, which requires $\rho>0$ (if $\rho=0$
      then $C\in\{q,q+1\}$); hence $\rho\ge1$ and
      $\sigma=\rho+p_q-1\ge0$, with equality iff $\rho=1$, $p_q=0$.

It remains to identify the equality semigroups.  In both equality
alternatives we have $h=1$, $T=0$, $\alpha_q=1$, $p_q=0$, so (1.2) gives
$m=1+1+0+1=3$ and $s=1$ gives $e=m-s=2$.  Thus $S$ is two-generated
with multiplicity $3$: $S=\langle3,a\rangle$ with $a\ge4$, $3\nmid a$.
Conversely, for such $a$, writing $a\equiv\pm1\pmod3$:
if $a=3t+1$ then $c=6t$, $q=2t$, $\rho=0$, $\ell=3t$, so
$\Delta=\ell-q=t=q/2$; if $a=3t+2$ then $c=6t+2$, $q=2t+1$, $\rho=1$,
$\ell=3t+1$, so $\Delta=t=(q-1)/2$.  In both cases $P=\{3,a\}$ (the
third Apéry element is $2a=a+a$), so $p_q=0$, and $e=2$, $\ell=c/2$
yield $W=0$; since $p_q=0$ and $\Delta\ge1$, $W_0=W=0$.  Hence
$\sigma=W_0+p_q=0$.  This proves the equality statement of Theorem 1.
$\square$

---

## 5. Theorem 2: the range $n\ge s$ for $s\ge2$

Let $s\ge2$.  Recall $W_0+p_q=n\Delta-qs+\rho+p_q$, $\Delta=h+D$,
$h=n+T-1$ (from (1.2)), and $q\le D+3$ (Lemma 2).

### 5.1 The case $n\ge s+1$

From Lemma 2, $h\ge2$ and hence also $q\le\Delta+1$.  Write
$t:=n-s-1\ge0$.  Then
\[
 \sigma:=W_0+p_q\ge n\Delta-s(\Delta+1)+\rho+p_q
 =(n-s)\Delta-s+\rho+p_q .
\tag{5.1}
\]
Since $h=n+T-1=s+t+T\ge s+t$ and $\Delta\ge h$:

* If $t\ge1$, then $(n-s)\Delta-s=(1+t)\Delta-s\ge2(s+1)-s=s+2>0$.
* If $t=0$, then $n=s+1$, $h=s+T$, $\Delta=h+D=s+T+D$, and
  \[
   (n-s)\Delta-s=\Delta-s=T+D\ge0 .
  \]
  If $T+D+\rho+p_q>0$, then $\sigma>0$ by (5.1).  If
  $T=D=\rho=p_q=0$, then $h=s$, $\Delta=s$, all $d_v=1$ for $v\in H$.
  Since $s\ge2$, there is a decomposable $w_r$; as $T=0$ we have $d_r=0$,
  and its witness pair $\{a,b\}$ has $d_a=d_b=1$ and
  $C=d_a+d_b-d_r=2$.  Because $\rho=0$, $C\in\{q,q+1\}$, forcing $q=2$
  (as $q\ge2$; note $q=1$ gives $s=0$).  But then
  \[
   \sigma=n\Delta-qs=(s+1)s-2s=s(s-1)>0,
  \]
  a contradiction with $\sigma\le0$.  Hence $\sigma>0$ in all cases.

### 5.2 The case $n=s$

Using $\Delta=h+D$ and (1.2),
\[
 \sigma=s(\Delta-q)+\rho+p_q
      =s(h+D-q)+\rho+p_q .
\]
Put $e_0:=D+3-q\ge0$ (Lemma 2).  Since $h=n+T-1=s+T-1$,
\[
 \sigma=s(s+T-4+e_0)+\rho+p_q .
\tag{5.2}
\]

* **$s\ge5$:** $s+T-4+e_0\ge1$, so $\sigma\ge s+\rho+p_q>0$.

* **$s=4$:** $\sigma=4(T+e_0)+\rho+p_q\ge0$.  Equality would force
  $T=e_0=\rho=p_q=0$.  Then $h=s+T-1=3$, $D=q-3$,
  $\Delta=h+D=3+q-3=q$, and (1.2) gives
  $\alpha_q=s-T=4$, $m=1+h+p_q+\alpha_q=1+3+0+4=8$; also $e=m-s=4$ and
  $W=e\Delta-qs+\rho=4q-4q=0$.  Thus an equality point would be an element
  of $E_0$.  By m3's accepted Corollary 4
  (`research/shallow-target-3/m3/report.md`), every element of $E_0$ has
  $s\ge5$ and $m\ge9$; this contradicts $s=4$, $m=8$.  Hence
  $\sigma>0$ for $s=4$ as well.

* **$s=3$, $n=3$:** (5.2) gives $\sigma=3(T+e_0-1)+\rho+p_q$.
  - If $T+e_0\ge2$, then $\sigma\ge3>0$.
  - If $T+e_0=1$ and $\rho+p_q>0$, then $\sigma=\rho+p_q>0$.
  - If $T+e_0=1$ and $\rho=p_q=0$, then either:
    * $T=1,e_0=0$: $h=3+1-1=3$ and $\Delta=h+D=3+(q-3)=q$;
      $\alpha_q=s-T=2$, $m=1+3+0+2=6$, $e=3$, $W=e\Delta-qs=0$;
    * $T=0,e_0=1$: $h=2$ and $\Delta=2+(q-2)=q$;
      $\alpha_q=3$, $m=1+2+0+3=6$, $e=3$, $W=0$.
    Both cases contradict Svoray's Lemma 2.5 (`sources/svoray-2026.txt`,
    lines 401–418): for $e=3<m$ one has $3\ell>c$, i.e. $W>0$.
  - If $T=e_0=0$, then $T=0$, $h=n+T-1=2$, $D=q-3$, $\Delta=q-1$,
    and $\sigma=\rho+p_q-3$.  We show $\rho\ge3$.  Since $T=0$ and
    $\alpha_q=s=3$, the three decomposable targets of the two elements
    $H=\{a,b\}$ use the three distinct unordered pairs
    $\{a,a\},\{a,b\},\{b,b\}$ (there are only three pairs from a
    two-element set).  By Lemma 1 their $C$-values are
    $2d_a$, $d_a+d_b$, $2d_b$, each in $\{q-1,q,q+1\}$ (or $\{q,q+1\}$
    if $\rho=0$).  Their sum is
    $2d_a+(d_a+d_b)+2d_b=3(d_a+d_b)=3\Delta=3(q-1)$.  As each term is
    $\ge q-1$, all three equal $q-1$; hence
    $q$ is odd and $d_a=d_b=(q-1)/2=:t$.  In particular
    $q-1\in C_\rho$, so $\rho>0$.
    Now put $q=2t+1$ and $m=1+h+p_q+\alpha_q=6+p_q$.  For the loop
    target $2w_a$, its residue $r_1\equiv2a\pmod m$ has $d_{r_1}=0$, so
    $k_{r_1}\in\{q-1,q\}=\{2t,2t+1\}$.  On the other hand
    $k_{r_1}=2k_a+\lfloor 2a/m\rfloor$ with $k_a=b_a-d_a$ and
    $b_a\in\{q-1,q\}$, so $k_a\in\{t,t+1\}$.  If $k_a=t+1$, then
    $2k_a\ge2t+2>q$, impossible; hence $k_a=t$ and $b_a=q-1$.
    Similarly $k_b=t$ and $b_b=q-1$.  Since $b_r=q-1$ exactly for
    $r>m-1-\rho$, we get $a,b\ge m-\rho$.
    There are two distinct such residues below $m$, so $m-\rho\le m-2$,
    i.e. $\rho\ge2$.  If $\rho=2$, then $\{a,b\}=\{m-2,m-1\}$; for
    whichever element $x\in\{m-2,m-1\}$ equals $m-1$, one has
    $2x\equiv m-2\in H\pmod m$.  The corresponding target $2w_x$ would
    have residue in $H$ and hence positive deficit, while $T=0$ says it
    has deficit $0$; contradiction.  Therefore $\rho\ge3$, and
    $\sigma=\rho+p_q-3\ge0$.  If $\sigma=0$, then $\rho=3$, $p_q=0$,
    $m=6$, $\{a,b\}\subset\{3,4,5\}$.  Checking the three pairs:
    $\{3,4\}$ and $\{3,5\}$ give $2\cdot3\equiv0\pmod6$, impossible
    since the residue $0$ Apéry element is $0\ne2w_3$; and $\{4,5\}$
    gives $2\cdot5\equiv4=a\in H$, again impossible.  Hence
    $\sigma\ge1$, so $W_0+p_q>0$ for $s=3,n=3$.

* **$s=2$, $n=2$:** this is the already established $n\le2$ range
  (`results/wilf-completion.md`, Theorem 2.1; `research/shallow-target-2/m5/report.md`,
  §2.3): $W_0\ge0$, and $W_0=0$ forces $e=n=2$, $p_q=0$, hence $S$
  two-generated with $m\ge3$.  With $s=2$ this gives $m=4$, i.e.
  $S=\langle4,a\rangle$ with $a\ge5$ odd.  Conversely these semigroups
  have $e=2$, $p_q=0$, $W_0=0$, so they satisfy target equality.

This proves Theorem 2, and together with Theorem 1 the stated Corollary.
$\square$

---

## 6. Exact verification

`verify.py` performs exact integer checks only:

1. **Full Kunz boxes** $m\le9,\ k_r\le5$ (91,021 valid vectors) and
   $m=10,\ k_r\le4$ (58,057 valid vectors, disjoint from the first box).
   For every row the verifier recomputes the Apéry set, all invariants,
   the deficits, $H,h,T,\alpha_q,D$, and checks all exact identities
   (1.2)–(1.4).
   * strict-parent lemma on **all witness pairs** (143,146 in box 1 and
     the corresponding pairs in box 2): 0 failures;
   * Lemma 2, $q\le D+3$ for all $s\ge2$ rows: 0 failures in both boxes;
   * target violations in the whole boxes: **0**; minimum target slack $0$;
   * covered rows (Theorem 1 or 2: $s\le1$ or $s\ge2$ with $n\ge s$):
     **90,131** in box 1 and **57,388** in box 2, 0 failures;
   * strict range $n\ge s+1$: **35,068** rows (box 1) and **31,553**
     (box 2), all with positive slack;
   * $n=s$: 1,859 rows in box 1, 0 failures; the only box equality rows
     in this range are the two $s=2$ rows ($m=4$, $q=3,5$, i.e.
     $\langle4,5\rangle,\langle4,7\rangle$);
   * all **9** equality rows of box 1 are standard two-generated
     $\langle m,m+1\rangle$ rows with $m=3,4,5,6$, $e=2$, $n=2$, $p_q=0$
     (4 with $s=1$, 2 with $s=2$, and the $m=5,6$ ones with $n=2$ covered
     by the prior $n\le2$ theorem); box 2 has no equality rows.
2. **Two-generated families, directly from generators** (Dijkstra Apéry
   closure, no Kunz input):
   * $\langle3,a\rangle$, $4\le a\le200$, $3\nmid a$: 132 cases, all
     $s=1,e=2,p_q=0,n=2$, target slack $0$; $q$ from 2 to 133.
   * $\langle4,a\rangle$, $5\le a\le199$, $a$ odd: 98 cases, all
     $s=2,e=2,p_q=0,n=2$, target slack $0$; $q$ from 3 to 149.

Saved output: `verify.out`; certificate: `certificate.json`
(`status: PASS`).

---

## 7. Relation to the prior record and open remainder

* Lemma 2 improves the recorded bound
  $\Delta-h\ge\lfloor q/2\rfloor-1$ (`results/counterexample-construction-2.md`,
  §1) to $\Delta-h\ge q-3$ whenever $s\ge2$.
* Theorems 1–2 are disjoint from the previously proved target ranges
  $q\le3$, $n\le2$, $\Delta\le q+2$ (and from the shifted-family ranges):
  for example the boxes contain rows with $s=2$, $n=4$, $q=5$,
  $\Delta=9$, far beyond $\Delta\le q+2$.
* **Still open in this direction:** all semigroups with $s\ge3$ and
  $n<s$ (for example $(s,n)=(4,3),(5,3),(5,4),(6,3)$ in the checked box),
  and of course the general target and Wilf's conjecture.  No counterexample
  to (T), (E), or Wilf is claimed or found.
