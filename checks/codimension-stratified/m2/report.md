# Structured classes in the codimension stratification: pseudo-symmetric $n=2$ and symmetric $D=1$ realizability

**Member.** m2 (direction d3), swarm `smxy1odnb`.
**Date.** 2026-12-22.
**Arithmetic.** Every assertion in the proofs is exact integer algebra; every
certificate and verifier assertion uses Python `int` only. No floating point
occurs in any assertion. No file under `results/` or `paper/` was modified.

**Reproduction.** From the repository root:

```bash
bash .ultramath/smxy1odnb/m2/run.sh
```

It runs `verify.py`, rewrites `certificate.json` in this directory, and prints
`ALL EXACT CHECKS PASSED`.

---

## 1. Headlines

1. **Theorem A (pseudo-symmetric $n=2$).** Let $S$ be pseudo-symmetric of
   depth $q\ge 4$ with $n=|P\cap L|=2$. Then the multiplicity is $m=3$.
   Moreover, for every $q\ge 3$ there is exactly one pseudo-symmetric
   numerical semigroup of multiplicity $3$ and depth $q$ with $n=2$, namely
   the Kunz vector
   $$k=\Bigl(0,\frac{q+1}{2},q\Bigr)\quad(q\ \text{odd}),\qquad
     k=\Bigl(0,q,\frac q2\Bigr)\quad(q\ \text{even}), \tag{1.1}$$
   where $w_i=i+3k_i$ is the Apéry element in residue $i\bmod 3$. All of them
   have
   $$e=3,\quad D=0,\quad p_q=1,\quad |L|=\frac{c-1}{2},\quad W_0=q-1,\quad
     F=2(q-1)>0, \tag{1.2}$$
   with $c=3q$, $\rho=0$, $W=3(q-1)/2$ for $q$ odd, and $c=3q-1$, $\rho=1$,
   $W=(3q-4)/2$ for $q$ even. In particular no pseudo-symmetric $n=2$
   semigroup attains $B_q(2),B_q(2)+1,L_q(2)$ or $L_q(2)+1$. The depth
   hypothesis $q\ge4$ is necessary: at depth $2$ the vector $k=(0,1,2,1)$ is
   pseudo-symmetric with $m=4,n=2,D=1,c=7,F=0$.
2. **Theorem B (symmetric $D=1$ realizability).** For every $q\ge4$ and
   $n\ge2$ there exists a symmetric numerical semigroup of depth $q$ with
   $D=1$ and $|P\cap L|=n$; every such semigroup has $m=n+1$, $e=n$, $p_q=0$,
   its unique decomposable Apéry element in $I_q$, and
   $$F=n(n-1)(q-1)-q,\qquad W_0=W=\frac{(n-2)c}{2}. \tag{1.3}$$
   Explicit attaining families ($m=n+1$):
   $$\textsf E\ (q=2a\ge4):\quad k=(0,\underbrace{a,\dots,a}_{m-2},2a), \tag{1.4}$$
   $$\textsf O\ (q=2a+1\ge5):\quad k=(0,\,2a+1,\underbrace{a,\dots,a}_{m-2}). \tag{1.5}$$
   Both are symmetric, have $D=1$, $n=m-1$, unique tight index at level $q$,
   $\rho=0$ for $\textsf E$ and $\rho=m-2$ for $\textsf O$. This settles the
   symmetric $D=1$ realizability open point of the previous report: the
   stratum is nonempty for **all** $(q,n)$ with $q\ge4$, $n\ge2$, and its
   value is the AMED minimum $(n^2-n)(q-1)-q$ (which by m1's Theorem 3.11
   never attains $B_q,B_q+1,L_q,L_q+1$).
3. **Exact verification.** `verify.py` checks $5{,}373$ instances of families
   $\textsf E,\textsf O$ (including all invariants, symmetry of the Apéry set,
   strict/tight Kunz indices and levels), $198$ formula cases of (1.1), the
   uniqueness of (1.1) among all multiplicity-$3$ Kunz vectors of depth
   $q\le40$, the absence of pseudo-symmetric $n=2$ semigroups with $m\ge4$ in
   the exact boxes $m\le6,q\le8$ and $m=7,q\le7$ (and $m\le10$ at $q=3$), the
   depth-$2$ exception $k=(0,1,2,1)$, and $4{,}479$ small-box symmetric $D=1$
   semigroups. `certificate.json` records all counts and samples.

---

## 2. Notation and recalled results

We use exactly the notation of `results/structured-d.md` §2 and
`results/proof-patterns.md` §2.1. Let $S$ be a numerical semigroup with
multiplicity $m$, conductor $c$, Frobenius number $G:=c-1$, depth
$q=\lceil c/m\rceil\ge4$, $\rho=qm-c\in[0,m-1]$, levels
$I_j=[jm-\rho,(j+1)m-\rho)$ ($0\le j\le q$), Apéry set
$X=\operatorname{Ap}(S,m)=\{w_0=0,w_1,\dots,w_{m-1}\}$ with
$w_i=i+mk_i$, primitive set $P$, $e=|P|$, $L=S\cap[0,c)$,
$n=|P\cap L|$, $p_j=|P\cap I_j|$, $L_p=\sum_{j=1}^{q-1}(j-1)p_j$,
$d_q=m-p_q$, $|L|$, $W_0=n|L|-qd_q+\rho$, $W=e|L|-c$,
$F:=W_0-\rho+nL_p$.

We recall the proved identities (`results/proof-patterns.md` (I5)–(I7),
restated in `results/structured-d.md` §§2–3.1):
$$D:=m-e=\#\{\text{decomposable nonzero Apéry elements}\}=\sum_{j=2}^q b_j, \tag{2.1}$$
$$J:=\sum_{j=2}^q j b_j=\sum_{\substack{x\in X\setminus\{0\}\\x\notin P}}
   \operatorname{lev}(x),\qquad \operatorname{lev}(x)=\Bigl\lfloor\frac{x+\rho}{m}\Bigr\rfloor, \tag{2.2}$$
$$|L|=1+(q-1)n-L_p+qD-J,\qquad
  F=n(n-1)(q-1)+q(n-1)D-nJ. \tag{2.3}$$
Here $b_j$ counts the decomposable Apéry elements in $I_j$; equivalently
$b_j=\#\{x\in X\cap I_j:x\ne0,\ x\notin P\}$.

We also use the structured-class results of the previous report
(`results/structured-d.md` §3.6, Theorems 3.7–3.8, and
`.ultramath/smxxv7s61/m2/report.md` Theorems 5.1 and 8.1):

* **(P1) Pseudo-symmetric structure.** If $S$ is pseudo-symmetric of depth
  $q\ge4$, then $|L|=(c-1)/2$, $X\cap I_q=\{W_{\max}\}$ where
  $W_{\max}=\max X=c+m-1$, $p_q\le1$, $e\le n+1$. If $n=2$, then necessarily
  $p_q=1$, $e=3$, $D=m-3$, and there is one primitive element $v\in P\cap I_q$
  (so $v=W_{\max}$) and one primitive $u\in P\cap L\setminus\{m\}$.
* **(S1) Symmetric structure.** If $S$ is symmetric of depth $q\ge4$ and
  multiplicity $m\ge3$, then $X\cap I_q=\{W_{\max}\}$, $p_q=0$, $e=n\ge2$,
  $D\ge1$, and $W_0=W=(n-2)c/2$. If $D=1$, the unique decomposable Apéry
  element is $W_{\max}$ at level $q$, so $b_q=1$, $J=q$, and
  $F=n(n-1)(q-1)-q$.
* **(A1) Standard characterizations.** A numerical semigroup is symmetric iff
  $2g=c$ (equivalently $|L|=c/2$, i.e. $c$ even and $G=c-1$ odd); it is
  pseudo-symmetric iff $G$ is even and $g=(G+2)/2$ (equivalently
  $|L|=(c-1)/2$). These are used only in the converses below; the direct
  Apéry pairing is also checked.
* **(A2) AMED minimum.** `results/bacher-farey-2.md` Theorem 3.11: for
  $D=1$ (i.e. $e=m-1$) one has $n\ge2$ and
  $F=W_0-\rho+nL_p\ge n(n-1)(q-1)-q\ge2$, with equality iff the unique
  decomposable Apéry element lies in $I_q$; Theorem 3.13 gives attaining
  families.

**Remark on notation.** In this report $F$ is always the codimension
functional $W_0-\rho+nL_p$, never the Frobenius number; the Frobenius number
is written $G=c-1$.

---

## 3. Theorem A: pseudo-symmetric semigroups with $n=2$

Let $S$ be pseudo-symmetric of depth $q\ge4$ and $n=2$. By (P1),
$p_q=1$, $e=3$, $D=m-3$, and
$$P=\{m,u,v\},\qquad m<u<c\le v<c+m,\qquad v=W_{\max}=c+m-1, \tag{3.1}$$
with $u\in L$ primitive and $v\in P\cap I_q$. In particular
$B:=P\cap L\setminus\{m\}=\{u\}$.

### 3.1 The Apéry set of a pseudo-symmetric $n=2$ semigroup

**Lemma A1.** Assume $S$ is pseudo-symmetric of depth $q\ge4$ with $n=2$.
Put $R:=\max\{r\ge1:ru\in X\}$. Then
$$R=m-2,\qquad X=\{0,u,2u,\dots,(m-2)u\}\cup\{v\}, \tag{3.2}$$
and $ku<c$ for every $1\le k\le m-2$.

*Proof.* Every decomposable nonzero Apéry element is a sum of at least two
elements of $B=\{u\}$. Indeed, $m$ cannot be a summand (otherwise $x-m\in S$,
contradicting $x\in X$), and any sum involving $v\ge c$ and another positive
element of $S$ is at least $v+u\ge c+m+1>W_{\max}$, hence is not in $X$.
Thus the decomposable nonzero Apéry elements are exactly
$2u,3u,\dots,Ru$. They are distinct because $u>0$; if $r'<r\le R$ and
$r'u\notin X$, then $r'u-m\in S$ and hence
$ru-m=(r-r')u+(r'u-m)\in S$, contradicting $ru\in X$. Therefore
$D=R-1$. Since $D=m-3$ by (P1), $R=m-2$.

The elements $0,u,\dots,(m-2)u$ are $m-1$ distinct Apéry elements, and $v$ is
a further one (if $v=ku$ with $k\ge2$, then $v$ would be a sum of copies of
$u\in S$, contradicting $v\in P$; and $u\ne v$ as $u<c\le v$). Since
$|X|=m$, (3.2) follows. Finally, if $ku\ge c$ for some $1\le k\le m-2$ and
$ku\ne v$, then $ku\in I_q$ because $ku\le W_{\max}=c+m-1$; but
$X\cap I_q=\{W_{\max}\}$ by (P1), forcing $ku=v$, a contradiction. Hence
$ku<c$. $\square$

**Lemma A2 (residues and the missing residue).** In the situation of Lemma A1
let $b:=u\bmod m$. Then $m\ge4$ implies that $b$ is invertible modulo $m$
and $v\equiv -b\pmod m$.

*Proof.* The residues $kb\bmod m$ for $1\le k\le m-2$ are pairwise distinct
and nonzero. Nonzero: if $kb\equiv0\pmod m$, then $ku-m$ is a nonnegative
multiple of $m$ (because $ku\ge m$), hence lies in $S$, contradicting
$ku\in X$. Distinct: if $1\le k<k'\le m-2$ and $k'b\equiv kb\pmod m$, then
$k'u-ku$ is a positive multiple of $m$, so
$k'u-m=ku+(k'u-ku-m)\in S$ (the bracketed term is a nonnegative multiple of
$m$), contradicting $k'u\in X$.

Let $d=\gcd(b,m)$. The residues $b,2b,\dots$ form one orbit of size $m/d$,
containing $m/d-1$ nonzero residues. Therefore
$$m-2\le \frac m d-1.$$
If $d\ge2$, then $m/d-1\le m/2-1<m-2$ for $m\ge4$, contradiction. Hence
$d=1$. Then $\{b,2b,\dots,(m-1)b\}$ is the set of all nonzero residues
modulo $m$, so $\{b,2b,\dots,(m-2)b\}$ misses exactly
$(m-1)b\equiv -b\pmod m$. Since $X$ is a complete residue system modulo $m$
and its residues are $\{0\}\cup\{kb:1\le k\le m-2\}\cup\{v\bmod m\}$, we
obtain $v\equiv -b\pmod m$. $\square$

### 3.2 Pairing lemma and proof that $m=3$

**Pairing lemma.** In the situation (3.1) (for any $m\ge3$), let
$x=w_i\in X\setminus\{0\}$ and $r_0:=v\bmod m$. Then $x-m$ is a positive
gap: $x\ge m+1$ (no positive integer below $m$ is in $S$) and
$x-m\notin S$ by Apéry minimality. If $x-m\ne G/2$, where $G=c-1$,
pseudo-symmetry gives
$$G-(x-m)=c-1-x+m=c+m-1-x=v-x\in S.$$
Let $j\equiv r_0-i\pmod m$. Since $v-x\in S$ has residue $j$, Apéry
minimality gives $v-x\ge w_j$; on the other hand, $x+w_j\in S$ has residue
$r_0$, so $x+w_j\ge w_{r_0}=v$. Hence
$$v-x=w_j\in X. \tag{3.3}$$
(Note that $v=w_{r_0}\in X$ and $x\le v$.)

Now assume for contradiction that $m\ge4$. Then $m-2\ge2$. Apply (3.3) to
$x=ku$ for $1\le k\le m-2$. If $ku\ne G/2+m$, then
$0<v-ku<v$, so by (3.2) the element $v-ku=w_j$ must equal $k'u$ for some
$1\le k'\le m-2$. Reducing modulo $m$ and using Lemma A2 gives
$$k'b\equiv -b-kb=-(k+1)b\equiv (m-k-1)b\pmod m.$$
Both $k'$ and $m-k-1$ lie in $\{1,\dots,m-2\}$, where the residues are
pairwise distinct; hence $k'=m-k-1$ and
$$v-ku=(m-k-1)u,\qquad\text{i.e.}\qquad v=(m-1)u. \tag{3.4}$$
At most one index $k\in\{1,\dots,m-2\}$ satisfies $ku=G/2+m$ (as $u>0$).
Because $m-2\ge2$, we can choose $k$ with $ku\ne G/2+m$, so (3.4) holds.
But $u\in S\setminus\{0\}$ and $m-1\ge3\ge2$, so $(m-1)u\in S+S$,
contradicting $v\in P$. Therefore
$$m\le3.$$
Since $e=3$ and $D=m-e=m-3\ge0$, we have $m\ge3$. Hence $m=3$. $\square$

### 3.3 Classification for $m=3$

Now $m=3$, $n=2$, $q\ge4$, $e=3$, and $D=0$. Thus every nonzero Apéry
element is primitive, and $X=\{0,w_1,w_2\}$ with $w_i=i+3k_i$,
$k_1,k_2\ge1$ and maximal depth $q=\max(k_1,k_2)$. By (P1), one nonzero
Apéry element, say $v$, equals $W_{\max}=c+2$ and lies in $I_q$; the other,
call it $u$, satisfies $u<c$ and belongs to $P\cap L$.

**The exceptional value.** The number $u-3$ is a positive gap. If
$u-3\ne G/2$, then the pairing step (3.3) applied to $x=u$ (which did not use
$m\ge4$) gives
$$v-u=G-(u-3)=c-1-u+3=c+2-u=w_j\in X.$$
Because $0<v-u<v$ and $X=\{0,u,v\}$, this forces $v-u=u$, i.e. $v=2u$,
contradicting $v\in P$ (as $u\in S\setminus\{0\}$). Hence
$$u-3=\frac{G}{2}=\frac{c-1}{2},\qquad\text{i.e.}\qquad
u=\frac{c-1}{2}+3. \tag{3.5}$$

**Two residue cases.** Write $u=w_i$ with $i\in\{1,2\}$.

* If $u=w_1=1+3k_1$: from (3.5), $c=2u-5=6k_1-3$, and
  $v=c+2=6k_1-1$. Since $v=w_2=2+3k_2$, we obtain
  $2+3k_2=6k_1-1$, hence $k_2=2k_1-1$. For $k_1\ge2$,
  $q=\max(k_1,k_2)=k_2=2k_1-1$ is odd and $k_1=(q+1)/2$. (If $k_1=1$,
  then $c=3$ and $q=1$, outside depth $\ge2$.)
* If $u=w_2=2+3k_2$: from (3.5), $c=2u-5=6k_2-1$, and
  $v=c+2=6k_2+1$. Since $v=w_1=1+3k_1$, we obtain $k_1=2k_2$, hence
  $q=\max(k_1,k_2)=k_1=2k_2$ is even and $k_2=q/2$. (If $k_2=1$, then
  $q=2$ and $u=5=c$, contradicting $u<c$; so $k_2\ge2$, $q\ge4$.)

This gives the two families in (1.1) for every $q\ge3$ (odd) and $q\ge4$
(even).

### 3.4 Converse and exact invariants

Take $m=3$ and either of the vectors in (1.1). For $m=3$, the Kunz
inequalities reduce to the two strict inequalities
$$2k_1>k_2,\qquad 2k_2+1>k_1 \tag{3.6}$$
(the pairs $(1,1)\mapsto2$, $(1,2)\mapsto0$ with carry, $(2,2)\mapsto1$ with
carry). Both vectors satisfy them:

* $q=2a+1$, $k=(0,a+1,2a+1)$: $2(a+1)=2a+2>2a+1$ and
  $2(2a+1)+1=4a+3>a+1$.
* $q=2a$, $k=(0,2a,a)$: $4a>a$ and $2a+1>2a$.

Hence all three Kunz inequalities are strict, so $D=0$ and every nonzero
Apéry element is primitive; in particular $P=\{3,w_1,w_2\}$ and $e=3$.
Direct computation of $X=\{0,w_1,w_2\}$, $c=\max X-2$, $\rho=qm-c$, $|L|$
(or the formula in (2.3) with $D=J=0$), and the defining characterizations
(A1) gives:

| $q$ | $X$ | $c$ | $\rho$ | $|L|$ | $W_0$ | $W$ | $F$ | $G=c-1$ |
|---|---|---|---|---|---|---|---|---|
| $2a+1$ | $\{0,3a+4,6a+5\}$ | $6a+3=3q$ | $0$ | $3a+1$ | $2a=q-1$ | $3a$ | $4a=2(q-1)$ | $6a+2$ even |
| $2a$ | $\{0,6a+1,3a+2\}$ | $6a-1=3q-1$ | $1$ | $3a-1$ | $2a-1=q-1$ | $3a-2$ | $4a-2=2(q-1)$ | $6a-2$ even |

In both rows $|L|=(c-1)/2$ and $G$ is even, so by (A1) the semigroup is
pseudo-symmetric; the unique primitive above $c$ is $w_2$ (first row) or
$w_1$ (second row), so $p_q=1$ and $P\cap L=\{3,u\}$ has size $n=2$. This
proves (1.2) and completes the proof of Theorem A. $\square$

**Consequences.**
* A pseudo-symmetric semigroup of depth $q\ge4$ with $n=2$ has $D=0$
  (MED) and $F=2(q-1)\ge6$. Since
  $B_q(2)=-\lfloor(q-3)^2/4\rfloor\le0$ and
  $L_q(2)=-\lfloor(q-2)^2/8\rfloor\le0$ (`results/proof-patterns-2.md`
  Corollary B; `results/bacher-farey-2.md` Theorem 3.10 proof), none attains
  $B_q(2),B_q(2)+1,L_q(2)$ or $L_q(2)+1$.
* The bound $m=3$ fails at $q=2$: the vector $k=(0,1,2,1)$ (multiplicity $4$)
  is pseudo-symmetric with $n=2$, $D=1$, $e=3$, $c=7$, $F=0$, $W_0=1$, $W=2$
  (exact check in `verify.py`). At $q=3$, the exhaustive box $m\le10$ found
  no pseudo-symmetric $n=2$ semigroup with $m\ge4$.

---

## 4. Theorem B: symmetric semigroups in codimension $D=1$

### 4.1 Necessary form

Let $S$ be symmetric of depth $q\ge4$ with $D=1$. If $m=2$, then
$S=\langle2,2q+1\rangle$ has $e=2=m$, hence $D=0$, impossible. Thus $m\ge3$
and (S1) applies: $X\cap I_q=\{W_{\max}\}$, $p_q=0$, $e=n\ge2$, and
$D=m-e=m-n=1$, so $m=n+1$. Since $D=1$, there is exactly one decomposable
nonzero Apéry element; by (S1) it is $W_{\max}\in I_q$. Hence
$$b_q=1,\qquad b_j=0\ (j<q),\qquad J=q.$$
Substituting $D=1$ and $J=q$ into (2.3) gives
$$F=n(n-1)(q-1)+(nq-q)\cdot1-nq=n(n-1)(q-1)-q.$$
Also $W_0=W=(n-2)c/2$ by (S1). This proves the "every" part of Theorem B.

### 4.2 Family $\mathsf E$: $q=2a\ge4$

Let $m\ge3$, $n=m-1$, $a\ge2$, and set
$$k_0=0,\qquad k_i=a\ (1\le i\le m-2),\qquad k_{m-1}=2a. \tag{4.1}$$

**Kunz inequalities and tight indices.** Let $1\le i,j\le m-1$ and
$s=(i+j)\bmod m$, $\varepsilon=\mathbf 1_{i+j\ge m}$. We check
$k_i+k_j+\varepsilon\ge k_s$.

* If $s=0$, the right side is $0$.
* If $1\le s\le m-2$, then $k_s=a$; since every $k_i\ge a$, the left side
  is at least $2a>a$.
* If $s=m-1$, then $k_s=2a$. Since $2\le i+j\le2m-2$ and
  $i+j\equiv m-1\pmod m$, we must have $i+j=m-1$ (the alternative $2m-1$ is
  $>2m-2$). Then $i,j\le m-2$, so $k_i=k_j=a$ and the left side is $2a$,
  equality.

Thus the only tight index is $i=m-1$; it is tight from every pair
$i+j=m-1$ with $1\le i,j\le m-2$ (e.g. $i=1,j=m-2$). Hence $D=1$ and the
unique decomposable Apéry element is
$$W:=w_{m-1}=m-1+2am.$$
(It is the maximum: $w_i=i+am\le m-2+am<W$ for $1\le i\le m-2$.) Therefore
$c=W-m+1=2am=qm$, $\rho=0$, and $\operatorname{lev}(W)=2a=q$; thus $J=q$,
$b_q=1$.

**Profile, $|L|$, symmetry.** The primitive set is
$P=\{m\}\cup\{w_i:1\le i\le m-2\}$; indeed the $w_i$ ($1\le i\le m-2$) are
not tight, and all are $<c=2am$:
$w_i\le m-2+am<2am$ and $m<2am$. Hence $e=m-1=n$ and $p_q=0$. Levels:
$\operatorname{lev}(m)=\lfloor m/m\rfloor=1$ and
$\operatorname{lev}(w_i)=\lfloor(i+am)/m\rfloor=a$ for $1\le i\le m-2$.
Thus $p_1=1$, $p_a=m-2$, and
$$L_p=(a-1)(m-2).$$
By (2.3) (with $D=1,J=q=2a$),
$$|L|=1+(2a-1)(m-1)-(a-1)(m-2)+2a-2a=am=\frac c2.$$
Moreover the Apéry set is explicitly symmetric about $W$: for
$1\le i\le m-2$, put $j=m-1-i\in\{1,\dots,m-2\}$; then
$$w_i+w_j=i+j+m(a+a)=m-1+2am=W,$$
and the pairs involving $0$ and $m-1$ are trivial. Thus $S$ is symmetric
(both by the Apéry pairing criterion and by $|L|=c/2$, $c$ even). Finally,
(2.3) gives
$$F=n(n-1)(q-1)-q,\qquad
W_0=W=(n-2)\frac c2,$$
and $W_0=n|L|-qm=(m-1)am-2am=am(m-3)=(n-2)c/2$.

### 4.3 Family $\mathsf O$: $q=2a+1\ge5$

Let $m\ge3$, $n=m-1$, $a\ge2$, and set
$$k_0=0,\qquad k_1=2a+1,\qquad k_i=a\ (2\le i\le m-1). \tag{4.2}$$

**Kunz inequalities and tight indices.** Let $1\le i,j\le m-1$,
$s=(i+j)\bmod m$, $\varepsilon=\mathbf1_{i+j\ge m}$.

* If $i+j<m$, then $s=i+j\ge2$ and $k_s=a$. If $i,j\ge2$, the left
  side is $a+a=2a>a$; if one of $i,j$ equals $1$, then the other is at
  least $1$ and the left side is at least $(2a+1)+a>a$ (and for $i=j=1$,
  $s=2$ and $2(2a+1)>a$). So all these inequalities are strict.
* If $i+j\ge m$, then $s=i+j-m\in\{0,\dots,m-2\}$.
  - For $s=0$, the right side is $0$.
  - For $s\ge2$, $k_s=a$ and the left side is at least $a+a+1> a$, strict.
  - For $s=1$, we have $i+j=m+1$. Since $1\le i,j\le m-1$, neither $i$
    nor $j$ can equal $1$ (otherwise the other would be $m$, not a valid
    residue), so $i,j\in\{2,\dots,m-1\}$ and $k_i=k_j=a$. The left side
    is $a+a+1=2a+1=k_1$, equality. Such pairs exist, e.g. $i=2,j=m-1$
    (valid for $m\ge3$).

Thus the only tight index is $i=1$; hence $D=1$ and the unique decomposable
Apéry element is $W:=w_1=1+m(2a+1)$. It is the maximum because for
$2\le i\le m-1$, $w_i=i+ma\le m-1+ma<1+m(2a+1)$ (as $ma+2>0$). Hence
$$c=W-m+1=m(2a+1)-m+2=2am+2,\qquad \rho=qm-c=(2a+1)m-(2am+2)=m-2,$$
and
$$\operatorname{lev}(W)=\Bigl\lfloor\frac{W+\rho}{m}\Bigr\rfloor
 =\Bigl\lfloor\frac{1+m(2a+1)+m-2}{m}\Bigr\rfloor=q;$$
so $J=q$ and $b_q=1$.

**Profile, $|L|$, symmetry.** The primitive set is
$P=\{m\}\cup\{w_i:2\le i\le m-1\}$, e=$m-1=n$. All these elements are
$<c=2am+2$: $m<c$ and
$w_i\le m-1+am<2am+2$ for $2\le i\le m-1$. Hence $p_q=0$. Levels
(recall $\rho=m-2$):
$$\operatorname{lev}(m)=\Bigl\lfloor\frac{m+m-2}{m}\Bigr\rfloor=1,$$
and, since $2\le i\le m-1$ implies $m\le i+m-2\le2m-3$,
$$\operatorname{lev}(w_i)=\Bigl\lfloor\frac{i+am+m-2}{m}\Bigr\rfloor
 =a+\Bigl\lfloor\frac{i+m-2}{m}\Bigr\rfloor=a+1.$$
Thus $p_1=1$, $p_{a+1}=m-2$, and
$$L_p=a(m-2).$$
By (2.3) (with $D=1$, $J=q=2a+1$),
$$|L|=1+2a(m-1)-a(m-2)+q-q=am+1=\frac c2.$$
The Apéry set is symmetric about $W$: for $2\le i\le m-1$, put
$j=m+1-i\in\{2,\dots,m-1\}$; then
$$w_i+w_j=i+j+m(a+a)=m+1+2am=1+m(2a+1)=W,$$
and the pairs involving $0$ and $1$ are trivial. Thus $S$ is symmetric.
Finally,
$$F=n(n-1)(q-1)-q,\qquad
W_0=n|L|-qm+\rho=(m-1)(am+1)-(2a+1)m+(m-2)$$
$$=(m-1)(am+1)-2(am+1)=(m-3)(am+1)=(n-2)\frac c2,$$
and $W=e|L|-c=(m-1)(am+1)-(2am+2)=W_0$.

This proves Theorem B. $\square$

### 4.4 Corollaries

* The symmetric $D=1$ stratum contains a semigroup for every $(q,n)$ with
  $q\ge4$, $n\ge2$ (multiplicity $m=n+1$). Hence the realizability
  classification is complete: no pair $(q,n)$ is missing, and every
  symmetric $D=1$ semigroup has the same value
  $F=n(n-1)(q-1)-q$, the AMED minimum of `results/bacher-farey-2.md`
  Theorem 3.11.
* By Theorem 3.11 of `results/bacher-farey-2.md`, no AMED semigroup
  (equivalently no symmetric $D=1$ semigroup) attains $B_q(n)$, $B_q(n)+1$,
  $L_q(n)$ or $L_q(n)+1$; and it satisfies $F\ge L_q(n)+2\ge B_q(n)+2$.
* Together with the previous classification (`results/structured-d.md`
  Theorem 3.7 and `.ultramath/smxxv7s61/m2/report.md` Theorems 5.1, 6.1),
  the symmetric class is now completely described in codimensions $D=0$
  (MED, only $n=1$ extremal), $D=1$ (all $(q,n)$ realizable, exact AMED
  value, never extremal) and, for $n=2$, all $D$ (two-generated; exact
  equality only at $\langle5,6\rangle$ and $\langle5,7\rangle$).

---

## 5. What is proved, checked, refuted, and open

**Proved analytically (complete proofs above).**

* **Theorem A.** For depth $q\ge4$, pseudo-symmetric + $n=2$ forces $m=3$,
  and then the unique family (1.1) with invariants (1.2). No
  pseudo-symmetric $n=2$ semigroup attains $B_q(2),B_q(2)+1,L_q(2)$ or
  $L_q(2)+1$.
* **Theorem B.** Every symmetric $D=1$ semigroup of depth $q\ge4$ has
  $m=n+1$ and $F=n(n-1)(q-1)-q$; the stratum is nonempty for all
  $q\ge4,n\ge2$, attained by families $\mathsf E$ (1.4) and $\mathsf O$
  (1.5).

**Checked exactly (saved in `verify.py` / `certificate.json`).**

* $5{,}373$ instances of families $\mathsf E,\mathsf O$ over the grids
  $4\le q\le120$, $2\le n\le30$ and $121\le q\le300$, $2\le n\le12$:
  Kunz inequalities, $q,m,n,e,D,p_q,J,b_j,L_p,\rho,c,|L|,W_0,W,F$,
  direct Apéry symmetry, and non-pseudo-symmetry.
* $198$ cases of (1.1), $q=3,\dots,200$, including direct verification of
  the defining pseudo-symmetry property on all gaps; uniqueness of (1.1)
  among all multiplicity-$3$ Kunz vectors of exact depth $q\le40$; absence
  of pseudo-symmetric $n=2$ with $m\ge4$ in the exact boxes
  $m\in\{4,5,6\},q\le8$ and $m=7,q\le7$; absence at $q=3$ for $4\le m\le10$;
  the depth-$2$ exception $k=(0,1,2,1)$ for $m=4$ (unique in $4\le m\le10$).
* $4{,}479$ semigroups in the small boxes $m=3,q\le40$, $m=4,5,q\le7$,
  $m=6,q\le6$: every symmetric $D=1$ semigroup found satisfies $m=n+1$,
  $p_q=0$, $J=q$, $F=n(n-1)(q-1)-q$ and $W_0=W=(n-2)c/2$.
* $3{,}228$ semigroups in $m\le6,q\le6$ re-check the codimension identities
  (2.1)–(2.3).

**Refuted / corrected.**

* The previous open item "pseudo-symmetric $n=2$, $m\ge4$" is settled
  negatively for $q\ge4$: no such semigroup exists. At $q=2$ the exception
  $k=(0,1,2,1)$ shows the depth hypothesis is indispensable; at $q=3$ no
  exception was found for $m\le10$.
* The previous open item "which $(q,n)$ admit a symmetric AMED extremal
  semigroup" is settled positively for all $q\ge4,n\ge2$; the new family
  $\mathsf O$ (1.5) covers the odd-$q$ cells that the earlier families
  $\mathsf O1,\mathsf O2$ did not realize symmetrically.

**Still open (not claimed).**

* Proportionally modular and compound-sequence classes were not analyzed in
  this report; no claim is made about them.
* The boundary depth $q=3$ statement $m=3$ for pseudo-symmetric $n=2$ is
  proved only in the checked range $m\le10$; a general proof at $q=3$ is not
  included (the depth $q\ge4$ proof uses $X\cap I_q=\{W_{\max}\}$).
* Other open items of `results/structured-d.md` §6 (general $D\ge n$ layers,
  realizability gap, near-attainment beyond $q\le120$, frontier exclusions)
  are not addressed here and remain open.

---

## 6. Files

* `report.md` — this report (complete proofs and status).
* `verify.py` — self-contained exact integer verifier.
* `certificate.json` — exact certificate written by `verify.py`.
* `run.sh` — single reproduction command.

**Results used from the repository (all read-only):** `results/structured-d.md`
(identity §3.1, structured classes §3.6, open problems §6),
`results/proof-patterns.md` §2.1 (I5)–(I7), `results/proof-patterns-2.md`
Corollary B, `results/bacher-farey-2.md` Theorem 3.10 proof,
Theorems 3.11 and 3.13; `.ultramath/smxxv7s61/m2/report.md` Theorems 5.1,
6.1, 8.1; `research/structured-d/coordinator/semigroup_lib.py` (reference
implementation whose formulas the self-contained verifier reproduces).
