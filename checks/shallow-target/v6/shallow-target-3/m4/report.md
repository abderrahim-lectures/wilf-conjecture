# Shallow target III — m4: sharpened pair counting for (C1) and the boundary layers $D_q=q+1,q+2$

**Member.** m4 (direction d4). **Date.** 2026-12-22.
**Scope.** Goal 3, inequality (C1): $eD_q\ge sq$, in the open region $s\ge2$, $e<s$ ($m>2e$), plus the exact boundary structure of $D_q$.

All arithmetic in this report, in `verify.py` and in `certificate.json` is exact
integer (and exact rational `Fraction` only in the algebraic check); no floating
point occurs in any assertion or certificate field.

---

## 0. Results

Write $D=D_q=\sum_{r=1}^{m-1}(q-k_r)$ and $s=m-e$.

**Theorem 1 (sharpened pair bound).** For every proper numerical semigroup with
$q\ge3$,
\[
\boxed{\ s\ \le\ \frac{(2cD+q-1)^2}{8(q-1)(2c^2-q+1)},\qquad c=\Big\lceil\frac q2\Big\rceil.\ }
\tag{1}
\]
Equivalently,
\[
8(q-1)(2c^2-q+1)\,s\le (2cD+q-1)^2.
\tag{1'}
\]
This improves the quadratic constant of Easy-axiom III (there
$e^2\ge s(2q+3)$); asymptotically (1) gives
$s\lesssim D^2/[4(q-1)]$ instead of $\lesssim 2D^2/q$ (a factor $\approx8$).

**Corollary 1 (new C1 range).** Let $q\ge3$, $c=\lceil q/2\rceil$ and
$Q_1=8(q-1)(2c^2-q+1)$. Then
\[
\boxed{\ Q_1\,e^2s\ >\ \bigl(2cqs+e(q-1)-2c\bigr)^2
\quad\Longrightarrow\quad eD_q\ge sq.\ }
\tag{2}
\]
(For fixed $q$, this covers roughly
$s\lesssim \frac{2(q-1)(2c^2-q+1)}{c^2q^2}\,e^2\approx\frac4q\,e^2$,
i.e. $e^2\gtrsim (q/4)s$.)

**Theorem 2 (boundary $D_q=q+1$).** If $q\ge4$, $s\ge2$ and $D_q=q+1$, then
\[
\boxed{\ e\ge s.\ }
\tag{3}
\]
Together with the known $D_q=q$ boundary theorem (m6, Easy-axiom III Theorem 2.1)
this gives, in the open region,
\[
\boxed{\ q\ge4,\ s\ge2,\ e<s\quad\Longrightarrow\quad D_q\ge q+2.\ }
\tag{4}
\]
Consequently (C1) holds whenever
\[
\boxed{\ q\ge4,\ s\ge2,\ e<s,\qquad q(s-e)\le 2e.\ }
\tag{5}
\]

**Theorem 3 (boundary $D_q=q+2$ in the open embedding-dimension range).**
If $q\ge4$, $s\ge2$, $e\ge5$ and $D_q=q+2$, then
\[
\boxed{\ e\ge s.\ }
\tag{6}
\]
Hence
\[
\boxed{\ q\ge4,\ s\ge2,\ e\ge5,\ e<s\quad\Longrightarrow\quad D_q\ge q+3,\ }
\tag{7}
\]
and (C1) holds whenever
\[
\boxed{\ q\ge4,\ s\ge2,\ e\ge5,\ e<s,\qquad q(s-e)\le 3e.\ }
\tag{8}
\]
(The hypothesis $e\ge5$ only excludes cases already known for $e\le4$ by
Svoray 2026, as recorded in the accepted record; the statement of (7)–(8) is
self-contained for $e\ge5$.)

**Theorem 3 proof is analytic except one exact finite enumeration**
(all valid Kunz vectors with $m=11,q=4,D_q=6$, 3067 rows, max $s=5$;
see §4). Everything else in Theorems 1–3 is proved below without computer
assistance; `verify.py` provides exact certificates and independent checks.

**What is not proved.** Full (C1) remains open; no counterexample is claimed
(any C1 failure would refute Wilf). The remaining open set is $s\ge2$, $e<s$
outside (2), (5), (8).

---

## 1. Notation and exact identities

Let $S\ne\mathbb N$ be a numerical semigroup with multiplicity $m$, conductor
$c$, embedding dimension $e=|P|$, $q=\lceil c/m\rceil\ge2$,
$\rho=qm-c\in\{0,\dots,m-2\}$. Let $w_r=r+mk_r$ ($1\le r\le m-1$) be the
Kunz coordinates; then $k_r\ge1$, $q=\max_r k_r$, and if
$r^*=\max\{r:k_r=q\}$ then $\rho=m-1-r^*$ and $c=qm-\rho$.

Put
\[
x_r:=q-k_r\ge0,\qquad D_q:=\sum_{r=1}^{m-1}x_r,\qquad
s:=m-e.
\tag{1.1}
\]
Then $x_r\le q-1$, and $D_q=\sum_{r=1}^{m-1}(q-k_r)=\Delta+\rho$ with
$\Delta=|L|-q$ as in the shared notation. We recall the exact identity
\[
eD_q-sq=W(S)+(e-1)\rho,\qquad W(S)=e|L|-c,
\tag{1.2}
\]
so $W(S)\ge0$ implies (C1); in particular (C1) holds for $q\le3$ (Eliahou 2018,
cited in Easy-axiom II) and in every known Wilf-positive range. We also recall
from Easy-axiom II (m3) that $s\ge2\Rightarrow D_q\ge q$.

**Witness-pair lemma.** A nonzero Apéry element $w_r$ is decomposable in $S$
(i.e. $w_r\in(S\setminus\{0\})+(S\setminus\{0\})$) if and only if there exist
$i,j\in\{1,\dots,m-1\}$ with $w_r=w_i+w_j$.

*Proof.* If $w_r=s_1+s_2$ with $s_1,s_2\in S\setminus\{0\}$, write
$s_t=w_{i_t}+m a_t$ with $a_t\ge0$. If $i_t=0$ then $a_t\ge1$ and
$w_r=w_{i_{3-t}}+m(a_1+a_2)$ has the same residue as $w_{i_{3-t}}$ and is
strictly larger, contradicting the minimality of the Apéry element. Thus
$i_t\in\{1,\dots,m-1\}$. Since $w_r$ is the least element of $S$ in its residue
class and $w_i+w_j\in S$ has residue $r$, we get $w_r\le w_i+w_j\le s_1+s_2=w_r$,
so equality and $a_1=a_2=0$. The converse is immediate. ∎

Let $R\subseteq\{1,\dots,m-1\}$ be the set of decomposable residues, $|R|=s$.
For each $r\in R$ fix one unordered pair (multiset) $P_r=\{a_r,b_r\}$ of nonzero
residues with $w_r=w_{a_r}+w_{b_r}$. Let
\[
\varepsilon_r:=1 \text{ if } a_r+b_r\ge m,\quad 0\text{ otherwise}.
\]
Comparing residues and $m$-levels in $w_{a_r}+w_{b_r}=w_r$ gives
\[
k_r=k_{a_r}+k_{b_r}+\varepsilon_r,
\qquad\text{hence}\qquad
x_{a_r}+x_{b_r}=q+\varepsilon_r+x_r\ge q,
\tag{1.3}
\]
and, since $k_{a_r},k_{b_r}\ge1$,
\[
x_{a_r}\ge x_r+1,\qquad x_{b_r}\ge x_r+1.
\tag{1.4}
\]
In particular both parents have positive $x$ (both lie in $H:=\{t:x_t>0\}$),
and every pair has $x$-weight at least $q$. Distinct targets $r\ne r'$ choose
distinct unordered pairs $P_r\ne P_{r'}$, because $w_{a_r}+w_{b_r}=w_r$ is a
number determined by the pair, and distinct Apéry elements have distinct
residues (hence distinct values).

---

## 2. Proof of Theorem 1 (sharpened pair bound)

Assume $q\ge3$. Set $c=\lceil q/2\rceil$ and split
\[
A:=\{t\in H:x_t\ge c\},\qquad L:=H\setminus A,\qquad
a:=|A|,\quad X:=\sum_{t\in A}x_t,\quad Y:=D_q-X.
\]
Every $P_r$ has weight $x_{a_r}+x_{b_r}\ge q$ by (1.3).

1. **No pair lies in $L$.** If $u,v\in L$, then
   $x_u,x_v\le c-1$, so $x_u+x_v\le2(c-1)$.
   For even $q=2t$, $c=t$ and $2(c-1)=q-2<q$; for odd $q=2t+1$, $c=t+1$
   and $2(c-1)=q-1<q$. Thus no valid witness pair is contained in $L$
   (a loop in $L$ included).

2. **Pairs inside $A$.** There are at most $\binom{a+1}{2}$ unordered
   pairs (multisets of size two) from $A$. Since $x_t\ge c$ for $t\in A$,
   $a\le X/c$, hence
   \[
   \#\{P_r\subseteq A\}\le \frac{a(a+1)}2
   \le \frac{X^2}{2c^2}+\frac{X}{2c}.
   \tag{2.1}
   \]

3. **Pairs meeting $L$.** Such a pair is $\{y,z\}$ with $y\in L$, $z\in A$.
   Fix $y\in L$ with $x_y=w$; a partner $z\in A$ must satisfy
   $x_z\ge q-w$. Because the qualifying $z$ are distinct elements with total
   weight at most $X$,
   \[
   \#\{z\in A:x_z\ge q-w\}\le \frac{X}{q-w}.
   \]
   For $1\le w\le c-1\le q/2$, the function $w\mapsto w(q-w)$ is increasing,
   so $w(q-w)\ge 1\cdot(q-1)=q-1$. Therefore
   $\frac1{q-w}\le\frac{w}{q-1}$. Summing over $y\in L$,
   \[
   \#\{P_r\text{ meeting }L\}\le \frac{X}{q-1}\sum_{y\in L}x_y
   =\frac{XY}{q-1}.
   \tag{2.2}
   \]

Combining (2.1)–(2.2) and $Y=D_q-X$,
\[
s\le \frac{X^2}{2c^2}+\frac{X}{2c}+\frac{X(D_q-X)}{q-1}
= \Bigl(\frac{D_q}{q-1}+\frac1{2c}\Bigr)X
 -\Bigl(\frac1{q-1}-\frac1{2c^2}\Bigr)X^2 .
\tag{2.3}
\]
For $q\ge3$, $2c^2\ge q^2/2>q-1$, so
$\delta:=\frac1{q-1}-\frac1{2c^2}>0$. Maximizing the concave quadratic over
real $X$ gives
\[
s\le \frac{\bigl(\frac{D_q}{q-1}+\frac1{2c}\bigr)^2}{4\delta}
=\frac{(2cD_q+q-1)^2}{8(q-1)(2c^2-q+1)},
\tag{2.4}
\]
which is (1). ∎

**Proof of Corollary 1.** Suppose $eD_q<sq$. Since $eD_q,sq$ are integers,
$D_q\le (sq-1)/e$. The right side of (1) is increasing in $D_q\ge0$, so (1')
gives
\[
Q_1 s e^2\le \bigl(2cD_q+q-1\bigr)^2e^2
\le \bigl(2c(sq-1)+e(q-1)\bigr)^2
=\bigl(2cqs+e(q-1)-2c\bigr)^2,
\]
contradicting (2). ∎

*Remark.* In the small exhaustive box of the verifier, (1') holds on all
41,646 rows with $q\ge3$, and (2) implies $eD_q\ge sq$ on all 29,278 rows where
(2) holds, with no exception.

---

## 3. Boundary theorems

### 3.1 Proof of Theorem 2 ($D_q=q+1$)

Assume $q\ge4$, $s\ge2$, $D_q=q+1$. All $x_t$ are nonnegative integers,
$x_t\le q-1$, and every witness pair $P_r$ has weight $\ge q$.

**Claim 1.** If $P,Q$ are two distinct **non-loop** witness pairs
($P=\{a,b\}$, $a\ne b$; $Q=\{c,d\}$, $c\ne d$), then they intersect in a
residue $z$ with $x_z\ge q-1$.

*Proof.* Let $\sigma(P)=x_a+x_b\ge q$ and $\sigma(Q)\ge q$. If $P,Q$ are
disjoint as multisets, then $\sigma(P)+\sigma(Q)\le\sum_{t\in H}x_t=D_q=q+1$,
impossible since $2q>q+1$. Otherwise they share exactly one residue $z$
(they are distinct non-loop pairs, so they cannot share two occurrences), and
$\sigma(P)+\sigma(Q)\le D_q+x_z$. Hence
$2q\le q+1+x_z$, i.e. $x_z\ge q-1$. ∎

There is at most one residue $z$ with $x_z\ge q-1$: two distinct such residues
would have sum $\ge2(q-1)>q+1$ for $q\ge4$. Since $x_z\le q-1$, a residue with
$x_z\ge q-1$ actually has $x_z=q-1$.

**Case A: there are at least two non-loop pairs.** By Claim 1 there is a unique
residue $z$ with $x_z=q-1$, and for any non-loop pair $Q$, choosing another
non-loop pair $Q'$ and applying Claim 1 to $Q,Q'$ shows $z\in Q$. Thus every
non-loop pair is $\{z,y\}$ with $y\ne z$. Since $\sigma(\{z,y\})=q-1+x_y\ge q$,
we have $x_y\ge1$. The remaining weight is
\[
\sum_{t\ne z}x_t=D_q-(q-1)=2.
\]
Distinct pairs $\{z,y\}$ have distinct $y$'s, so there are at most two non-loop
pairs. There is at most one loop $\{z,z\}$. A loop $\{y,y\}$ with $y\ne z$
requires $2x_y\ge q$, while $x_y\le2$; hence it can exist only when $q=4$,
$x_y=2$, and then it exhausts the remaining weight $2$, leaving at most one
non-loop pair $\{z,y\}$. Thus in all subcases the total number of witness pairs
is at most $2+1=3$.

**Case B: at most one non-loop pair.** All other pairs are loops $\{y,y\}$ at
distinct residues, each satisfying $2x_y\ge q$, i.e.
$x_y\ge\lceil q/2\rceil$. Three such loop residues would have total weight
$\ge3\lceil q/2\rceil>q+1=D_q$ (for $q\ge4$: if $q=2r$, $3r>2r+1$ for $r\ge2$;
if $q=2r+1$, $3(r+1)>2r+2$), so there are at most two loops. Together with at
most one non-loop pair, $s\le3$.

Therefore in every case $s\le3$. If $e<s$, then $e\ge2$ and $s\le3$ force
$s=3$, $e=2$, $m=5$. For a two-generated semigroup $S=\langle m,a\rangle$
($\gcd(m,a)=1$, $a>m$) one has $F=ma-m-a$, $c=(m-1)(a-1)$ even,
$|L|=c/2$, $W=0$, and hence
\[
D_q=|L|-q+\rho=\frac{c}{2}-q+\rho
=\frac{q(m-2)+\rho}{2}.
\]
With $m=5$ and $D_q=q+1$ this gives $3q+\rho=2q+2$, i.e. $\rho=2-q<0$
for $q\ge4$, a contradiction. Thus $e\ge s$. ∎

Together with the known boundary theorem $D_q=q\Rightarrow e\ge s$ (m6; valid
for $q\ge4$ and $s\ge2$), if $q\ge4,s\ge2,e<s$ then $D_q\ge q+2$, proving (4).
If moreover $q(s-e)\le2e$, then $eD_q\ge e(q+2)\ge q(e+(s-e))=qs$, proving
(5).

### 3.2 Proof of Theorem 3 ($D_q=q+2$ for $e\ge5$)

Assume $q\ge4$, $s\ge2$, $e\ge5$, $D_q=q+2$. Suppose for contradiction that
$e<s$; then $s\ge6$ (since $e\ge5$).

* **$q=5,6$.** By Theorem 1:
  \[
  \begin{array}{c|c|c|c}
  q&D_q=c&\text{numerator }(2cD_q+q-1)^2&\text{denominator }Q_1(q)\\\hline
  5&7&(6\cdot7+4)^2=46^2=2116&448\\
  6&8&(6\cdot8+5)^2=53^2=2809&520
  \end{array}
  \]
  Hence $448s\le2116\Rightarrow s\le4$ for $q=5$, and
  $520s\le2809\Rightarrow s\le5$ for $q=6$, contradicting $s\ge6$.

* **$q=4$.** Theorem 1 gives $120s\le(4\cdot6+3)^2=27^2=729$, so $s\le6$.
  Together with $s\ge6$ and $e\ge5,e<s$ this forces $e=5,s=6,m=11$. The exact
  enumeration of all valid Kunz vectors with $m=11,q=4,D_q=6$ (3067 rows,
  `enumerate_D_layer(11,4,6)` in `verify.py`) has maximum $s=5$; in particular
  no row has $e=5,s=6$. Contradiction.

* **$q\ge7$.** We prove $s\le4$ unconditionally. Let
  $H=\{t:x_t>0\}$ and consider the witness pairs.
  - For two distinct non-loop pairs $P,Q$, the disjoint case is impossible
    ($2q>D_q$ for $q>2$); if they share $z$ then
    $2q\le D_q+x_z$, so $x_z\ge q-2$.
  - Two distinct residues cannot both have $x\ge q-2$, because their sum would
    be $\ge2q-4>q+2=D_q$ for $q\ge7$. Also $x_t\le q-1$.
  - If there are at least two non-loop pairs, there is a unique residue $z$
    with $x_z\in\{q-2,q-1\}$ and every non-loop pair contains $z$. The
    remaining weight is $R:=D_q-x_z\le4$. A non-loop pair $\{z,y\}$ requires
    $x_y\ge q-x_z$: if $x_z=q-2$ then $x_y\ge2$, giving at most two such
    pairs; if $x_z=q-1$ then $x_y\ge1$, giving at most three. Hence there are
    at most three non-loop pairs. There is at most one loop $\{z,z\}$. A loop
    $\{y,y\}$ with $y\ne z$ requires $x_y\ge\lceil q/2\rceil\ge4$, so it can
    occur only if $R=4$, $x_y=4$, and then it exhausts $R$; all non-loop pairs
    must use this single $y$, so there is at most one of them. In all cases
    there are at most $4$ pairs.
  - If there are at most one non-loop pair, all remaining pairs are loops.
    Every loop residue $y$ has $x_y\ge\lceil q/2\rceil\ge4$, and
    $3\lceil q/2\rceil>q+2=D_q$ for $q\ge7$, so there are at most two loops;
    hence at most $1+2=3$ pairs.

  Thus $s\le4$ for $q\ge7$, contradicting $s\ge6$ (indeed contradicting
  $s>e\ge5$).

This proves (6). Combining (6) with the $D_q=q$ and $D_q=q+1$ boundary theorems
gives: for $q\ge4$, $s\ge2$, $e\ge5$ and $e<s$, one has $D_q\ge q+3$, which
is (7). Finally, if $q(s-e)\le3e$, then
$eD_q\ge e(q+3)\ge q(e+s-e)=qs$, proving (8). ∎

---

## 4. Exact verification and certificates

Everything is reproduced by one command from the package directory:

```bash
cd research/shallow-target-3/m4 && python3 verify.py
```

The script uses only exact integer arithmetic (and `Fraction` in the algebraic
pair-bound check), exits $0$ if all assertions pass, writes
`certificate.json`, and prints the certificate. On the author VM it takes
about 9 seconds. It checks:

1. **Exhaustive Kunz box.** All 42,156 valid Kunz vectors with
   $2\le m\le8,\ 1\le k_r\le5$ together with $2\le m\le9,\ 1\le k_r\le4$
   (deduplicated): the identity $eD_q-sq=W+(e-1)\rho$ holds on all 42,156 rows;
   (1') holds on all 41,646 rows with $q\ge3$; (2) holds on 29,278 rows and
   all of them satisfy $eD_q\ge sq$; there are 190 boundary rows
   $q\ge4,D_q=q+1,s\ge2$, none with $e<s$; zero C1 violations.
2. **Boundary $D_q=q+1$ layers.** Exact enumeration of all normalized valid
   Kunz vectors with $D_q=q+1$ for
   $(q,m_{\max})=(4,14),(5,12),(6,11),(7,10),(8,9)$:
   $1255,382,417,181,126$ rows with $s\ge2$, respectively; zero rows with
   $e<s$. It also checks the cited $D_q=q$ boundary in the same ranges
   (328 rows, zero violations).
3. **Boundary $D_q=q+2$ finite ingredients.** Exact integer floors of (1):
   $q=4\Rightarrow s\le6$, $q=5\Rightarrow s\le4$, $q=6\Rightarrow s\le5$;
   and the complete enumeration of all normalized valid Kunz vectors with
   $m=11,q=4,D_q=6$: 3067 rows, maximum $s=5$, zero rows with $e\ge5,e<s$.
4. **Algebraic check.** The rational completing-square identity used in
   Theorem 1 is checked with exact `Fraction` arithmetic for
   $3\le q\le60$ (406 rational checks).
5. **Novel-range witness.** A valid semigroup in the new range (2) outside the
   previously recorded filters is checked exactly from its minimal generators
   and Apéry/Kunz data.

### Novel-range witness

Take
\[
S=\langle 70,78,87,95,101,105,124,136,168,170,181,186,191,195,197\rangle.
\]
Exact computation (Dijkstra Apéry set, directly checked Kunz vector) gives
\[
m=70,\quad e=15,\quad s=55,\quad q=4,\quad \rho=25,\quad c=255,\quad
|L|=62,\quad W=675,\quad D_q=83,
\]
and C1 slack $eD_q-sq=15\cdot83-55\cdot4=1025>0$. The new condition (2) is
\[
120\cdot15^2\cdot55=1\,485\,000\ >\ (2\cdot2\cdot4\cdot55+15\cdot3-4)^2
=921^2=848\,241.
\]
It is outside all previously recorded sufficient filters: the old quadratic
range fails ($15^2=225<55\cdot11=605$), DELF $e\ge m/4$ fails
($60<70$), Zhai's inequality fails ($2(15-1)25=700<13\cdot69=897$), the
boundary band (5) fails ($4(55-15)=160>30$), the linear ratio fails
($3e=45<70$), and the small boxes/limits fail ($m>19$, $c>200$, genus
$c-|L|=193>100$, $|L|>20$). Thus (2) genuinely extends the certified C1
region.

---

## 5. Statement of what is and is not proved

* **Proved completely analytically:** Theorem 1, Corollary 1, Theorem 2, and
  Theorem 3 for $q\ge5$ (via Theorem 1) and for $q\ge7$ (structural argument);
the $q=4$ case of Theorem 3 reduces to
  the exact finite enumeration recorded above.
* **Proved with exact finite certificate:** the $q=4$ case of Theorem 3 and
  the checks listed in §4.
* **Consequences:** the C1 ranges (2), (5), (8); in the open region with
  $e\ge5$, the lower bounds $D_q\ge q+3$ (and $D_q\ge q+2$ for all $e$), the
  first boundary layer beyond the known $D_q=q$.
* **Not proved:** the remaining open region of (C1) (in particular large
  $s$ relative to $e^2$ when $e\ge5$, and the special $\rho=0$ Wilf case),
  any equality classification beyond what is cited, and Wilf's conjecture in
  general. No counterexample was found.
