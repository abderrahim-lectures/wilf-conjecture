# Easy-axiom V — member m1 (direction D1): refined witness-pair counting and new node-1 ranges

**Swarm.** `smxyoavkc`, member `m1`.
**Direction.** D1: refine the witness-pair bound
$8(q-1)s\le(2D_q+1)^2$ of Easy-axiom IV (m4) beyond its threshold
counting, and apply the result to node 1
(`conj_deficit_rho_free_inequality`) in the residual box.

**Outcome.** A new exact bound
$$
s\le \max\Bigl\{\frac{2D_q^2}{q^2}+\frac{D_q}{q},
                    \frac{(2D_q+1)^2}{16q-24}\Bigr\}
\tag{1.1}
$$
is proved for every proper numerical semigroup and $q\ge4$ (Theorem 1.2).
Both entries are strictly below the Easy-axiom IV m4 bound
$(2D_q+1)^2/(8(q-1))$ (Corollary 1.3).  Consequently:

* node 1 holds for $4\le q\le6$ whenever $e(e-1)\ge2s$
  (Corollary 2.2), strictly extending Easy-axiom IV's quadratic range in
  that $q$-range;
* for all $q\ge4$, node 1 holds whenever
  $$
  e(e-1)\ge2s
  \quad\text{and}\quad
  (2sq+e-2)^2<s\,e^2(16q-24)
  \tag{1.2}
  $$
  (Corollary 2.3);
* any node-1 failure in the residual box forces the **strict**
  inequality $8(q-1)s e^2<(2sq+e-2)^2$ (Corollary 2.4);
* node-1 equality $eD_q=sq$ is restricted to a disjunction of two
  inequalities, and for $q\le6$ to $e(e-1)\le2s$ (Theorem 2.5);
* explicit exact witnesses outside the Easy-axiom IV ranges and inside
  the residual box are recorded (§2.4).

The full residual box is **not** closed.  The remaining range after
these results, and the obstruction to purely weight-counting
improvements, are stated in §4.  All arithmetic in this report and in
`verify.py` is exact integer or `fractions.Fraction`; no floating point
is used in any assertion.

---

## 0. Notation and quoted facts

We use the notation of `results/easy-axiom-4.md` and
`research/easy-axiom-5/COMMON.md`.  Let $S\ne\mathbb N$ have multiplicity
$m$, conductor $c$, Kunz vector $k_r$ ($1\le r\le m-1$, $k_r\ge1$),
$q=\max_r k_r$, $w_r=r+mk_r$,
$$
\delta_r:=q-k_r\in[0,q-1],\qquad
D_q:=\sum_{r=1}^{m-1}\delta_r,\qquad
s:=m-e=|\{r:\exists a,b\ne0,\ w_r=w_a+w_b\}|.
$$

We quote the following facts from Easy-axiom IV:

* **(Witness pairs, Easy-axiom IV §1.1).**  For every $r\in R$ there
  exist $a,b\in\{1,\ldots,m-1\}$ with $w_r=w_a+w_b$, $a+b=r+\varepsilon m$
  ($\varepsilon\in\{0,1\}$), and
  $$
  \delta_a+\delta_b=q+\delta_r+\varepsilon\ge q .
  \tag{0.1}
  $$
  Choosing one such unordered pair for each $r\in R$ gives $s$ **distinct**
  unordered pairs (loops allowed): indeed the unordered pair determines
  $a+b\pmod m=r$, so two different $r$ cannot share a chosen pair.
* **Node 1 and its slack.**  Node 1 is $eD_q\ge sq$; moreover
  $eD_q-sq=W+(e-1)\rho$ where $W=e\ell-c$, and for $s\ge2$ one has
  $D_q\ge q$ (Easy-axiom III §2.4; Easy-axiom IV §1).  A failure of
  node 1 means the integer inequality $eD_q\le sq-1$.
* **Easy-axiom IV m4 bound.**  For $q\ge2$ and $D=\sum_{x=1}^{m-1}\delta_x$,
  any $s$ distinct unordered pairs with $\delta_a+\delta_b\ge q$ satisfy
  $$
  8(q-1)s\le(2D+1)^2.
  \tag{0.2}
  $$

No other external result is used in §§1–2.

---

## 1. Refined witness-pair count

The proof replaces the elementary high/low split of (0.2) by the vertex
structure of a fractional vertex-cover polytope.

### Lemma 1.1 (vertex values of a threshold pair polytope)

Let $q\ge4$, let $V$ be a finite set, and let $E$ be a simple graph on $V$
with loops allowed (a loop at $v$ means the unordered pair $\{v,v\}$).
Suppose $w:V\to[0,q-1]$ satisfies
$$
w_a+w_b\ge q\quad\text{for every }\{a,b\}\in E,
\qquad
2w_a\ge q\quad\text{for every loop }\{a,a\}\in E.
\tag{1.1}
$$
Put $P=|E|$ and $D=\sum_{v\in V}w_v$.  Then there exists
$y:V\to\{0,1,q/2,q-1\}$ satisfying the same constraints (1.1) and
$$
\sum_{v\in V}y_v\le D.
\tag{1.2}
$$

*Proof.* Consider the bounded polytope
$$
\mathcal P=\Bigl\{y\in\mathbb R^V:\ 0\le y_v\le q-1,\ 
y_a+y_b\ge q\ (\{a,b\}\in E,\ a\ne b),\
2y_a\ge q\ (\{a,a\}\in E)\Bigr\}.
$$
The vector $w$ lies in $\mathcal P$, so $\mathcal P\ne\varnothing$.
Choose a vertex $y$ of $\mathcal P$ minimizing the linear functional
$\sum_v y_v$; then (1.2) holds.  Scale $z_v=y_v/q$ and put
$c=(q-1)/q=1-1/q\in[1/2,1)$.  The constraints become
$$
0\le z_v\le c,\qquad z_a+z_b\ge1\ (\text{non-loop}),
\qquad z_a\ge\tfrac12\ (\text{loop}).
$$
We claim every coordinate of a vertex $z$ is in
$\{0,\ 1/q,\ 1/2,\ c\}$.  Indeed, call a coordinate free if
$0<z_v<c$ and, if $v$ carries a loop, $z_v\ne1/2$.  Form the graph of
tight non-loop equalities $z_a+z_b=1$ on the free coordinates (also
joining a free coordinate to a coordinate equal to $c$ if the edge is
tight).  A free coordinate with no tight constraint can be perturbed
slightly, so it does not occur at a vertex.  On a connected component of
tight edges:
* if the component contains a vertex with value $c$, the edge equations
  force its neighbours to have value $1-c=1/q$, then $c$, alternating:
  all values are $c$ or $1/q$;
* if the component contains a vertex whose loop constraint is tight, its
  value is $1/2$, and all tight edge equations force all values to
  $1/2$;
* if the component contains an odd cycle of tight edges, the equations
  $z_a+z_b=1$ along the cycle force all values to $1/2$;
* otherwise the component is bipartite and has no vertex at $c$ and no
  tight loop constraint; then its values alternate $t,1-t$ for a free
  parameter $t$, and a small perturbation of $t$ preserves all tight
  equalities and (by finiteness and strictness of the remaining
  inequalities) all other inequalities, contradicting that $z$ is a
  vertex.

Thus $z_v\in\{0,1/q,1/2,c\}$, i.e. $y_v\in\{0,1,q/2,q-1\}$. $\square$

### Theorem 1.2 (refined witness-pair bound)

Let $q\ge4$ and $D=\sum_{x=1}^{m-1}\delta_x$.  For any $s$ distinct
unordered pairs (loops allowed) from $\{1,\ldots,m-1\}$ satisfying
$\delta_a+\delta_b\ge q$,
$$
s\le \max\left\{
 \frac{2D^2}{q^2}+\frac Dq,\ 
 \frac{(2D+1)^2}{16q-24}
\right\}.
\tag{1.3}
$$
In particular (1.3) holds with $D=D_q$ for the chosen witness pairs of a
numerical semigroup, with $s=|R|$.

*Proof.* Let $E$ be the graph whose edges are the $s$ chosen pairs (loops
allowed).  The integer weights $w_v=\delta_v\in[0,q-1]$ satisfy (1.1)
for every edge.  Let $y$ be the vertex produced by Lemma 1.1.  Put
$$
h=\#\{v:y_v=q-1\},\quad
r=\#\{v:y_v=q/2\},\quad
l=\#\{v:y_v=1\},\quad
n:=h+r .
$$
Every non-loop edge $\{a,b\}\in E$ satisfies $y_a+y_b\ge q$, and every
loop satisfies $2y_a\ge q$.  For $q\ge4$ the only positive values
$1,q/2,q-1$ satisfy
* $1+1<q$, $1+q/2<q$ (since $q>2$), so neither $1$-$1$ nor $1$-$(q/2)$
  pairs can be edges;
* $q/2+q/2=q$, $q-1+1=q$, and all pairs inside $\{q-1,q/2\}$ have sum
  $\ge q$.

Hence
$$
P:=|E|\le \binom{h+r+1}{2}+h\,l=\frac{n^2+n}{2}+h l.
\tag{1.4}
$$
By (1.2),
$$
D\ge \sum_v y_v=(q-1)h+\frac q2 r+l
=\frac q2\,n+c_0 h+l,
\qquad c_0:=\frac{q-2}{2}\ge1.
\tag{1.5}
$$
Therefore $l\le D-\frac q2 n-c_0 h$, and from (1.4)
$$
P\le F(n,h):=\frac{n^2+n}{2}
+h\left(D-\frac q2 n-c_0 h\right),
\tag{1.6}
$$
on the compact convex polygon
$$
\mathcal D=\left\{(n,h):\ n\ge0,\ 0\le h\le n,\ \frac q2 n+c_0 h\le D\right\}.
$$
The Hessian of the quadratic $F$ is
$$
\begin{pmatrix}1&-q/2\\-q/2&-2c_0\end{pmatrix},
\qquad
\det=-2c_0-\frac{q^2}{4}<0,
$$
so $F$ has no interior local maximum.  Hence its maximum over $\mathcal D$
is attained on the boundary edges:

1. $h=0$: $F=\frac{n^2+n}{2}$ with $0\le n\le 2D/q$, attained at
   $n=2D/q$:
   $$
   F\le \frac{(2D/q)^2+2D/q}{2}
   =\frac{2D^2}{q^2}+\frac Dq.
   $$
2. $h=n$: using $c_0=\frac{q-2}{2}$,
   $$
   F=nD-\Bigl(\frac q2+c_0-\frac12\Bigr)n^2+\frac n2
   =nD-\Bigl(q-\frac32\Bigr)n^2+\frac n2.
   $$
   Completing the square over real $n\ge0$ gives
   $$
   F\le \frac{(D+\frac12)^2}{4(q-\frac32)}
   =\frac{(2D+1)^2}{16q-24}.
   $$
3. $l=0$, i.e. $\frac q2n+c_0h=D$: on this segment
   $F=\frac{n^2+n}{2}$, whose maximum is at the endpoint $h=0,n=2D/q$,
   already bounded by case 1.
4. $n=0$: $F=0$.

Combining the boundary values yields (1.3). $\square$

### Corollary 1.3 (strict improvement over the Easy-axiom IV bound)

Let $q\ge4$, $D\ge2$, and put
$$
A(D):=\frac{2D^2}{q^2}+\frac Dq,\qquad
B(D):=\frac{(2D+1)^2}{16q-24},\qquad
O(D):=\frac{(2D+1)^2}{8(q-1)}.
$$
Then
$$
O(D)-A(D)=\frac{(2D(q-2)-q)^2}{8(q-1)q^2}\ge0,
\qquad
\frac{B(D)}{O(D)}=\frac{q-1}{2q-3}<1.
\tag{1.7}
$$
If $D\ge2$, equality $A(D)=O(D)$ cannot occur (the numerator square
vanishes only at $D=q/(2(q-2))\le1$ for $q\ge4$), so in fact
$$
\max\{A(D),B(D)\}<O(D)\qquad(q\ge4,\ D\ge2).
\tag{1.8}
$$
Moreover for $q\in\{4,5,6\}$ and every $D\ge1$,
$$
A(D)>B(D).
\tag{1.9}
$$
In particular (1.3) is strictly stronger than the Easy-axiom IV bound
(0.2) for $q\ge4$, $D\ge2$, and for every $q\ge4$ with $s\ge2$ one has
$D_q\ge q\ge4$, so the improvement is strict on all such semigroups.

*Proof.*  The two identities in (1.7) are immediate from expanding with
common denominators.  The numerator of $A-B$ is
$$
4D^2\bigl(-(q-2)(q-6)\bigr)+12Dq(q-2)-q^2,
\]
which for $q=4,5,6$ equals respectively
$16(D^2+6D-1)$, $12D^2+180D-25$, and $288D-36$, all positive for
$D\ge1$; this gives (1.9). $\square$

---

## 2. Consequences for node 1

### Theorem 2.1 (exact rational exclusion criterion)

Assume $q\ge4$, $s\ge2$, and suppose node 1 fails, i.e. $eD_q\le sq-1$.
Then necessarily
$$
s e^2 q^2 \le 2(sq-1)^2+e q(sq-1)
\qquad\text{and}\qquad
s e^2(16q-24)\le (2sq+e-2)^2.
\tag{2.1}
$$
Consequently, if **both**
$$
s e^2 q^2>2(sq-1)^2+e q(sq-1)
\quad\text{and}\quad
s e^2(16q-24)>(2s q+e-2)^2,
\tag{2.2}
$$
then node 1 holds.

*Proof.*  If $eD_q\le sq-1$, then $D_q\le (sq-1)/e$.  By Theorem 1.2
and monotonicity of $A$ and $B$ in $D$,
$$
s\le \max\{A(D_q),B(D_q)\}
 \le \max\left\{A\!\left(\frac{sq-1}{e}\right),
                    B\!\left(\frac{sq-1}{e}\right)\right\}.
\tag{2.3}
$$
Thus at least one of the two right-hand entries is $\ge s$, which gives
the two necessary inequalities (2.1).  If (2.2) holds, both entries in
the last maximum are $<s$, contradicting (2.3); hence node 1 holds. $\square$

### Corollary 2.2 (clean range for $4\le q\le6$)

If $4\le q\le6$, $s\ge2$ and
$$
e(e-1)\ge 2s,
\tag{2.4}
$$
then node 1 holds: $eD_q\ge sq$.  Moreover if $e(e-1)>2s$, then
$eD_q>sq$.

*Proof.*  By (1.9), $B(D)<A(D)$ for every $D\ge1$, so
$\max\{A(D),B(D)\}=A(D)$.  Assume for contradiction $eD_q\le sq-1$.  Then
$D_q<sq/e$, hence
$$
s\le A(D_q)<A(sq/e)
=\frac{2s^2}{e^2}+\frac{s}{e}.
$$
Dividing by $s>0$ gives $1<2s/e^2+1/e$, equivalently
$e^2<2s+e$, i.e. $e(e-1)<2s$, contradicting (2.4).  If $eD_q=sq$ is
also assumed, then $D_q=sq/e$ and
$s\le A(sq/e)=2s^2/e^2+s/e$, whence $e(e-1)\le2s$; thus strict
inequality $e(e-1)>2s$ forces $eD_q>sq$. $\square$

### Corollary 2.3 (clean range for all $q\ge4$)

For every $q\ge4$ and $s\ge2$, if
$$
e(e-1)\ge2s
\quad\text{and}\quad
(2sq+e-2)^2<s\,e^2(16q-24),
\tag{2.5}
$$
then node 1 holds.  If both inequalities are strict,
$$
e(e-1)>2s
\quad\text{and}\quad
(2sq+e)^2<s\,e^2(16q-24),
\tag{2.6}
$$
then in fact $eD_q>sq$.

*Proof.*  Assume $eD_q\le sq-1$.  From $D_q<(sq/e)$ and
$e(e-1)\ge2s$:
$$
A(D_q)<A(sq/e)=\frac{2s^2}{e^2}+\frac{s}{e}
\le s\cdot\Bigl(\frac{2s/e^2+1/e}{1}\Bigr)\le s,
$$
where the last inequality follows from $e(e-1)\ge2s
\iff 2s/e^2+1/e\le1$.  Put $D_0:=(sq-1)/e$; then $D_q\le D_0$.  Since $B$ is increasing on
$D\ge0$,
$$
B(D_q)\le B(D_0)=\frac{(2D_0+1)^2}{16q-24}
=\frac{(2sq+e-2)^2}{e^2(16q-24)}
< s
$$
by the second inequality of (2.5).  Thus both entries of
$\max\{A(D_q),B(D_q)\}$ are $<s$, contradicting Theorem 1.2.  For
strictness, if $eD_q=sq$ then $D_q=sq/e$, and the two inequalities of
(2.6) give directly
$A(D_q)=A(sq/e)<s$ and $B(D_q)=B(sq/e)<s$, again a contradiction; hence
$eD_q>sq$. $\square$

### Corollary 2.4 (strict boundary inequality in the residual box)

Let $q\ge4$, $s\ge2$, and suppose node 1 fails.  Then the Easy-axiom IV
quadratic criterion holds in the **strict** form
$$
8(q-1)s e^2<(2sq+e-2)^2.
\tag{2.7}
$$
In particular no counterexample to node 1 can satisfy equality in
$8(q-1)s e^2\le(2sq+e-2)^2$.

*Proof.*  Since $s\ge2$ and $q\ge4$, one has $D_q\ge q\ge4$ (quoted
above).  On failure $D_q\le(sq-1)/e$; by (1.8),
$$
s\le\max\{A(D_q),B(D_q)\}<O(D_q)\le O\!\left(\frac{sq-1}{e}\right)
=\frac{(2sq+e-2)^2}{8(q-1)e^2}.
$$
Multiplying by $8(q-1)e^2>0$ gives (2.7). $\square$

### Theorem 2.5 (node-1 equality restrictions)

Assume $q\ge4$, $s\ge2$ and $eD_q=sq$ (equality in node 1).  Then
$$
\Bigl(e(e-1)\le2s\Bigr)
\quad\textbf{or}\quad
\Bigl((2sq+e)^2\ge s\,e^2(16q-24)\Bigr).
\tag{2.8}
$$
If $4\le q\le6$, the disjunction reduces to the single inequality
$$
e(e-1)\le2s.
\tag{2.9}
$$
In the residual equality case (iii) of the Easy-axiom IV trichotomy
($e>2,\ s>0,\ e<s,\ D_q=sq/e>q,\ W=-(e-1)\rho$), (2.8) (and (2.9)
when $q\le6$) therefore holds.

*Proof.*  Put $D_q=sq/e$.  By Theorem 1.2,
$s\le\max\{A(D_q),B(D_q)\}$, so either $A(D_q)\ge s$ or $B(D_q)\ge s$.
Now
$$
A(sq/e)=\frac{2s^2}{e^2}+\frac{s}{e}\ge s
\iff 2s+e\ge e^2\iff e(e-1)\le2s,
$$
and
$$
B(sq/e)=\frac{(2sq/e+1)^2}{16q-24}
=\frac{(2sq+e)^2}{e^2(16q-24)}\ge s
\iff (2sq+e)^2\ge s e^2(16q-24),
$$
proving (2.8).  For $4\le q\le6$ we have $B(D)<A(D)$ for all $D\ge1$
by (1.9), hence $\max\{A(D),B(D)\}=A(D)$, so only the first alternative
is possible. $\square$

### Remark 2.6 (relation to Easy-axiom IV Corollary 1.3)

For $4\le q\le6$ the range (2.4) strictly contains
$e^2\ge s(q-1)$: indeed $q-1\ge3$ and, for $e\ge3$,
$e(e-1)\ge\frac23e^2\ge2s$, while $e=2$ and $e^2\ge3s$ with $s\ge2$
is impossible.  For general $q$, the bound (1.3) is strictly stronger
than (0.2) by Corollary 1.3, and Theorem 2.1 is the exact rational
refinement of the m4 rational criterion.

### Explicit exact witnesses

All three rows are recomputed from scratch by `verify.py` (Kunz validity,
Apéry set, minimal generators, conductor, $\ell$, $W$, identities,
bounds, slack):

1. **Residual-box witness covered by the new Corollary 2.2.**
   $$
   m=10,\quad k=(0,1,1,2,2,2,3,3,4,4),\quad
   q=4,\ \rho=0,\ c=40,\ \ell=18,\ W=32,
   $$
   $$
   e=4,\ s=6,\ D_q=14,\quad e(e-1)=12=2s,\quad
   e^2=16<18=s(q-1),\quad
   eD_q-sq=32.
   $$
   It lies in the residual box:
   $8(q-1)se^2=2304\le2500=(2sq+e-2)^2$, and is outside the
   Easy-axiom IV range $e^2\ge s(q-1)$; it has equality in (2.4).

2. **$q=6$ witness outside the old range.**
   $$
   m=8,\quad k=(0,2,2,2,4,4,4,6),\quad
   q=6,\ \rho=0,\ c=48,\ \ell=24,\ W=48,
   $$
   $$
   e=4,\ s=4,\ D_q=18,\quad e(e-1)=12\ge8,\quad
   e^2=16<20=s(q-1),\quad eD_q-sq=48.
   $$

3. **$q=7$ witness outside the old range and satisfying both clean
   inequalities (2.5).**
   $$
   m=8,\quad k=(0,2,2,3,4,5,6,7),\quad
   q=7,\ \rho=0,\ c=56,\ \ell=27,\ W=52,
   $$
   $$
   e=4,\ s=4,\ D_q=20,\quad e(e-1)=12\ge8,\quad
   e^2=16<24=s(q-1),
   $$
   $$
   (2sq+e-2)^2=58^2=3364<4\cdot16\cdot(16\cdot7-24)=5632,
   \quad eD_q-sq=52.
   $$

---

## 3. Exact verification performed

`verify.py` is self-contained (standard library + `fractions.Fraction`),
uses no floating point and prints `ALL CHECKS PASSED`; it writes
`m1_certificate.json`.

It checks exactly:

1. **Algebra grid** (`check_algebra_grid`): $q=4,\ldots,60$,
   $D=1,\ldots,200$ (11,400 rows) — exact identities
   $O(D)-A(D)=(2D(q-2)-q)^2/(8(q-1)q^2)$,
   $B(D)/O(D)=(q-1)/(2q-3)<1$, $A\le O$, $A<O$ and $B<O$ for $D\ge2$,
   and $A>B$ for $q\in\{4,5,6\}$, $D\ge1$.
2. **Weight-multiset grid** (`check_weight_multiset_grid`): all
   multisets of $1\le N\le6$ weights in $\{0,\ldots,q-1\}$ for
   $q=4,\ldots,8$ (6,310 rows) — direct count $P$ of unordered pairs
   (loops allowed) with weight sum $\ge q$ satisfies
   $P\le\max\{A(D,q),B(D,q)\}$ exactly as a `Fraction`.  There are 53
   tight rows, showing the continuous bounds are attained by integral
   weights at small sizes (e.g. $q=4$, weights $(2,2,2)$, $D=6$,
   $P=6=A(6,4)$).
3. **Three named witnesses** of §2.4: Kunz validity, full conductor and
   Apéry data, direct count of $\ell$, minimal generators, exact
   identities, slack, old/new criteria, residual-box membership.
4. **Exhaustive Kunz boxes**
   $(m,Q)\in\{(2,6),(3,6),(4,6),(5,6),(6,6),(7,6),(8,6),(9,5),(10,4),(11,3)\}$:
   211,866 valid Kunz rows; 74,240 with $q\ge4,s\ge2$.  On every row:
   identities, the refined bound (1.3) ($0$ failures), node-1 scan
   ($0$ failures), new-range theorem (2.5) ($0$ failures), strict-range
   corollaries ($0$ failures), equality restriction (2.8) ($0$ failures),
   and residual-box counters.  Counters: 73,240 old-range rows
   ($e^2\ge s(q-1)$), 74,094 rows satisfying $e(e-1)\ge2s$, 854
   new-not-old rows, 597 residual-box rows, of which 453 satisfy the new
   clean criterion (2.5); minimum node-1 slack is $0$, attained only at
   the four known $e=2,\rho=0$ equality rows in these boxes (listed in
   the certificate), none with $e>2$.

Reproduction:

```sh
cd research/easy-axiom-5/m1 && python3 verify.py
```

or `bash research/easy-axiom-5/m1/run_all.sh` from the repository root.

---

## 4. What is proved, what remains open

**Proved in this package (all unconditional, exact):**

* Theorem 1.2: the refined witness-pair bound (1.3), strictly stronger
  than the Easy-axiom IV m4 bound (0.2) for all $q\ge4,D\ge2$
  (Corollary 1.3).
* Theorem 2.1: exact rational exclusion criterion (2.2) for node-1
  failures.
* Corollary 2.2: node 1 for $4\le q\le6$, $s\ge2$, $e(e-1)\ge2s$ (and
  strict $eD_q>sq$ when $>$).
* Corollary 2.3: node 1 for $q\ge4$, $s\ge2$ under both inequalities
  (2.5), strict under (2.6).
* Corollary 2.4: a node-1 counterexample in the residual box must obey
  the strict inequality (2.7).
* Theorem 2.5: equality restrictions (2.8), and (2.9) for
  $4\le q\le6$, applicable in particular to residual trichotomy case
  (iii).
* Exact recorded witnesses in the new ranges and in the residual box.

**Not proved / remains open:** the full residual box
$q\ge4,\ s\ge2,\ e<s,\ e^2<s(q-1)$ with
$8(q-1)s e^2\le(2sq+e-2)^2$ and
$eD_q<sq$ is not eliminated in general.  By Corollary 2.4 any
counterexample must satisfy the strict boundary inequality and, by
Theorem 2.1, at least one of the two complementary inequalities in
(2.1); by Corollary 2.2, for $4\le q\le6$ it must satisfy
$e(e-1)<2s$.  No counterexample was found in the exact boxes.  A full
proof needs information beyond weight counting: the extremal
configurations of the bound (1.3) (all $\delta_x=q/2$, giving
$\binom{n+1}{2}=\frac{2D^2}{q^2}+\frac{D}{q}$ at $D=nq/2$, or the
$(q-1,1)$ split giving $B$) use the same residue twice as endpoint and
as label only prohibited by distinct-sum/carry structure, so a further
argument must exploit the additive structure of $R$ (Goal 1(a) of the
brief), not just degrees/weights.  No counterexample to node 1, node 3
or Wilf is claimed; the target (T), Criterion (C) and the other
members' goals were not touched.

---

## 5. Files

* `REPORT.md` — this report.
* `verify.py` — self-contained exact verifier; prints `ALL CHECKS PASSED`
  and writes `m1_certificate.json`.
* `m1_certificate.json` — exact certificate with all key numbers,
  witnesses, box counters and reproduction command.
* `run_all.sh` — runs `verify.py` and exits 0 iff all checks pass.
