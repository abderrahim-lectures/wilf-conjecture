# Easy-axiom V follow-up — member m3: $\eta=1$ strict $S4$ for $q\ge3$, and reductions

**Member.** m3 (direction d3). **Date.** 2026-12-22.
**Scope.** Exact-intteger proofs of: (i) the strict $S4$ inequality
$\operatorname{slack}\ge 4(e-1)+1$ for **all** $\eta=1$ ideals with
$r<e$ and $q\ge3$ (extending the accepted $r=e-1$ case of
`results/easy-axiom-4.md` Prop. 2.9); (ii) the $q=2$, $L_0=m$ sub-case
of $\eta=1$ $S4$ with equality classification; (iii) the $r=1$
structure theorem $\delta=\alpha=b$, $\eta=\ell$ and $S4$ for $r=1$
when $s\le2$; (iv) exact reductions of restricted $H$ for $\eta\ge2$
to the single case $\eta=2$, $u\le s$.

All arithmetic in proofs, verifier and certificate is exact integer
arithmetic (Python `int`; C++ `long long`); no floating point occurs in
any certificate assertion. Notation is that of
`research/easy-axiom-5/COMMON.md` and `results/easy-axiom-4.md` §0.
We write $s=m-e$, $D_q=\sum_{r=1}^{m-1}(q-k_r)=\Delta+\rho$ with
$\Delta=\ell-q$, $u:=\#\{1\le r\le m-1:k_r=1\}$, and for a proper
nonempty $S$-ideal $E$ with $r$ minimal generators and invariants
$\delta,\alpha,\eta$:
$$D:=\operatorname{slack}-4(e-1),\qquad
\operatorname{slack}=(e+r)(\ell+\eta)-2c+(e+r-2)\alpha
=H_{\rm margin}+(r-1)(\ell+\eta)+(e+r-2)\alpha,$$
$$H_{\rm margin}:=(e+1)(\ell+\eta)-2c,\qquad
C(S):=(m+e)\ell-2c=2W+s\ell\ \ge0 .$$
Here $C(S)\ge0$ is the accepted Theorem 1.4 of `research/easy-axiom-5/m4/REPORT.md`
(equality iff $S=T_{m,q}$), and Theorem 2.6 (the $\eta=1$
classification) and Theorems 2.7--2.8 (restricted $H$ for $\eta=1$ and
for $q=2,u>s$) are the accepted results of `results/easy-axiom-4.md`
§2.4--2.5 and `research/easy-axiom-5/m3/REPORT.md`.

---

## 1. The $\eta=1$ reduction formula

**Lemma 1.1 (exact $\eta=1$ formula).** Let $E$ be a proper nonempty
$S$-ideal with $\eta=1$. Then there are $L_0\in[2,m]$ and
$\alpha\ge0$ with $x:=c+\alpha-L_0\in S\cap[1,\infty)$ such that
$$r=m-A(L_0),\qquad A(L_0):=\#\{1\le i<L_0:k_i=1\},\qquad
\delta=\ell+\alpha-1,$$
and
$$D=(e+r)\ell-2c+(r-3e+4)+(e+r-2)\alpha
   =H_1(S)+(e+r)+(r-1)\ell+(e+r-2)\alpha-5e+3, \tag{1.1}$$
where $H_1(S):=(e+1)(\ell+1)-2c$. In particular $\eta=1$ and $r<e$
force $A(L_0)\ge s+1$.

*Proof.* By Theorem 2.6 ($\eta=1$ classification) $E=E_x=[c_T,\infty)\cup(x+m\mathbb N)$
with $c_T=c+\alpha$, $x\in S\cap[c_T-m,c_T-2]$ (note $x\ge1$ because
$0\notin E$), $L_0=c_T-x\in[2,m]$ and $r=m-A(L_0)$; moreover
$\delta=\ell+\alpha-\eta=\ell+\alpha-1$. Inserting
$\eta=1$ into
$\operatorname{slack}=H_{\rm margin}+(r-1)(\ell+\eta)+(e+r-2)\alpha$
and $H_{\rm margin}=(e+1)(\ell+1)-2c$ gives
$$\operatorname{slack}=(e+r)(\ell+1)-2c+(e+r-2)\alpha,$$
hence
$D=(e+r)(\ell+1)-2c+(e+r-2)\alpha-4(e-1)=(e+r)\ell-2c+(r-3e+4)+(e+r-2)\alpha$;
the second form of (1.1) is the same expansion using $H_1(S)$.
Finally $r<e=m-s$ reads $m-A(L_0)<m-s$, i.e. $A(L_0)>s$. $\square$

**Lemma 1.2 (two elementary Kunz facts).**
1. $u\le e-1$.
2. For every $S$ and every $L_0\in[2,m]$, if $r=m-A(L_0)<e$ then
   $A(L_0)\le e-1$ and $A(L_0)\le m-2$ whenever $r\ge2$.

*Proof.* (1) If $k_i=1$ then $w_i=m+i<2m+2\le w_a+w_b$ for all
$a,b\in\{1,\dots,m-1\}$ (as $w_a\ge m+1$), so $w_i$ is not
decomposable, i.e. $w_i\in P\setminus\{m\}$; distinct $i$ give distinct
$w_i$, hence $u\le|P|-1=e-1$. (2) $A(L_0)\le u\le e-1$ by (1); and
$A(L_0)=m-r\le m-2$ if $r\ge2$. $\square$

---

## 2. Theorem 1: strict $S4$ for all $\eta=1$ ideals with $q\ge3$

**Theorem 1.** Let $S$ be a proper numerical semigroup and $E$ a proper
nonempty $S$-ideal with $\eta(E)=1$, $r<e$ and $q\ge3$. Then
$$\operatorname{slack}\ \ge\ 4(e-1)+1. \tag{2.1}$$
No hypothesis on $W(S)$ or on $e<m$ is used; the inequality is strict
also when $e=m$.

*Proof.* Put $A=A(L_0)$ and $t:=A-s-1\ge0$ (Lemma 1.1), so
$r=m-A=e-1-t$ and $A=s+1+t$. By Lemma 1.2 and $t\ge0$,
$$0\le t\le e-2-s,\qquad A\le e-1 . \tag{2.2}$$
Also $q\ge3$ forces $e\ge3$ and $r\ge2$: if $r=1$ then $E=b+S$ and
Theorem 3 below gives $\eta=\ell$, so $\eta=1$ forces $\ell=1$, hence
$q=1$, contradiction; and $e=2$ would force $r=1$.

By (1.1), and since $\alpha\ge0$ and $e+r-2\ge1$,
$$D\ \ge\ (e+r)\ell-2c+(r-3e+4). \tag{2.3}$$
Write $\ell=q+\Delta$, $c=qm-\rho$; then
$(e+r)\ell-2c=(e+r)\Delta-(2m-e-r)q+2\rho$, and
$$2m-e-r=2m-(m-s)-(e-1-t)=2s+1+t=s+A . \tag{2.4}$$
Let $r_{\max}:=\max\{i:k_i=q\}$, so $\rho=m-1-r_{\max}$, and let
$I:=\{1\le i<L_0:k_i=1\}$, $|I|=A$. Every index $i>r_{\max}$ has
$k_i\le q-1$, so
$$D_q=\sum_{i=1}^{m-1}(q-k_i)\ \ge\ \sum_{i\in I}(q-1)+\sum_{i>r_{\max},\,i\notin I}1
\ \ge\ A(q-1)+\rho-|I\cap(r_{\max},m-1]|.$$
Since $|I\cap(r_{\max},m-1]|\le\min(A,\rho)$ we obtain, using
$\Delta=D_q-\rho$,
$$\Delta\ \ge\ A(q-1)-\min(A,\rho). \tag{2.5}$$
The right-hand side is $\ge A(q-2)\ge1$ because $q\ge3$ and $A\ge s+1\ge1$.
Substituting (2.5) into (2.3), with $r=e-1-t$, $A=s+1+t$ and (2.4),
$$D\ \ge\ (2e-1-t)\bigl(A(q-1)-\min(A,\rho)\bigr)-(s+A)q+2\rho+r-3e+4
=:F(q,\rho). \tag{2.6}$$

*Step 1: monotonicity in $q$.* The coefficient of $q$ in $F$ is
$(2e-1-t)A-(s+A)=A(2e-2-t)-s$. By (2.2),
$2e-2-t\ge 2e-2-(e-2-s)=e+s=m$, while $A\ge1$, so this coefficient
is $\ge m-s=e>0$. Hence $F$ is increasing in $q$ and the minimum over
$q\ge3$ is at $q=3$. If $\rho>A$, the coefficient of $q$ in
$F=(2e-1-t)A(q-2)-(s+A)q+2\rho+r-3e+4$ is the same
$A(2e-2-t)-s>0$, so again $q=3$ is minimal.

*Step 2: $\rho\le A$.* Using $q=3$,
$$F(3,\rho)=(2e-1-t)(2A-\rho)-3(s+A)+2\rho+r-3e+4 .$$
Its coefficient of $\rho$ is $2-(2e-1-t)=-(2e-3-t)<0$ because
$t\le e-2$; so the minimum over $0\le\rho\le A$ is at $\rho=A$:
$$F(3,A)=(2e-1-t)A-3s-3A+2A+r-3e+4=A(2e-2-t)-3s-2e-t+3 .$$
With $A=s+1+t$ this equals
$$1+s(2e-5-t)+t(2e-4-t). \tag{2.7}$$
By (2.2), $2e-5-t\ge 2e-5-(e-2)=e-3\ge0$ and
$2e-4-t\ge 2e-4-(e-2)=e-2\ge1$; hence (2.7) is $\ge1$.

*Step 3: $\rho>A$.* Then (2.5) gives $\Delta\ge A(q-2)$, so
$$F=(2e-1-t)A(q-2)-(s+A)q+2\rho+r-3e+4 .$$
Its coefficient of $\rho$ is $+2$, so the minimum over $\rho>A$
(i.e. $\rho\ge A+1$) is at $\rho=A+1$, and with $q=3$ it equals
$A(2e-2-t)-3s-2e-t+5=(2.7)+2\ge3$.

In both steps $D\ge F\ge1$, proving (2.1). $\square$

**Remark 2.1 (sharpness of the boundary).** For $q\ge3$, $\eta=1$ the
smallest value of $D$ observed in exact boxes is $2$ (at $m=4$,
$k=(0,3,1,1)$, $\lambda=(3,0,0,1)$: $e=3,r=2,\alpha=0$, $D=2$); the
bound $1$ of (2.1) is what the proof gives uniformly and is attained
by the algebraic relaxation ((2.7) with $s=t=0$).

---

## 3. Theorem 2: the $q=2$, $L_0=m$ sub-case of $\eta=1$

**Theorem 2 (corrected).** Let $q=2$, $\eta(E)=1$ and $L_0=m$ (so
$A(L_0)=u$ and $r=m-u<e$, i.e. $u>s$). Put
$$B_0:=u(2m-s-u)-3u-2m+s+4 .$$
Then $\alpha\ge\rho$ and
$$D=B_0+(e+r-2)(\alpha-\rho)\ \ge\ B_0\ \ge\ 0. \tag{3.1}$$
Moreover $B_0\ge0$, with $B_0=0$ if and only if $s=0$ and $u=1$.
Hence $D=0$ if and only if $s=0$, $u=1$ and $\alpha=\rho$
(equivalently $x=m$, the canonical least representative of the class).
In particular, if $e<m$ ($s\ge1$) then $D\ge1$ on this class.

*Proof.* Since $q=2$ we have $k_i\in\{1,2\}$, $\Delta=\ell-2=u-\rho$,
$\ell=2+u-\rho$, $c=2m-\rho$. Because $L_0=m$, the parameter
$t_0:=c-L_0=m-\rho$ lies in $[2,m]$. If $\rho=0$ then $t_0=m\in S$,
so $\alpha=0=\rho$. If $\rho>0$ then $1\le t_0\le m-1$, so
$t_0\notin S$ (all $1,\dots,m-1$ are gaps); the least element of $S$
which is $\ge t_0$ is $m$, hence $x=t_0+\alpha\in S$ forces
$x\ge m$, i.e. $\alpha\ge m-t_0=\rho$. (Strict inequality
$\alpha>\rho$ is possible: $x$ may be any element of $S$ above $t_0$.)
Inserting $e=m-s$, $r=m-u$, $\ell=2+u-\rho$, $c=2m-\rho$ into (1.1)
gives (with $2m-s-u=e+r$)
$$\begin{aligned}
D&=(2m-s-u)(2+u-\rho)-2(2m-\rho)+(m-u-3m+3s+4)+(2m-s-u-2)\alpha\\
&=u(2m-s-u)-3u-2m+s+4+(2m-s-u-2)(\alpha-\rho)\\
&=B_0+(e+r-2)(\alpha-\rho),
\end{aligned}$$
where in the second line we split $\alpha=\rho+(\alpha-\rho)$ and used
that the $\rho$-terms cancel: $-(2m-s-u)+2+(2m-s-u-2)=0$.
Since $e+r-2\ge1$ and $\alpha-\rho\ge0$, this gives $D\ge B_0$.
For $B_0$: by hypothesis $s+1\le u\le e-1=m-s-1$; in particular
$2s\le m-2$ and $m\ge3$. For fixed $m,s$, $B_0$ is a concave quadratic
function of $u$ (coefficient $-1$), so its minimum on
$[s+1,m-s-1]$ is attained at an endpoint.
At $u=s+1$: $B_0=s(2m-2s-5)\ge0$ because
$2m-2s-5\ge2m-(m-2)-5=m-3\ge0$; it equals $0$ exactly when $s=0$
(the odd integer $2m-2s-5$ never vanishes).
At $u=m-s-1$: $B_0=m(e-5)+3s+6\ge0$ ($e\ge5$ clear; $e=4$ gives
$2s+2\ge0$; $e=3$ gives $s\ge0$; $e=2$ forces $s=0,u=1$ and $m=2$,
where $q=1$, excluded). Hence $B_0\ge0$, and concavity shows $B_0=0$
only at $u=s+1$, $s=0$, i.e. $s=0,u=1$. Finally $D=0$ forces
$B_0=0$ and $(\alpha-\rho)=0$ since $e+r-2\ge1$. $\square$

For $q=2$, $s=0$, $u=1$ the canonical rows ($\alpha=\rho$) with $D=0$
are exactly the vectors with $k_i=2$ for all $i$ except one position
with $k_j=1$ and $s=0$ (verified in the exact scans: 35 rows for
$m\le12$, e.g. $m=5$, $k=(0,2,2,1,2)$), giving $D=0$ at $e=m$.
Allowing $\alpha>\rho$ raises $D$ by $(e+r-2)(\alpha-\rho)>0$; e.g.
$m=5$, $k=(0,1,2,2,1)$, $\lambda=(3,0,0,0,1)$ ($x=6$, $\alpha=2$,
$\rho=1$) has $B_0=3$ and $D=3+5\cdot1=8$.

---

## 4. Theorem 3: $r=1$ ideals

**Theorem 3.** Let $E$ be a proper nonempty $S$-ideal with $r=1$ minimal
generator. Then $E=b+S$ for a unique $b\in S\setminus\{0\}$, and
$$\delta=b,\qquad \alpha=b,\qquad \eta=\ell,\qquad
\operatorname{slack}=2W+2\ell+(e-1)b,\qquad
D=2W+2\ell+(e-1)(b-4). \tag{4.1}$$
Moreover $C(S)=2W+s\ell$, so
$$D=C(S)+(2-s)\ell+(e-1)(b-4). \tag{4.2}$$

*Proof.* $E=b+S$ with $b\in S\setminus\{0\}$, and
$D_0=S\setminus E=\{s\in S:s-b\notin S\}$. For each residue class mod
$b$, let $x$ be its least element of $S$ (exists: $S$ is cofinite).
Then $x-b\notin S$, so $x\in D_0$. Conversely, if $s\in D_0$, then
$s-x$ is a nonnegative multiple $tb$ of $b$ ($s,x\in S$ in the same
class and $s\ge x$); if $t\ge1$ then $s-b=x+(t-1)b\in S$ (as
$x\in S$, $b\in S$), contradicting $s\in D_0$. Hence $s=x$, and
$s\mapsto s\bmod b$ is a bijection $D_0\to\mathbb Z/b\mathbb Z$;
$\delta=b$. Next $F+b\in S$ (as $F+b\ge c$) and $(F+b)-b=F\notin S$,
so $F+b\in D_0$; and any $s\in D_0$ satisfies $s-b\le F$, i.e.
$s\le F+b$. Thus $\max D_0=F+b$ and
$\alpha=\max(0,\max D_0-F)=b$. Then
$\eta=\ell+\alpha-\delta=\ell$, and
$$\operatorname{slack}=2W+2r\eta+2(e-1)\alpha-(e-r)\delta
=2W+2\ell+2(e-1)b-(e-1)b=2W+2\ell+(e-1)b .$$
Finally $C(S)=2W+s\ell$ is the accepted identity $C=2W+s\ell$
(`results/easy-axiom-4.md` §0/§2), giving (4.2). $\square$

**Corollary 4.1.** Let $E$ be a proper $S$-ideal with $r=1$ and
$s=m-e\le2$. Then $\operatorname{slack}\ge4(e-1)$ (i.e. $S4$ holds
on this class).

*Proof.* If $m\ge4$ then $b\ge m\ge4$ (every positive element of $S$
is $\ge m$), so $(e-1)(b-4)\ge0$ and $(2-s)\ell\ge0$; (4.2) and
$C(S)\ge0$ give $D\ge0$. If $m=3$: $e\in\{2,3\}$, $b\ge3$. For
$b=3$ and $e=3$ we have $D=C+2\ell-2\ge0$ (if $\ell=1$ then
$S=T_{3,1}$ and $C=0$, giving $D=0$; else $2\ell-2\ge2$); for
$b\ge4$ or $e=2$ all terms of (4.2) are $\ge0$ directly
($b-4\ge0$ or $-(b-4)\ge1$ when $e=2$). If $m=2$: $S=\langle2,2k_1+1\rangle$,
$e=2$, $s=0$, $\ell=k_1$, $W=0$, so $D=2k_1+b-4\ge0$ as $k_1\ge1$,
$b\ge2$. $\square$

---

## 5. Reductions for restricted $H$ ($\eta\ge2$)

**Proposition 5.1 (affine dependence on $\eta$).** For a fixed
semigroup $S$ and any proper $S$-ideal $E$,
$$H_{\rm margin}=(e+1)(\ell+\eta)-2c=H_1(S)+(e+1)(\eta-1),\qquad
H_1(S):=(e+1)(\ell+1)-2c. \tag{5.1}$$
Hence $H_{\rm margin}$ is strictly increasing in $\eta$.

**Proposition 5.2 (reduction to $\eta=2$ and $u\le s$).** Assume
$e<m$ and $u>s$. Then for every proper $S$-ideal $E$ with $r<e$,
$$H_{\rm margin}\ \ge\ 2+(e+1)(\eta-1)\ \ge\ \eta+1 . \tag{5.2}$$
In particular restricted $H$ ($H_{\rm margin}\ge2$) holds for all such
ideals of all $\eta$, and for $\eta\ge2$ the bound is $\ge5$.
Consequently, the restricted-$H$ target for $\eta\ge2$, $e<m$, $r<e$,
$q\ge3$ reduces to the class
$$u\le s,\qquad \eta=2, \tag{5.3}$$
and there it is equivalent to the single semigroup inequality
$(e+1)(\ell+2)\ge2c+2$ for every $S$ that possesses an $\eta=2$ ideal
with $r<e$.

*Proof.* By Theorem 2.6, $e<m$ and $u>s$ imply the existence of an
$\eta=1$ ideal $E_1$ with $r(E_1)<e$. By Theorem 2.7 (for $q\ge3$:
$H_{\rm margin}\ge4$; for $q=2$: $H_{\rm margin}\ge2$) and
Theorem 2.8 (for $q=2$, $u>s$, all $\eta$: $H_{\rm margin}\ge2$), we
have $H_{\rm margin}(S,E_1)\ge2$, i.e. $H_1(S)+(e+1)(1-1)\ge2$, so
$H_1(S)\ge2$ (and $H_1(S)\ge4$ if $q\ge3$). By (5.1) every proper
ideal of $S$ with $r<e$ satisfies (5.2). Since $e\ge2$, for $\eta\ge2$
the right side is $\ge2+(e+1)\ge5$. If $u>s$ is false, i.e. $u\le s$,
Theorem 2.6 says no $\eta=1$ ideal with $r<e$ exists at all, so the
smallest $\eta$ to consider is $\eta\ge2$; and by Proposition 5.1 the
worst case is $\eta=2$, where $H_{\rm margin}=(e+1)(\ell+2)-2c$
depends only on $S$. $\square$

---

## 6. Exact verification

All checks are exact integer computations; `verify.py` prints
`ALL CHECKS PASSED` and writes `verify_certificate.json`.

* **L1.** On the ideal box $m\le5$, $q\le4$, $\alpha\le3$ the
  $\eta=1$ ideals with $r<e$ (130 pairs) are matched against formula
  (1.1): recovering $L_0=c+\alpha-x$ from the enumerated boundary
  vector, $\delta,\alpha,r$ and $D$ agree exactly (130/130).
* **T1/T2/delta-bound.** On the Kunz box $m\le7$, $q\le4$: for all
  $L_0\in[2,m]$ with $A(L_0)>s$ (i.e. $r<e$), (2.5) holds on all 663
  rows; Theorem 1 was checked on 421 rows with $q\ge3$ (minimum
  $D=2\ge1$); Theorem 2 (canonical rows $\alpha=\rho$) on 89 rows with
  $q=2$, $L_0=m$ (11 rows with $B_0=0$, all with $s=0$, $u=1$); $q=1$
  rows have $D\ge0$ (min $0$). In addition, for every $S$ of the box
  with $q=2$, $u>s$ and every admissible $x\in S$, $x\ge\max(1,c-m)$
  (arbitrary $\alpha=x+m-c$), it is checked that
  $\alpha\ge\rho$, $B_0\ge0$ and $D=B_0+(e+r-2)(\alpha-\rho)$
  exactly (see `T2_general_alpha_rows` in the certificate), including
  the witness $m=5$, $k=(0,1,2,2,1)$, $\lambda=(3,0,0,0,1)$:
  $\alpha=2$, $\rho=1$, $B_0=3$, $D=8$.
* **T2 all $q=2$ semigroups.** All $4082$ semigroups with $q=2$ and
  $m\le12$ (every vector in $\{1,2\}^{m-1}$ is a valid Kunz vector)
  satisfy $B_0\ge0$ whenever $u>s$; $B_0=0$ occurs in exactly $35$
  rows, all with $s=0$, $u=1$ (the canonical equality family).
* **R1.** On the ideal box $m\le5$, $q\le4$, $\alpha\le4$: all 72
  ideals with $r=1$ satisfy $\delta=\alpha=b$, $\eta=\ell$ and
  (4.1); all with $s\le2$ satisfy $D\ge0$.
* **RH.** 9501 ideal pairs check (5.1); for $e<m$, $u>s$ and $r<e$
  (5.2) is confirmed on all box pairs.
* **INEQ.** The algebraic inequality chain (2.6)--(2.7) is checked on
  1,359,288 exact integer parameter tuples ($e<30$, $s<30$, $q<15$):
  minimum $1$.
* **CEN.** Raw census over the ideal box $m\le5$, $q\le4$,
  $\alpha\le3$: 9259 ideals, 0 violations of $S4$, restricted $H\ge2$
  ($e<m,r<e$), min $S4$ excess $=0$, min $H_{\rm margin}=2$.
* **C++ scan** `scan_eta1.cpp` (`g++ -O2 -std=c++17`), run
  `./scan_eta1 12 5 > scan_eta1.out`: all 5,016,876 valid Kunz vectors
  with $m\le12$, $k_r\le5$; 271,298 lines $(S,L_0)$ with
  $A(L_0)>s$: 256,719 rows with $q\ge3$ have $D\ge2$ (min $2$);
  14,513 rows with $q=2$ have $D\ge0$ (min $0$), of which 3260 have
  $L_0=m$ with (3.1) exact and 35 equality rows; 66 rows with $q=1$
  have $D\ge0$; (2.5) holds on all 271,298 rows; 0 violations.
  SHA-256: `scan_eta1.out`
  `16efed81e171767f137c04c6b30cef05255f490e6d786f268ef6d5c1a0e650f1`,
  `scan_eta1.cpp`
  `391d42074ef3f3e80567609725a424f3a988d2d3d0bfab7dd5f328d6af0eb042`.
  These finite scans support the theorems; they are not used in the
  proofs.

## 7. What remains open

* $S4$ for $\eta=1$ with $q\le2$ and general $L_0\in[2,m]$ (the
  $L_0=m$ case is Theorem 2); in the $q=2$ row the term
  $(e+r-2)\alpha$ is essential and $\alpha$ is governed by the
  $\{1,2\}$-set combinatorics.
* $S4$ for $\eta\ge2$ (all $q$), restricted $H$ for $\eta=2$ in the
  reduced class (5.3) ($u\le s$, $q\ge3$), equality classification of
  $S4$ at $e=m$.
* $r=1$ $S4$ for $s\ge3$: reduces to $2W+2\ell+(e-1)(m-4)\ge0$, which
  is proved above only for $s\le2$; for $s\ge3$ it is weaker than
  Wilf's conjecture but not implied by $C(S)\ge0$ alone.

## 8. Files

* `REPORT.md` — this report.
* `verify.py` — exact Python verifier; prints `ALL CHECKS PASSED`,
  writes `verify_certificate.json`.
* `verify_certificate.json` — exact integer certificate.
* `scan_eta1.cpp`, `scan_eta1` (binary), `scan_eta1.out`,
  `scan_eta1.sha256` — deterministic C++ scanned box and its SHA-256.
* `core.py`, `semigroup_tools.py` — reusable exact helpers copied from
  `research/easy-axiom-4/`.
* `run_all.sh` — compiles and runs the scan, checks SHA-256, runs
  `verify.py`; exits $0$ iff everything passes.
