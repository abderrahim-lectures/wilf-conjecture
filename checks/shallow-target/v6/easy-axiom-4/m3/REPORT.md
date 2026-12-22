# Member m3 report — swarm smxyihfw5 (Easy-axiom IV)

**Direction d5** (exact counterexample search in new boxes/structured families, plus
structural reductions discovered from the search). All arithmetic is exact integer
arithmetic; no floating point occurs in any proof, verifier or certificate.

## 0. Summary of checked results

1. **Node 1, complete proof for the infinite `{1,2}` family (q = 2):**
   if every nonzero Kunz coordinate satisfies $k_r\in\{1,2\}$ (equivalently
   $q=2$), then $eD_q\ge sq$ holds, with exact equality classification:
   $S=T_{m,2}$ ($A=\varnothing$, case (i) of the trichotomy) or
   $m=3,\ A=\{1\}$ ($S=\langle3,4\rangle$, case (ii), $e=2,\rho=0$).
   This family contains rows with $e<s$, $3e<m$ and $e^2<s(2q+3)$,
   e.g. $m=26$, $A=\{1,3,4,9,10,12,13\}$, $q=2,\rho=0,e=8,s=18,D_q=7,\ell=9,W=20$,
   slack $20$ (outside Eliahou's $e\ge m/3$ range and outside the quadratic
   range of Easy-axiom III).
2. **Node 3 elementary lemmas:** $\delta\ge e-r+1$ with equality
   characterization; $\eta\ge1$, with $\eta=0\iff E=[c+\alpha,\infty)$ and
   $r=m$; hence $r<e$ forces $\eta\ge1$.
3. **Exact classification of $\eta=1$ ideals:** every proper $S$-ideal with
   $\eta=1$ is $E_x=[c+\alpha,\infty)\cup(x+m\mathbb N)$ for a unique
   $x\in S\cap[c+\alpha-m,c+\alpha-2]$; its minimal ideal generator number is
   $r=m-A(L_0)$ where $L_0=c+\alpha-x\in[2,m]$ and
   $A(L_0)=\#\{1\le r<L_0:k_r=1\}$. Consequently, for $e<m$, an $\eta=1$
   ideal with $r<e$ exists iff $u:=\#\{r:k_r=1\}>s:=m-e$. Then
   $e\ge u+1\ge s+2$, so $e>m/2$.
4. **Restricted $H$ at $\eta=1$ for $q=2$ (proved):** if $k_r\in\{1,2\}$,
   $e<m$ and $u>s$, then $H\text{-margin}$ at $\eta=1$ satisfies
   $(e+1)(\ell+1)-2g\ge0$ (i.e. $H\text{-margin}\ge2$); equality occurs for
   the sharp family $A=\{a,m-1\}$, $1\le a<(m-1)/2$, extending the known
   sharp example $a=1$ to all $1\le a<(m-1)/2$.
5. **20 new exhaustive ideal boxes** (64,931 semigroup rows counting each box,
   36,971,477 ideal pairs): no violation of node 3, $G$, restricted
   $H\ge2$, $\operatorname{slack}\ge4(e-1)$ ($r<e$), or $\delta\ge e-r+1$;
   exact minima $\min H=2$, $\min(\operatorname{slack}-4(e-1))=0$,
   $\min(\operatorname{slack}-F)=-2$ exactly in the boxes containing the
   known $m=9$ sharp-$F$ refutation, and the unrestricted-$H$ minimum
   reproduces $5-m$ (Theorem 3.5 of Easy-axiom III) in the boxes containing
   the family.
6. **Reduced $H$ scan** over 7 further Kunz boxes (up to $m=12$, $Q=4$,
   594,238 semigroups, 29,687 rows with $u>s,e<m$): $\min Hm=2$, no
   violation, and no $u>s,e<m$ row with $W<0$.

## 1. Node 1: the `{1,2}` family (proof and equality)

Let $q=2$ and $k_r\in\{1,2\}$ for $1\le r\le m-1$. Put
$A=\{r:k_r=1\}$, $u=|A|$, $B=\{1,\dots,m-1\}\setminus A$. If $B=\varnothing$
then $k_r=1$ for all $r$ and $S=\{0\}\cup[m,\infty)$ has $q=1$, so we assume
$B\ne\varnothing$. Then $q(S)=2$: indeed
$w_r=m+r$ for $r\in A$, $w_r=2m+r$ for $r\in B$,
$M=\max w=2m+b$ with $b=\max B$, $c=m+b+1$, $2m<c\le3m-1$, hence $q=2$
and $\rho=2m-c=m-1-b$.

**Lemma 1.1.** $D_q=\sum_{r=1}^{m-1}(2-k_r)=u$. The decomposable nonzero
Apéry elements are exactly the residues in
$((A+A)\cap[1,m-1])\setminus A$; in particular
$s:=\left|((A+A)\cap[1,m-1])\setminus A\right|$ is the number of distinct
sums $a+a'<m$ of two (not necessarily distinct) elements of $A$ lying
outside $A$, and $e=m-s$.

*Proof.* $w_a+w_b$ for $a,b\in A$ with $a+b<m$ equals $2m+a+b=w_{a+b}$
if $a+b\in B$, and is $>w_{a+b}$ if $a+b\in A$. If $a+b\ge m$, then
$w_a+w_b\ge3m>M$. Any pair with at least one member of $B$ has sum
$\ge(m+a)+(2m+b)>3m-1\ge M$ (for $q=2$, $M\le3m-1$). Hence only pairs from
$A$ with $a+b<m$ and $a+b\in B$ decompose. $\square$

**Theorem 1.2.** For every semigroup with $q=2$ and all $k_r\in\{1,2\}$,
node 1 holds:
$$eD_q-sq=(m-s)u-2s\ge0.$$
Equality holds iff either
* $A=\varnothing$ (so $s=0$, $D_q=0$ and $S=T_{m,2}$), or
* $m=3$ and $A=\{1\}$ (so $k=(0,1,2)$, $S=\langle3,4\rangle$, $e=2$,
  $\rho=0$).

*Proof.* If $u=0$ then $s=0$ and the slack is $0$. Let $u\ge1$. New sums
lie in $B$, so $s\le|B|=m-1-u$, i.e. $m-s\ge u+1$. Also every new sum is
the sum of an unordered pair (with repetition) from $A$, so
$s\le u(u+1)/2$. Therefore
$$(m-s)u-2s\ge u(u+1)-2s\ge u(u+1)-u(u+1)=0.$$
Equality forces both $s=|B|$ (every element of $B$ is a pair sum) and
$s=u(u+1)/2$ (all unordered pair sums are distinct, lie below $m$, and
outside $A$). Hence $[1,m-1]=A\sqcup(A+A)$ with all pair sums distinct and
below $m$, and $m=1+u+u(u+1)/2$.

If $u\ge3$: $1\notin A+A$, so $1\in A$; $2=1+1\in A+A$, so $2\notin A$;
$3\notin A+A$ (since $3=1+2$ and $2\notin A$), so $3\in A$;
$4=1+3\in A+A$; $5\notin A+A$ (possible pairs use $1,3$, $2\notin A$), so
$5\in A$. Then $6=1+5=3+3$ are two distinct unordered pairs from $A$
giving the same sum, a contradiction.
If $u=2$: $1\in A$, $2\notin A$; write $A=\{1,x\}$, $x\ge3$. Then
$m=1+2+3=6$ and the three pair sums $2,1+x,2x$ must all be $<6$, distinct,
and outside $A$; for $x=3,4,5$ one of them is $\ge6$ (respectively
$6,8,10$). Contradiction.
If $u=1$: $A=\{a\}$ and $s\le1$; equality requires $s=1$ and
$m=1+1+1=3$. Then $a=1$ works ($1+1=2\notin A$), $a=2$ gives $2a\ge3$,
so $A=\{1\}$. Finally $k=(0,1,2)$ has $w=(0,4,8)$, $c=6$, $M=8$, so
$\rho=0$ and $S=\langle3,4\rangle$. $\square$

**Exact scan of this family.** `fam12.cpp` enumerates every subset
$A\subseteq[1,m-1]$ for $m\le26$ (all $2^{m-1}-1$ rows per $m$): 0
violations, exactly one equality row per $m\ge4$ (the row $A=\varnothing$,
$T_{m,2}$; for $m=2,3$ the two-generator exceptions) and no residual
equality ($e>2,s>0,e<s$) in the whole range. The open-regime rows with
$3e<m$ first occur at $m=25$ (31 rows) and $m=26$ (8 rows); the largest-$s$
witnesses are:
* $m=25$, $A=\{1,3,5,7,9,11,12\}$: $q=2,\rho=0,e=8,s=17,D_q=7,\ell=9,W=22$,
  node-1 slack $22$;
* $m=26$, $A=\{1,3,4,9,10,12,13\}$: $q=2,\rho=0,e=8,s=18,D_q=7,\ell=9,W=20$,
  node-1 slack $20$.
Both have $e<s$, $3e<m$ and $e^2<s(2q+3)$, so they lie outside Eliahou's
$e\ge m/3$ range and outside Easy-axiom III's quadratic range.

## 2. Node 3: elementary bounds, $\eta=1$ classification, restricted $H$

Let $P$ be the minimal generators of $S$ ($|P|=e$), $B$ the minimal
$S$-ideal generators of $E=B+S$ ($|B|=r$), $D_0=S\setminus E$,
$\delta=|D_0|$, $g=\sum_{r=1}^{m-1}k_r$ the genus, so $c=\ell+g$.

**Lemma 2.1 ($\delta\ge e-r+1$).** For every proper $S$-ideal $E=B+S$,
$\delta\ge e-r+1$, with equality iff $B\subseteq P$ and
$D_0=\{0\}\cup(P\setminus B)$.

*Proof.* If $p\in P\cap E$, write $p=b+s$ with $b\in B$, $s\in S$. If
$s>0$ then $b,s$ are both positive elements of $S$ (as $0\notin E$), so
$p$ is decomposable, contradiction. Thus $s=0$ and $p=b\in B$. Hence
$P\cap E\subseteq B$, so $P\setminus B\subseteq P\setminus E\subseteq
S\setminus E=D_0$. Also $0\in D_0$ and $0\notin P$. Therefore
$\delta\ge1+|P\setminus B|=1+e-|P\cap B|\ge e-r+1$. Equality forces
$|P\cap B|=r$ and $D_0=\{0\}\cup(P\setminus B)$. $\square$

**Lemma 2.2 ($\eta\ge1$).** Every proper $S$-ideal has $\eta\ge1$;
$\eta=0$ iff $E=[c+\alpha,\infty)$ and then $r=m$. In particular
$r<e\le m$ implies $\eta\ge1$.

*Proof.* Write the boundary values $c_i=\min(E\cap(i+m\mathbb N))=w_i+\lambda_i m$
($0\le i<m$). They are $m$ distinct integers with
$C_{\max}:=\max c_i=M+\alpha=c+\alpha+m-1$. If $\eta=|E\cap[0,c+\alpha)|=0$,
all $c_i\ge c+\alpha$ and $c_i\le C_{\max}$, so the $m$ distinct $c_i$
are exactly $c+\alpha,\dots,c+\alpha+m-1$; then
$E=\bigcup_i(c_i+m\mathbb N)=[c+\alpha,\infty)$. Its $m$ boundary values
are pairwise at distance $<m$, so no difference is a positive element of
$S$; hence all are minimal and $r=m$. The converse is immediate. $\square$

**Theorem 2.3 ($\eta=1$ classification).**
Let $E$ be a proper $S$-ideal with $\eta=1$, and put
$c_T=c+\alpha$. Then
$$E=E_x:=[c_T,\infty)\cup(x+m\mathbb N)$$
for a unique $x\in S\cap[c_T-m,c_T-2]$. Conversely every such $x$ yields a
proper $S$-ideal $E_x$ with $\eta=1$ and $\alpha(E_x)=\alpha$. Its number of
minimal ideal generators is
$$r(E_x)=m-A(L_0),\qquad L_0:=c_T-x\in[2,m],\qquad
A(L_0):=\#\{1\le r<L_0:k_r=1\}.$$
Consequently, if $e<m$ then there exists a proper $S$-ideal with $\eta=1$
and $r<e$ if and only if
$$u:=\#\{1\le r\le m-1:k_r=1\}>s:=m-e.$$

*Proof.* Let $x$ be the unique element of $E\cap[0,c_T)$. Since
$x+m\in E$ and $\eta=1$, $x+m\ge c_T$, so $x\ge c_T-m$. Let $i_0=x\bmod m$.
The boundary value $c_{i_0}$ is $x$. All other $m-1$ boundary values are
distinct integers in $[c_T,C_{\max}]=[c_T,c_T+m-1]$; the one value omitted
from this interval must be the unique element of the interval congruent to
$i_0$, namely $x+m$ (note $x+m\in[c_T,c_T+m-1]$ and $x+2m>C_{\max}$).
Hence the boundary set is $\{x\}\cup([c_T,c_T+m-1]\setminus\{x+m\})$, and
$E=E_x$. The maximum boundary is $c_T+m-1=C_{\max}$, so necessarily
$x+m\ne C_{\max}$, i.e. $x\le c_T-2$.
Conversely, for $x\in S\cap[c_T-m,c_T-2]$ the set $E_x$ is an $S$-ideal:
for every nonzero $s\in S$, $x+s\ge x+m\ge c_T$, and $[c_T,\infty)+S\subseteq
[c_T,\infty)$. Its boundary is as above with maximum $c_T+m-1=M+\alpha$,
so $\alpha(E_x)=\alpha$, and $E_x\cap[0,c_T)=\{x\}$.
For $r$: among the boundary values, $x$ is minimal (it is the smallest);
values of $[c_T,c_T+m-1]$ are mutually at distances $<m$, so none is
reachable from another. A value $c$ of this interval is nonminimal iff
$c-x\in S$, i.e. $c-x>0$ is a non-gap. As $c$ ranges over
$[c_T,c_T+m-1]\setminus\{x+m\}$, $t=c-x$ ranges over
$[L_0,L_0+m-1]\setminus\{m\}$. The gaps in this interval are all $m-L_0$
integers in $[L_0,m-1]$ (all $<m$), plus $m+u$ with $1\le u<L_0$ and
$k_u\ge2$ (since $m+u\in S\iff m+u\ge w_u\iff k_u=1$). Their number is
$(m-L_0)+(L_0-1-A(L_0))=m-1-A(L_0)$, so $r=1+(m-1-A)=m-A(L_0)$.
Finally, for every $L_0\in[2,m]$, taking any $\alpha\ge L_0$ gives
$x=c+\alpha-L_0\ge c\in S$, so an $\eta=1$ ideal with this $L_0$ exists.
Thus existence of $r<e=m-s$ is equivalent to the existence of
$L_0\in[2,m]$ with $A(L_0)>s$; since $A(L_0)$ is nondecreasing and
$A(m)=u$, this is equivalent to $u>s$. $\square$

**Corollary 2.4.** If $u>s$ then $e\ge u+1\ge s+2$, so $e>m/2$.
*Proof.* For each $r$ with $k_r=1$, $w_r=m+r$ satisfies $m<w_r<2m$; it is
primitive (any sum of two nonzero Apéry elements is $\ge2(m+1)>w_r$).
Together with $m$, these give $e\ge u+1$. $\square$

**Theorem 2.5 ($q=2$, $\eta=1$, restricted $H$ sharp).**
Suppose $q=2$ and every $k_r\in\{1,2\}$. With the notation of Section 1
($u=|A|$, $s=|(A+A)_{<m}\setminus A|$, $e=m-s$, $b=\max B$,
$\rho=m-1-b$, $\ell=u+2-\rho$, $W=e\ell-(2m-\rho)$, $g=\sum k_r$), assume
$e<m$ (so $s\ge1$) and $u>s$. Then
$$H_1:=H\text{-margin at }\eta=1=e+1+2W-(e-1)\ell\ge2,$$
equivalently $(e-1)(\ell+1)\ge2g$.

*Proof.* Put $v:=u-\rho$. Since the top $\rho$ residues
$b+1,\dots,m-1$ all lie in $A$, we have $0\le v\le u$. If $v=0$, then
$A=\{m-\rho,\dots,m-1\}$; any sum of two elements of $A$ below $m$ lies
$>b=m-1-\rho$ and hence in $A$, so $s=0$, contrary to $s\ge1$. Thus
$v\ge1$. Direct algebra from $e=m-s$ and the formulas above gives
$$H_1-2=m(v-1)+(1-s)(v+3)+2u-2v-2. \tag{2.1}$$
Every sum below $m$ involving an element of the top interval
$\{b+1,\dots,m-1\}$ is $>b$, hence lies in $A$ (if $<m$), so it is not a
new sum in $B$. New sums therefore come only from pairs of the $v=u-\rho$
elements of $A\cap[1,b]$; hence
$$s\le \frac{v(v+1)}2. \tag{2.2}$$
Also $s\le|B|=m-1-u$, so $m\ge u+s+1$.
* If $v=1$: (2.2) and $s\ge1$ give $s=1$, and (2.1) gives
  $H_1-2=2u-4=2(u-2)\ge0$ because $u>s=1$.
* If $v=2$: (2.2) gives $s\le3$; from (2.1) and $m\ge u+s+1$,
  $H_1-2\ge3u-4s\ge3u-12$. For $u\ge4$ this is $\ge0$; for $u=2,3$
  (with $v=2\le u$) and $s\le\min(u-1,3)$ direct substitution gives
  $H_1-2\ge2$ and $\ge1$ respectively.
* If $v\ge3$: from (2.1), $m\ge u+s+1$ and $s\le u-1$,
  $$H_1-2\ge (u+s+1)(v-1)+(1-s)(v+3)+2u-2v-2
  =u(v+1)-4s\ge u(v-3)+4\ge4.$$
Thus $H_1\ge2$ in all cases. $\square$

Equality $H_1=2$ occurs when $v=1,u=2,s=1$, which is exactly
$A=\{a,m-1\}$ with $1\le a<(m-1)/2$ (then $s=1,e=m-1,q=2,\rho=1,\ell=3,
W=m-2$). This gives the sharp family of Theorem 3.6 of Easy-axiom III,
extended from $a=1$ to every $a$ with $2a<m-1$.

**Consequence for restricted $H$ (all $\eta\ge1$ for $q=2$ when $u>s$).**
For any proper ideal $E$ of a $q=2$ semigroup with $u>s$, $\eta\ge1$ gives
$H\text{-margin}=(e+1)\eta+2W-(e-1)\ell=H_1+(e+1)(\eta-1)\ge H_1\ge2$;
so restricted $H$ holds with margin $\ge2$ for the whole semigroup class
$u>s$. The remaining $q=2$ case $u\le s$ has no $\eta=1$ ideal with $r<e$
by Theorem 2.3; it is left open here (in particular $\eta\ge2$ ideals
need a separate argument; finite boxes still show $H\ge2$).

## 3. New exhaustive boxes and exact checks

`ideal_box.cpp` enumerates all valid Kunz vectors of length $m$ with
$k_r\le Q$, then all boundary vectors $\lambda$ with $\alpha\le\text{gap}$
(closure checked exactly), computes $r,\delta,\alpha,\eta,\operatorname{slack},
G,H,F,S4$ in 64-bit integers, and records minima, equality counts and any
violation. The 20 boxes below are all disjoint from the previously reported
exhaustive ideal boxes (Easy-axiom II m1: $m\le6,k\le3,\alpha\le5$;
Easy-axiom III m8: $m\le6,k\le4,\alpha\le4$; Easy-axiom III m7:
$(7,3,5)$ and $(6,4,5)$).

| $(m,Q,\text{gap})$ | semigroups | ideals | min H | min S4 | min G |
|---|---|---|---|---|---|
| $(5,5,5)$ | 295 | 58,910 | 2 | 0 | 0 (r≥e; r<e min 2) |
| $(5,6,4)$ | 531 | 82,467 | 2 | 0 | 0 (r<e min 4) |
| $(5,7,5)$ | 882 | 356,548 | 2 | 0 | 0 (r<e min 2) |
| $(5,8,4)$ | 1,380 | 399,728 | 2 | 0 | 0 (r<e min 4) |
| $(5,9,4)$ | 2,064 | 789,133 | 2 | 0 | 0 (r<e min 4) |
| $(6,4,6)$ | 540 | 195,345 | 2 | 0 | 0 (r<e min 2) |
| $(6,5,4)$ | 1,325 | 333,614 | 2 | 0 | 0 (r<e min 6) |
| $(6,6,4)$ | 2,796 | 1,113,249 | 2 | 0 | 0 (r<e min 6) |
| $(6,6,5)$ | 2,796 | 1,420,465 | 2 | 0 | 0 (r<e min 4) |
| $(7,3,6)$ | 436 | 124,016 | 2 | 0 | 0 (r<e min 4) |
| $(7,4,4)$ | 1,596 | 473,365 | 2 | 0 | 0 (r<e min 8) |
| $(7,4,5)$ | 1,596 | 646,718 | 2 | 0 | 0 (r<e min 6) |
| $(7,5,4)$ | 4,434 | 2,452,209 | 2 | 0 | 0 (r<e min 8) |
| $(8,3,5)$ | 1,215 | 442,110 | 2 | 0 | 0 (r<e min 8) |
| $(8,4,4)$ | 5,678 | 3,397,274 | 2 | 0 | 0 (r<e min 10) |
| $(8,4,5)$ | 5,678 | 4,590,388 | 2 | 0 | 0 (r<e min 8) |
| $(9,3,4)$ | 3,097 | 1,316,342 | 2 | 0 | 0 (r<e min 12) |
| $(9,3,5)$ | 3,097 | 1,896,192 | 2 | 0 | 0 (r<e min 10) |
| $(9,4,2)$ | 17,052 | 10,451,366 | 2 | 0 | 0 (r<e min 16) |
| $(10,3,4)$ | 8,443 | 6,432,038 | 2 | 0 | 0 (r<e min 14) |

Write $S4:=\operatorname{slack}-4(e-1)$ (for $r<e$). Across all 20 boxes
(36,971,477 ideal pairs):
* `violSlack=violG=violH=violS4=violDelta=0`;
* $\min H(e<m,r<e)=2$, $\min S4=0$, $\min(\delta-(e-r+1))=0$;
* $G\text{-margin}\ge0$ everywhere, with minimum $0$ only at $r\ge e$;
  for $r<e$ the minimum is $\ge2$ (values in the table);
* unrestricted $H$ on $r<e$ (without $e<m$) has minimum exactly $5-m$ for
  every box containing the family of Theorem 3.5 (checked $m=5..10$:
  $0,-1,-2,-3,-4,-5$), independently confirming the enumerator;
* $\min(\operatorname{slack}-F)=-2$ exactly in the three boxes containing
  the known $m=9$ sharp-$F$ refutation $(9,3,4),(9,3,5),(9,4,2)$; all
  other boxes have $\min(\operatorname{slack}-F)=0$.

`h_reduced.cpp` checks the $\eta=1$ reduction of Theorem 2.3 on larger
Kunz boxes: for all valid Kunz vectors, if $e<m$ and $u>s$ then
$Hm:=H\text{-margin}$ at $\eta=1$ is $\ge2$. Results:
$m=7,Q=5$ (4,434 sg; 115 rows), $m=8,Q=4$ (5,678; 454),
$m=8,Q=5$ (18,941; 516), $m=9,Q=3$ (3,097; 862), $m=10,Q=3$ (8,443;
2,509), $m=11,Q=3$ (21,399; 5,936), $m=12,Q=4$ (594,238; 29,687):
`minHm=2`, `viol2=0`, `viol0=0`, `condWneg=0` (no $u>s,e<m$ row has
$W<0$). This is consistent with Corollary 2.4 ($e>m/2$).

## 4. What was not proved / open points

* Node 1 remains open for general $e<s$ semigroups outside the `{1,2}`
  family and other known ranges; no counterexample was found.
* Restricted $H$ (margin $\ge0$ or $\ge2$) is proved here only in the
  $\eta=1$, $q=2$ case and on finite boxes; the $\eta\ge2$ case for
  $u\le s$ and general $q$ remains open. No counterexample to $H\ge2$
  (or $H\ge0$) was found.
* $S4$ ($\operatorname{slack}\ge4(e-1)$ for $r<e$) and $G$ were verified
  on the new boxes but not proved in general; no counterexample was found.
* Node 3 in general $2\le r\le e-1$ remains open; the boxes above only add
  finite verification (all semigroups have $m\le10$, so $W\ge0$ holds in
  these boxes by known Wilf ranges $m\le19$; no $W<0$ node-3 test is
  possible there).

## 5. Files, reproduction, hashes

All files are in `.ultramath/smxyihfw5/m3/`:
* `core.py` — exact Python Kunz/ideal invariants (asserts all identities);
* `ideal_box.cpp`, `h_reduced.cpp`, `fam12.cpp` — exact C++ scanners;
* `verify.py` — standalone exact Python verifier (ids, `{1,2}` family
  exhaustive $m\le14$, $\eta=1$ construction and $r=m-A(L_0)$ equivalence,
  $\delta$ bound on independent Python boxes $(5,5,5)$ and $(5,6,4)$
  matching C++ counts, sharp $H$ family $m=4..60$, output-file assertions);
* `run_boxes.sh` — recompiles and reruns all scans (boxes, $h$-reduced,
  `{1,2}` up to $m=26$);
* `boxes_new.out` (20 lines), `h_reduced.out` (7 lines), `fam12.out`
  (25 lines), `CERTIFICATE.json`, `REPORT.md`.

Reproduce from this directory:
```sh
bash run_boxes.sh        # exact C++ scans, writes the three .out files
python3 verify.py        # exact Python verifier, prints ALL ... PASSED
```
`verify.py` was run (exit 0):
```
OK fam12 exhaustive m<=14, node1 slack >=0, equality as classified
OK fam12 witnesses m=25,26 (outside Eliahou e<m/3 and quadratic)
OK python independent box m=5 Q=5 gap=5: sg=295 ideals=58910 minH=2 minS4=0
OK python independent box m=5 Q=6 gap=4: sg=531 ideals=82467 minH=2 minS4=0
OK sharp H=2 family A={a,m-1}, 1<=a<(m-1)/2, m=4..60
OK parsed boxes_new.out (20 boxes), fam12.out (m<=26), h_reduced.out (7 boxes)
ALL PYTHON VERIFIER CHECKS PASSED
```
SHA-256: `boxes_new.out` `8994353e1451f9e9c3639abbdd5715cb2ade00704ee7550b0a80da508e8128ac`;
`h_reduced.out` `75fbbc07959aecf6020a4b90aacc008a1c7a54c735a3660c80adaca31576e1e1`;
`fam12.out` `97c9ad53c6be989575e969b11ef66365a7c5852dc0f38926cd92453bd52e7c02`.
