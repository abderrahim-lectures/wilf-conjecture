# Easy-axiom V — member m3 (swarm `smxyoavkc`), direction D7

**Scope.** Node 3 and its $G$-margin strengthening in the regimes not
covered by restricted $H$: exact reduction $H_{\mathrm{res}}\Rightarrow
G\Rightarrow$ node 3, a new tail-deficit lemma, and an unconditional proof
of the sharp bound $G_{\mathrm{margin}}\ge 4$ for all $\eta=1$ ideals with
$r\ge e$ (all $q$, all $S$, no $W\ge0$ assumption). Consequences for node 3
and partial ranges for general $\eta\ge2$ are recorded. All arithmetic is
exact integer arithmetic; no floating point is used in any proof or
certificate assertion.

Notation and exact identities are those of `research/easy-axiom-5/COMMON.md`
and `results/easy-axiom-4.md` §0. In particular, $m=e+s$,
$D_q=\sum_{r=1}^{m-1}(q-k_r)=\ell-q+\rho$, and for a proper nonempty
$S$-ideal $E$ with $r$ minimal $S$-generators:
$$
G_{\mathrm{margin}}=(e+r)(\ell+\eta)-2c,\qquad
H_{\mathrm{margin}}=(e+1)(\ell+\eta)-2c,
$$
$$
\operatorname{slack}=(e+r)(\ell+\eta)-2c+(e+r-2)\alpha
=G_{\mathrm{margin}}+(e+r-2)\alpha,
$$
$$
\operatorname{slack}
=H_{\mathrm{margin}}+(r-1)(\ell+\eta)+(e+r-2)\alpha .
$$
We also use the exact identity
$$
G_{\mathrm{margin}}
=(r-e)\ell+(e+r)\eta+2W
=(e+r)D_q+(e+r)\eta-(2m-e-r)q-(e+r-2)\rho. \tag{0.1}
$$
The first form follows from $c=e\ell-W$; the second from
$\ell=q+D_q-\rho$ and $c=qm-\rho$.

---

## 1. Exact reduction of $H_{\mathrm{res}}$ to $G$ and to node 3

**Proposition 1.1 (formal reduction).** Let $E$ be any proper nonempty
$S$-ideal with $r$ minimal $S$-generators.
1. $G_{\mathrm{margin}}=H_{\mathrm{margin}}+(r-1)(\ell+\eta)$.
2. $\operatorname{slack}=G_{\mathrm{margin}}+(e+r-2)\alpha
   =H_{\mathrm{margin}}+(r-1)(\ell+\eta)+(e+r-2)\alpha$.
3. Hence, on any class of pairs $(S,E)$ on which $H_{\mathrm{margin}}\ge0$
   (respectively $H_{\mathrm{margin}}\ge2$) holds, one has
   $G_{\mathrm{margin}}\ge0$ (respectively $G_{\mathrm{margin}}\ge2+(r-1)(\ell+\eta)$)
   and $\operatorname{slack}\ge0$; similarly $G_{\mathrm{margin}}\ge0$
   implies node 3, $\operatorname{slack}\ge0$.

*Proof.* First identity: $(e+r)(\ell+\eta)-2c
=((e+1)(\ell+\eta)-2c)+(r-1)(\ell+\eta)$. The slack identities are the
ones recalled in §0. All summands $(r-1)(\ell+\eta)$ and
$(e+r-2)\alpha$ are nonnegative since $r\ge1$, $\ell\ge1$, $\eta\ge1$
whenever $r<m$ (and $\eta\ge0$ in general by the elementary ideal bound
$\eta\ge0$), and $e+r\ge3$. $\square$

Thus restricted $H$ with margin $0$ or $2$ automatically gives $G$ and
node 3 on its range $r<e$; the remaining targets for this direction are
the regimes $r\ge e$ without $W\ge0$, and general $\eta\ge2$.

---

## 2. Two elementary lemmas on Kunz deficits

Write $\delta_r=q-k_r$ ($1\le r\le m-1$), $D_q=\sum_r\delta_r$, and
$r_{\max}=\max\{r:k_r=q\}$, so that $\rho=m-1-r_{\max}$ and
$T:=\{r_{\max}+1,\dots,m-1\}$ has $|T|=\rho$. For every $t\in T$ one has
$k_t\le q-1$, hence $\delta_t\ge1$.

**Lemma 2.1 (tail-deficit bound).** If $s=m-e\ge2$, then
$$
D_q\ge q+\rho-1. \tag{2.1}
$$

*Proof.* Define weights
$$
w_x=\begin{cases}\delta_x,&x\le r_{\max},\\ \delta_x-1,&x\in T.\end{cases}
$$
Then $\sum_{x=1}^{m-1}w_x=D_q-\rho$, and (2.1) is equivalent to
$\sum_x w_x\ge q-1$.

For each $r\in R$ (decomposable residues, $|R|=s$) choose a witness pair
$\{a,b\}\subseteq\{1,\dots,m-1\}$ with $w_r=w_a+w_b$. If $a+b=r+\varepsilon m$,
$\varepsilon\in\{0,1\}$, then
$$
\delta_a+\delta_b=q+\delta_r+\varepsilon. \tag{2.2}
$$
Distinct $r\in R$ have distinct unordered witness pairs (the same pair
would give the same value $w_a+w_b=w_r$).

**Case 1: some $r\in R$ has a non-loop witness $a\ne b$.** We claim
$w_a+w_b\ge q-1$.
* If not both $a,b\in T$, then $\delta_a+\delta_b\ge q$ by (2.2) and at
  most one endpoint is in $T$, so $w_a+w_b\ge q-1$.
* If $a,b\in T$ and $a+b\ge m$, then $\varepsilon=1$ in (2.2), giving
  $\delta_a+\delta_b\ge q+1$, so $w_a+w_b\ge q+1-2=q-1$.
* If $a,b\in T$ and $a+b<m$, then $r=a+b>r_{\max}$ (as $a,b>r_{\max}$),
  hence $r\in T$ and $\delta_r\ge1$; now (2.2) with $\varepsilon=0$ gives
  $\delta_a+\delta_b\ge q+1$, so again $w_a+w_b\ge q-1$.
In all subcases $\sum_xw_x\ge w_a+w_b\ge q-1$.

**Case 2: every witness of every decomposable residue is a loop.**
Since $s\ge2$, choose two distinct decomposable residues; their witness
pairs are distinct loops $\{a,a\}\ne\{b,b\}$, so $a\ne b$. For a loop
witness at $a$, (2.2) gives $2\delta_a=q+\delta_r+\varepsilon\ge q$.
If $a\notin T$, then $w_a=\delta_a\ge\lceil q/2\rceil\ge\lfloor q/2\rfloor$.
If $a\in T$ and $2\delta_a=q$, then $\delta_r=0$ and $\varepsilon=0$;
$\delta_r=0$ means $k_r=q$, hence $r\le r_{\max}$, while
$\varepsilon=0$ means $2a=r<m$; but $a>r_{\max}\ge1$ gives
$r=2a>r_{\max}$, a contradiction. Thus for $a\in T$,
$\delta_a\ge\lfloor q/2\rfloor+1$ and
$w_a=\delta_a-1\ge\lfloor q/2\rfloor$.
Therefore $\sum_x w_x\ge w_a+w_b\ge2\lfloor q/2\rfloor\ge q-1$.
This proves (2.1). $\square$

Equality in (2.1) occurs (e.g. $m=5$, $k=(0,3,1,1,2)$: $q=3$, $\rho=3$,
$s=2$, $D_q=5=q+\rho-1$).

**Lemma 2.2.** For every proper numerical semigroup,
$$
u:=\#\{r\in\{1,\dots,m-1\}:k_r=1\}\le e-1. \tag{2.3}
$$

*Proof.* If $k_r=1$, then $w_r=m+r<2m+2$. Every sum of two nonzero Apéry
elements is at least $2(m+1)=2m+2>w_r$, so $w_r$ is not decomposable,
i.e. $w_r\in P\setminus\{m\}$. Distinct $r$ give distinct $w_r$, so
$u\le|P\setminus\{m\}|=e-1$. $\square$

---

## 3. Unconditional $G_{\mathrm{margin}}\ge4$ for all $\eta=1$, $r\ge e$

We use the $\eta=1$ classification of `results/easy-axiom-4.md`
(Theorem 2.6): if $E$ is a proper $S$-ideal with $\eta=1$, then
$E=E_x=[c_T,\infty)\cup(x+m\mathbb N)$ with $c_T=c+\alpha$,
$x\in S\cap[c_T-m,c_T-2]$, and with $L_0:=c_T-x\in[2,m]$,
$$
r(E)=m-A(L_0),\qquad A(L_0):=\#\{1\le i<L_0:k_i=1\}. \tag{3.1}
$$
Also $A(L_0)\le u\le e-1$ by Lemma 2.2.

**Theorem 3.1.** Let $S$ be a proper numerical semigroup and let $E$ be a
proper nonempty $S$-ideal with $\eta(E)=1$ and $r(E)\ge e$. Then
$$
G_{\mathrm{margin}}(S,E)=(e+r)(\ell+1)-2c\ge4. \tag{3.2}
$$
No assumption $W(S)\ge0$ is used. Consequently
$\operatorname{slack}\ge4$.

*Proof.* Put $A=A(L_0)$, $r=m-A$. Since $r\ge e=m-s$, we have $A\le s$.
Also $A\le e-1$ by Lemma 2.2. In particular $A\le\min(s,e-1)$.
Set
$$
C:=e+r=2m-s-A,\qquad B:=s+A=2m-C.
$$
Using $\ell=q+D_q-\rho$ and $c=qm-\rho$,
$$
\begin{aligned}
G_{\mathrm{margin}}
&=C(\ell+1)-2c\\
&=C(q+D_q-\rho+1)-2(qm-\rho)\\
&=C D_q+C-Bq-(C-2)\rho . \tag{3.3}
\end{aligned}
$$
We consider the three cases $s=0,1,\ge2$.

**Case $s=0$.** Then $e=m$; $r\ge e=m$ forces $r=m$ and $A=0$.
By (0.1), $G_{\mathrm{margin}}=2m+2W$. Since $s=0$,
$W=e\Delta-sq+\rho=m\Delta+\rho\ge0$ (as $\Delta=\ell-q\ge0$,
$\rho\ge0$). Hence $G_{\mathrm{margin}}\ge2m\ge4$.

**Case $s=1$.** Then $e=m-1$ and $r\ge e$ gives $A\le1$; also $m\ge3$.
We use the known bound $s=1\Rightarrow 2D_q\ge q$ (Easy-axiom II, quoted
in `results/easy-axiom-4.md` §1) and the trivial $D_q\ge\rho$.
* If $A=0$, then $r=m$, $C=2m-1$, $B=1$. From (3.3),
  $$
  G\ge C\max(\lceil q/2\rceil,\rho)+C-q-(C-2)\rho.
  $$
  Putting $t=\lceil q/2\rceil$: if $\rho\le t$, this is at least
  $Ct+C-q-(C-2)t=2t+C-q\ge C>0$; if $\rho\ge t$, it is
  $2\rho+C-q\ge2t+C-q\ge C>0$.
* If $A=1$, then $r=m-1=e$, $C=2m-2$, $B=2$, and there is an index with
  $k_i=1$, so $D_q\ge q-1$. Using $D_q\ge\max(q-1,\rho)$ in (3.3):
  if $\rho\le q-1$, then
  $G\ge C(q-1)+C-2q-(C-2)\rho=(C-2)(q-\rho)\ge C-2\ge2$;
  if $\rho\ge q-1$, then
  $G\ge C\rho+C-2q-(C-2)\rho=2\rho+C-2q\ge C-2\ge2$.
  For $m=3$ we have $e=2$, $s=1$, $A=1$, $r=2$; the Kunz inequalities
  together with $A=1$ and $s=1$ force $k=(0,1,2)$ (if $k_1=1$ then
  $k_2\le2$ and $q=2$; if $k_2=1$ then direct checking gives $s=0$),
  for which $c=6$, $\ell=3$ and $G=(2+2)(\ell+1)-2c=16-12=4$.
  For $m\ge4$, $C-2=2m-4\ge4$.
Thus (3.2) holds for $s=1$.

**Case $s\ge2$.** Then $q\ge2$: if $q=1$ then all $k_r=1$ and all
$w_r=m+r$ are primitive, so $s=0$.
By Lemma 2.1, $D_q\ge q+\rho-1$; also $D_q\ge A(q-1)$ because the $A$
indices with $k_i=1$ below $L_0$ each contribute $q-1$ to $D_q$.
Substituting $d:=\max(q+\rho-1,A(q-1))$ in (3.3),
$$
G_{\mathrm{margin}}\ge L:=C d+C-Bq-(C-2)\rho . \tag{3.4}
$$
We show $L\ge4$ under $e\ge2$, $s\ge2$, $q\ge2$, $\rho\ge0$ and
$0\le A\le\min(s,e-1)$.

*If $d=q+\rho-1$*, then
$$
L\ge C(q+\rho-1)+C-Bq-(C-2)\rho=(C-B)q+2\rho=2(e-A)q+2\rho\ge4,
$$
because $C-B=2m-2B=2(e-A)$ and $A\le e-1$.

*If $d=A(q-1)$*, then $A(q-1)\ge q+\rho-1$; in particular $A\ge1$.
If $A=1$, then $\rho=0$ and
$L\ge(C-B)q=2(e-1)q\ge4$.
Assume $A\ge2$. Put $f:=CA-B$. On $1\le A\le\min(s,e-1)$, $f$ is
concave in $A$ with endpoint values
$f(1)=2(e-1)$ and $f(\min(s,e-1))\ge2(e-1)$ (at $A=s$ it equals
$2s(e-1)$, at $A=e-1$ it equals $e(e-1)+s(e-2)\ge2(e-1)$).
Hence $f\ge2(e-1)>0$. From $A(q-1)\ge q+\rho-1$ we get
$q\ge1+\rho/(A-1)$ (and $q\ge2$). Substituting into
$L\ge f q+C(1-A)-(C-2)\rho$ gives
$$
L\ge f+C(1-A)+\rho\Bigl(\frac{f}{A-1}-(C-2)\Bigr).
$$
A direct computation gives
$$
\frac{f}{A-1}-(C-2)
=\frac{C+A-s-2}{A-1}
=\frac{2(e-1)}{A-1}>0.
$$
Hence the worst case is $\rho$ as small as allowed; using $q\ge2$ the
minimum is attained at $\rho=A-1$, $q=2$:
$$
L\ge 2f+C(1-A)-(C-2)(A-1)=2(2e-A-1)\ge4,
$$
since $A\le e-1$. (Equivalently, splitting $\rho\le A-1$ and
$\rho\ge A-1$ yields the same bound.) Thus $L\ge4$ in all cases, proving
(3.2). $\square$

**Sharpness.** Equality $G_{\mathrm{margin}}=4$ is attained, e.g. by
$m=2$, $k=(0,2)$ ($S=\langle2,5\rangle$), $\lambda=(1,0)$
($e=2,r=2,s=0,\ell=2,\eta=1$), and by $m=3$, $k=(0,1,2)$
($S=\langle3,4\rangle$), $\lambda=(1,1,0)$
($e=2,r=2,s=1,\ell=3,\eta=1$). Both have $\operatorname{slack}=4$.

**Corollary 3.2.** Every proper $S$-ideal $E$ with $\eta=1$ and $r\ge e$
satisfies node 3, with
$$
\operatorname{slack}=G_{\mathrm{margin}}+(e+r-2)\alpha\ge4 .
$$
Together with the previously proved restricted $H$ for all $\eta=1$ ideals
with $r<e$ and $e<m$ (`results/easy-axiom-4.md`, Theorem 2.7), this settles
$G_{\mathrm{margin}}\ge2$ and node 3 for all $\eta=1$ ideals with $r<e$
and $e<m$ as well. The remaining case $e=m$, $r<e$, $\eta=1$ also satisfies
$G_{\mathrm{margin}}\ge2$: here $s=0$, $W=m\Delta+\rho\ge0$,
$r=m-A$ with $A=A(L_0)\ge1$, $A\le u\le m-1$, and $D_q=\Delta+\rho\ge
A(q-1)$ (the $A$ indices with $k_i=1$ each contribute $q-1$ to $D_q$).
Writing $q=1+t$ and using $G=2m-A(\ell+1)+2W$ with $\ell=q+\Delta$,
$$
G=(2m-A)\Delta-Aq+2m-A+2\rho .
$$
If $q=1$, then $G=(2m-A)\Delta+2m-2A\ge2$ as $A\le m-1$. If $q\ge2$:
when $\Delta\ge A(q-1)$,
$G\ge(2m-A)A(q-1)-Aq+2m-A\ge2$; when $\Delta<A(q-1)$, the constraint
$\rho\ge A(q-1)-\Delta$ gives
$$
G\ge(2m-A-2)\Delta+A(q-2)+2m-A\ge2m-A\ge2.
$$
Thus $G_{\mathrm{margin}}\ge2$ for **all** $\eta=1$ ideals, all $S$, all $q$
(and $\ge4$ when $r\ge e$).

Notice that $H_{\mathrm{margin}}$ can be negative in the range of
Theorem 3.1: for $m=7$, $k=(0,1,2,1,2,2,2)$, $\lambda=(1,1,0,1,0,0,0)$
one has $e=4$, $s=3$, $r=5>e$, $\eta=1$, $G_{\mathrm{margin}}=17$,
$\operatorname{slack}=17$, but $H_{\mathrm{margin}}=-3$. Hence the proof
of Theorem 3.1 genuinely avoids $H$.

---

## 4. General $\eta$: exact lower bound and new explicit ranges

**Theorem 4.1 (conditional lower bound).** Let $s\ge2$ and let $E$ be a
proper nonempty $S$-ideal with $\eta\ge1$. Then
$$
G_{\mathrm{margin}}\ge 2(r-s)q+(e+r)(\eta-1)+2\rho, \tag{4.1}
$$
and also
$$
G_{\mathrm{margin}}\ge 2(r-s)q+(e+r)\eta-(e+r-2)\rho. \tag{4.2}
$$
(For (4.2) one uses the known $D_q\ge q$ for $s\ge2$; for (4.1) one uses
Lemma 2.1.)

*Proof.* From (0.1),
$G=(e+r)D_q+(e+r)\eta-(2m-e-r)q-(e+r-2)\rho$.
Substituting $D_q\ge q+\rho-1$ gives (4.1):
$$
\begin{aligned}
G&\ge (e+r)(q+\rho-1+\eta)-(2m-e-r)q-(e+r-2)\rho\\
&=2(e+r-m)q+(e+r)(\eta-1)+2\rho\\
&=2(r-s)q+(e+r)(\eta-1)+2\rho .
\end{aligned}
$$
Substituting $D_q\ge q$ gives
$(e+r)q+(e+r)\eta-(2m-e-r)q-(e+r-2)\rho
=2(r-s)q+(e+r)\eta-(e+r-2)\rho$. $\square$

**Corollary 4.2 (new unconditional $G$-range for $s\ge2$).** If $s\ge2$,
$\eta\ge1$, and $r\ge\max(e,s)$, then
$$
G_{\mathrm{margin}}\ge (e+r)(\eta-1)+2\rho\ge0.
$$
Moreover $G_{\mathrm{margin}}\ge4$:
* if $\eta=1$, this is Theorem 3.1;
* if $\eta\ge2$, (4.1) gives
  $G_{\mathrm{margin}}\ge e+r\ge4$.

Hence node 3 holds on this whole range without assuming $W\ge0$.
For $s=0$ (MED), $r\ge e=m$ forces $r=m$ and
$G_{\mathrm{margin}}=2W+2m\eta\ge0$ for all $\eta\ge0$ (using
$W=m\Delta+\rho\ge0$). Together with Theorem 3.1 this gives unconditional
$G_{\mathrm{margin}}\ge0$ and node 3 for $r\ge e$ in the subranges:
$\eta=1$ (all $s$), $s=0$ (all $\eta$), and $s\ge2$ with
$r\ge\max(e,s)$ (all $\eta$).

**Proposition 4.3 ($e=2$, all $r\ge e$, all $\eta$).** If $e=2$ and
$r\ge2$, then
$$
G_{\mathrm{margin}}=(r-2)\ell+(r+2)\eta\ge0,
\qquad\text{and }G_{\mathrm{margin}}\ge4\text{ if }\eta\ge1. \tag{4.3}
$$
*Proof.* A numerical semigroup with $e=2$ is two-generated and symmetric,
so $c=2\ell$ and $W=0$ (`results/easy-axiom-4.md` §2.2, item 3). Then
(0.1) gives $G=(r-2)\ell+(r+2)\eta$. If $\eta=0$ then $r=m$, so
$r-2=m-2\ge0$ (as $e=2$, $m\ge3$ unless $m=2$ where $r=2$ and the term
is $0$); if $\eta\ge1$, both coefficients are nonnegative and
$r+2\ge4$, so $G\ge4$. $\square$

**Remaining open in this direction.** For $s\ge2$, $r\ge e$, $\eta\ge2$,
the bound (4.1) is negative when $r<s$ and $q$ is large, so the range
$e\le r<s$ remains open in general; likewise $\eta=0$ (necessarily $r=m$,
where $G_{\mathrm{margin}}=C(S)=(m+e)\ell-2c$) remains the open conductor
inequality (being attacked in direction D6). No counterexample to
$G_{\mathrm{margin}}\ge0$ was found in any exact scan.

---

## 5. Exact finite verification

The Python verifier `verify.py` (exact integer arithmetic, no floats)
checks:
* the algebraic parameter grid for $L\ge4$ in the proof of Theorem 3.1
  ($14{,}602$ integer rows, minimum $4$);
* all valid Kunz vectors with $2\le m\le7$, $q\le4$
  ($2{,}348$ semigroups): identities, $u\le e-1$, Lemma 2.1
  ($735$ rows with $s\ge2$, minimum of $D_q-q-\rho+1$ equal to $0$),
  the known $s=1$ bound, and the predicted $\eta=1$ margin $G\ge4$ over
  all $L_0$ with $A(L_0)\le s$ ($12{,}354$ rows, minimum $4$);
* all proper $S$-ideals in the exhaustive boxes $2\le m\le6$, $q\le4$,
  $\alpha\le3$ ($752$ semigroups, $68{,}563$ ideal pairs): exact
  identities, $G_{\mathrm{margin}}\ge0$, $\operatorname{slack}\ge0$,
  Theorem 3.1 on all $\eta=1$, $r\ge e$ pairs ($8{,}125$ pairs, minimum
  $G=4$), all $\eta=1$ pairs with $G\ge2$, Proposition 4.3 on all
  $e=2$, $r\ge e$ pairs, both (4.1)
  ($14{,}524$ checks) and the range of Corollary 4.2 ($11{,}702$ checks);
  minima in this box:
  $\min G_{\mathrm{margin}}=0$, $\min G_{\mathrm{margin}}$ over
  $r\ge e,r<m$ is $4$, $\min\operatorname{slack}=0$;
* exact witnesses including the sharp cases $m=2,k=(0,2),\lambda=(1,0)$
  and $m=3,k=(0,1,2),\lambda=(1,1,0)$ ($G_{\mathrm{margin}}=4$), the
  $H$-negative example $m=7,k=(0,1,2,1,2,2,2)$ with $G=17$, $H=-3$, and
  the Lemma 2.1 equality case $m=5,k=(0,3,1,1,2)$;
* the saved SHA-256 of the C++ scan output.

The C++ scan `scan.cpp` (`g++ -O2 -std=c++17`, exact 64/128-bit integer)
enumerates all valid Kunz vectors with $2\le m\le12$, $q\le5$:
$5{,}016{,}876$ semigroups, $53{,}170{,}149$ pairs $(S,L_0)$ with
$A(L_0)\le s$. It finds $0$ violations of $u\le e-1$, Lemma 2.1
($3{,}003{,}690$ rows with $s\ge2$), and the predicted bound $G\ge4$
(minimum $4$, attained at $m=2,3$). Output `scan.out`, SHA-256
`5fdf121f053a0a9e86af6fec6255637f9be133536b704102e7997897a13ac3dc`.
These finite scans support but are not part of the proofs.

---

## 6. Files

* `REPORT.md` — this report.
* `verify.py` — exact Python verifier; prints `ALL CHECKS PASSED` and
  writes `verify_certificate.json`.
* `verify_certificate.json` — exact certificate (integers only).
* `scan.cpp`, `scan` (compiled binary), `scan.out`, `scan.sha256` —
  exhaustive Kunz scan source, deterministic output and its SHA-256
  (`g++ -O2 -std=c++17 -o scan scan.cpp; ./scan 12 5 > scan.out`).
* `core.py`, `semigroup_tools.py` — reusable exact helpers copied from
  `research/easy-axiom-4/`.
* `run_all.sh` — compiles/runs `scan`, reruns `verify.py`, checks the
  saved hash, exits $0$ iff all checks pass.
