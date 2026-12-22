# Member m7 report — the $h\le 3$ slice of target $(T)$ and sharp half-deficit families

**Swarm.** `smxyo5fti`, member `m7`, direction `d8` (constructive parametric ansatz families).
**Files in this package.** `report.md`, `verify.py`, `certificate.json`, `verify.out`,
`h3_box.cpp` (the exact C++ box checker; its source is also embedded in `verify.py`).
**Single exact reproduction command** (from this directory; exact integers and exact
`Fraction`s only, no floating point in any assertion):

```bash
python3 verify.py
```

It exits 0 in about 28 s, prints `ALL CHECKS PASSED`, writes `certificate.json`, and
compiles `h3_box.cpp` into `build/h3_box` to run the exact finite box check.

---

## 0. Outcome

Let $S\ne\mathbb N$ be a numerical semigroup with the notation of the task and of
`results/shallow-target-3.md` / `research/shallow-target-3/m1/report.md`: multiplicity $m$,
conductor $c$, primitive set $P$, $e=|P|$, $L=S\cap[0,c)$, $\ell=|L|$,
$n=|P\cap L|$, $q=\lceil c/m\rceil\ge2$, $\rho=qm-c\in[0,m-2]$, Apéry set
$w_r=r+mk_r$ ($1\le r\le m-1$), $b_r=q$ for $r\le m-1-\rho$ and $b_r=q-1$
otherwise, $d_r=b_r-k_r\ge0$, $H=\{r:d_r>0\}$, $h=|H|$, $\Delta=\ell-q=\sum_r d_r$,
$D=\Delta-h$, $s=m-e$, $T=\#\{$decomposable $w_r$ with $d_r>0\}$ and
$\alpha_q=\#\{$decomposable $w_r$ with $d_r=0\}$. We use the accepted exact identities

$$
s=T+\alpha_q,\qquad n=1+h-T,\qquad m=1+h+p_q+\alpha_q,\qquad
W_0+p_q=n\Delta-qs+\rho+p_q
\tag{0.1}
$$

and the target $(T):\ W_0(S)+p_q(S)\ge0$.

> **Theorem A (the $h\le3$ slice of the open target range).**
> Let $S$ be a numerical semigroup with $q\ge4$, $n\ge3$, $s\ge2$ and $n<s$ (the remaining
> open range of target $(T)$). If $h=|\{r:d_r>0\}|\le3$, then
> $$
> \boxed{\ W_0(S)+p_q(S)\ge 1\ }.
> $$
> In particular target $(T)$ holds strictly and equality $W_0=-p_q$ is impossible in this
> range. (In the open range $h\le3$ is automatically $h=3$; see §2.)

The proof is a complete case analysis of the six unordered pairs of residues in $H$,
combined with:

* an exact pair criterion for decompositions $w_r=w_i+w_j$ in terms of $d_r$ and a carry
  $\kappa_{ij}\in\{-1,0,1\}$ (§1);
* exact rational linear-system enumerations (66 consistent patterns for Case I,
  $\alpha_q=5$, and $12{,}798+4{,}158+594=17{,}550$ for Case II, all recorded in
  `certificate.json`) yielding small _a priori_ bounds for the only finite residual
  patterns (§4 and §5);
* one exact C++ finite box check, $m\le21$, $q\le9$, with $102{,}756{,}465$ profile rows
  and an exact Kunz validation of every row with $W_0+p_q\le0$ (§5).

No counterexample to $(T)$, $(E)$ or Wilf's conjecture is found or claimed.

We also give the constructive parametric ansatz that motivated the slice:

> **Proposition B (half-deficit ansatz).** Let $m\ge5$, let $q\ge4$ be even, and let
> $H\subset\{1,\dots,m-2\}$ with $|H|=3$. Define $k_r=q/2$ for $r\in H$ and $k_r=q$
> for $r\notin H$ ($1\le r\le m-1$). Then $k$ is a valid Kunz vector of a numerical
> semigroup $S(H,m,q)$ with $q(S)=q$, $\rho(S)=0$, $d_r=q/2$ on $H$ and $d_r=0$
> outside $H$. If $\alpha$ denotes the number of distinct residues $i+j\notin H$ with
> $i\le j$, $i,j\in H$ and $i+j<m$, then
> $$
> T=0,\quad s=\alpha,\quad n=4,\quad p_q=m-4-\alpha,\quad
> \Delta=\frac{3q}{2},\quad W_0=6q-\alpha q,
> $$
> $$
> \boxed{\ W_0+p_q=(6-\alpha)q+m-4-\alpha\ }.
> $$

Specializing to $(m,H)=(9,\{1,3,4\})$ gives an infinite family with $q$ even $\ge4$,
$\alpha=5$, $p_q=0$, $\Delta=3q/2$, $W_0+p_q=q$; for $q\ge6$ these lie in the open layer
$\Delta\ge q+3$. Specializing to $(m,H)=(13,\{1,4,6\})$ gives an infinite family with
$\alpha=6$, $p_q=3$, $W_0+p_q=3$, and for $q=4$ the explicit example
$S=\langle13,27,30,32,55,61,63\rangle$. An explicit $T=1$, $\alpha=3$ example with
$W_0+p_q=6$ is $S=\langle8,11,18,31\rangle$. All three are checked from the definition
of the Apéry set in `verify.py` (§6).

---

## 1. Exact pair criterion and the profile reduction

Let $r_0:=m-1-\rho$. By definition $q=\max_r k_r$ and $r_0$ is the largest index
attaining the maximum $q$. Put
$$
\lambda_r:=q-d_r=\left\lfloor\frac{w_r+\rho}{m}\right\rfloor,\qquad
u_r:=(r+\rho)\bmod m\in[0,m-1].
\tag{1.1}
$$
One checks from the definition of $b_r$ (both cases $r\le r_0$ and $r>r_0$) that
$$
w_r=m\lambda_r+u_r-\rho\qquad (1\le r\le m-1).
\tag{1.2}
$$
Indeed, if $r\le r_0$ then $\lambda_r=k_r=q-d_r$ and $u_r=r+\rho$; if $r>r_0$
then $\lambda_r=k_r+1=q-d_r$ and $u_r=r+\rho-m$. Also every nonzero Apéry element
satisfies $w_r\ge m$.

### Lemma 1 (exact decomposition criterion)

Let $1\le i\le j\le m-1$ with $r:=(i+j)\bmod m\ne0$. Put
$$
\kappa_{ij}:=\left\lfloor\frac{u_i+u_j-\rho}{m}\right\rfloor\in\{-1,0,1\}.
\tag{1.3}
$$
Then
$$
\boxed{\ w_r=w_i+w_j\quad\Longleftrightarrow\quad d_i+d_j-d_r=q+\kappa_{ij}\ }.
\tag{1.4}
$$
If $i+j\equiv0\pmod m$, then $w_r=w_i+w_j$ is impossible for $r=0$.

**Proof.** From (1.2),
$$
w_i+w_j=m(\lambda_i+\lambda_j)+u_i+u_j-2\rho.
$$
Since $r\equiv i+j\pmod m$, we have $u_i+u_j-\rho\equiv r+\rho=u_r\pmod m$ and
both $u_r$, $(u_i+u_j-\rho-\kappa_{ij}m)$ lie in $[0,m-1]$; hence
$u_i+u_j-\rho=\kappa_{ij}m+u_r$. Therefore
$$
w_i+w_j=m(\lambda_i+\lambda_j+\kappa_{ij})+u_r-\rho.
$$
Comparing with $w_r=m\lambda_r+u_r-\rho$ gives $w_r=w_i+w_j\iff
\lambda_r=\lambda_i+\lambda_j+\kappa_{ij}$. Substituting $\lambda_t=q-d_t$ yields
$q-d_r=2q-d_i-d_j+\kappa_{ij}$, i.e. (1.4). For $r=0$ we have $w_0=0$ while
$w_i+w_j\ge2m>0$, so equality is impossible. $\square$

### Lemma 2 (the carry in terms of wrap status)

Let $r_0=m-1-\rho$. Then
$$
\kappa_{ij}=
\begin{cases}
1,& i,j\le r_0\ \text{and}\ i+j\ge m-\rho,\\
0,& i,j\le r_0\ \text{and}\ i+j<m-\rho,\\
0,& \text{exactly one of }i,j\ \text{is}>r_0,\\
-1,& i,j>r_0\ \text{and}\ i+j<2m-\rho,\\
0,& i,j>r_0\ \text{and}\ i+j\ge2m-\rho.
\end{cases}
\tag{1.5}
$$
In particular, if $\rho=0$ then $\kappa_{ij}\in\{0,1\}$ always.

**Proof.** If $i,j\le r_0$, then $u_i=i+\rho$, $u_j=j+\rho$ and
$u_i+u_j-\rho=i+j+\rho\in[2,m-1+\rho]$; this is $<m$ iff $i+j<m-\rho$
and $\ge m$ otherwise (it is $<2m$ because $i+j\le2r_0=2m-2-2\rho$). If
exactly one, say $j$, satisfies $j>r_0$, then $u_i=i+\rho$,
$u_j=j+\rho-m$ and $u_i+u_j-\rho=i+j+\rho-m$; since $i\le m-1-\rho$ and
$j\le m-1$, this number lies in $[1,m-2]$, so the floor is $0$. If both
$i,j>r_0$, then $u_i=i+\rho-m$, $u_j=j+\rho-m$ and
$u_i+u_j-\rho=i+j+\rho-2m\in[-\rho,\rho-2]$, whose floor is $-1$ when
$i+j+\rho<2m$, and $0$ otherwise. $\square$

Lemma 2 is checked against the floor formula (1.3) on all pairs of $H$ in
72,986 exact profile evaluations in `verify.py`.

### Lemma 3 (witness pairs lie in $H$; strict parent)

If $w_r=w_i+w_j$ (so $r\ne0$ in the notation of Lemma 1), then
$$
d_i,d_j\ge d_r+1\ge1,\qquad
d_i+d_j-d_r\in\{q-1,q,q+1\}
\tag{1.6}
$$
(with $\{q,q+1\}$ if $\rho=0$). In particular $i,j\in H$.

**Proof.** Since $w_r=w_i+w_j\ge w_i+m$, comparing levels
$\lambda_r=\lfloor(w_r+\rho)/m\rfloor$ gives
$\lambda_r\ge\lambda_i+1$, hence $d_i=q-\lambda_i\ge q-( \lambda_r-1)=d_r+1$
and symmetrically $d_j\ge d_r+1$. The second claim follows from
(1.4) and $\kappa_{ij}\in\{-1,0,1\}$ (and from (1.5) with $\rho=0$). $\square$

Thus every decomposable nonzero Apéry element is witnessed by an unordered pair
of residues from $H$. For $h=|H|=3$, write $H=\{a,b,c\}$ and $x=d_a$,
$y=d_b$, $z=d_c$. There are exactly six unordered pairs of occurrences from $H$:

$$
\{(a,a),(a,b),(b,b),(a,c),(b,c),(c,c)\}.
\tag{1.7}
$$

For such a pair $P=\{i,j\}$ put $r_P:=(i+j)\bmod m$ and
$\kappa_P:=\kappa_{ij}$. The pair is **active** if $r_P\ne0$ and
$$
d_i+d_j-d_{r_P}=q+\kappa_P
\tag{1.8}
$$
where $d_{r_P}=0$ if $r_P\notin H$ (and $d_{r_P}$ is the deficit of that element
if $r_P\in H$). By Lemmas 1 and 3, $T$ is the number of distinct active target
residues in $H$, and $\alpha_q$ is the number of distinct active target residues
outside $H\cup\{0\}$.

---

## 2. Reduction of the open range for $h\le3$

Assume $q\ge4$, $n\ge3$, $s\ge2$, $n<s$.

* $h\le1$ gives $n=1+h-T\le2$, impossible.
* $h=2$ gives $n=3-T$; hence $n\ge3$ forces $T=0$ and $n=3$. Then
  $H$ has only three unordered pairs, so $\alpha_q\le3=n$, contradicting $n<s$.
  Thus necessarily $h=3$.
* For $h=3$ we have $n=4-T$, so $n\ge3$ gives $T\le1$.
  * If $T=0$ then $n=4$, $s=\alpha_q$; $n<s$ forces $\alpha_q\in\{5,6\}$.
  * If $T=1$ then $n=3$, $s=1+\alpha_q$; $n<s$ forces $\alpha_q\ge3$;
    moreover at least one pair is used for the positive-deficit witness, so
    $\alpha_q\le5$, hence $\alpha_q\in\{3,4,5\}$.

So Theorem A is exactly the following two statements:

* **Case I.** $h=3$, $T=0$, $\alpha_q\in\{5,6\}$: prove $W_0+p_q\ge1$ (§3–§4).
* **Case II.** $h=3$, $T=1$, $\alpha_q\in\{3,4,5\}$: prove $W_0+p_q\ge1$ (§5).

---

## 3. Case I, $\alpha_q=6$

Here $n=4$, $s=6$, and there are six active pairs with six distinct outer
targets. In particular all six pairs (1.7) are active and, for each pair $P$,
$$
s_P:=d_i+d_j=q+\kappa_P.
\tag{3.1}
$$
The sum of all six pair sums of $x,y,z$ is
$$
(2x+2y+2z)+((x+y)+(x+z)+(y+z))=4\Delta.
\tag{3.2}
$$
Let $K:=\sum_P\kappa_P$. Summing (3.1) over the six pairs gives
$$
4\Delta=6q+K,
\tag{3.3}
$$
and therefore
$$
W_0+p_q=4\Delta-6q+\rho+p_q=K+\rho+p_q.
\tag{3.4}
$$

Let $w\in\{0,1,2,3\}$ be the number of elements of $H$ larger than
$r_0=m-1-\rho$ (the "wrapped" residues). We analyze all cases using (1.5)
and the parity of $q$. Recall all $s_P=q+\kappa_P$ lie in
$\{q-1,q,q+1\}$.

### (a) $w=0$ (all three residues unwrapped)

Then every $\kappa_P\in\{0,1\}$, so every pair sum lies in $\{q,q+1\}$.
In particular the loops give $2x,2y,2z\in\{q,q+1\}$.

* If $q$ is even, then $2x,2y,2z$ are even, so $2x=2y=2z=q$ and
  $x=y=z=q/2$. All six pair sums equal $q$, hence $K=0$ and
  $W_0+p_q=\rho+p_q\ge0$. Equality in (3.4) would force $\rho=p_q=0$,
  hence $m=1+h+p_q+\alpha_q=10$ and $r_0=9$. Since every pair sum is
  $q=q+\kappa_P$, all $\kappa_P=0$; for unwrapped pairs this means
  $i+j\le r_0=9$ for all six pairs, so $2\max H\le9$ and
  $H\subset\{1,2,3,4\}$. The four $3$-subsets of $\{1,2,3,4\}$ all fail to
  have six distinct nonzero pair sums outside $H$ (checked exactly in
  `verify.py`: $\{1,2,3\}\to2,3,4,4,5,6$; $\{1,2,4\}\to2,3,4,5,6,8$ with
  $2\in H$; $\{1,3,4\}\to2,4,5,6,7,8$ with $4\in H$;
  $\{2,3,4\}\to4,5,6,6,7,8$). Hence $W_0+p_q>0$, indeed $\ge1$.
* If $q$ is odd, then $2x,2y,2z$ are even, so $2x=2y=2z=q+1$,
  $x=y=z=(q+1)/2$. All pair sums equal $q+1$, so $K=6$ and
  $W_0+p_q=6+\rho+p_q\ge6$.

### (b) $w=1$ (say $a,b$ unwrapped, $c$ wrapped)

The pairs $(a,a),(b,b),(a,b)$ have both endpoints unwrapped, so their sums
lie in $\{q,q+1\}$; the mixed pairs $(a,c),(b,c)$ have $\kappa=0$, so
$x+z=y+z=q$, hence $x=y$; the loop $(c,c)$ has both endpoints wrapped, so
$2z\in\{q-1,q\}$.

* $q$ even: $2x\in\{q,q+1\}$ forces $2x=q$ (parity), so $x=y=q/2$,
  $z=q-x=q/2$. All pair sums equal $q$, $K=0$, and
  $W_0+p_q=\rho+p_q\ge1$ because $w=1$ requires a wrapped residue, i.e.
  $\rho\ge1$.
* $q$ odd: $2x=q+1$, so $x=y=(q+1)/2$, $z=(q-1)/2$. The sums of
  $(a,a),(b,b),(a,b)$ are $q+1$ ($\kappa=1$ for three pairs), the mixed
  sums are $q$ ($\kappa=0$), and $2z=q-1$ ($\kappa=-1$). Thus
  $K=3-1=2$ and $W_0+p_q=2+\rho+p_q\ge2$.

### (c) $w=2$ (say $a$ unwrapped, $b,c$ wrapped)

The mixed pairs give $x+y=x+z=q$, so $y=z$; the loop $(a,a)$ gives
$2x\in\{q,q+1\}$; the wrapped pairs $(b,b),(c,c),(b,c)$ give
$2y\in\{q-1,q\}$.

* $q$ even: $2x=q$, so $x=y=z=q/2$. All pair sums are $q$, $K=0$, and
  $W_0+p_q=\rho+p_q\ge2$ because two wrapped residues require $\rho\ge2$.
* $q$ odd: $2x=q+1$, so $x=(q+1)/2$, $y=z=(q-1)/2$. The sum of $(a,a)$
  is $q+1$ ($\kappa=1$), the mixed sums are $q$ ($\kappa=0$), and the three
  wrapped sums are $q-1$ ($\kappa=-1$ each). Thus $K=1-3=-2$ and
  $$
  W_0+p_q=\rho+p_q-2\ge0
  $$
  since $w=2$ forces $\rho\ge2$. Equality would force $\rho=2$, $p_q=0$,
  hence $m=4+p_q+\alpha_q=10$. Then the wrapped set is
  $\{m-\rho,\dots,m-1\}=\{8,9\}$, so the two wrapped elements of $H$ are
  $8,9$. For the loop $(9,9)$ both endpoints are wrapped and
  $i+j=18\not<2m-\rho=18$, so $\kappa_{9,9}=0$ by (1.5), contradicting
  that the equation $2z=q-1$ requires $\kappa=-1$. Hence equality cannot
  occur, so $W_0+p_q\ge1$.

### (d) $w=3$ (all three residues wrapped)

All six pairs have both endpoints wrapped, so all pair sums lie in
$\{q-1,q\}$. In particular $2x,2y,2z\in\{q-1,q\}$.

* $q$ even: $2x,2y,2z$ are even, so $2x=2y=2z=q$ and $x=y=z=q/2$.
  All pair sums are $q$, so $K=0$ and $W_0+p_q=\rho+p_q\ge3$ because three
  wrapped residues require $\rho\ge3$.
* $q$ odd: $2x=2y=2z=q-1$, so $x=y=z=(q-1)/2$ and all pair sums are
  $q-1$. Thus $\kappa_P=-1$ for all six pairs and $K=-6$, so
  $$
  W_0+p_q=\rho+p_q-6.
  $$
  Write $i=m-\rho+u_i$ for $i\in H$ with $u_i\in\{0,\dots,\rho-1\}$
  (the wrapped coordinate). The condition $\kappa_P=-1$ for a wrapped pair
  is $i+j<2m-\rho$, i.e. $u_i+u_j<\rho$. Let
  $U=\{u_a,u_b,u_c\}\subset\{0,\dots,\rho-1\}$. The six pair sums
  $\sigma_P=u_i+u_j$ (loops included) are all $<\rho$ and must be pairwise
  distinct: the target residue of $P$ is
  $r_P\equiv i+j\equiv \sigma_P-2\rho\pmod m$; since
  $\sigma_P\in[0,\rho-1]$ and $\rho\le m-2$, two distinct $\sigma_P$ give
  distinct residues modulo $m$, while $\alpha_q=6$ requires six distinct
  targets. If $\rho\le6$, an exhaustive check over all $3$-subsets
  $U\subset\{0,\dots,\rho-1\}$ ($\rho=3,4,5,6$; 35 subsets) shows that no
  such $U$ has six distinct pair sums all $<\rho$ (recorded exactly in
  `certificate.json`; the first possible value is $\rho=7$ with
  $U=\{0,1,3\}$, sums $0,1,2,3,4,6$). Hence $\rho\ge7$ and
  $$
  W_0+p_q=\rho+p_q-6\ge1.
  $$

This proves Case I with $\alpha_q=6$: in all cases $W_0+p_q\ge1$. $\square$

---

## 4. Case I, $\alpha_q=5$

Now $n=4$, $s=5$. Choose one active pair witnessing each of the five distinct
outer targets; these are five distinct unordered pairs among the six pairs
(1.7). Let $P_0$ be the remaining (sixth) pair, and let $A$ be the chosen set
of five active pairs. For every $P\in A$ we have $d_{r_P}=0$ and
$s_P=d_i+d_j=q+\kappa_P$. Using (3.2) again,
$$
4\Delta=\sum_{P\in A}(q+\kappa_P)+s_{P_0}
=5q+\sum_{P\in A}\kappa_P+s_{P_0},
$$
where $s_{P_0}$ is the raw pair sum $2x$, $2y$, $2z$, $x+y$, $x+z$ or
$y+z$ of the remaining pair $P_0$. Therefore
$$
W_0+p_q=4\Delta-5q+\rho+p_q
=\underbrace{s_{P_0}+\sum_{P\in A}\kappa_P}_{=:B}+\rho+p_q.
\tag{4.1}
$$

We need the following exact finite lemma.

> **Finite Lemma 4.1.** Consider all choices of a missing pair $P_0$ among the
> six pairs (1.7), all assignments $\kappa_P\in\{-1,0,1\}$ to the five pairs
> $A$, all integers $q\ge4$ and all positive integers $d_a,d_b,d_c\ge1$
> satisfying the five linear equations $d_i+d_j=q+\kappa_P$ ($P=\{i,j\}\in A$).
> Among all such solutions, the inequality $B=s_{P_0}+\sum_{P\in A}\kappa_P\le0$
> holds exactly for the nine rows of Table 1.

| $B$ | $q$ | $(d_a,d_b,d_c)$ | missing pair $P_0$ | $\kappa_P$ on the five active pairs |
|---:|---:|:---|:---|:---|
| $-1$ | 5 | $(2,2,2)$ | any of the six pairs | $(-1,-1,-1,-1,-1)$ |
| $0$ | 4 | permutation of $(1,2,2)$ | loop at the coordinate with deficit $1$ | contains a $-1$ (exact rows in certificate) |

More precisely, the six $B=-1$ rows are (for each of the six choices of $P_0$)
$q=5$, $(d_a,d_b,d_c)=(2,2,2)$ with all five $\kappa_P=-1$; the three $B=0$
rows are $q=4$, missing pair a loop, deficits a permutation of $(1,2,2)$,
and their five $\kappa$-lists are $(-1,0,-1,0,0)$,
$(0,-1,0,-1,0)$, $(0,0,0,-1,-1)$ for the loops at the deficit-$1$
coordinate.

**Proof of Finite Lemma 4.1 (and exact verification).** The five equations
are a linear system over $\mathbb Q$ in the four unknowns
$(d_a,d_b,d_c,q)$ (one loop index is relabelled to $0$). There are
$6\cdot3^5=1458$ assignments of $P_0$ and the five values $\kappa_P$.
`verify.py` performs exact rational Gaussian elimination (`rref`) for each.
Every consistent system has solution set either a single rational point or
an affine line (no system has a $2$-dimensional solution set; the verifier
asserts this). Integer solutions with $q\ge4$, $d_i\ge1$ and $B\le0$ are
enumerated by exact rational interval bounds (`integer_solutions`): the
constraints $q\ge4$, $d_i\ge1$, $B\le0$ cut the line to a finite interval
(the verifier asserts no unbounded direction occurs), and every integer
lattice point in it is checked. The 9 rows above are the complete output;
66 systems are consistent in total. $\square$

Now apply the lemma to an actual semigroup with $h=3,T=0,\alpha_q=5$.

* If $B\ge1$, then (4.1) gives $W_0+p_q\ge1$.
* If $B=-1$, then all five active pairs have $\kappa_P=-1$. By (1.5) both
  endpoints of each such pair are wrapped. In the graph on the three
  vertices $H$ whose edges are the six pairs (1.7), deleting one edge leaves
  every vertex incident with an active edge (each vertex has three incident
  pairs: its loop and two cross-pairs). Hence all three elements of $H$ are
  wrapped, so $\rho\ge3$, and (4.1) gives
  $W_0+p_q\ge-1+3=2>0$.
* If $B=0$, some active pair has $\kappa_P=-1$, so at least one element of
  $H$ is wrapped and $\rho\ge1$. Then (4.1) gives
  $W_0+p_q\ge0+1=1$.

Thus Case I with $\alpha_q=5$ also satisfies $W_0+p_q\ge1$. $\square$

---

## 5. Case II: $T=1$, $\alpha_q\in\{3,4,5\}$

Now $n=3$, $s=1+\alpha_q$. Let $r^\ast\in H$ be the unique decomposable
element of positive deficit. Choose one witness pair $P^\ast$ for $r^\ast$
and, for each of the $\alpha_q$ distinct outer targets, one witness pair.
These $1+\alpha_q$ pairs are distinct (a pair of residues determines its
target residue modulo $m$). For $P^\ast=\{i,j\}$ we have by (1.4) and
Lemma 3
$$
d_i+d_j-d_{r^\ast}=q+\kappa_{P^\ast},\qquad
d_i,d_j\ge d_{r^\ast}+1,
\tag{5.1}
$$
and for each outer witness $P=\{i,j\}$ we have $d_i+d_j=q+\kappa_P$.

### Finite Lemma 5.1 (pattern bounds)

Fix $\alpha\in\{3,4,5\}$. Among all choices of a set $A$ of $\alpha+1$
distinct pairs out of the six pairs (1.7), a distinguished pair
$P^\ast\in A$ with a distinguished target index $h^\ast\in\{0,1,2\}$,
assignments $\kappa_P\in\{-1,0,1\}$ to $A$, and integers $q\ge4$,
$d_a,d_b,d_c\ge1$ satisfying the $\alpha+1$ linear equations
$$
d_i+d_j-d_{h^\ast}=q+\kappa_{P^\ast}\quad (P^\ast=\{i,j\}),
\qquad
d_i+d_j=q+\kappa_P\quad (P\in A\setminus\{P^\ast\}),
\tag{5.2}
$$
together with the strict-parent inequalities $d_i,d_j\ge d_{h^\ast}+1$ for
$P^\ast=\{i,j\}$, every solution with
$$
B:=3\Delta-q(1+\alpha)\le0
\tag{5.3}
$$
satisfies
$$
q\le9,\qquad \max(d_a,d_b,d_c)\le6,\qquad
m\le 4+\alpha-B.
\tag{5.4}
$$
The exact verifier output is:

| $\alpha$ | consistent patterns | solutions with $B\le0$ | $\min B$ | $\max q$ | $\max d_i$ | $\max(4+\alpha-B)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 12798 | 90 | $-2$ | 9 | 6 | 9 |
| 4 | 4158 | 258 | $-5$ | 9 | 6 | 13 |
| 5 | 594 | 45 | $-12$ | 9 | 6 | 21 |

**Proof and exact verification.** There are at most
$\binom{6}{\alpha+1}\cdot(\alpha+1)\cdot3\cdot3^{\alpha+1}$ cases
(respectively 12798, 4158, 594 consistent linear systems). For each system
`verify.py` solves (5.2) exactly over $\mathbb Q$ and enumerates all
integer solutions with $q\ge4$, $d_i\ge1$ and $B\le0$ by exact rational
interval bounds; no system is underdetermined and no unbounded branch
occurs (asserted in the verifier). Before recording a row, the strict
parent inequalities of (5.1) are imposed. The maxima in the table are the
exact maxima over the recorded rows. $\square$

Now let $S$ be an actual semigroup in Case II, so $h=3$, $T=1$,
$\alpha=\alpha_q\in\{3,4,5\}$. By (0.1), $m=4+p_q+\alpha$, so
$p_q=m-4-\alpha$, and
$$
W_0+p_q=3\Delta-q(1+\alpha)+\rho+p_q=B+\rho+p_q
\ge B+m-4-\alpha.
\tag{5.5}
$$
If $W_0+p_q\le0$, then $B\le0$, so Lemma 5.1 gives $q\le9$,
$d_i\le6$ and
$$
m\le4+\alpha-B\le21.
\tag{5.6}
$$
Therefore any counterexample in Case II must occur in the finite box
$$
4\le m\le21,\qquad 4\le q\le9,\qquad h=3,\qquad
1\le d_r\le b_r-1.
\tag{5.7}
$$

### Finite Lemma 5.2 (exact box check)

Enumerate all $m=4,\dots,21$, all $\rho\in\{0,\dots,m-2\}$, all $q=4,\dots,9$,
all $H=\{a<b<c\}\subset\{1,\dots,m-1\}$ and all deficits
$1\le d_r\le b_r-1$ for $r\in H$ (where $b_r=q$ if $r\le m-1-\rho$ and
$b_r=q-1$ otherwise). For each profile evaluate $T$ and $\alpha_q$ by the
exact active-pair criterion (1.8) and compute
$F=W_0+p_q=(4-T)\Delta-qs+\rho+(m-4-\alpha_q)$. Whenever $F\le0$ (or
$T\le1$, $\alpha_q\ge3$, $F\le20$), test exact Kunz validity:
$k_r=b_r-d_r\ge1$, $k_{r_0}=q$ with $r_0=m-1-\rho$ (equivalently
$r_0\notin H$), and all Kunz inequalities
$k_i+k_j\ge k_{i+j}$ ($i+j<m$),
$k_i+k_j+1\ge k_{i+j-m}$ ($i+j>m$). The exact C++ output is:

* $102{,}756{,}465$ profile rows were enumerated;
* among all valid Kunz profiles with $F\le0$, there are exactly
  $6$ rows; they all have $(T,\alpha_q)=(2,1)$ and are the known
  two-generated equality rows at $m=5$ (outside the open range $n\ge3$);
* no valid Kunz profile with $T\le1$, $\alpha_q\ge3$ has $F\le0$
  (`valid_region_viol = 0`);
* the minimum $F$ among valid checked profiles in the region
  $T\le1$, $\alpha_q\ge3$ is $3$ (attained at $m=13$, $q=4$, $\rho=0$,
  $H=\{1,4,6\}$, $d_r=2$).

`verify.py` asserts these values and independently recomputes the six
$F=0$ rows from their Kunz vectors, confirming $e=2$, $n=2$, $p_q=0$,
$W_0=W=0$. $\square$

By (5.6), any Case II profile with $W_0+p_q\le0$ would lie in the box of
Lemma 5.2, contradicting its output. Hence $W_0+p_q\ge1$ in Case II as
well. This completes the proof of Theorem A. $\square$

---

## 6. Half-deficit ansatz families and explicit examples

### Proof of Proposition B

Let $m\ge5$, $q\ge4$ even, $H\subset\{1,\dots,m-2\}$ with $|H|=3$, and set
$k_r=q/2$ for $r\in H$, $k_r=q$ otherwise. All $k_r\ge q/2\ge2$.
For any $1\le i\le j\le m-1$ we have $k_i+k_j\ge q$, while every $k_s\le q$;
hence both Kunz inequalities hold:
* if $i+j<m$: $k_i+k_j\ge q\ge k_{i+j}$;
* if $i+j>m$: $k_i+k_j+1\ge q+1>k_{i+j-m}$.
The maximum $q$ is attained at $r=m-1$ (since $m-1\notin H$ because
$H\subset\{1,\dots,m-2\}$), so the associated semigroup has $q(S)=q$,
$r_0=m-1$, $\rho=0$, and $b_r=q$ for all $r$. Its deficits are
$d_r=q-k_r=q/2$ on $H$ and $0$ outside $H$; in particular $h=3$ and
$\Delta=3q/2$.

Because every witness pair must lie in $H$ (Lemma 3), only the six pairs
from $H$ can be active. For such a pair $\{i,j\}$ with target
$r=(i+j)\bmod m\ne0$: if $r\notin H$, then $d_i+d_j-d_r=q$; by (1.5) with
$\rho=0$ (all residues unwrapped) $\kappa_{ij}=1$ if $i+j\ge m$ and
$0$ if $i+j<m$; hence the pair is active exactly when $i+j<m$. If
$r\in H$, then $d_i+d_j-d_r=q/2<q\le q+\kappa_{ij}$ (as $\kappa_{ij}\in\{0,1\}$),
so no pair targets an element of $H$; therefore $T=0$. If a pair has
$i+j<m$ and $i+j\notin H$, it is active and contributes the outer target
$i+j$; distinct sums give distinct targets. Hence $\alpha=\alpha_q$ is the
number of distinct residues $i+j\notin H$ with $i\le j$, $i,j\in H$,
$i+j<m$. Then
$$
n=1+h-T=4,\quad s=T+\alpha=\alpha,\quad
p_q=m-1-h-\alpha=m-4-\alpha,
$$
and
$$
W_0= n\Delta-qs = 4\cdot\frac{3q}{2}-q\alpha=(6-\alpha)q,
\qquad
W_0+p_q=(6-\alpha)q+m-4-\alpha.
$$
$\square$

### Two infinite sharp families

1. $m=9$, $H=\{1,3,4\}$, $q\ge4$ even. The six sums $i+j$ ($i\le j$ in
   $H$) are $2,4,5,6,7,8$; the sum $4$ lies in $H$, the other five are
   distinct and outside $H$, so $\alpha=5$. Proposition B gives
   $p_q=9-4-5=0$, $\Delta=3q/2$ and
   $W_0+p_q=(6-5)q+9-4-5=q\ge4$.
   At $q=4$ the semigroup is $\langle9,19,21,22\rangle$ (the primitive
   Apéry set is $\{9,19,21,22\}$), with $c=36$, $\ell=10$, $e=4$, $s=5$,
   $n=4$, $\Delta=6$, $W_0=4=W$, target $4$. For $q=6$, $\Delta=9=q+3$,
   $n=4<s=5$, so this family lies in the open layer $\Delta\ge q+3$
   for all even $q\ge6$; the target grows linearly as $q$.
2. $m=13$, $H=\{1,4,6\}$, $q\ge4$ even. The six sums are
   $2,5,7,8,10,12$, all distinct, $<13$, and outside $H$, so $\alpha=6$.
   Proposition B gives $p_q=13-4-6=3$, $\Delta=3q/2$, $W_0=0$ and
   $W_0+p_q=3$ for every even $q\ge4$.
   At $q=4$ the semigroup is $\langle13,27,30,32,55,61,63\rangle$:
   $c=52$, $\ell=10$, $e=7$, $s=6$, $n=4$, $p_q=3$, $\Delta=6$,
   $W_0=0$, $W=18=9q/2$, $W_0+p_q=3$. This shows that the target can be
   as small as $3$ with $h=n=4$ parameters in the open range.

### An explicit $T=1$, $\alpha_q=3$ example

For $m=8$, $q=4$, $\rho=3$, $H=\{2,3,6\}$ and deficits
$d_2=2$, $d_3=3$, $d_6=1$, the Kunz vector is
$k=(4,2,1,4,3,2,3)$ (positions $1,\dots,7$). Direct computation from the
Apéry set gives $c=29$, $\ell=10$, $e=4$, $s=4$, $n=3$, $p_q=1$,
$\Delta=6$, $W_0=5$, $W=11$, target $W_0+p_q=6$; the primitive elements
are $\{8,11,18,31\}$, so $S=\langle8,11,18,31\rangle$. Its profile has
$h=3$, $T=1$, $\alpha_q=3$, $n=3<s=4$, so it is a genuine Case II example.

All three examples and both infinite families (for every even
$4\le q\le60$, plus the symbolic inequality check for all even $q\ge4$)
are verified from the Apéry set/Kunz definition in `verify.py`.

---

## 7. Verification, certificate and saved output

`python3 verify.py` runs the following exact checks in about 28 s and
writes `certificate.json`:

1. **Structural Kunz box** ($m=2,\dots,8$, $1\le k_r\le4$; 21,844 tuples,
   8,026 valid Kunz vectors, 72,986 pair evaluations):
   recomputes all invariants from the Apéry set defined by the Kunz
   coordinates, checks the identities (0.1), the exact pair criterion
   (1.4), the carry table (1.5) and the strict-parent inequalities (1.6)
   against direct decompositions $w_i+w_j=w_r$. Zero failures.
2. **$T=0,\alpha_q=6$ finite checks**: the four $H\subset\{1,2,3,4\}$
   subsets in the equality case of §3(a); and all 35 three-subsets
   $U\subset\{0,\dots,\rho-1\}$ for $\rho=3,4,5,6$ in §3(d), plus the
   $\rho=7$ example $U=\{0,1,3\}$.
3. **$T=0,\alpha_q=5$ Finite Lemma 4.1**: exact rational enumeration of all
   1458 patterns; asserts 66 consistent systems, no underdetermined or
   unbounded branch, and exactly the 9 rows with $B\le0$ listed in §4
   (full rows in `certificate.json`).
4. **$T=1$ Finite Lemma 5.1**: exact rational enumeration for
   $\alpha=3,4,5$; asserts the counts and bounds of the table in §5
   (full 393 rows with $B\le0$ in `certificate.json`; no
   underdetermined or unbounded branch).
5. **Finite Lemma 5.2**: compiles `h3_box.cpp` with `g++ -O2 -std=c++17`
   and runs it for $m\le21$, $q\le9$; asserts 102,756,465 profile rows,
   0 valid violations in the region $T\le1,\alpha_q\ge3$, exactly 6 valid
   $F\le0$ rows (all $T=2$, $\alpha=1$, $m=5$, two-generated equality).
   The six rows are independently recomputed from their Kunz vectors.
6. **Families and examples**: verifies the two even-$q$ families for
   $q=4,6,\dots,60$ and checks all Kunz differences symbolically as linear
   functions of $q$ with nonnegative slope and value at $q=4$; verifies
   the explicit $T=1$ example.

All arithmetic in Python is exact `int`/`fractions.Fraction`; the C++ box
uses only exact integers. No floating point occurs in any certificate
assertion. `certificate.json` stores all finite rows and the raw C++ output.

---

## 8. Scope, dependencies and open gaps

* **Proved here.** Target $(T)$ holds strictly, $W_0+p_q\ge1$, for every
  semigroup in the remaining open range $q\ge4$, $n\ge3$, $s\ge2$, $n<s$
  with $h\le3$ (equivalently $h=3$). Also the half-deficit ansatz
  formula and two infinite sharp families; the examples with
  $W_0+p_q=4$ (Case I, $\alpha=5$), $3$ (Case I, $\alpha=6$),
  $6$ (Case II, $\alpha=3$).
* **Dependencies on prior accepted work.** The notation and the exact
  identities (0.1) are those of `results/shallow-target-3.md` §0 and
  `research/shallow-target-3/m1/report.md` (equations (1.2)–(1.4)).
  Lemma 3 is the strict-parent lemma of m1 (reproved here from the exact
  pair criterion). No other external theorem is used in Theorem A.
* **Finite assertions.** Lemmas 4.1, 5.1 and 5.2 are finite exact
  assertions; each has a saved verifier (`verify.py` + embedded
  `h3_box.cpp`), a deterministic certificate (`certificate.json`) and a
  single reproduction command. The bounds in Lemma 5.1 were obtained by
  exact rational elimination and interval bounding, with explicit
  assertions that no branch is underdetermined or unbounded.
* **Not proved or claimed in this package.** (i) Target $(T)$ for $h\ge4$ in the
  open range; (ii) the general equality conjecture $(E)$ beyond the $h\le3$
  slice; (iii) Svoray's four-generated $E_0$ class $e=4,m>4,p_q=0,W=0$;
  (iv) optimality of the lower bound $1$ in Theorem A (the smallest value
  seen in the explicit families and the checked box is $3$). No
  counterexample to $(T)$, $(E)$ or Wilf's conjecture is given.
