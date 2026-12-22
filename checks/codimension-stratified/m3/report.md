# Exact codimension strata for $n=3$: the layers $D=4,5,6,7$ and closure of the 16 universal-poset misses

**Member.** m3 (direction d1), swarm `smxy1odnb`.
**Task.** Continuation of `results/structured-d.md` §6, item 1 (next codimension layers).
**Files in this directory.** `report.md` (this file), `verify_residue.cpp`, `exact_fm.py`,
`cells.py`, `dump_cells.py`, `families.py`, `symbolic_fam.py`, `verify_param_box.py`,
`verifier.py`, `certificate.json`, `run.sh`, and the generated logs
`residue_D{4,5,6,7}.log`, `param_box.log`, `verifier.log`, `run_all.out`.
**Single reproduction command** (from this directory):

```bash
bash run.sh
```

It recompiles the C++ exact checker, regenerates all cell tables by exact
Fourier–Motzkin, runs all residue checks, the structural parametrization box
check, the symbolic family checks, and writes `certificate.json`.  Typical time
about 3 minutes on the shared VM.  Every assertion is in Python `int` /
`fractions.Fraction` or C++ integers; no floating point is used in any
certificate assertion (the only floating point in `verify_residue.cpp` is the
printed diagnostic `max(-F)=0`, and the failure test itself is the exact
integer test `num > 0`).

We use the notation of `results/structured-d.md`: $m,c,q,\rho$, levels
$I_j=[jm-\rho,(j+1)m-\rho)$, $L=S\cap[0,c)$, $P$ primitive generators,
$e=|P|$, $n=|P\cap L|$, $X=\operatorname{Ap}(S,m)$,
$B=P\cap L\setminus\{m\}$, $b_j=\sum_{r\ge2}\beta_{j,r}$,
$D=m-e=\sum_{j=2}^q b_j$, $J=\sum_{j=2}^q j\,b_j$,
$\mathcal E:=qD-J$, and
$$F=W_0-\rho+nL_p=n(n-1)(q-1)-qD+n\mathcal E .$$
For $n=3$ we have $F=6(q-1)-qD+3\mathcal E$.

---

## 1. Headlines (what is proved)

1. **Structural lemma for $n=3$.** Every numerical semigroup with
   $P\cap L=\{m,u,v\}$ ($u<v$) determines a downset $W$ of size $D$ in
   $\{\,(\alpha,\beta)\in\mathbb Z_{\ge0}^2:\alpha+\beta\ge2\,\}$ (the set of
   minimal $B$-words of its decomposable Apéry elements) and exact level data
   $j=\operatorname{lev}(u)$, $k=\operatorname{lev}(v)$,
   $\theta,\varphi,r\in[0,1)$ such that for every $(\alpha,\beta)\in W$
   $$\operatorname{lev}(\alpha u+\beta v)
     =\alpha j+\beta k+\Big\lfloor \alpha\theta+\beta\varphi-(\alpha+\beta-1)r\Big\rfloor
     \in[2,q]. \tag{1.1}$$
   This gives a finite relaxation $\mathcal E(S)\ge R_D(q)$ whose exact
   evaluation is a finite rational-linear problem.

2. **Exact minima for $n=3$ and every $D\in\{4,5,6,7\}$, all $q\ge4$.**
   For every numerical semigroup $S$ with $n=|P\cap L|=3$, depth $q\ge4$ and
   codimension $D\in\{4,5,6,7\}$,
   $$\mathcal E(S)=qD-J\ \ge\ E_D(q), \tag{1.2}$$
   with equality attained for every such $(q,D)$ by explicit families
   (Section 4), where
   $$\begin{aligned}
   E_4(q)&=3\Big\lfloor\frac q6\Big\rfloor+
       \mathbf 1_{\,q\bmod 6\in\{3,4,5\}},\\
   E_5(q)&=\begin{cases}
       2,3,3,5,6,6,7,9,&q=4,5,6,7,8,9,10,11,\\
       q-3,&q\ge12,
     \end{cases}\\
   E_6(q)&=q+f_6(q\bmod 12),\\
   E_7(q)&=3\Big\lfloor\frac q3\Big\rfloor,
   \end{aligned}\tag{1.3}$$
   with $f_6=(-1,-1,-2,-2,-1,-2,-1,-2,-2,-1,-1,-2)$.
   Equivalently, the exact minimum of $F$ at fixed $(q,n=3,D)$ is
   $$F_{\min}(q,D)=6(q-1)-qD+3E_D(q). \tag{1.4}$$
   For example at $q=4$ the values for $D=4,5,6,7$ are
   $$F_{\min}(4,D)=5,\ 4,\ 3,\ -1,$$
   with witnesses having $m=16,18,20,26$ respectively.  (This corrects the
   provisional observed list $5,10,15,17,19$ quoted in the task template; the
   exact values are smaller and are certified below.)

3. **The 16 exceptional cells of the universal poset bound**
   ($m\le9,\ q\le7$ box, `research/structured-d/m4/certificate.json`) are all
   determined: the exact minimum of $\mathcal E$ in each cell is known
   globally (our formula for the 11 cells with $n=3$; the exact $n=2$ theorem
   $f(q,D)$ of `results/structured-d.md` Theorem 3.4 for the 5 cells with
   $n=2$), and is strictly above the universal poset bound in the box (and
   globally except at $(q,n,D)=(5,3,4)$, where the bound $1$ is attained by our
   $m=20$ witness, i.e. outside the $m\le9$ box).  The full table is in §5.

4. **Exact parametrization and realization.** The $n=3$ stratum is proved to be
   parametrized by two-generator Apéry data $T=\langle h,a,b\rangle$ with two
   distinguished Apéry elements $a,b$ and a shift $\tau$; this yields the
   explicit attaining families and gives an independent structural proof.

5. **Exact checks saved.** 2,492,108 finite rational-linear cases (over the
   9,281 carry cells of the 101 ideals of sizes 4–7) are verified with exact integer arithmetic in
   `verify_residue.cpp` (0 bad, 0 unbounded, exact $\max(-F)=0$), the
   relaxation minima for $q=4,\dots,12$ are checked by exact integer
   enumeration, the 8,903 $n=3$ semigroups of the box $m\le8,q\le7$ are checked
   against the parametrization, and all families are verified symbolically for
   all $q$ (finite small cases checked directly).

---

## 2. Structural lemma for $n=3$

Let $S$ be a numerical semigroup with $n=|P\cap L|=3$.  Then
$P\cap L=\{m,u,v\}$ with $m<u<v<c$; put $B=\{u,v\}$.

**Lemma 2.1 (decomposables and words).**
1. Every decomposable Apéry element $x\in X\setminus(\{0\}\cup P)$ is a sum of
   at least two elements of $B$.  Conversely every sum of at least two elements
   of $B$ that lies in $X$ is decomposable and not primitive.
2. The decomposable Apéry elements are in bijection with the set $W$ of
   minimal $B$-words: choose for each such $x$ its minimal representation
   $x=\alpha u+\beta v$; then $|W|=D=m-e$.
3. $W$ is a downset in $\mathcal P=\{(\alpha,\beta)\in\mathbb Z_{\ge0}^2:
   \alpha+\beta\ge2\}$ under coordinatewise order: if
   $(\alpha,\beta)\in W$ and $\alpha+\beta\ge3$, then
   $(\alpha-1,\beta),(\alpha,\beta-1)\in W$ (when the coordinate is
   nonnegative).

*Proof.* (1) Write $x$ as a sum of elements of $P$.  A summand $p\in P$ with
$p\ge c$ would give $x=p+y$ with $y\in S\setminus\{0\}$ (as $x$ is not
primitive), so $x-m=p+(y-m)\in S$, contradicting $x\in\operatorname{Ap}(S,m)$.
A summand $m$ similarly gives $x-m\in S$.  Hence all summands are in
$P\cap[1,c)=\{m\}\cup B$, and $m$ does not occur.  The converse is immediate.

(2) A word $(\alpha,\beta)$ of minimal $B$-length representing $x$ is unique:
if $\alpha u+\beta v=\alpha'u+\beta'v$ with different lengths, the longer
word is not minimal; if the lengths are equal and $(\alpha,\beta)\ne
(\alpha',\beta')$, then $(\alpha-\alpha')u=(\beta'-\beta)v$ with
$\alpha-\alpha'=-(\beta'-\beta)\ne0$, forcing $u=v$, contradiction.  The map
$W\to X\setminus(\{0\}\cup P)$ is therefore bijective.

(3) Let $(\alpha,\beta)\in W$ with $\alpha+\beta\ge3$ and put
$x=\alpha u+\beta v\in X$.  Then $x-u\in S\setminus\{0\}$; if $x-u\notin X$,
then $(x-u)-m\in S$, whence $x-m=(x-u-m)+u\in S$, contradicting $x\in X$.
Thus $x-u\in X$, it is a sum of $\alpha+\beta-1\ge2$ elements of $B$, and its
minimal $B$-length is exactly $\alpha+\beta-1$ (otherwise adding $u$ would
shorten the word of $x$).  Hence $(\alpha-1,\beta)\in W$; symmetrically for
$(\alpha,\beta-1)$. $\square$

**Lemma 2.2 (exact level formula).**  Put
$$j=\operatorname{lev}(u)=\Big\lfloor\frac{u+\rho}{m}\Big\rfloor,\qquad
k=\operatorname{lev}(v)=\Big\lfloor\frac{v+\rho}{m}\Big\rfloor .$$
Since $u,v\in L=S\cap[0,c)$ and $u,v\ge m$, we have $j,k\in[1,q-1]$.  Write
$$u+\rho=jm+\theta m,\qquad v+\rho=km+\varphi m,\qquad \rho=r m$$
with $\theta,\varphi,r\in[0,1)\cap\mathbb Q$.  Then for all
$\alpha,\beta\ge0$,
$$\operatorname{lev}(\alpha u+\beta v)
 =\alpha j+\beta k+
   \Big\lfloor\alpha\theta+\beta\varphi-(\alpha+\beta-1)r\Big\rfloor.
 \tag{2.1}$$
Moreover, for every $(\alpha,\beta)\in W$,
$\operatorname{lev}(\alpha u+\beta v)\in[2,q]$.

*Proof.* From $u=jm+\theta m-\rho$, $v=km+\varphi m-\rho$ we get
$\alpha u+\beta v+\rho=(\alpha j+\beta k)m+
(\alpha\theta+\beta\varphi-(\alpha+\beta-1)r)m$; taking floors gives (2.1).
The upper bound $\le q$ holds because every Apéry element lies in
$\bigcup_{i\le q}I_i$.  For the lower bound, if
$(\alpha,\beta)\in W$ with $\alpha+\beta\ge2$, then
$x=\alpha u+\beta v\in X$ and $x-u\in S^*$ (the latter is a nonempty sum of
elements of $B$); by Lemma 1.1(1) of `research/structured-d/m4/report.md`
(monotonicity $a\prec_S b\Rightarrow\operatorname{lev}(b)\ge
\operatorname{lev}(a)+1$), $\operatorname{lev}(x)\ge\operatorname{lev}(u)+1
\ge2$. $\square$

Consequently, for every $S$ with $n=3$,
$$E(S):=qD-J=\sum_{(\alpha,\beta)\in W}
  \Big(q-\operatorname{lev}(\alpha u+\beta v)\Big). \tag{2.2}$$

---

## 3. The finite relaxation and its exact evaluation

For $D\ge1$ and $q\ge4$ define $R_D(q)$ as the minimum of
$$\sum_{(\alpha,\beta)\in W}\Big(q-\alpha j-\beta k-e_{\alpha,\beta}\Big)$$
over the finite set of data:
* $W$ a downset in $\mathcal P$ of cardinality $D$;
* integers $j,k\ge1$;
* $(\theta,\varphi,r)\in[0,1)^3$ with
  $e_{\alpha,\beta}=\lfloor\alpha\theta+\beta\varphi-(\alpha+\beta-1)r
  \rfloor\in\mathbb Z$;
* $2\le\alpha j+\beta k+e_{\alpha,\beta}\le q$ for every
  $(\alpha,\beta)\in W$.

By Lemmas 2.1–2.2, every semigroup with $n=3$, codimension $D$ and depth $q$
satisfies
$$E(S)\ge R_D(q). \tag{3.1}$$

**Lemma 3.1 (carry-cell localization).**  For a fixed $W$ and
$(\theta,\varphi,r)\in[0,1)^3$, every floor value satisfies
$$-(\alpha+\beta-1)\le e_{\alpha,\beta}\le \alpha+\beta-1 . \tag{3.2}$$
The set of attainable vectors $e=(e_w)_{w\in W}\in\mathbb Z^{|W|}$ is finite
and is exactly the set of integer vectors for which the system
$$e_w\le \alpha\theta+\beta\varphi-(\alpha+\beta-1)r<e_w+1
\quad(w\in W),\qquad 0\le\theta,\varphi,r<1 \tag{3.3}$$
is feasible over $\mathbb R$.

*Proof.*  Bound (3.2) follows from
$-(\alpha+\beta-1)\le
\alpha\theta+\beta\varphi-(\alpha+\beta-1)r<\alpha+\beta$.  Feasibility of
(3.3) is a system of linear inequalities over $\mathbb Q$ in three variables;
it is decided exactly by Fourier–Motzkin elimination (`exact_fm.feasible_3d`).
$\square$

For the four ideals of size $D=4$ the enumeration gives the following counts
(for all ideals, not just a sample; files `cells_D4.txt` etc., SHA-256 in
`certificate.json`):
$$D=4:\ 13\ \text{ideals},\ 383\ \text{carry cells};\quad
  D=5:\ 20,\ 1042;\quad
  D=6:\ 28,\ 2418;\quad
  D=7:\ 40,\ 5438. \tag{3.4}$$

**Proposition 3.2 (exact evaluation of the relaxation).**  With $E_D(q)$
defined in (1.3), for every $q\ge4$ and $D\in\{4,5,6,7\}$,
$$R_D(q)=E_D(q). \tag{3.5}$$
In particular, $E(S)\ge E_D(q)$ for every $n=3$ semigroup of depth $q$ and
codimension $D\in\{4,5,6,7\}$.

*Proof of the lower bound $R_D(q)\ge E_D(q)$.*  Fix $W,e$, integers $j,k\ge1$
and put $L_w=\alpha_w j+\beta_w k+e_w$ for $w=(\alpha_w,\beta_w)\in W$,
$Q=\max_{w\in W}L_w$, and choose $w_0$ with $L_{w_0}=Q$.  Then
$$E(S)=\sum_{w\in W}(q-L_w)=D(q-Q)+\Big(DQ-\sum_{w\in W}L_w\Big). \tag{3.6}$$
The contribution at $Q$ is controlled by the following finite linear
inequality.  Put $A=\sum_{w\in W}\alpha_w$, $B=\sum_{w\in W}\beta_w$,
$\Sigma e=\sum_w e_w$, and for each $w_0$ consider the cone
$Q\ge L_w$ for all $w\in W$ together with $L_w\ge2$ and $Q\ge4$.
We claim that for every integer solution in this cone,
$$A j+B k+\Sigma e\ \le\ DQ-E_D(Q). \tag{3.7}$$
The verification of (3.7) is exact and finite:

* For $D=4$ use period $P=6$ with $E_4(Q+6t)=E_4(Q)+3t$;
  for $D=6$, $P=12$, $E_6(Q+12t)=E_6(Q)+12t$;
  for $D=7$, $P=3$, $E_7(Q+3t)=E_7(Q)+3t$;
  for $D=5$, use the linear minorant $E_5(Q)\ge Q-3$ and period $P=1$.
* Split $j=P x+j_0$, $k=P y+k_0$ with $0\le j_0,k_0<P$ and
  $x,y\in\mathbb Z$; then $Q$ has a fixed residue mod $P$, so
  $DQ-E_D(Q)$ is an affine integer linear function of $x,y$ on each residue
  class.  The cone conditions and lower level conditions are affine integer
  inequalities in $x,y$.
* Replace every inequality $a x+b y\le c$ ($a,b,c\in\mathbb Z$) by its valid
  integer strengthening $(a/g)x+(b/g)y\le\lfloor c/g\rfloor$,
  $g=\gcd(|a|,|b|)$; all integer solutions satisfy the rounded system.
* On the resulting rational polygon (contained in the first quadrant, hence
  pointed and, if nonempty, having a vertex), check by exact vertex enumeration
  that the linear function (3.7) has the correct sign at every vertex and that
  it is not unbounded in the improving direction.

This is implemented in `verify_residue.cpp` using `__int128` integer rational
arithmetic.  The complete run gives
$$\begin{array}{c|rrrr}
D&4&5&6&7\\ \hline
\text{cases}&55\,152&5\,210&2\,089\,152&342\,594\\
\text{bad}&0&0&0&0\\
\text{unbounded}&0&0&0&0\\
\max(-F)&0&0&0&0
\end{array} \tag{3.8}$$
(total $2\,492\,108$ exact cases).  Here
$F=DQ-E_D(Q)-(Aj+Bk+\Sigma e)$; the condition checked at every vertex is
exactly $F\ge0$ (the printed max is exactly $0$).

For $D=5$ the same computation with the linear minorant $Q-3$ gives
$E(Q)\ge Q-3$ for all $Q\ge4$; for $Q\ge12$ this is $E(Q)\ge E_5(Q)$.  For
$Q\le11$ the relaxation is evaluated directly: exact enumeration of all
$(W,e)$ and integer $j,k$ with all levels in $[2,Q]$ gives the following
minimum values of $E$ (all equal to $E_5(Q)$, hence in particular $\ge
E_5(Q)$):
$$Q=4,5,6,7,8,9,10,11:\qquad 2,3,3,5,6,6,7,9. \tag{3.9}$$
(The same direct finite check for $Q=4,\dots,12$ gives the exact values
$E_D(Q)$ for all four $D$, recorded in `certificate.json`.)

Finally, to pass from $Q$ to the actual depth $q\ge Q$:
* If $Q\ge4$, then $E(S)=D(q-Q)+(DQ-\sum L_w)\ge D(q-Q)+E_D(Q)$.
  Since $E_D(q)-E_D(Q)\le D(q-Q)$ for the formulas (1.3) (the slope of
  $E_D$ is at most $1\le D$), this is $\ge E_D(q)$.
* If $Q\le3$, then every $L_w\le3$, so
  $E(S)\ge Dq-3D$.  At $q=4$ this equals $3,5,6,7$ for $D=4,5,6,7$, all
  $\ge E_D(4)$; both sides are increasing in $q$ with RHS slope $\le1<D$, so
  $E(S)\ge E_D(q)$ for all $q\ge4$.

This proves (3.5) and the theorem. $\square$

*Remark (what the exact computation is and is not).*  The only inputs to the
lower bound are the strict structural facts of Lemmas 2.1–2.2 and exact
rational linear algebra.  No floating point is used in any assertion.  The
carry-cell tables are regenerated from scratch by `dump_cells.py` on every run
of `run.sh`, so the finite check is independent of stored data.

---

## 4. Realization and sharp families

We now prove that (1.3) is attained for every $q\ge4$ and $D=4,5,6,7$.

### 4.1 The realization construction

**Proposition 4.1.**  Let $h\ge3$, $\tau\in\{0,\dots,h-1\}$, $q\ge4$, and
integers $a,b\ge h$ with distinct nonzero residues $\bar a,\bar b\pmod h$,
$\gcd(h,a,b)=1$, such that:
1. $a,b$ are the Apéry elements of $T=\langle h,a,b\rangle$ in their residues
   modulo $h$ (i.e. $z_{\bar a}=a$, $z_{\bar b}=b$ where $z_r$ is the least
   element of $T$ in residue $r\pmod h$);
2. $a+\tau<qh$ and $b+\tau<qh$.

Put $g=2$, $m=2h$, $\rho=2\tau$, $u=2a$, $v=2b$, $c=qm-\rho=2(qh-\tau)$, and
$$S=\langle m,u,v\rangle\cup[c,\infty).$$
Then $S$ is a numerical semigroup of multiplicity $m$ and conductor $c$ (hence
depth $q$), with $P\cap L=\{m,u,v\}$, $n=3$; writing
$$\mathrm{Dec}=\bigl\{r\in\{1,\dots,h-1\}\setminus\{\bar a,\bar b\}:
   z_r<(q+1)h-\tau\bigr\},$$
one has
$$D(S)=|\mathrm{Dec}|,\qquad
\mathcal E(S)=\sum_{r\in\mathrm{Dec}}
  \Big(q-\Big\lfloor\frac{z_r+\tau}{h}\Big\rfloor\Big). \tag{4.1}$$

*Proof.*  All generators of $\langle m,u,v\rangle$ are even, while
$c=2(qh-\tau)$ is even; hence $c-1$ is odd and not in $S$, so the conductor is
exactly $c$ (and $0\le\rho=2\tau<2h=m$), giving depth $q$.  For even residue
$2r\pmod m$ the Apéry element of $S$ is $2z_r$ if
$z_r<(q+1)h-\tau$ and the representative of $2r$ in $[c,c+m)$ otherwise; for
odd residues it is the representative in $[c,c+m)$ (level $q$).  The primitive
Apéry elements below $c$ are exactly $m,u,v$: in an even residue with
$z_r=a$ or $b$ we get $u=2a$ or $v=2b$ (below $c$ by condition 2), and every
other even Apéry element below $c$ is a sum of at least two elements of
$\{u,v\}$; an odd Apéry representative lies in $[c,c+m)$, and an even
representative with $z_r\ge(q+1)h-\tau$ is primitive since its half is not in
$T$.  Consequently $n=3$ and the decomposable Apéry elements are exactly
$2z_r$ for $r\in\mathrm{Dec}$.  Their levels in $S$ are
$\lfloor (2z_r+2\tau)/(2h)\rfloor=\lfloor(z_r+\tau)/h\rfloor$, giving (4.1).
$\square$

### 4.2 Explicit sharp families

In the following tables, given $(h,\tau,a,b)$ we form $S$ by Proposition 4.1
($m=2h$, $\rho=2\tau$, $u=2a$, $v=2b$, $c=qm-\rho$).  All parameters are
integers and the identities for $E(S)$ are checked symbolically for all
$q\ge4$.

**$D=4$.**  Write $q=6k+r$, $0\le r\le5$.

| $r$ | range | $h$ | $\tau$ | $a$ | $b$ |
|---:|:---:|---:|---:|---|---|
| 0 | $k\ge1$ | 8 | 3 | $8(2k-1)+7$ | $8(3k)+2$ |
| 1 | $k\ge1$ | 8 | 0 | $8(2k)+5$ | $8(3k)+6$ |
| 2 | $k\ge1$ | 8 | 2 | $8(2k)+7$ | $8(3k+1)+2$ |
| 3 | $k\ge1$ | 8 | 1 | $8(2k+1)+1$ | $8(3k+1)+6$ |
| 4 | $k\ge0$ | 8 | 3 | $8(2k+1)+3$ | $8(3k+2)+2$ |
| 5 | $k\ge0$ | 10 | 7 | $10(2k+1)+7$ | $10(3k+2)+6$ |

**$D=5$.**  For $q\ge12$, write $q=4m+r$ and put $h=11$, $\tau=9$,
$a=11A+8$, $b=11B+7$ with

| $r$ | $A$ | $B$ |
|---:|---:|---:|
| 0 | $m$ | $2m-2$ |
| 1 | $m$ | $2m-1$ |
| 2 | $m$ | $2m$ |
| 3 | $m+1$ | $2m-1$ |

For the eight small depths $q=4,\dots,11$ use:
$$\begin{array}{c|cccccccc}
q&4&5&6&7&8&9&10&11\\ \hline
(h,\tau,a,b)&
(9,5,11,17)&(8,6,13,14)&(11,9,19,29)&(9,5,17,32)&
(8,6,21,22)&(11,9,30,40)&(11,9,30,51)&(8,6,29,30).
\end{array}$$

**$D=6$.**  Write $q=12t+r$, $0\le r\le11$, and put $a=hA+\bar a$,
$b=hB+\bar b$:

| $r$ | range | $h$ | $\tau$ | $A$ | $\bar a$ | $B$ | $\bar b$ |
|---:|:---:|---:|---:|---:|---:|---:|---:|
| 0 | $t\ge1$ | 10 | 4 | $4t-1$ | 9 | $4t$ | 3 |
| 1 | $t\ge1$ | 10 | 4 | $4t$ | 3 | $4t$ | 4 |
| 2 | $t\ge1$ | 10 | 6 | $4t$ | 7 | $4t$ | 8 |
| 3 | $t\ge1$ | 11 | 7 | $3t$ | 9 | $6t+1$ | 6 |
| 4 | $t\ge0$ | 10 | 4 | $4t+1$ | 3 | $4t+1$ | 4 |
| 5 | $t\ge0$ | 10 | 6 | $4t+1$ | 7 | $4t+1$ | 8 |
| 6 | $t\ge0$ | 10 | 4 | $4t+1$ | 9 | $4t+2$ | 3 |
| 7 | $t\ge0$ | 11 | 7 | $3t+1$ | 9 | $6t+3$ | 6 |
| 8 | $t\ge0$ | 10 | 6 | $4t+2$ | 7 | $4t+2$ | 8 |
| 9 | $t\ge0$ | 10 | 4 | $4t+2$ | 9 | $4t+3$ | 3 |
| 10 | $t\ge0$ | 10 | 4 | $4t+3$ | 3 | $4t+3$ | 4 |
| 11 | $t\ge0$ | 10 | 6 | $4t+3$ | 7 | $4t+3$ | 8 |

**$D=7$.**  Write $q=3k+r$.

| $r$ | range | $h$ | $\tau$ | $a$ | $b$ |
|---:|:---:|---:|---:|---|---|
| 0 | $k\ge2$ | 13 | 0 | $13k+1$ | $13k+4$ |
| 1 | $k\ge1$ | 13 | 1 | $13k+6$ | $13k+8$ |
| 2 | $k\ge1$ | 13 | 8 | $13k+9$ | $13k+10$ |

**Verification of the families (all $q$).**  `symbolic_fam.py` verifies each
row for all parameter values $t\ge t_0$ (the $t_0$'s are 1 or 0 for $D=4$,
4,3,3,4 for the four rows of $D=5$, 1 or 0 for $D=6$, and 2,1,1 for $D=7$):
for every residue modulo $h$, the minimal word of length $\le h-1$ is
identified at a large $t$ and checked by an exact linear inequality
$(\text{word})-(\text{competitor})\ge0$ for all $t\ge t_0$; the generators are
checked to be minimal in their residues, the set $\mathrm{Dec}$ is shown
constant for all $t\ge t_0$, and $E(S)$ is compared coefficient-by-coefficient
with (1.3).  For the finitely many $t<t_0$ and for $q=4,\dots,100$ the
semigroup invariants are computed directly from the Apéry set
(`families.build_inv`, using `research/structured-d/coordinator/semigroup_lib.py`);
all checks pass.  The level sum of $S$ is $J=qD-E_D(q)$ by construction, so
equality holds in (1.2).

---

## 5. The 16 exceptional cells of the universal poset bound

The file `research/structured-d/m4/certificate.json` records 16 cells of the
box $m\le9$, $q\le7$ where the universal poset relaxation
$\max(y_*(n,D),\binom{R_*(n,D)}2)$ is strictly below the exact minimum of
$\mathcal E$.  Using our exact $n=3$ theorem and the exact $n=2$ formula
$E_2(q,D)=\frac12\bigl(f(q,D)-2(q-1)+qD\bigr)$ (from
`results/structured-d.md` Theorem 3.4), every cell is now determined globally:

| $q$ | $n$ | $D$ | universal bound | box min $\mathcal E$ | global min $\mathcal E$ | bound attained globally? |
|---:|---:|---:|---:|---:|---:|:---:|
| 4 | 3 | 5 | 1 | 2 | 2 | no |
| 4 | 3 | 6 | 1 | 5 | 3 | no |
| 5 | 3 | 4 | 1 | 2 | 1 | yes (at $m=20$) |
| 5 | 3 | 5 | 1 | 3 | 3 | no |
| 5 | 3 | 6 | 1 | 6 | 3 | no |
| 6 | 2 | 2 | 1 | 2 | 2 | no |
| 6 | 2 | 3 | 3 | 4 | 4 | no |
| 6 | 3 | 4 | 1 | 3 | 3 | no |
| 6 | 3 | 5 | 1 | 4 | 3 | no |
| 6 | 3 | 6 | 1 | 7 | 5 | no |
| 7 | 2 | 2 | 1 | 2 | 2 | no |
| 7 | 2 | 3 | 3 | 4 | 4 | no |
| 7 | 2 | 4 | 6 | 7 | 7 | no |
| 7 | 3 | 4 | 1 | 3 | 3 | no |
| 7 | 3 | 5 | 1 | 5 | 5 | no |
| 7 | 3 | 6 | 1 | 8 | 5 | no |

The 11 cells with $n=3$ are given by $E_4,E_5,E_6$ at $q=4,5,6,7$; the 5
cells with $n=2$ are given by Theorem 3.4.  Thus the universal poset bound is
not sharp in 15 of the 16 cells globally (and in all 16 inside the
$m\le9$ box); the single global equality is $(q,n,D)=(5,3,4)$, whose minimizer
has $m=20>9$ and is given by the $D=4$ family:
$(h,\tau,a,b)=(10,7,17,26)$, i.e. $m=20,u=34,v=52,\rho=14,c=86$, with
$D=4,\mathcal E=1,F=7$.  This closes all 16 cells in the sense that their exact
minima are now known; a sharper universal bound must use the carry/level
structure of Sections 2–3, not only the poset shadow counts of m4.

---

## 6. What is proved, checked, refuted, open

**Proved.**
* Structural Lemma 2.1–2.2 (downset of minimal $B$-words, exact level formula)
  for every numerical semigroup with $n=3$.
* Proposition 3.2: exact evaluation $R_D(q)=E_D(q)$ of the finite relaxation
  for $D=4,5,6,7$ and all $q\ge4$, by the exact finite verification described
  in §3 (cell enumeration + exact rational vertex checks).
* Proposition 4.1 (realization from two-generator Apéry data) and the
  attaining families of §4.2 for all $q\ge4$ (symbolic linear checks plus
  finite direct checks).
* Consequently Theorem 1.2/1.4: exact minima $E_D(q)$ and $F_{\min}(q,D)$ for
  $n=3$, $D=4,5,6,7$, all $q\ge4$.
* Closure of the 16 universal-poset misses (§5), including the global equality
  at $(5,3,4)$.

**Checked exactly.**
* 2,492,108 residue/cone inequalities in C++ integer arithmetic, 0 bad,
  0 unbounded, exact $\max(-F)=0$.
* 383+1042+2418+5438 carry cells regenerated by exact Fourier–Motzkin.
* Exact small-$q$ relaxation enumeration for $q=4,\dots,12$ (all four $D$).
* 8,903 $n=3$ semigroups in the box $m\le8$, $q\le7$ checked against the
  parametrization $(h,a,b,\tau)$ and the floor reduction of $\tau$ (0 bad).
* Families verified symbolically for all parameters, and directly for
  $q=4,\dots,100$.

**Refuted / corrected.**
* The provisional "observed best $F$ values $5,10,15,17,19$" at $n=3,q=4$
  are not the exact minima: the exact values for $D=4,5,6,7$ are
  $5,4,3,-1$ (witnesses with $m=16,18,20,26$).  In particular $F$ can be
  negative already at $q=4,n=3,D=7$ (witness $m=26,c=102,\rho=2$, $F=-1$,
  $W_0=1$, $W=145>0$).
* The universal poset bound is not sharp in 15 of the 16 missed cells globally
  (and all 16 in the box); the exact values above replace it.

**Still open.**
* $D\ge8$ for $n=3$ (and the general $D\ge n$ problem for $n\ge4$); the same
  relaxation/carry-cell method applies in principle but the cell counts and
  the formulas grow quickly.
* General $n\ge4$ codimension strata; sharp general-profile bounds;
  Conjecture L outside the known pairs/strata; Wilf's conjecture itself.
* The finite lower-bound check is a machine-verified exact computation rather
  than a short hand inequality; a human-readable closed-form dual proof of
  (3.7) for arbitrary $D$ remains a natural next step.

---

## 7. Files and reproduction

```bash
cd .ultramath/smxy1odnb/m3
bash run.sh
```

Expected tail of output:

```
n=3 box semigroups checked 8903 bad 0 []
RESIDUE CASES TOTAL: 2492108
CELL COUNTS: {4: 383, 5: 1042, 6: 2418, 7: 5438}
SMALL-Q RELAXATION: PASS
SYMBOLIC FAMILIES: PASS
PARAM BOX: {'checked': 8903, 'bad': 0}
16 MISSES: 16 n=3: 11 n=2: 5
N3 CODIMENSION D=4..7 VERIFIER: ALL EXACT CHECKS PASSED
N3 CODIMENSION PACKAGE: ALL EXACT CHECKS PASSED
```

No file under `results/`, `paper/` or `research/` was modified.  The only
external inputs read are `research/structured-d/coordinator/semigroup_lib.py`
and `research/structured-d/m4/certificate.json` (read-only cross-check for the
16 cells).
