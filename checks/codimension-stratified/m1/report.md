# Band-polytope extremization, the codimension-stratified realizability gap, and exact concentrated $D$-strata

**Direction.** `d7` (member `m1`, swarm `smxy1odnb`), continuation of `results/structured-d.md` §6 item 2.
**Date.** 2026-12-22.
**Arithmetic.** Every finite assertion below is checked in exact Python `int` / `fractions.Fraction` arithmetic by `verify.py`; the saved output is `certificate.json`. No floating point is used in any assertion. Nothing outside this directory was modified.
**Reproduce (single command, from this directory):**

```bash
bash run.sh
```

It runs `python3 verify.py`, writes `certificate.json`, and prints `ALL EXACT CHECKS PASSED`.

**Sources used.** `results/structured-d.md` (continuation report, identities and Theorems 3.1–3.4), `results/homology-resolutions-3.md` (Theorem 4.1/4.3, level-window Lemma 1.1, band-polytope $L_q(n)$), `results/proof-patterns.md` (§2.1 identities, Lemma 2.1–2.2, §4.1 m1/m7 results), `results/proof-patterns-2.md` (Theorem A/C, Remark 6.2), `results/bacher-farey-2.md` (closed forms $B_q(2),L_q(2)$, Conjecture L context), and `research/structured-d/coordinator/semigroup_lib.py` (reference conventions only; `verify.py` is self-contained).

---

## 0. Notation and the located facts used

We use the notation of `results/structured-d.md` and `results/proof-patterns.md` §2.1: $S\subseteq\mathbb N$ numerical semigroup, $m$ multiplicity, $c$ conductor, $q=\lceil c/m\rceil\ge4$, $\rho=qm-c$, levels $I_j=[jm-\rho,(j+1)m-\rho)$, $X=\mathrm{Ap}(S,m)$, $n=|P\cap L|$, $B=P\cap L\setminus\{m\}$ ($|B|=n-1$), $\beta_{j,r}$ counting elements of $X_j$ (for $j=q$, of $X_q\setminus P$) of minimal $B$-length $r$, $b_j=\sum_{r\ge2}\beta_{j,r}$,
$$D=\sum_{j=2}^q b_j=m-e,\qquad J=\sum_{j=2}^q j b_j,\qquad F:=W_0-\rho+nL_p=n(n-1)(q-1)+q(n-1)D-nJ.$$
A profile is *concentrated* iff $L_p=\sum_{j=2}^{q-1}(j-1)p_j=0$, equivalently $B\subset I_1$.

Recall the normalized band array
$$h_r^{(w)}=\sum_{j=r}^{\min(q,r+w-1)}\beta_{j,r},\qquad B_r=\binom{n+r-2}{r},\qquad W_r=q+1-r,\qquad \lambda_{r,w}=\frac{h_r^{(w)}}{B_r}\quad(2\le r\le q,\ 1\le w\le W_r),$$
so that (`results/proof-patterns.md` Lemma 2.2, eq. (F))
$$F=\Phi_q^{\rm band}(\lambda):=n(n-1)(q-1)+\sum_{r=2}^{q}B_r\Bigl(-q\lambda_{r,W_r}+n\sum_{w=1}^{W_r-1}\lambda_{r,w}\Bigr). \tag{0.1}$$
The monotonicity constraints are
$$0\le\lambda_{r,w}\le1,\qquad \lambda_{r,w}\le\lambda_{r,w+1},\qquad \lambda_{r,w}\le\lambda_{r-1,w}\ (r\ge3). \tag{0.2}$$
For a concentrated profile the level window $r\le j\le2r-1$ of exact minimal $r$-sums adds (`results/homology-resolutions-3.md` Lemma 1.1)
$$\lambda_{r,w}=\lambda_{r,w+1}\qquad (w\ge r). \tag{0.3}$$
Put
$$H_k=\binom{n+k-1}{k},\qquad D_k:=H_k-n=\sum_{r=2}^k B_r\ \ (D_1=0),$$
and for $1\le k\le q$ put (`results/homology-resolutions-3.md` Theorem 4.1)
$$F_k(q,n):=\begin{cases}
H_k\,[n(q+1-2k)+2k-q]-n, & 1\le k\le\lfloor(q+1)/2\rfloor,\\[2mm]
aH_a+(k-q)H_k-n,\quad a=q+1-k, & \lfloor(q+1)/2\rfloor<k\le q,
\end{cases}\qquad L_q(n):=\min_{1\le k\le q}F_k(q,n). \tag{0.4}$$
Also put $B_q^{(k)}(n):=(q-k)(n^2-H_k)$ and let $F_{\rm band}(q,n,D)$ be the piecewise-linear interpolation of the points $(D_k,B_q^{(k)}(n))$ (`results/structured-d.md` Theorem 3.2), and $\Phi_q(n)=n^2-\binom{n+q-2}{q-1}$.

The facts (0.1)–(0.3) and the Boolean threshold principle are quoted from the located record and re-checked on our grids; the new proofs below are self-contained given them.

---

## 1. The codimension-stratified concentrated band bound

Define, for integers $q\ge4$, $n\ge2$ and $0\le D\le D_q$,
$$L_q^{\rm tail}(q,n,D):=\text{the lower convex envelope of }\{(D_k,F_k(q,n)):1\le k\le q\}\text{ evaluated at }D. \tag{1.1}$$

### Theorem 1 (D-stratified concentrated band bound)

Let $S$ be a concentrated numerical semigroup of depth $q\ge4$ with $n=|P\cap L|\ge2$ and codimension $D=D(S)$. Then
$$F(S)=W_0(S)-\rho(S)\ \ge\ L_q^{\rm tail}(q,n,D)\ \ge\ \max\bigl(L_q(n),\,F_{\rm band}(q,n,D)\bigr). \tag{1.2}$$
Moreover:
1. $1\le D\le D_q$ (and $D=0$ is the empty array), and $D_k-D_{k-1}=B_k$.
2. At a knot $D_k$ one has $L_q^{\rm tail}(q,n,D_k)\le F_k(q,n)$, with equality exactly when the point $(D_k,F_k(q,n))$ lies on the lower convex hull (i.e. it is a hull vertex, or lies on a hull edge). In general $L_q^{\rm tail}$ is linear between consecutive vertices of the lower convex hull; it is **not** in general the interpolation of consecutive pairs $(D_k,F_k(q,n))$. For example, at $(q,n)=(8,2)$ the knot $D_2=1$ has $F_2=16$ while $L_8^{\rm tail}(8,2,1)=52/5<16$ (the hull segment there joins $(0,14)$ to $(5,-4)$).

*Proof.* Let $\lambda$ be the normalized band array of $S$. By (0.2)–(0.3), for every $\theta\in[0,1]$ the threshold array $\lambda^\theta_{r,w}=\mathbf 1_{\{\lambda_{r,w}\ge\theta\}}$ is again monotone and tail-constant; by layer-cake integration, $\lambda=\int_0^1\lambda^\theta\,d\theta$, hence from (0.1)
$$F(\lambda)=\int_0^1 F(\lambda^\theta)\,d\theta,\qquad D(\lambda):=\sum_{r=2}^q B_r\lambda_{r,W_r}=\int_0^1 D(\lambda^\theta)\,d\theta. \tag{1.4}$$
A $0/1$ monotone tail-constant array has in row $r$ a suffix of $t_r\in\{0,\dots,W_r\}$ ones. Vertical monotonicity $\lambda_{r,w}\le\lambda_{r-1,w}$ forces the positive $t_r$'s to occur on a prefix $r=2,\dots,k$ and to satisfy $t_r\ge t_{r+1}+1$, i.e. $t_r\ge k+1-r$; tail constancy (0.3) forces $t_r\ge W_r-r+1=q+2-2r$ when $r\le W_r$; and $t_r\ge1$ for active rows. Hence
$$t_r\ \ge\ t_r^{\min}(k):=\max(1,q+2-2r,k+1-r)\qquad(2\le r\le k),\qquad t_r=0\ (r>k). \tag{1.5}$$
For an active row with suffix length $t_r$, the sum in (0.1) is $n(t_r-1)-q$ because $\lambda_{r,W_r}=1$ and exactly $t_r-1$ of the columns $w<W_r$ equal $1$; inactive rows contribute $0$. Therefore
$$F(\lambda^\theta)=n(n-1)(q-1)+\sum_{r=2}^kB_r\bigl(n(t_r-1)-q\bigr)\ \ge\ n(n-1)(q-1)+\sum_{r=2}^kB_r\bigl(n(t_r^{\min}(k)-1)-q\bigr)=F_k(q,n). \tag{1.6}$$
Here the last equality is exactly the closed form (0.4) of `results/homology-resolutions-3.md` Theorem 4.1 (checked directly against the sum in `verify.py`, 693 triples). Also
$$D(\lambda^\theta)=\sum_{r=2}^qB_r\lambda^\theta_{r,W_r}=\sum_{r=2}^kB_r=D_k. \tag{1.7}$$
Let $g=L_q^{\rm tail}(q,n,\cdot)$; it is convex and $g(D_k)\le F_k(q,n)$. By (1.4), (1.6), (1.7) and Jensen,
$$F(\lambda)=\int_0^1F(\lambda^\theta)\,d\theta\ge\int_0^1F_{k(\theta)}(q,n)\,d\theta\ge\int_0^1g(D_{k(\theta)})\,d\theta\ge g\!\left(\int_0^1D_{k(\theta)}\,d\theta\right)=g(D(\lambda)).$$
This proves the first inequality in (1.2). Item 2 follows from the definition of the lower convex envelope of the points $(D_k,F_k(q,n))$ and the fact that $D_k$ is strictly increasing with increments $B_k>0$: the envelope coincides with the data on the lower hull and is linear between consecutive hull vertices (not necessarily between consecutive indices $k$).

For the second inequality in (1.2): by definition $g\ge\min_kF_k=L_q(n)$. Also $F_k(q,n)\ge B_q^{(k)}(n)$ because the monotone minimal array $t_r=k+1-r$ is a relaxation of (1.5) (cf. `results/proof-patterns.md` Lemma 2.1), and $g\ge L_q(n)$. The function $D\mapsto\max(L_q(n),F_{\rm band}(q,n,D))$ is convex (the slopes of the interpolation of $B_q^{(k)}$ are $a_{k+1}/B_{k+1}$ with $a_s:=n(H_{s-1}-n)-qB_s$, increasing in $s$; `results/structured-d.md` proof of Theorem 3.2) and lies below $F_k(q,n)$ at every $D_k$. By maximality of the lower convex envelope, it is $\le g$. Since $D(\lambda)=\sum_rB_r\lambda_{r,W_r}\le\sum_{r=2}^qB_r=D_q$, the range statement is clear. $\square$

**Remark 1.1 (sharpness inside the relaxation).** The bound $L_q^{\rm tail}$ is exact for the convex relaxation: at $D=D_k$ the Boolean tail-constant array $\lambda^k$ with $t_r=t_r^{\min}(k)$ realizes $F=F_k(q,n)$ and $D=D_k$. It need not be realizable by a semigroup; §2–§4 analyze that gap.

---

## 2. Equality locality and the scalar realizability obstruction

### Theorem 2 (equality locality)

Let $S$ be concentrated of depth $q\ge4$ with $n\ge2$, and let $K^*=\arg\min_{1\le k\le q}F_k(q,n)$. If $F(S)=L_q(n)$, then for a.e. $\theta\in[0,1]$ there is $k(\theta)\in K^*$ with $\lambda^\theta=\lambda^{k(\theta)}$. Consequently
$$D(S)\in\mathrm{conv}\{D_k:k\in K^*\}. \tag{2.1}$$
If $K^*=\{k^*\}$ is a singleton, then
$$D(S)=D_{k^*}=H_{k^*}-n,\qquad \lambda=\lambda^{k^*}. \tag{2.2}$$

*Proof.* In the proof of Theorem 1, $F(\lambda)\ge\int_0^1F_{k(\theta)}(q,n)\,d\theta\ge L_q(n)$. Equality $F(\lambda)=L_q(n)$ forces $F_{k(\theta)}(q,n)=L_q(n)$ for a.e. $\theta$ (since every value is $\ge L_q(n)$), hence $k(\theta)\in K^*$ a.e. For fixed $k=k(\theta)$, the expression (1.6) is strictly increasing in each $t_r$ ($nB_r>0$), so $F(\lambda^\theta)=F_k(q,n)$ forces $t_r=t_r^{\min}(k)$ for all $r\le k$, i.e. $\lambda^\theta=\lambda^k$. Integrating $\lambda^\theta$ gives (2.1); if $K^*=\{k^*\}$ then $\lambda=\lambda^{k^*}$ and $D=\sum_rB_r\lambda_{r,W_r}=D_{k^*}$. $\square$

### Lemma 2.1 (level formula for concentrated profiles)

Let $S$ be concentrated, $B=P\cap L\setminus\{m\}\ne\varnothing$. For $b\in B$ write $b=m+z_b$ with $1\le z_b\le m-\rho-1$, and put
$$x_b:=\frac{z_b+\rho}{m}\in[0,1),\qquad \alpha:=\frac{\rho}{m}\in[0,1).$$
For a multiset $b_1,\dots,b_r$ from $B$,
$$\operatorname{lev}(b_1+\cdots+b_r):=\Big\lfloor\frac{b_1+\cdots+b_r+\rho}{m}\Big\rfloor
=r+\Big\lfloor\sum_{i=1}^r x_{b_i}-(r-1)\alpha\Big\rfloor. \tag{2.3}$$
In particular, with $x:=\max_{b\in B}x_b=1-\delta$ ($\delta\in(0,1]$), the maximum level of an exact $r$-sum is
$$J_r^{\max}=r+\lfloor r x-(r-1)\alpha\rfloor=2r-\big\lceil r\delta+(r-1)\alpha\big\rceil. \tag{2.4}$$

*Proof.* Since $b_i=m+z_{b_i}$, the sum plus $\rho$ equals $rm+\sum z_{b_i}+\rho=m\bigl(r+\sum x_{b_i}-(r-1)\alpha\bigr)$. Taking floors gives (2.3). The maximum of $\lfloor\sum x_{b_i}-(r-1)\alpha\rfloor$ over multisets of size $r$ is attained when all $b_i$ maximize $x_{b_i}$, i.e. at $x_b=x$. Substituting $x=1-\delta$ gives $\lfloor r-(r\delta+(r-1)\alpha)\rfloor=2r-\lceil r\delta+(r-1)\alpha\rceil$. $\square$

### Lemma 2.2 (scalar obstruction for $\lambda^k$)

Suppose a concentrated semigroup $S$ has normalized band array equal to the Boolean array $\lambda^k$ with $2\le k\le q-1$. Then there exist $\delta\in(0,1]$ and $\alpha\in[0,1)$ such that
$$\big\lceil r\delta+(r-1)\alpha\big\rceil=m_r(k):=\max(1,\,2r-q,\,r-q+k)\qquad(2\le r\le k). \tag{2.5}$$
If
$$\Big\lfloor\frac q2\Big\rfloor+2\ \le\ k\ \le\ q-2, \tag{2.6}$$
then the system (2.5) has no solution; in particular no concentrated semigroup realizes $\lambda^k$.

*Proof.* In the Boolean array $\lambda^k$ row $r\le k$ has suffix length $t_r^{\min}(k)\le W_r-1$ (because $k\le q-1$ and $r\ge2$: both $q+2-2r$ and $k+1-r$ are $\le W_r-1=q-r$ when $k\le q-1$). Thus $\lambda_{r,W_r-t_r}=0$ and $\lambda_{r,W_r-t_r+1}=1$. Since $h_r^{(w)}$ counts exact $r$-sums of level $\le r+w-1$, this says that the maximum level of exact $r$-sums is exactly
$$L_r^{\max}=r+(W_r-t_r+1)-1=q+1-t_r^{\min}(k)=\min(q,\,2r-1,\,q-k+r).$$
Because $T_r=B_r$ (the row is saturated), the extremal multiset consisting of $r$ copies of a $b$ with $x_b=\max_B x_b$ is among the exact $r$-sums, so by (2.4)
$$2r-\lceil r\delta+(r-1)\alpha\rceil=L_r^{\max}=2r-m_r(k),$$
which is (2.5).

Now assume (2.6). Put
$$r_0:=q-k+1\ge3,\qquad J:=k-r_0=2k-q-1\ge2.$$
For $2\le r\le r_0$ we have $2r-q\le r-q+k\le1$, so $m_r(k)=1$ and (2.5) gives $\gamma_r:=r\delta+(r-1)\alpha\in(0,1]$. In particular
$$\gamma_{r_0}=r_0\delta+(r_0-1)\alpha\le1. \tag{2.7}$$
For $r=k=r_0+J$ we have $m_k(k)=J+1$, so
$$\gamma_k\in(J,J+1],\qquad\text{i.e.}\qquad \gamma_{r_0}+J(\delta+\alpha)>J.$$
(Use $\gamma_{r_0+J}-\gamma_{r_0}=J(\delta+\alpha)$.) Hence
$$s:=\delta+\alpha>1-\frac{\gamma_{r_0}}{J}\ge1-\frac1J.$$
Now
$$\gamma_{r_0}=(r_0-1)(\delta+\alpha)+\delta>(r_0-1)\Bigl(1-\frac1J\Bigr).$$
Since $r_0\ge3$ and $J\ge2$, we have $(r_0-1)(1-1/J)\ge1$, and the inequality is strict (if $r_0=3,J=2$ use $\delta>0$; otherwise the product is $>1$). Thus $\gamma_{r_0}>1$, contradicting (2.7). $\square$

The exact infeasibility of (2.5) in the range (2.6) was also verified by exact rational Fourier–Motzkin elimination for all $8\le q\le30$ and all $k$ in that range (155 systems), and the elementary contradiction inequalities $r_0\ge3,J\ge2$, $(r_0-1)(1-1/J)\ge1$ were checked for all $8\le q\le200$ (9,505 pairs).

---

## 3. Location of the minimizers and non-attainment of $L_q(n)$

The Boolean minimizers of $L_q(n)$ in the range $k>\lfloor(q+1)/2\rfloor$ are indexed by $s=q-k$, $0\le s\le\lfloor(q-2)/2\rfloor$, through (`results/proof-patterns.md` §4.1 item 6, due to m1)
$$G_{q,n}(s):=n\Bigl(\binom{n+s}{s}-1\Bigr)-s\binom{n+q-s-1}{n-1}=F_{q-s}(q,n). \tag{3.1}$$
Indeed, $k=q-s$, $a=s+1$, and $(s+1)\binom{n+s}{s+1}=n\binom{n+s}{s}$.

### Lemma 3.1 (small-$k$ values exceed $\Phi_q$)

For $q\ge8$, $2\le n\le q-1$ and $2\le k\le\lfloor q/2\rfloor+1$, one has $F_k(q,n)>\Phi_q(n)$.

*Proof.* For $k\le\lfloor(q+1)/2\rfloor$, (0.4) gives
$$F_k(q,n)=H_k\bigl[(n-1)(q-2k)+n\bigr]-n.$$
If $k\le(q+1)/2$, then $q-2k\ge-1$; the coefficient $(n-1)(q-2k)+n$ is $n>0$ if $q-2k\ge0$ and equals $1>0$ if $q-2k=-1$. Hence $F_k\ge H_k-n>0$ because $H_k=\binom{n+k-1}{k}\ge\binom{n+1}{2}>n$ for $n\ge2$. On the other hand $\Phi_q(n)<0$ for $q\ge8$, $2\le n\le q-1$: for $n=2$, $\Phi_q(2)=4-q<0$; for $n=3$, $\Phi_q(3)=9-\binom{q+1}{2}<0$; for $n\ge4$, $\binom{n+q-2}{q-1}\ge\binom{q+2}{3}$ while $n^2\le(q-1)^2$, and $\binom{q+2}{3}>(q-1)^2$ for $q\ge8$.

It remains to treat $q=2m$ even and $k=m+1=\lfloor q/2\rfloor+1$ (the only point outside $k\le\lfloor(q+1)/2\rfloor$). Here $a=q+1-k=m$ and
$$F_{m+1}(2m,n)=mH_m-(m-1)H_{m+1}-n=\frac{H_m\,(n+2m-mn)}{m+1}-n,$$
using $H_{m+1}=H_m\frac{n+m}{m+1}$. For $n=2$ this equals $2\frac{H_m}{m+1}-2=0>\Phi_{2m}(2)$. For $n\ge3$ the numerator is negative, and
$$F_{m+1}(2m,n)>-(n-2)H_m-n.$$
We claim $H_{2m-1}>(n-2)H_m+n^2+n$ for all $m\ge4$ and $3\le n\le2m-1$. Put
$$R(n):=\frac{H_{2m-1}}{H_m}=\frac{\binom{n+2m-2}{n-1}}{\binom{n+m-1}{n-1}}=\prod_{k=m+1}^{2m-1}\Bigl(1+\frac{n-1}{k}\Bigr).$$
First, $R(n)>n-1$. For $n=3$,
$$R(3)=\frac{2m(2m+1)}{(m+1)(m+2)}>2$$
because $2m(2m+1)-2(m+1)(m+2)=2(m^2-2m-2)>0$ for $m\ge4$. For $n=4$: direct evaluation gives $R(4)>3$ for $m=4,5,6$ ($33/10$, $715/189$, $117/28$), while for $m\ge7$ one has $R(4)=R(3)\frac{2m+3}{m+4}>2\cdot\frac32=3$. For the induction step $n\to n+1$ with $n\ge4$,
$$\frac{R(n+1)}{R(n)}=\prod_{k=m+1}^{2m-1}\frac{n+k}{n+k-1}=\frac{n+2m-1}{n+m},$$
so $R(n)>n-1$ gives
$$R(n+1)>(n-1)\frac{n+2m-1}{n+m}\ge n,$$
because $(n-1)(n+2m-1)-n(n+m)=(m-2)n-(2m-1)\ge4(m-2)-(2m-1)=2m-7>0$ for $n\ge4,m\ge4$. This proves $R(n)>n-1$ for all $3\le n\le2m-1$.

Next, $H_m\ge\binom{n+3}{4}$ (as $m\ge4$ and $H_m=\binom{n+m-1}{n-1}$ increases with $m$), and
$$\frac{\binom{n+3}{4}}{n^2+n}=\frac{(n+2)(n+3)}{24}>1\qquad(n\ge3),$$
so $H_m>n^2+n$. Therefore
$$H_{2m-1}=R(n)H_m>(n-1)H_m=(n-2)H_m+H_m>(n-2)H_m+n^2+n.$$
Hence $-(n-2)H_m-n>n^2-H_{2m-1}=\Phi_{2m}(n)$, completing the boundary case. $\square$

### Lemma 3.2 (monotonicity of $\rho_s$ and minimizer location)

For $q\ge8$, $2\le n\le q-1$, and $0\le s\le\lfloor(q-2)/2\rfloor$, write
$$\Delta G(s):=G_{q,n}(s+1)-G_{q,n}(s)=A_s(1-\rho_s),\qquad
A_s:=\frac{n^2}{s+1}\binom{n+s}{s}>0, \tag{3.2}$$
$$\rho_s:=\frac{\binom{n+q-s-1}{n-1}(q-sn)(s+1)}{n^2\binom{n+s}{s}(n+q-s-1)}. \tag{3.3}$$
Whenever $\rho_s,\rho_{s+1}>0$ one has $\rho_s>\rho_{s+1}$. In particular, letting $S:=\lfloor(q-2)/3\rfloor$ and $\tau:=\min\{s\ge1:\rho_s\le1\}$, every minimizer $s$ of $G_{q,n}$ satisfies
$$1\le s\le S,\qquad\text{equivalently}\qquad k^*=q-s\ \text{satisfies}\ 3k^*\ge2q+2. \tag{3.4}$$
If moreover $L_q(n)<\Phi_q(n)$, then every minimizer has $2\le s\le S$, i.e. $\lfloor q/2\rfloor+2\le k^*\le q-2$ and $k^*\ge(q+1)/2$.

*Proof.* Formula (3.2) follows from Pascal's rule: with $A=\binom{n+s}{s}$, $B=\binom{n+q-s-1}{n-1}$, one has $A'=\frac{n+s+1}{s+1}A$, $B'=\frac{q-s}{n+q-s-1}B$, and
$$G(s+1)-G(s)=n(A'-A)-(s+1)B'+sB=\frac{n^2A}{s+1}-\frac{B(q-sn)}{n+q-s-1}.$$
The ratio computation gives
$$\frac{\rho_s}{\rho_{s+1}}=\frac{(n+q-s-2)\,(q-sn)\,(n+s+1)}{(q-s)\,(q-sn-n)\,(s+2)}>1$$
when both $\rho$'s are positive: the middle factor is $>1$, the third is $1+(n-1)/(s+2)>1$, and the first is $1+(n-2)/(q-s)\ge1$. Hence $\rho_s$ decreases on its positive range, so $\Delta G(s)<0$ for $s<\tau$ and $\Delta G(s)>0$ for $s>\tau$ (if $\rho_\tau=1$, then $\tau$ and $\tau+1$ are the two minimizers; if $\rho_\tau<1$, $\tau$ is the unique minimizer).

We now show $\rho_S<1$ for $S=\lfloor(q-2)/3\rfloor$, which gives $\tau\le S$.
If $q-Sn\le0$ this is immediate. Assume $q>S n$.
- $n=2$: $\rho_S=\frac{q-2S}{2(S+2)}<1$ because $q\le3S+4<4S+4$.
- $n=3$: write $q=3S+u+2$, $u\in\{0,1,2\}$. Then
  $$\rho_S=\frac{(q-S+1)(q-3S)}{3(S+3)(S+2)}=\frac{(2S+u+3)(u+2)}{3(S+3)(S+2)}<1,$$
  as checked for $u=0,1,2$ (for $u=2$: $8S+20<3S^2+15S+18$ for $S\ge1$; here $q\ge8$ gives $S\ge2$).
- $n\ge4$: if $q\ge20$, then $S>(q-5)/3\ge q/4\ge q/n$, contradicting $q>Sn$. For $8\le q\le19$, $4\le n\le q-1$, the finitely many inequalities $\rho_S<1$ are verified exactly in `verify.py` (certificate field `rho_S_finite_cases`).

Thus $\tau\le S$, so every minimizer satisfies $s\le S$ (including the possible tie case $s=\tau+1$: since $\rho_S<1$ strictly, $\rho_\tau=1$ would force $\tau<S$). This gives $3k^*=3(q-s)\ge3(q-S)\ge2q+2$. If $L_q(n)<\Phi_q(n)$, then $G(1)=\Phi_q(n)$ is not a minimum and $G(0)=0>\Phi_q(n)>L_q(n)$ (as $\Phi_q(n)<0$), so $s\ge2$ and $k^*\le q-2$; also $S\le(q-2)/3\le(q-1)/2$ gives $k^*\ge(q+1)/2$. $\square$

### Theorem 3 (non-attainment of $L_q(n)$ for unique minimizers)

Let $q\ge8$, $3\le n\le q-1$, and assume $L_q(n)<\Phi_q(n)$. If the minimizer $k^*$ of $F_k(q,n)$ is unique, then no concentrated numerical semigroup of depth $q$ with $|P\cap L|=n$ attains $L_q(n)$; consequently every such semigroup satisfies
$$F(S)=W_0(S)-\rho(S)\ \ge\ L_q(n)+1. \tag{3.5}$$

*Proof.* Suppose $F(S)=L_q(n)$ with $S$ concentrated. By Theorem 2 and uniqueness, $\lambda=\lambda^{k^*}$ and, by Lemma 3.2, $3k^*\ge2q+2$ and $k^*\le q-2$. For $q\ge8$, $3k^*\ge2q+2$ implies $k^*\ge\lfloor q/2\rfloor+2$ (check parity: for $q=2m$, $k^*\ge(4m+2)/3\ge m+2$ since $m\ge4$; for $q=2m+1$, $k^*\ge(4m+4)/3\ge m+2$). Thus $k^*$ lies in the forbidden range (2.6), contradicting Lemma 2.2. Since $F$ is an integer (`results/proof-patterns.md` Remark 2.5), $F>L_q(n)$ gives $F\ge L_q(n)+1$. $\square$

**Corollary 3.3 (all $n=3$; no ties and all strict cells).** For $n=3$ there are no ties: substituting $n=3$ into $\rho_s=1$ gives $(q-s+1)(q-3s)=3(s+3)(s+2)$; with $Q=q-s+1$ and $q-3s=Q-2s-1$ the discriminant is $16(s+2)^2+9$, and $m^2-16(s+2)^2=9$ factors as $(m-4s-8)(m+4s+8)=9$, whose positive factorisations give only $s=-1$ or $s=-2$. Hence, for every $q\ge8$ and every $3\le n\le q-1$ with $L_q(n)<\Phi_q(n)$ (in particular $n=3$ for all $q\ge8$), $L_q(n)$ is not attained by concentrated semigroups and $F\ge L_q(n)+1$. For $n=3$ this gives an independent proof of m7's Theorem 1 (`results/proof-patterns.md` §4.1 item 3) and, for general $n$, removes the finite-grid restriction of m7 Proposition 2 in the unique-minimizer case.

**Ties.** If the minimizer is not unique, then by (3.2) there is exactly one tie index $s$ with $\rho_s=1$, the minimizers are $s,s+1$, and Theorem 2 only forces $\lambda=(1-t)\lambda^{q-s}+t\lambda^{q-s-1}$. Our scalar obstruction (Lemma 2.2) does not exclude such mixtures. Exact binary search in the tie equation $\rho_s=1$ shows that for $q\le200$, $3\le n\le q-1$, the only tie is $(q,n,s)=(16,4,3)$ (also checked for $n=4$ up to $q=3000$ and $n=5,6,7$ up to $q=1200$: no others). The tie $(16,4)$ is excluded for concentrated profiles in `results/proof-patterns-2.md` Remark 6.2 (mechanical necessity plus $d=\gcd(16,4)=4\mid F,L$; see `research/proof-patterns-2/verify_tie_attainment.py`). A general classification of tie mixtures remains open.

**Remark 3.4.** For $n=2$ the exact formula of §4 below proves stronger: $L_q(2)$ is not attained by concentrated semigroups for any $q\ge9$ (with or without ties).

---

## 4. Exact realizable $D$-stratified minimum for concentrated $n=2$

### Theorem 4 (exact concentrated $n=2$ codimension-stratified minimum)

Let $q\ge4$, let $S$ be concentrated of depth $q$ with $n=|P\cap L|=2$, and let $D=D(S)\in[1,q-1]$; put $R:=D+1\in[2,q]$. Then
$$\min_{\substack{S\text{ concentrated}\\ q(S)=q,\ n(S)=2,\ D(S)=D}}F(S)
=\begin{cases}
q(R+1)-2R^2, & 2R\le q+1,\\[1mm]
q-2R+1+\gcd(q-R,\,R-1), & 2R>q+1.
\end{cases} \tag{4.1}$$
Write this value as $F_{\rm conc}(q,D)$. The bound is attained for every $q\ge4$ and every $1\le D\le q-1$ by the explicit Apéry families of Lemma 4.2.

*Proof (lower bound).* A concentrated $n=2$ semigroup has $B=P\cap L\setminus\{m\}=\{u\}$ with $u=m+z$, $1\le z\le m-\rho-1$. Every decomposable nonzero Apéry element is a sum of $r\ge2$ copies of $u$; as in `results/structured-d.md` proof of Theorem 3.4, the set $\{r\ge1:ru\in X\}$ is a prefix $1,\dots,R_0$ for some $R_0\ge1$, and the decomposable Apéry elements are exactly $2u,\dots,R_0u$. Hence $D=R_0-1$, so $R_0=R=D+1$, and with $j_r:=\operatorname{lev}(ru)$,
$$F=2(q-1)+\sum_{r=2}^R(q-2j_r),\qquad j_r=r+\Big\lfloor\frac{rz}{m}+\frac{\rho}{m}\Big\rfloor. \tag{4.2}$$
Put $t:=z/m\in(0,1)$ and $\alpha:=\rho/m\in[0,1)$; concentration $u\in I_1$ is $t+\alpha<1$. Then $j_1=1$, $j_r$ is strictly increasing, $j_R\le q$, and
$$j_r=r+\lfloor rt+\alpha\rfloor,\qquad \lfloor rt+\alpha\rfloor\le r-1\quad\text{for all }r\ge1, \tag{4.3}$$
because $rt+\alpha=(r-1)t+(t+\alpha)<r$. To minimize (4.2) for fixed $R$ we maximize $J:=\sum_{r=2}^Rj_r$.

*Case A: $2R\le q+1$.* By (4.3), $j_r\le2r-1$, hence $j_R\le2R-1\le q$, and the maximum $J=\sum_{r=2}^R(2r-1)$ is attained by any $(t,\alpha)$ with $\lfloor rt+\alpha\rfloor=r-1$ for $r\le R$; this holds for instance for $t=R/(R+1)$, $\alpha=1/(R+2)$ (then $rt+\alpha=r-\frac{r}{R+1}+\frac1{R+2}\in[r-1,r)$ for $2\le r\le R$). Substituting $j_r=2r-1$ into (4.2) gives
$$F=2(q-1)+\sum_{r=2}^R(q+2-4r)=q(R+1)-2R^2. \tag{4.4}$$

*Case B: $2R>q+1$.* Put $L:=q-R\ge0$. The constraint $j_R\le q$ is $\lfloor Rt+\alpha\rfloor\le L$. Write $\beta:=t+\alpha\in(0,1)$; then for $2\le r\le R$,
$$rt+\alpha=\frac{r-1}{R-1}(Rt+\alpha)+\frac{R-r}{R-1}\beta\le \frac{r-1}{R-1}(L+1)+\frac{R-r}{R-1}=1+\frac{(r-1)L}{R-1}$$
with strict inequality, so
$$\lfloor rt+\alpha\rfloor\le \Big\lceil\frac{(r-1)L}{R-1}\Big\rceil\qquad(2\le r\le R), \tag{4.5}$$
while for $r=R$ we have $j_R\le q$ by definition. Choosing
$$t=\frac{L}{R-1}-\eta,\qquad \alpha=1-t-\varepsilon\ \Longleftrightarrow\ \alpha=1-\frac{L}{R-1}+(\eta-\varepsilon)$$
with $\eta,\varepsilon>0$ small enough (see Lemma 4.2) achieves
$$j_r=r+\Big\lceil\frac{(r-1)L}{R-1}\Big\rceil\quad(2\le r\le R-1),\qquad j_R=q. \tag{4.6}$$
Therefore
$$J=q+\sum_{s=1}^{D-1}\Bigl(s+1+\Big\lceil\frac{sL}{D}\Bigr\rceil\Bigr),\qquad D=R-1.$$
Using the standard floor sum $\sum_{s=1}^{D-1}\lceil sL/D\rceil=\frac{(L-1)(D-1)+2D-1-g}{2}$ with $g=\gcd(L,D)$ (valid for $L\ge0$, including $L=0$), substitution into (4.2) gives
$$F=q-2R+1+\gcd(q-R,\,R-1). \tag{4.7}$$
(For $R=q$, $L=0$, the same formula gives $F=0$.) This proves the lower bound and identifies the maximizing level sequences. $\square$

### Lemma 4.1 (standard floor sum)

For integers $D\ge1$, $L\ge0$, with $g=\gcd(L,D)$,
$$\sum_{s=1}^{D-1}\Big\lceil\frac{sL}{D}\Big\rceil=\frac{(L-1)(D-1)+2D-1-g}{2}. \tag{4.8}$$

*Proof.* Using $\lceil x\rceil=\lfloor x\rfloor+1$ for $x\notin\mathbb Z$ and the classical identity $\sum_{s=1}^{D-1}\lfloor sL/D\rfloor=\frac{(L-1)(D-1)+g-1}{2}$ (which holds for $L\ge1$; for $L=0$ both sides are $0$ after treating $\lceil0\rceil=0$), there are exactly $g-1$ indices $s\in[1,D-1]$ with $D\mid sL$. Thus $\sum\lceil sL/D\rceil=\sum\lfloor sL/D\rfloor+(D-1)-(g-1)=\frac{(L-1)(D-1)+g-1}{2}+D-g=\frac{(L-1)(D-1)+2D-1-g}{2}$. $\square$

### Lemma 4.2 (explicit attaining concentrated families)

For every $q\ge4$ and $2\le R\le q$, put $D=R-1$ and define $(m,z,\rho,u)$ as follows (with a harmless scaling $\lambda=2$ ensuring $c-1\notin S$):
- if $2R\le q+1$:
  $$m_0=(R+1)(R+2),\quad z_0=R(R+2),\quad \rho_0=R+1;$$
- if $R=q$ (so $L=0$):
  $$m_0=2q,\quad z_0=1,\quad \rho_0=0;$$
- if $2R>q+1$ and $R<q$: put $L=q-R$, $M=R(R-1)+1$ and
  $$m_0=(R-1)M,\quad z_0=LM-(R-1),\quad \rho_0=(R-1-L)M.$$
Set $m=2m_0$, $z=2z_0$, $\rho=2\rho_0$, $u=m+z$, $c=qm-\rho$, and
$$X:=\{0,u,2u,\dots,Ru\}\ \cup\ \Bigl\{c+\bigl((s-c)\bmod m\bigr):\ s\not\equiv ru\pmod m,\ 1\le r\le R\Bigr\}. \tag{4.9}$$
Then $X=\mathrm{Ap}(S,m)$ for the numerical semigroup $S=X+m\mathbb N$, with conductor $c$, depth $q$, $\rho=qm-c$, $n=2$, $P\cap L=\{m,u\}$ concentrated, $D=R-1$, and $F(S)$ equal to (4.1).

*Proof.* We check the Apéry closure criterion (for all $x,y\in X$, $x+y\ge$ the representative of $x+y\bmod m$ in $X$) and the invariants.

*Case A:* $2R\le q+1$. One has $t=z/m=z_0/m_0=R/(R+1)$, $\alpha=\rho/m=1/(R+2)$, so $t+\alpha<1$, and for $r\ge1$,
$$\Big\lfloor\frac{rz}{m}+\alpha\Big\rfloor=\Big\lfloor r-\frac r{R+1}+\frac1{R+2}\Big\rfloor=r-1\quad(1\le r\le R),$$
hence $j_r=2r-1$ for $r\le R$, in particular $j_R=2R-1\le q$. Moreover $u=m+z\equiv z\pmod m$ and $\gcd(z,m)=\gcd(R(R+2),(R+1)(R+2))=(R+2)$ since $\gcd(R,R+1)=1$, so the order of $u$ modulo $m$ equals $m/\gcd(z,m)=(R+1)$. Thus the residues $u,2u,\dots,Ru$ are distinct and nonzero, and $(R+1)u\equiv0\pmod m$. For sums of multiples: if $r+s\le R$, then $(r+s)u\in X$ is the representative; if $r+s\ge R+1$, write $r+s=k(R+1)+r'$ with $0\le r'<R+1$; then $(r+s)u$ has residue $r'u$ (or $0$) whose representative in $X$ is $r'u$ (or $0$), and $(r+s)u-r'u=k(R+1)u$ is a positive multiple of $m$. Sums involving a top-level element $x\in T\subset[c,c+m)$ satisfy $x+y\ge c+(m+1)>c+m-1\ge$ every element of $X$ for every nonzero $y\in X$. Hence $X$ is the Apéry set of a numerical semigroup, and since $c+m-1$ corresponds to the top-level element in residue $c-1$ (not a multiple residue because multiples of $u$ are divisible by $2$ while $c-1\equiv-1\pmod2$), the conductor is exactly $c$. The decomposable Apéry elements are exactly $2u,\dots,Ru$, so $D=R-1$; the primitive elements below $c$ are $m$ and $u$ (and the elements of $T$ lie above $c$), so $n=2$, concentrated; and $F$ is (4.4).

*Case B1:* $R=q$ ($L=0$). Take $t=z/m=1/(2q)$, $\alpha=0$. Then $\lfloor rt+\alpha\rfloor=0$ for $1\le r\le q$, so $j_r=r$, $j_q=q$, and $j_{q+1}=q+1>q$; the order of $u$ modulo $m$ is $2q>R$, and $(R+1)u=qu+u$ has level $q+1>q$. Thus no multiple beyond $Ru$ is Apéry; the closure argument is as in Case A (sums of two multiples with $r+s\ge R+1$ exceed $c+m$ because $j_{R+1}>q$ implies $(R+1)u\ge c+m$). All claims follow; $F=0$ by (4.1).

*Case B2:* $2R>q+1$, $R<q$. Put $L=q-R\in[1,R-2]$, $M=R(R-1)+1$, and
$$t=\frac{z_0}{m_0}=\frac{L}{R-1}-\frac1M,\qquad \alpha=\frac{\rho_0}{m_0}=1-\frac{L}{R-1}.$$
Then $t+\alpha=1-1/M<1$, $t>0$, $\alpha>0$ (since $L\le R-2$), and the order of $u$ modulo $m$ is $m_0/\gcd(z_0,m_0)\ge M>R$. For $2\le r\le R-1$,
$$rt+\alpha=(r-1)t+(t+\alpha)=\frac{(r-1)L}{R-1}-\frac{r-1}{M}+1-\frac1M=x_r+1-\frac rM,$$
where $x_r=\frac{(r-1)L}{R-1}$. Since $x_r$ is a rational with denominator dividing $R-1$ and $0<r/M\le R/M<1/(R-1)$ (as $M=R(R-1)+1$), we get $\lfloor rt+\alpha\rfloor=\lceil x_r\rceil$. For $r=R$:
$$Rt+\alpha=(R-1)t+1-\frac1M=L+1-\frac{R}{M},$$
and $0<R/M<1$, so $\lfloor Rt+\alpha\rfloor=L$ and $j_R=R+L=q$; for $r=R+1$ we have $j_{R+1}\ge j_R+1=q+1>q$ (or directly $u>m$). Hence the multiples $u,\dots,Ru$ are distinct nonzero residues, $(R+1)u$ has level $>q$ so $(R+1)u\ge c+m$, and the Apéry closure argument is as in Case A; the conductor is exactly $c$ because $c-1\equiv-1\pmod2$ while all multiples of $u$ are divisible by $2$. The levels (4.6) and the formula (4.7) follow. $\square$

**Verification.** `verify.py` constructs these Apéry sets and recomputes all invariants for all $4\le q\le12$, $2\le R\le q$ (63 families), confirming $D=R-1$, $n=2$, $L_p=0$, conductor $c$, and $F=F_{\rm conc}(q,D)$. It also optimizes over rational $(t,\alpha)$ grids for all $4\le q\le9$, $2\le R\le q$ (33 cells) and enumerates all concentrated $n=2$ semigroups with $4\le q\le7$, $m\le7$ (200 semigroups), confirming the lower bound $F\ge F_{\rm conc}(q,D)$.

### Corollary 4.3 (comparison of the three bounds; the realizability gap)

For every $q\ge4$ and $1\le D\le q-1$ (with $n=2$),
$$F_{\rm band}(q,2,D)\ \le\ L_q^{\rm tail}(q,2,D)\ \le\ F_{\rm conc}(q,D),$$
while the exact all-profile $n=2$ minimum satisfies $f(q,D)\le F_{\rm conc}(q,D)$, where $f(q,D)=2\lceil q/(D+1)\rceil-D-3+\gcd(q,D+1)$ is the exact all-profile minimum of `results/structured-d.md` Theorem 3.4. Both inequalities $F_{\rm band}<L_q^{\rm tail}$ and $L_q^{\rm tail}<F_{\rm conc}$ are strict on many cells: for example at $(q,D)=(7,1)$,
$$F_{\rm band}=5\ <\ L_7^{\rm tail}(7,2,1)=\frac{17}{2}\ <\ F_{\rm conc}(7,1)=13,$$
and in the range $4\le q\le40$, $1\le D\le q-1$ the strict counts are 703 cells for $F_{\rm band}<L_q^{\rm tail}$ and 701 cells for $L_q^{\rm tail}<F_{\rm conc}$ (777 cells checked). Also $f(10,5)=-2<F_{\rm conc}(10,5)=0$ shows that concentration is a genuine restriction at fixed $D$, realized by non-concentrated semigroups.

*Proof.* The first inequality is Theorem 1 (and $L_q^{\rm tail}\ge F_{\rm band}$), the second holds because the explicit families of Lemma 4.2 are concentrated semigroups and Theorem 1 applies to them, and $f(q,D)\le F_{\rm conc}(q,D)$ because $f$ is a minimum over all profiles (including concentrated). The strict numerical instances are in `certificate.json`. $\square$

### Corollary 4.4 (minimum over $D$ and attainment of $L_q(2)$)

For $q\ge4$, the minimum of $F_{\rm conc}(q,D)$ over $1\le D\le q-1$ is $4-q=\Phi_q(2)$, attained exactly at $D=q-2$ for all $q\ge4$ and additionally at $D=q-1$ when $q=4$. Since $L_q(2)=-\lfloor(q-2)^2/8\rfloor$ (and $L_q(2)=\Phi_q(2)$ iff $q\le8$), the value $L_q(2)$ is attained by concentrated $n=2$ semigroups exactly as follows:
- $q=4$: $D\in\{2,3\}$;
- $5\le q\le8$: $D=q-2$;
- $q\ge9$: no $D$ (and the exact minimum is $\Phi_q(2)=4-q>L_q(2)$).

*Proof.* The closed form (4.1) gives at $D=q-2$ (so $R=q-1$, $2R>q+1$):
$$F_{\rm conc}(q,q-2)=q-2(q-1)+1+\gcd(1,q-2)=4-q.$$
The minimum over the table (4.1) is checked directly for all $q\le200$ in `verify.py`; for all $q$: in Case A ($2R\le q+1$), $R\mapsto q(R+1)-2R^2$ is concave, hence minimized at an endpoint $R=2$ or $R=\lfloor(q+1)/2\rfloor$, where its values are $3q-8$ and $>0$, both $>4-q$; in Case B, $F=q-2R+1+g$ with $g\ge1$ gives for $2\le R\le q-2$ the bound $F\ge q-2(q-2)+2=6-q>4-q$, for $R=q-1$ it equals $4-q$, and for $R=q$ it equals $0>4-q$. The $q=4$ extra point is $F_{\rm conc}(4,3)=0=4-4$. Since $L_q(2)=-\lfloor(q-2)^2/8\rfloor$ equals $4-q$ for $q\le8$ and is $<4-q$ for $q\ge9$ (as $(q-2)^2>8(q-4)$ for $q\ge9$), for $q\ge9$ no entry of (4.1) equals the smaller value $L_q(2)$. $\square$

**First/unique codimension attaining $L_q(n)$.** Combining Theorem 2 and Corollary 4.4:
- for $n=2$ concentrated, the only $D$ that can attain $L_q(2)$ are $D_{k}$ with $k\in K^*$; the exact list is Corollary 4.4. In particular the "first" (smallest) $D$ is $2$ for $q=4$, $q-2$ for $5\le q\le8$, and none for $q\ge9$.
- for $n\ge3$ with strict $L_q(n)<\Phi_q(n)$ and unique minimizer, Theorem 3 says no $D$ attains $L_q(n)$ (while $\Phi_q(n)$ is attained at $D=D_{q-1}$ by the shifted family in the non-strict cases $L_q=\Phi_q$; see `results/proof-patterns-2.md` Theorem 6.1). The only possible codimension of an attainment for a unique minimizer is $D_{k^*}=H_{k^*}-n$ by Theorem 2.

---

## 5. Conjecture L inside the codimension strata

Conjecture L states $F(S)=W_0-\rho+nL_p\ge L_q(n)$ for every numerical semigroup of depth $q\ge4$ with $n=|P\cap L|$. Our results give:
1. For concentrated profiles, $F\ge L_q(n)$ is `results/homology-resolutions-3.md` Theorem 4.1; Theorem 1 strengthens it to the $D$-stratified bound $F\ge L_q^{\rm tail}(q,n,D)\ge\max(L_q(n),F_{\rm band}(q,n,D))$, strictly stronger in codimension strata (Remark 1.1, Corollary 4.3).
2. For $n=2$ arbitrary profiles, Conjecture L is proved in the stronger form $F\ge\Phi_q(2)\ge L_q(2)$ in `results/proof-patterns-2.md` Theorem A; our Corollary 4.4 gives the complementary exact concentrated stratification.
3. For $n\ge3$ and strict $L_q<\Phi_q$: Conjecture L predicts $F\ge L_q(n)$; for concentrated profiles our Theorem 3 improves this to $F\ge L_q(n)+1$ whenever the minimizer is unique (and always for $n=3$, Corollary 3.3). No general-profile proof of Conjecture L in the strict range was obtained here; exact tests on our enumerated samples (`verify.py`, 200 concentrated $n=2$ semigroups) found no violation.

---

## 6. Ledger: proved, checked, refuted, open

**Proved (complete proofs in this report).**
- Theorem 1: $F\ge L_q^{\rm tail}(q,n,D)\ge\max(L_q(n),F_{\rm band}(q,n,D))$ for concentrated profiles, with the lower convex-envelope definition (1.1); equality at $D_k$ precisely for hull points, and a counterexample to interpolation of non-hull knots at $(q,n,k)=(8,2,2)$.
- Theorem 2: equality $F=L_q(n)$ forces $D\in\mathrm{conv}\{D_k:k\in K^*\}$; if unique, $D=D_{k^*}$ and $\lambda=\lambda^{k^*}$.
- Lemma 2.2: scalar obstruction; $\lambda^k$ unrealizable for $\lfloor q/2\rfloor+2\le k\le q-2$.
- Lemma 3.1–3.2: small-$k$ bound $F_k>\Phi_q$; minimizers satisfy $3k^*\ge2q+2$ for all strict $(q,n)$, $q\ge8$, $2\le n\le q-1$.
- Theorem 3 + Corollary 3.3: non-attainment of $L_q(n)$ and $F\ge L_q(n)+1$ for concentrated profiles for all strict $q\ge8$, $3\le n\le q-1$ with unique minimizer (all $n=3$; ties only $(16,4)$ in checked range).
- Theorem 4 + Lemma 4.2 + Corollaries 4.3–4.4: exact concentrated $n=2$ $D$-stratified minimum (4.1), explicit attaining Apéry families, comparison chain $F_{\rm band}\le L_q^{\rm tail}\le F_{\rm conc}$ and $f\le F_{\rm conc}$, exact attainment classification of $L_q(2)$.
- Lemma 4.1: floor-sum identity.

**Exact finite checks (`verify.py`, `certificate.json`).**
- 693 closed-form $F_k$ checks plus 1,517 boundary-inequality checks for Lemma 3.1 ($m\le40$, $3\le n\le2m-1$); 3,127 $L_q^{\rm tail}$ dominance checks, 100,235 hull-interpolation checks, and 308 equality / 317 strict knot checks ($5\le q\le16$, $2\le n\le\min(q,6)$); explicit non-hull knot counterexample $(q,n,k)=(8,2,2)$ with $L^{\rm tail}=52/5<16=F_k$; corrected strict chain example $(q,D)=(7,1)$: $5<17/2<13$.
- 11,045 minimizer values $3k^*\ge2q+2$ for all strict pairs $8\le q\le150$, $2\le n<q$; 11,009 strict pairs; ties list.
- 19,686 exact checks $\rho_S<1$ for $8\le q\le200$, $2\le n\le q-1$, plus finite $n\ge4$, $q\le19$ cases recorded.
- 155 exact Fourier–Motzkin infeasibility checks ($8\le q\le30$) and 9,505 analytic contradiction rows ($8\le q\le200$).
- 63 explicit Apéry-family reconstructions ($4\le q\le12$, every $R$); 33 rational-grid optimizations ($4\le q\le9$); 200 small concentrated $n=2$ semigroups; 777 comparison cells ($4\le q\le40$).
- Tie scans: 44,829 $n=3$ tie-equation checks; $\rho_s=1$ scan for $3\le n\le q-1$, $q\le200$; extended fixed-$n$ scans $n=4$ to $q=3000$, $n=5,6,7$ to $q=1200$: only $(16,4,3)$.
- $n=2$ attainment sets $q\le100$; minimum over $D$ equal to $4-q$ for $q\le200$.

**Refuted/nuanced.**
- $F_{\rm band}$ is not the exact realizable minimum even for concentrated profiles: strict chains $F_{\rm band}<L_q^{\rm tail}<F_{\rm conc}$ occur (e.g. $q=8,D=1$: $6<10<16$). The tail-constant band relaxation is exact as a convex relaxation but not realizable at small/generic $D$.
- The naive expectation that $L_q(n)$ is attained in all non-strict pairs with unique minimizer is false; the only attainments by concentrated profiles for $q\ge8$ in the strict range are none, while $L_q=\Phi_q$ cases are attained by shifted families at $D=D_{q-1}$.
- Small-$k$ values exceed $\Phi_q$ (so no minimizer below the middle range), proved in Lemma 3.1 (this also explains m1's checked range).

**Still open.**
- General classification of tie cells ($\rho_s=1$): only $(16,4)$ known; whether $n\ge4$ has finitely many or further ties is open. A general exclusion of convex-combination arrays $\lambda=(1-t)\lambda^k+t\lambda^{k-1}$ is not proved here (it would settle non-attainment of $L_q(n)$ for all strict cells, since ties are the only remaining case).
- Exact realizable $D$-stratified minimum for $n\ge3$ (we have the lower bound $L_q^{\rm tail}$ and the non-attainment results at the global minimum); the first $D$ attaining $L_q(n)$ for $n\ge3$ in the strict range is empty under unique minimizers, but ties/mixtures remain.
- Conjecture L for general (non-concentrated) profiles outside $n=2$ and the already proved pairs/strata; no counterexample found.
- Ties/mechanical realizability beyond the $(16,4)$ argument.

---

## 7. Files

- `report.md` — this report.
- `verify.py` — exact verifier (Python `int` / `Fraction` only); writes `certificate.json`.
- `certificate.json` — exact certificate data.
- `run.sh` — single-command reproduction.
- Auxiliary discovery scripts (`explore*.py`, `test_construct.py`, `tiescan.py`, `n2conc.py`) are kept in the directory but are not needed for reproduction; `run.sh` runs only `verify.py`.
