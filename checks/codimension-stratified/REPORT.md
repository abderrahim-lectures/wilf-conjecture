# Codimension-stratified bounds II: gluing, structured classes, all-depth $n=2$ near-attainment, equality strata, realizability and next layers

**Date.** 2026-12-22.
**Continuation.** `results/structured-d.md` (kept unchanged). **Swarm.** `smxy1odnb`
(8 members, model `deepseek/deepseek-v4.1-flash`, max reasoning, 120 model calls,
360 min). **Status.** Coordinator report integrating the accepted submissions
(m7 = gluing bound, m2 = structured classes, m8 = all-$q$ near-attainment and
$W_0$ minima, m6 = equality/defect-one strata; further accepted submissions are
listed in the relevant sections and in the verification table) and the
coordinator re-verifications. The papers named in the task template
(`wilf-codimension-stratified.tex`, `wilf-band-calculus.tex`,
`wilf-strict-band-sparse.tex`, `wilf-topheavy-boundary.tex`) are absent from
this snapshot; the authoritative record is `results/structured-d.md`, the
reports in `results/`, the sources and this report.

**Arithmetic.** Every assertion below is either proved analytically from the
definitions or checked in exact Python `int` / `fractions.Fraction` arithmetic,
C++ integers, or Lean 4 where stated. No floating point occurs in any
certificate assertion. No file under `paper/` and no earlier report was
modified.

**Single reproduction command** (from the repository root):

```bash
bash research/structured-d-2/run_all.sh
```

It runs the coordinator verifiers (`verify_coordinator2.py`,
`verify_n3_witnesses.py`, `verify_m6_coordinator.py`) and every accepted member
verifier (copies under `research/structured-d-2/m*/`), writes logs to
`results/verification/structured-d-2-*.out`, and prints
`STRUCTURED-D-2 PACKAGE: ALL EXACT CHECKS PASSED`.

---

## 1. Headlines

1. **Sharp gluing bound and codimension corollary (m7).** For every proper
   gluing $S=k_1S_1+k_2S_2$ of numerical semigroups $S_i\ne\mathbb N$
   ($k_1,k_2\ge2$ coprime, $k_1\in S_2\setminus\{0\}$, $k_2\in S_1\setminus\{0\}$)
   with $W(S_i)\ge0$,
   $$W(S)\ \ge\ m(S)+2, \tag{1.1}$$
   sharp at $S=\langle4,6,9\rangle=2\langle2,3\rangle+3\langle2,3\rangle$
   ($W=6=m+2$). Consequently $n=e$, $p_q=0$, $W_0=W$ and
   $F(S)=W-\rho+eL_p\ge3>1\ge B_q(n)+1,L_q(n)+1$: no proper gluing of Wilf
   semigroups attains $B_q(n),B_q(n)+1,L_q(n)$ or $L_q(n)+1$. Contrapositive:
   a proper gluing with $W<m+2$ has a component with $W<0$.
2. **Structured classes: pseudo-symmetric $n=2$ and symmetric $D=1$ (m2).**
   (a) A pseudo-symmetric semigroup of depth $q\ge4$ with $n=|P\cap L|=2$
   has $m=3$ and is exactly one of the two Kunz vectors
   $k=(0,(q+1)/2,q)$ ($q$ odd) or $k=(0,q,q/2)$ ($q$ even), with $e=3$,
   $D=0$, $p_q=1$, $W_0=q-1$, $F=2(q-1)>0$; none attains
   $B_q(2),B_q(2)+1,L_q(2),L_q(2)+1$. The depth hypothesis is necessary
   ($k=(0,1,2,1)$ at $q=2$ has $m=4,n=2,D=1,F=0$).
   (b) For every $q\ge4$ and $n\ge2$ there is a symmetric semigroup of depth
   $q$ with $D=1$ and $|P\cap L|=n$ (families $\mathsf E$ for even $q$,
   $\mathsf O$ for odd $q$, multiplicity $m=n+1$); every such semigroup has
   $m=n+1$, $J=q$, $F=n(n-1)(q-1)-q$ and $W_0=W=(n-2)c/2$ (the AMED
   minimum, never extremal for $B_q$ or $L_q$).
3. **All-depth $n=2$ near-attainment and exact $W_0$ minima (m8).** With
   $f(q,D)=2\lceil q/(D+1)\rceil-D-3+\gcd(q,D+1)$,
   $B_q(2)=-\lfloor(q-3)^2/4\rfloor$, $L_q(2)=-\lfloor(q-2)^2/8\rfloor$:
   (a) $f(q,D)\ge4-q$, with equality iff $D=q-2$ or $(q,D)=(4,3)$.
   (b) The complete $k\in\{0,1\}$ near-attainment tables hold for **all**
   $q\ge4$ (not only $q\le120$):
   $f=B_q(2)$ iff $(q,D)\in\{(4,2),(4,3),(5,3),(6,4)\}$;
   $f=B_q(2)+1$ iff $\{(5,2),(5,4),(7,5)\}$;
   $f=L_q(2)$ iff $\{(4,2),(4,3),(5,3),(6,4),(7,5),(8,6)\}$;
   $f=L_q(2)+1$ iff $\{(5,2),(5,4),(7,4),(9,7)\}$.
   In particular no further solution exists for $q>120$ (or $q>7$ for
   $B/B+1$, $q>9$ for $L/L+1$). (c) For every fixed $k\ge0$ the solution
   set of $f=B_q(2)+k$ or $f=L_q(2)+k$ lies below the exact threshold
   $Q_B(k)=\min\{q\ge4:4-q-B_q(2)>k\}$ (resp. $Q_L(k)$), and complete tables
   for $0\le k\le30$ are saved (maximal hit depth $q=21$).
   (d) For $n=2$ and $q\ge4$: $\min W_0=2$ when $D=0$ (attained by
   $X=\{0,3q-2,3q+2\}$), and $\min W_0=0$ for every $1\le D\le q-1$
   (attained by an explicit Apéry-chain family for every $(q,D)$).
4. **Equality and defect-one classification in the strata (m6).** For
   $n=|P\cap L|=2$ and $D\ge1$, putting $R=D+1$ and $g=\gcd(q,R)$,
   $$W(S)\ \ge\ p_q\,\tau_{\min}(q,R)+\rho-R+g,\qquad
   \tau_{\min}(q,R)=\frac{q(R-1)-R+g}{2}. \tag{1.2}$$
   Hence $e=2\Rightarrow W=0$; $e\ge3\Rightarrow W\ge1$; and
   $W=1\iff S\in\{\langle4,5,11\rangle,\langle4,7,13\rangle\}$.
   Moreover $W=0\iff S=T_{m,q}$ ($m\ge2,q\ge1$) and
   $W=1\iff S=T'_{m,q}$ ($m\ge3,q\ge2$) in $D=0$; for $n\le2$,
   $W=0$ iff $S$ is two-generated or $T_{m,q}$, and $W=1$ iff
   $S\in\{\langle4,5,11\rangle,\langle4,7,13\rangle\}$ or $S=T'_{m,q}$;
   and at $q=2$, $W=1$ iff $S=T'_{m,2}$ or $S=\langle4,5,11\rangle$.
5. **Realizability gap and the $D$-stratified concentrated band bound (m1).**
   For concentrated profiles the normalized band array is tail-constant,
   $F\ge L_q^{\rm tail}(q,n,D)\ge\max(L_q(n),F_{\rm band}(q,n,D))$, where
   $L_q^{\rm tail}$ is the lower convex envelope of the knots
   $(D_k,F_k(q,n))$; equality at a knot holds exactly at hull points (not at
   every $D_k$). Equality $F=L_q(n)$ forces
   $D\in\mathrm{conv}\{D_k:k\in K^*\}$; for unique minimizers $D=D_{k^*}$.
   A scalar obstruction excludes the Boolean array $\lambda^k$ for
   $\lfloor q/2\rfloor+2\le k\le q-2$, so for $q\ge8$, $3\le n\le q-1$
   with $L_q(n)<\Phi_q(n)$ and unique minimizer (all $n=3$) no concentrated
   semigroup attains $L_q(n)$ and $F\ge L_q(n)+1$. For concentrated $n=2$
   the exact realizable $D$-stratified minimum is
   $$F_{\rm conc}(q,D)=\begin{cases}
   q(R+1)-2R^2,&2R\le q+1,\\
   q-2R+1+\gcd(q-R,R-1),&2R>q+1,\end{cases}\qquad R=D+1, \tag{1.3}$$
   attained for all $(q,D)$; the minimum over $D$ is $4-q$, and $L_q(2)$ is
   attained exactly at $D\in\{2,3\}$ ($q=4$), $D=q-2$ ($5\le q\le8$), and
   never for $q\ge9$.
6. **Next codimension layers (m3).** [See Section 3.6.]
7. **Applications and sharpened level-gap (m5).** [See Section 3.7.]
8. **Audit and Lean certification (m4).** [See Section 3.8.]
