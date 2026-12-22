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
6. **Next codimension layers $n=3$, $D=4,5,6,7$ (m3).** The exact minima $E_D(q)=\min\mathcal E$ are determined for all $q\ge4$: $E_4(q)=3\lfloor q/6\rfloor+\mathbf1_{q\bmod6\in\{3,4,5\}}$, $E_5(4..11)=(2,3,3,5,6,6,7,9)$ and $E_5(q)=q-3$ for $q\ge12$, $E_6(q)=q+f_6(q\bmod12)$ with $f_6=(-1,-1,-2,-2,-1,-2,-1,-2,-2,-1,-1,-2)$, $E_7(q)=3\lfloor q/3\rfloor$; all attained. Hence $F_{\min}(q,3,D)=6(q-1)-qD+3E_D(q)$ (at $q=4$: $5,4,3,-1$), and all 16 universal-poset misses are determined globally (strict in 15, equality only at $(5,3,4)$).
7. **Sharpened level-gap and completion range (m5 statement; coordinator proof).** For $q\ge4$, $n\ge2$, $D\ge2$, if $s+E=q-3$ then $E=0$ and $D\le\max(3,n-1)$; hence if $D>\max(3,n-1)$ then $s+E\ge q-2$ and $W\ge n(n+q-3)-qD+\rho+p_q\tau$, so $W\ge0$ whenever $qD\le n(n+q-3)+\rho+p_q\tau$. (m5's run ended before its report; the statement was checked by its verifier on 59,119 semigroups and 829 random samples; the proof is supplied in Section 3.7.)
8. **Audit and Lean certification (m4).** A clean-room exact audit checks 180,985 semigroups, 5,081 distinct dual certificates, explicit witnesses and structured classes, and records two documentation errata in `results/structured-d.md` (E1: at $n=2$, $a_s/B_s=2s-4-q$; E2: 5,081 distinct triples vs 5,107 check calls). A Lean 4 development (`StructuredDArithmetic.lean`, standard axioms only, no `sorry`/`admit`/`native_decide`) proves the closed forms $B_q(2)=-\lfloor(q-3)^2/4\rfloor$, $L_q(2)=-\lfloor(q-2)^2/8\rfloor$ and the complete all-$q$ near-attainment classification.

---

## 2. Recalled results with locations

We use the notation of `results/structured-d.md` §2 and `results/proof-patterns.md` §2.1: $m$ multiplicity, $c$ conductor, $q=\lceil c/m\rceil\ge4$, $\rho=qm-c$, levels $I_j=[jm-\rho,(j+1)m-\rho)$, $P$ primitive set, $e=|P|$, $L=S\cap[0,c)$, $n=|P\cap L|$, $p_j=|P\cap I_j|$, $L_p=\sum_{j=1}^{q-1}(j-1)p_j$, $X=\operatorname{Ap}(S,m)$, $\alpha_0=1$, $\alpha_j=|X\cap I_j|$ ($j<q$), $\alpha_q=|X_q\setminus P|$, $d_q=m-p_q$, $B=P\cap L\setminus\{m\}$, $\beta_{j,r}$ minimal $B$-length $r$, $b_j=\sum_{r\ge2}\beta_{j,r}$, $D=m-e=\sum_{j\ge2}b_j$, $J=\sum_{j=2}^q j b_j$, $E=qD-J\ge0$, $\tau=|L|-q$, $W_0=n|L|-qd_q+\rho$, $W=e|L|-c=W_0+p_q\tau$, $F=W_0-\rho+nL_p$. The exact identities of `results/structured-d.md` Theorem 3.1:
$$F=n(n-1)(q-1)+q(n-1)D-nJ=n(n-1)(q-1)-qD+nE,\qquad
|L|=1+(q-1)n-L_p+E, \tag{2.1}$$
$$\tau=(q-1)(n-1)-L_p+E,\qquad W_0=n\tau-qD+\rho,\qquad W=e\tau-qD+\rho. \tag{2.2}$$
Also:
* Band numbers $B_r=\binom{n+r-2}{r}$, $H_k=\binom{n+k-1}{k}$, $D_k=H_k-n$, $B_q^{(k)}(n)=(q-k)(n^2-H_k)$, $B_q(n)=\min_kB_q^{(k)}(n)$, $L_q(n)=\min_kF_k(q,n)$ with $F_k$ the piecewise closed form of `results/homology-resolutions-3.md` Theorem 4.1, $\Phi_q(n)=n^2-\binom{n+q-2}{q-1}$, $F_{\rm band}(q,n,D)$ the piecewise-linear interpolation of the points $(D_k,B_q^{(k)})$ (`results/structured-d.md` Theorem 3.2).
* Exact $n=2$ stratum: $1\le D\le q-1$ and $F\ge f(q,D)=2\lceil q/(D+1)\rceil-D-3+\gcd(q,D+1)$ (`results/structured-d.md` Theorem 3.4); closed forms $B_q(2)=-\lfloor(q-3)^2/4\rfloor$, $L_q(2)=-\lfloor(q-2)^2/8\rfloor$.
* Structured classes: symmetric semigroups satisfy $|L|=c/2$, $X\cap I_q=\{\max X\}$, $p_q=0$, $e=n$, $W_0=W=(n-2)c/2$; pseudo-symmetric ones satisfy $|L|=(c-1)/2$, $X\cap I_q=\{\max X\}$, $p_q\le1$, $e\le n+1$ (`results/structured-d.md` Theorems 3.7–3.8; the characterizations $g=(F+2)/2$ and $|L|=(c-1)/2$ are standard, `books/numerical-semigroups-and-applications-2016.txt` Corollary 6 and Proposition 14).
* $n=2$ stability: $W_0\ge0$ for all $n=2$ semigroups and the equality classification (`results/wilf-completion.md` Theorem 2.1).
* $S_k=\langle5k,\dots,5k+4\rangle$ obstruction to $D$-only band bounds (`results/structured-d.md` Proposition 3.12).
* The record frontier (for Section 3.7): every minimal-depth counterexample has $|L|\ge(21,32,36,37,42,45,49)$ at $q=(4,5,6,7,8,9,10)$ (combining `results/graph-type-2.md` $|L|\le20$, `results/topheavy-beyond-4.md` $q=7..10$ and $(6,35)$ exclusion, and the completion layers); $(5,32)$ is open.

---

## 3. Proved statements

### 3.1 Sharp gluing bound and codimension corollary (m7)

**Theorem 3.1 (m7).** Let $S=k_1S_1+k_2S_2$ be a proper gluing of numerical semigroups $S_1,S_2\ne\mathbb N$: $k_1,k_2\ge2$, $\gcd(k_1,k_2)=1$, $k_1\in S_2\setminus\{0\}$, $k_2\in S_1\setminus\{0\}$. If $W(S_i)\ge0$ for $i=1,2$, then
$$W(S)\ \ge\ m(S)+2. \tag{3.1}$$
Equality holds at $S=\langle4,6,9\rangle=2\langle2,3\rangle+3\langle2,3\rangle$ ($m=4,c=12,|L|=6,e=3,W=6$). Consequently $n(S)=e(S)$, $p_q(S)=0$, $W_0(S)=W(S)$, and
$$F(S)=W(S)-\rho(S)+e(S)L_p(S)\ \ge\ 3, \tag{3.2}$$
so $F(S)>B_q(n)+1$ and $F(S)>L_q(n)+1$: no proper gluing of Wilf semigroups attains any of $B_q(n),B_q(n)+1,L_q(n),L_q(n)+1$.

*Proof.* We use the gluing identities (`results/wilf-completion.md` §2f; `results/structured-d.md` Proposition 3.3b):
$$c(S)=k_1c_1+k_2c_2+2A,\quad |L(S)|=k_1|L_1|+k_2|L_2|+A,\quad e=e_1+e_2-\delta,$$
where $A=(k_1-1)(k_2-1)/2\in\mathbb Z$, $\delta\in\{0,1\}$, $m=\min(k_1m_1,k_2m_2)$, $m_1\le k_2,m_2\le k_1$, $e_i\ge2$, and
$$W(S)=k_1W_1+k_2W_2+k_1(e-e_1)|L_1|+k_2(e-e_2)|L_2|+(e-2)A. \tag{3.3}$$
Since $e-e_i=e_{3-i}-\delta\ge1$ and $|L_i|\ge1$, (3.3) gives $W\ge k_1+k_2+(e-2)A$.
If $e\ge4$, then $(e-2)A\ge2A=(k_1-1)(k_2-1)$, so $W\ge k_1k_2+1$; if $m<k_1k_2$ this is $\ge m+2$. If $m=k_1k_2$, then $m_i=k_{3-i}$ so $k_2\in P(S_1)$ and $k_1\in P(S_2)$, hence $\delta=1$, $e=e_1+e_2-1$. Setting $r=e_1-1\ge1$, $s=e_2-1\ge1$ (so $r+s=e-1\ge3$) and assuming $k_1\le k_2$:
$$W\ge k_1s+k_2r+(r+s-1)A=(k_1+A)(r+s)+(k_2-k_1)r-A
\ge 3(k_1+A)+(k_2-k_1)-A=2k_1+k_2+2A=k_1k_2+k_1+1\ge m+3.$$
If $e=3$, then $e_1=e_2=2$ and $\delta=1$, so $S_i=\langle m_i,b_i\rangle$ are two-generated; then $|L_i|=c_i/2=(m_i-1)(b_i-1)/2$, $W_i=0$, and $|L_i|\ge m_i(m_i-1)/2\ge m_i/2$. Thus $W=k_1|L_1|+k_2|L_2|+A\ge (a+b)/2+A$ with $a=k_1m_1$, $b=k_2m_2$, $m=\min(a,b)$. If $A\ge2$, WLOG $a\le b$ gives $W\ge a+2=m+2$. If $A=1$, then $\{k_1,k_2\}=\{2,3\}$: for $(2,3)$, $m_1\le3,m_2=2$; $m_1=2$ gives $W\ge(4+6)/2+1=6=m+2$, while $m_1=3$ gives $W\ge2\cdot3+3\cdot1+1=10\ge8=m+2$; the case $(3,2)$ similarly forces $(m_1,m_2)=(2,3)$ and $W\ge3\cdot1+2\cdot3+1=10\ge8=m+2$. Sharpness and (3.2) follow from $n=e$, $p_q=0$, $W_0=W$ (`results/graph-type-4.md` Theorem 3.3), $0\le\rho\le m-1$, and $B_q(n)\le0$, $L_q(n)\le0$ (the $k=q$ term vanishes). $\square$

### 3.2 All-depth $n=2$ near-attainment and exact $W_0$ minima (m8)

**Lemma 3.2 (m8).** For $q\ge4$ and $1\le D\le q-1$, $f(q,D)\ge4-q$, with equality iff $D=q-2$ or $(q,D)=(4,3)$.

*Proof.* Put $d=D+1\in[2,q]$; then $f(q,D)-(4-q)=2\lceil q/d\rceil+(q-d)-6+\gcd(q,d)$. If $d\le q-2$, then $q-d\ge2$, $\lceil q/d\rceil\ge2$, $\gcd\ge1$, so the RHS is $\ge1$. If $d=q-1$, the expression is $4+1-6+1=0$. If $d=q$, it is $2+0-6+q=q-4$, which is $0$ iff $q=4$. $\square$

**Theorem 3.3 (m8).** Let $n=2$, $q\ge4$, $1\le D\le q-1$. Put
$$g_B(q):=4-q-B_q(2)=4-q+\Big\lfloor\frac{(q-3)^2}{4}\Big\rfloor,\qquad
g_L(q):=4-q-L_q(2)=4-q+\Big\lfloor\frac{(q-2)^2}{8}\Big\rfloor.$$
1. $g_L$ is strictly increasing for $q\ge10$ (with $g_L(9)=1,g_L(10)=2$); $g_B$ is strictly increasing for $q\ge7$ (with $g_B(7)=1,g_B(8)=2$). Hence $f(q,D)\ge B_q(2)+2$ for $q\ge8$ and $f(q,D)\ge L_q(2)+2$ for $q\ge10$; in particular no further solution of either near-attainment equality exists for $q>120$ (indeed none beyond $q=7$ for $B/B+1$ and $q=9$ for $L/L+1$).
2. For all $q\ge4$ and $1\le D\le q-1$, the complete $k=0,1$ lists are exactly those of Headline 3(b). For every fixed $k\ge0$, with $Q_B(k)=\min\{q\ge4:g_B(q)>k\}$ and $Q_L(k)=\min\{q\ge4:g_L(q)>k\}$, one has $f(q,D)>B_q(2)+k$ for $q\ge Q_B(k)$ and $f(q,D)>L_q(2)+k$ for $q\ge Q_L(k)$; the exact hit sets for $0\le k\le30$ are saved in `research/structured-d-2/m8/certificate.json` (maximal hit depth $q=21$).
3. For $n=2$ and $q\ge4$: $\min W_0=2$ when $D=0$, attained by $X=\{0,3q-2,3q+2\}$ ($m=3,\rho=0$); and $\min W_0=0$ for every $1\le D\le q-1$, attained for every $(q,D)$ by an explicit Apéry-chain family.

*Proof.* (1) For $q\ge10$ with $m=q-2\ge8$,
$g_L(q+1)-g_L(q)=-1+\lfloor(m+1)^2/8\rfloor-\lfloor m^2/8\rfloor\ge-1+\lfloor(2m+1)/8\rfloor\ge1$; similarly for $g_B$ with $m=q-3\ge4$ modulo $4$. The initial values are direct. Then apply Lemma 3.2.

(2) For $q\ge Q_B(k)$ we have $4-q>B_q(2)+k$, and $f\ge4-q$, so no hit; similarly for $L$ (using $g_B\ge g_L$, i.e. $B_q(2)\le L_q(2)$). The finite ranges $q<Q_B(k),Q_L(k)$ are checked exactly in the verifier; for $k=0,1$ this gives the displayed tables.

(3) If $D=0$, then $e=m$ and all nonzero Apéry elements are primitive. With $n=2$, exactly one nonzero Apéry element $u$ lies below $c$ (level $j\in[1,q-1]$), and the other $m-2$ lie in $I_q$; hence $p_q=m-2$, $d_q=2$, $|L|=q+(q-j)=2q-j$, and $W_0=2(2q-j)-2q+\rho=2q-2j+\rho\ge2$. The set $X=\{0,3q-2,3q+2\}$ (residues $0,1,2$) has $c=3q$, $\rho=0$, and is closed since $2(3q-2)>3q+2$ for $q\ge3$, with all nonzero elements primitive; it attains $W_0=2$.
For $D\ge1$, $W_0\ge0$ is `results/wilf-completion.md` Theorem 2.1. For the construction write $u_0:=D+1\in[2,q]$, $B:=q-u_0+1$, and build $m,a,\rho$ and $X=\{rx:0\le r\le u_0\}=\{0,x,\dots,u_0x\}$ plus lifts $c+((s-c)\bmod m)$ for the unused residues, $c=qm-\rho$. One ensures $d:=m/\gcd(m,a)>u_0$, $b_{u_0}=q-u_0$, $u_0x\in I_q$, and either condition (i) $\rho=0$, $R_r+R_{u_0-r}=R_{u_0}$ for all $r$ (where $R_r=(ra+\rho)\bmod m$), or (ii) $R_{u_0}=m-1$ and $\{0,\dots,\rho-1\}\subseteq\{R_1,\dots,R_{u_0-1}\}$. Then the Apéry-chain lemma and the equality classification of `results/wilf-completion.md` Theorem 2.1 give $W_0=0$. Set $g=\gcd(q+1,u_0)$:
* Case A ($g=1$): take $\rho=0$, $b=q-u_0$, and $\alpha=(b+\theta)/u_0$ with rational $\theta\in(M,1)$, where $M=\max_r\min\{(u_0-s_r)/r,s_r/(u_0-r)\}<1$ and $s_r=rb\bmod u_0$; choosing $\theta$ with prime denominator $>u_0$ gives reduced denominator $d>u_0$. Then $\lfloor ra/m\rfloor+\lfloor(u_0-r)a/m\rfloor=b$ and $\lfloor u_0a/m\rfloor=b$, which is (i).
* Case B ($g\ge2$): choose $m>u_0g$ with $mB\equiv g\pmod{u_0}$ and $\gcd(m,g)=1$, put $\rho=g-1$, $a=(mB-g)/u_0$. Then $u_0a+\rho=mB-1$, so $b_{u_0}=B-1=q-u_0$, $R_{u_0}=m-1$; for $r_t=(u_0/g)(g-1-t)$ ($0\le t\le g-2$) one gets $R_{r_t}=t$, giving (ii). In both cases $d>u_0$, the residues $0,x,\dots,u_0x$ are distinct, the set is closed, its maximum is $c+m-1$, its only decomposable nonzero elements are $2x,\dots,u_0x$, and $n=2$. Thus $D=u_0-1$ and $W_0=0$. $\square$

### 3.3 Structured classes: pseudo-symmetric $n=2$ and symmetric $D=1$ (m2)

**Theorem 3.4 (m2).** (a) Let $S$ be pseudo-symmetric of depth $q\ge4$ with $n=|P\cap L|=2$. Then $m=3$, $D=0$, $p_q=1$, $e=3$, and the Kunz vector is exactly $k=(0,(q+1)/2,q)$ for $q$ odd or $k=(0,q,q/2)$ for $q$ even; all have $c=3q,\rho=0,W_0=q-1,F=2(q-1),W=3(q-1)/2$ (odd $q$) or $c=3q-1,\rho=1,W=(3q-4)/2$ (even $q$). No pseudo-symmetric $n=2$ semigroup attains $B_q(2),B_q(2)+1,L_q(2),L_q(2)+1$. At $q=2$ the vector $k=(0,1,2,1)$ is the exception ($m=4,n=2,D=1,F=0$).
(b) For every $q\ge4$ and $n\ge2$ there exists a symmetric numerical semigroup of depth $q$ with $D=1$ and $|P\cap L|=n$; every such semigroup has $m=n+1$, $e=n$, $p_q=0$, $J=q$, $F=n(n-1)(q-1)-q$ and $W_0=W=(n-2)c/2$. Explicit families ($m=n+1$): $\mathsf E$ for $q=2a\ge4$: $k=(0,a^{m-2},2a)$; $\mathsf O$ for $q=2a+1\ge5$: $k=(0,2a+1,a^{m-2})$.

*Proof.* (a) By `results/structured-d.md` Theorem 3.8, pseudo-symmetric $q\ge4$ with $n=2$ forces $p_q=1$, $e=3$, $D=m-3$, and $B=\{u\}$ is a singleton. The decomposable nonzero Apéry elements are exactly $2u,\dots,Ru$ where $R=m-2$; hence $X=\{0,u,\dots,(m-2)u\}\cup\{v\}$ with $v=c+m-1$, and $ku<c$ for $k\le m-2$.
If $m\ge4$, let $b=u\bmod m$. The residues $kb$ ($1\le k\le m-2$) are distinct and nonzero: $kb\equiv0$ gives $ku-m\in S$ contradicting $ku\in X$, and $k'b\equiv kb$ gives $k'u-m\in S$. Hence $d=\gcd(b,m)$ satisfies $m-2\le m/d-1$, forcing $d=1$, and $v\equiv-b\pmod m$. For $x=ku$ with $ku\ne G/2+m$ ($G=c-1$, at most one exceptional $k$, and $m-2\ge2$), pseudo-symmetry gives $v-x=G-(x-m)\in S$; Apéry minimality gives $v-x=w_j\in X$, say $k'u$. Modulo $m$, $k'b\equiv-b-kb=-(k+1)b\equiv(m-k-1)b$, so $k'=m-k-1$ and $v=(m-1)u$, contradicting $v\in P$ for $m\ge4$. Thus $m=3$. Then $D=0$, $X=\{0,w_1,w_2\}$, and writing $u< c$ the other element for $P\cap L=\{3,u\}$, the exceptional value is $u-3=G/2=(c-1)/2$; the two residue cases $u=w_1$ and $u=w_2$ yield $k=(0,(q+1)/2,q)$ (odd $q$) and $k=(0,q,q/2)$ (even $q$). The Kunz inequalities $2k_1>k_2$, $2k_2+1>k_1$ are strict, and direct computation gives the invariants; $|L|=(c-1)/2$ with $c-1$ even is equivalent to pseudo-symmetry (`books/numerical-semigroups-and-applications-2016.txt` Corollary 6).
(b) If $S$ is symmetric of depth $q\ge4$ with $D=1$, then `results/structured-d.md` Theorem 3.7 gives $m=n+1$, $e=n$, $p_q=0$, $X\cap I_q=\{\max X\}$, and the unique decomposable Apéry element is $\max X$ at level $q$, so $J=q$ and $F=n(n-1)(q-1)+q(n-1)-nq=n(n-1)(q-1)-q$. For the families, check the Kunz inequalities directly: for $\mathsf E$ ($q=2a$, $a\ge2$, $m=n+1\ge3$), $k_i=a$ for $1\le i\le m-2$ and $k_{m-1}=2a$; the only tight index is $m-1$ (from $i+j=m-1$), so $D=1$, and the Apéry pairing $w_i+w_{m-1-i}=w_{m-1}$ shows symmetry; the invariants follow. For $\mathsf O$ ($q=2a+1$, $a\ge2$), $k_1=2a+1$, $k_i=a$ for $2\le i\le m-1$, the only tight index is $1$ (from $i+j=m+1$), and $w_i+w_{m+1-i}=w_1$; direct evaluation gives $c=2am+2$, $\rho=m-2$, $|L|=am+1=c/2$, $W_0=W=(n-2)c/2$, and $F=n(n-1)(q-1)-q$. $\square$

### 3.4 Equality and defect-one strata (m6)

**Theorem 3.5 (m6).** (a) Let $n=|P\cap L|=2$ and $D=m-e\ge1$; put $R:=D+1$, $g:=\gcd(q,R)$ and
$$\tau_{\min}(q,R):=\frac{q(R-1)-R+g}{2}=Rq-\sum_{r=1}^R\Big\lceil\frac{rq}{R}\Big\rceil.$$
Then
$$W(S)\ \ge\ p_q\,\tau_{\min}(q,R)+\rho-R+g. \tag{3.4}$$
Hence $e=2\Rightarrow W=0$ (two-generated); $e\ge3\Rightarrow W\ge1$; and
$W=1\iff S\in\{\langle4,5,11\rangle,\langle4,7,13\rangle\}$.
(b) If $D=0$, then $W=0\iff S=T_{m,q}:=\{0,m,\dots,(q-1)m\}\cup[qm,\infty)$ ($m\ge2,q\ge1$), and $W=1\iff S=T'_{m,q}:=\{0,m,\dots,(q-1)m\}\cup[qm-1,\infty)$ ($m\ge3,q\ge2$).
(c) If $n\le2$, then $W=0$ iff $S$ is two-generated or $S=T_{m,q}$, and $W=1$ iff $S\in\{\langle4,5,11\rangle,\langle4,7,13\rangle\}$ or $S=T'_{m,q}$.
(d) If $q=2$, then $W=1$ iff $S=T'_{m,2}$ ($m\ge3$) or $S=\langle4,5,11\rangle$.

*Proof.* (a) For $n=2$ and $D\ge1$, $P\cap L=\{m,u\}$ and $X\cap[0,c+m)=\{0,u,\dots,Ru\}$ plus top lifts, with $R=D+1$; the levels $j_r=\lfloor(ru+\rho)/m\rfloor$ satisfy $1\le j_1<\dots<j_R\le q$ and, writing $u=m(1+\beta)$, $t=\rho/m$, $j_r\le\lceil rq/R\rceil$ (since $r\beta+t<\frac rR(q-R+1)+1-\frac rR=\frac{rq}R+1-r$). Hence $\tau=\sum_{r=1}^R(q-j_r)\ge\tau_{\min}(q,R)$ and $W=(2+p_q)\tau-q(R-1)+\rho\ge p_q\tau_{\min}+\rho-R+g$. If $e=2$ then $S$ is two-generated, hence symmetric with $W=0$. If $e\ge3$, then $p_q\ge1$; the cases $R\ge4$, $R=3$, $R=2$ give $W\ge1$ (for $R=2,q=3,\rho=0$ use $\tau\ge2$, since $\tau=1$ would force $(j_1,j_2)=(2,3)$ and hence $u\ge2m$ and $u<2m$). For $W=1$: $1\ge p_q\tau_{\min}+\rho-R+g\ge\Delta(R,q)+\rho$, where $\Delta=\tau_{\min}-R+g\le1$ only for $(R,q)\in\{(2,2),(2,3),(2,5),(3,4)\}$. Checking them: $(2,2)$ forces $p_q=1,\rho=0,u=5$ giving $\langle4,5,11\rangle$; $(2,3)$ forces $(p_q,\rho)=(1,1),u=7$ giving $\langle4,7,13\rangle$; $(2,5)$ and $(3,4)$ lead to the contradictory level pairs $(3,5)$ (u≥12 and u<12) and $(2,3,4)$ (u≥10 and u<10).
(b) When $D=0$, $W=m\tau+\rho$ with $m\ge2,\tau\ge0,0\le\rho<m$. So $W=0$ forces $\tau=\rho=0$; then $c=qm$, $|L|=q$ and $L$ contains $0,m,\dots,(q-1)m$, so $S=T_{m,q}$. Similarly $W=1$ forces $\tau=0,\rho=1$, hence $c=qm-1$, $|L|=q$, $L=\{0,m,\dots,(q-1)m\}$, and $m\ge3$ (otherwise $(q-1)m=c-1\in S$); so $S=T'_{m,q}$. Converse direct.
(c) Combine (a),(b) with $n=1\Rightarrow D=0$ (every decomposable nonzero Apéry element would be a sum of elements of $B=\varnothing$) and $n=0\Rightarrow q=1,S=T_{m,1}$.
(d) At $q=2$ use the parametrization of `results/structured-d.md` Theorem 3.9: $S=\{0\}\cup(m+C)\cup[m+u,\infty)$ with $2\le u\le m$, $0\in C\subseteq\{0,\dots,u-2\}$, $c=m+u$, $\rho=m-u$, $F=n(n-1)-2D$, $W=\rho+F+(m-\delta)(n-1)$ with $\delta=|(C+C)\cap[0,u)|$ and $D=\delta-n$. Since all terms are nonnegative, $W=1$ means exactly one equals $1$: (i) $(m-\delta)(n-1)=1$ gives $n=2,\delta=3,m=4,C=\{0,1\}$, i.e. $\langle4,5,11\rangle$; (ii) $\rho=1,F=0,(m-\delta)(n-1)=0$ gives $u=m-1$, $\delta=n(n+1)/2$; $n=1$ yields $T'_{m,2}$ ($m\ge3$), while $n\ge2$ forces $m=\delta$ and $C$ a Sidon set; distinct positive differences give $\binom n2\le a$ and all pair sums $<u$ give $2a\le m-2$, hence $n^2-3n+4\le0$, impossible; (iii) $\rho=0,F=1$ is impossible since $F=n(n-1)-2D$ is even. $\square$

### 3.5 Realizability gap, band-polytope extrema and concentrated $D$-strata (m1)

Let $\lambda_{r,w}=h_r^{(w)}/B_r$ be the normalized band array (`results/proof-patterns.md` Lemma 2.2). For a concentrated profile ($B\subset I_1$), exact $r$-sums have levels in $[r,2r-1]$, hence the tail-constancy $\lambda_{r,w}=\lambda_{r,w+1}$ for $w\ge r$ (`results/homology-resolutions-3.md` Lemma 1.1). Let
$$(L_q^{\rm tail}(q,n,D))_{0\le D\le D_q}:=\text{lower convex envelope of }\{(D_k,F_k(q,n)):1\le k\le q\},$$
where $F_k(q,n)$ is the closed form of `results/homology-resolutions-3.md` Theorem 4.1.

**Theorem 3.6 (m1).** (a) For every concentrated semigroup $S$ of depth $q\ge4$ with $n\ge2$ and codimension $D$,
$$F(S)\ \ge\ L_q^{\rm tail}(q,n,D)\ \ge\ \max\bigl(L_q(n),F_{\rm band}(q,n,D)\bigr). \tag{3.5}$$
Equality at a knot $D_k$ holds iff $(D_k,F_k(q,n))$ lies on the lower convex hull; in general interpolation is between consecutive hull vertices, not consecutive $(D_k,F_k)$ (e.g. at $(q,n,k)=(8,2,2)$: $D_2=1$, $F_2=16$, $L_8^{\rm tail}(8,2,1)=52/5$).
(b) If $F(S)=L_q(n)$ for a concentrated profile, then for a.e. $\theta\in[0,1]$ the threshold array $\lambda^\theta$ equals $\lambda^{k(\theta)}$ for some $k(\theta)\in K^*=\arg\min_kF_k(q,n)$; hence $D\in\mathrm{conv}\{D_k:k\in K^*\}$. If $K^*=\{k^*\}$, then $D=D_{k^*}$ and $\lambda=\lambda^{k^*}$.
(c) Realizing $\lambda=\lambda^k$ ($2\le k\le q-1$) forces the scalar system $\lceil r\delta+(r-1)\alpha\rceil=m_r(k):=\max(1,2r-q,r-q+k)$ ($2\le r\le k$) for some $\delta\in(0,1]$, $\alpha\in[0,1)$. For $\lfloor q/2\rfloor+2\le k\le q-2$ this system is infeasible.
(d) For $q\ge8$, $3\le n\le q-1$ with $L_q(n)<\Phi_q(n)$ and unique minimizer $k^*$, every concentrated semigroup satisfies $F(S)\ge L_q(n)+1$ (in particular for all $n=3$ and all $q\ge8$).
(e) For concentrated $n=2$ and every $q\ge4$, $1\le D\le q-1$, the exact minimum is (1.3), attained by explicit Apéry families; the minimum over $D$ is $4-q=\Phi_q(2)$, and $L_q(2)$ is attained by concentrated $n=2$ semigroups exactly at $D\in\{2,3\}$ for $q=4$, $D=q-2$ for $5\le q\le8$, and no $D$ for $q\ge9$.

*Proof.* (a) By layer cake $\lambda=\int_0^1\lambda^\theta d\theta$ and (0.1), $F(\lambda)=\int_0^1F(\lambda^\theta)d\theta$, $D(\lambda)=\int_0^1D(\lambda^\theta)d\theta$. A $0/1$ monotone tail-constant array has row suffix lengths $t_r$ satisfying $t_r\ge t_r^{\min}(k):=\max(1,q+2-2r,k+1-r)$ for $2\le r\le k$ (vertical monotonicity $t_r\ge t_{r+1}+1$ and tail constancy $t_r\ge W_r-r+1$), so $F(\lambda^\theta)\ge F_k(q,n)$ and $D(\lambda^\theta)=D_k$. If $g=L_q^{\rm tail}$ (convex), then $F(\lambda)\ge\int F_{k(\theta)}d\theta\ge\int g(D_{k(\theta)})d\theta\ge g(\int D_{k(\theta)}d\theta)=g(D(\lambda))$. Since $F_k\ge B_q^{(k)}$ and $F_k\ge L_q(n)$, the convex function $\max(L_q,F_{\rm band})$ lies below $F_k$ at every $D_k$, hence below $g$. Equality at a knot holds iff the point is on the lower hull.
(b) Equality $F(\lambda)=L_q$ forces equality throughout; in particular $F(\lambda^\theta)=F_{k(\theta)}$ and $k(\theta)\in K^*$ a.e.; strict increase in each $t_r$ forces $t_r=t_r^{\min}(k)$, i.e. $\lambda^\theta=\lambda^{k(\theta)}$. Integrating gives $D\in\mathrm{conv}\{D_k:k\in K^*\}$.
(c) If $\lambda=\lambda^k$, row $r\le k$ is saturated ($h_r^{(W_r)}=B_r$), so all size-$r$ multisets from $B$ are realized as minimal-length-$r$ Apéry elements; the maximum level over them is $J_r^{\max}=2r-\lceil r\delta+(r-1)\alpha\rceil$, while the band array gives $q+1-t_r^{\min}(k)$, yielding the system. For the forbidden range put $r_0=q-k+1\ge3$, $J=k-r_0=2k-q-1\ge2$; for $2\le r\le r_0$, $m_r(k)=1$ so $\gamma_r=r\delta+(r-1)\alpha\in(0,1]$, while for $r=k$, $\gamma_k\in(J,J+1]$. Then $s=\delta+\alpha>1-1/J$ and $\gamma_{r_0}=(r_0-1)s+\delta>(r_0-1)(1-1/J)\ge1$, contradiction.
(d) Write $G(s)=F_{q-s}(q,n)=n(\binom{n+s}{s}-1)-s\binom{n+q-s-1}{n-1}$; one computes $\Delta G(s)=A_s(1-\rho_s)$ with $A_s>0$ and $\rho_s$ strictly decreasing on its positive range, and $\rho_S<1$ for $S=\lfloor(q-2)/3\rfloor$. Hence minimizers satisfy $k^*\ge q-S$ and $3k^*\ge2q+2$; if $L_q<\Phi_q$ then $2\le s\le S$, so $\lfloor q/2\rfloor+2\le k^*\le q-2$. Uniqueness and (c) exclude realization, so $F\ge L_q+1$ (as $F$ is an integer). For $n=3$ the tie equation $\rho_s=1$ becomes $(q-s+1)(q-3s)=3(s+3)(s+2)$, whose discriminant $16(s+2)^2+9$ factors as $(M-4(s+2))(M+4(s+2))=9$, giving only negative $s$; so no ties occur for $n=3$.
(e) For concentrated $n=2$, $B=\{u\}$ with $u=m+z$, $1\le z\le m-\rho-1$; the decomposables are $2u,\dots,Ru$, $R=D+1$, and $j_r=r+\lfloor r t+\alpha\rfloor\le\min(q,2r-1)$ ($t=z/m,\alpha=\rho/m,t+\alpha<1$). Maximizing $J=\sum_{r=2}^Rj_r$: in Case A ($2R\le q+1$) $j_r\le2r-1$ gives $F=q(R+1)-2R^2$; in Case B ($2R>q+1$, $L=q-R$) $j_r\le r+\lceil(r-1)L/(R-1)\rceil$ for $r<R$ and $j_R\le q$, and the floor sum $\sum_{s=1}^{D-1}\lceil sL/D\rceil=((L-1)(D-1)+2D-1-g)/2$ gives $F=q-2R+1+\gcd(q-R,R-1)$. The explicit families of `research/structured-d-2/m1/report.md` Lemma 4.2 (with scaling factor 2 and $m_0,z_0,\rho_0$ as listed there) attain equality; the minimum over $D$ is $4-q$ at $D=q-2$ (plus $D=3$ at $q=4$), and comparing with $L_q(2)$ gives the stated attainment list. $\square$

*Erratum (E3) to the printed proof of the small-$k$ lemma in m1.* The report's Lemma 3.1 uses the identity $R(4)=R(3)\frac{2m+3}{m+4}$ and the values $33/10,715/189,117/28$; the correct identity is $R(4)=R(3)\frac{2m+2}{m+3}$ and the values are $24/7,55/14,13/3$ at $m=4,5,6$. The inequality $R(4)>3$ holds in every case, so the lemma and Theorem 3.6(d) stand.

### 3.8 Independent audit, errata and Lean certification (m4)

**Theorem 3.8 (m4, Lean 4).** For every $q\ge4$,
$$B_q(2)=-\Big\lfloor\frac{(q-3)^2}{4}\Big\rfloor,\qquad
L_q(2)=-\Big\lfloor\frac{(q-2)^2}{8}\Big\rfloor,$$
and for every $1\le D\le q-1$ the four all-$q$ near-attainment equivalences of Headline 3(b) hold. Both statements are formalized in Lean 4 in `research/structured-d-2/m4/StructuredDArithmetic.lean` (`Bq2_closed`, `Lq2_closed`, `near_attainment_all_q`, `near_attainment_min_form`) with no `sorry`, `admit` or `native_decide`, and `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`.

*Proof.* The closed forms are proved in Lean via `B2_isLeast`/`L2_isLeast`: for $B$, $v_k=(q-k)(3-k)$ equals $-ab$ with $a+b=q-3$ when $k\ge3$, so $ab\le\lfloor(q-3)^2/4\rfloor$, attained at $k=3+\lfloor(q-3)/2\rfloor$. For $L$, the small branch $k\le\lfloor(q+1)/2\rfloor$ is positive, and the large branch with $t=q+1-k$ satisfies $8F_k=(4t-(q+2))^2-(q-2)^2\ge-(q-2)^2$; attainment is at $q=4u+r$, $k_0=3u+r$, where $F_{k_0}=-u(2u+r-2)$ and $\lfloor(q-2)^2/8\rfloor=u(2u+r-2)$. For the near-attainment equivalence, $f(q,D)\ge-D\ge-(q-1)$, and $q\ge13$ gives $(q-2)^2>8(q+1)$ so $L_q(2)\le-(q+1)$, hence $f\ge L_q(2)+2>B_q(2)+1$; the finite range $4\le q\le12$ is decided by kernel reduction. $\square$

**Clean-room audit and errata (m4).** `research/structured-d-2/m4/audit_clean.py` (importing none of `research/structured-d/`) re-verifies 180,985 semigroups in the boxes $m=4..7,q\le8$ and $m=8,q\le7$ (179,086 with $q\ge4$), all identities, $F_{\rm band}$, the $W,W_0$ exclusions, the m8 level-gap bounds, the m4 shadow/chain/type bounds, the $q=2,3$ boundary identities, symmetric/pseudo-symmetric/MED classes, 5,081 distinct dual LP certificates, the $n=2$ and small-$D$ families, 814 small-$D$ instances, the near-attainment tables, and the explicit witnesses of `results/structured-d.md`. It found two documentation/count errata in the previous report, recorded here:
* **E1.** At $n=2$, $a_s/B_s=2s-4-q$, not $2s-2-q$ (with $a_s=n(H_{s-1}-n)-qB_s$, $H_{s-1}=s$, $B_s=1$). The proof only needs strict increase in $s$, which still holds.
* **E2.** `verify_dual_certificates.py` reports 5,107 check calls but only 5,081 distinct triples $(q,n,D)$: 26 boundary triples with $D_{\max}\le200$ are checked twice. The arithmetic is unaffected.

### 3.6 Next codimension layers: $n=3$, $D=4,5,6,7$ (m3)

**Theorem 3.6 (m3).** Let $S$ have $n=|P\cap L|=3$, depth $q\ge4$, codimension $D\in\{4,5,6,7\}$, and $E=qD-J$. Then
$$E\ \ge\ E_D(q), \tag{3.6}$$
where
$$\begin{aligned}
E_4(q)&=3\Big\lfloor\frac q6\Big\rfloor+\mathbf 1_{q\bmod6\in\{3,4,5\}},\\
E_5(q)&=\begin{cases}2,3,3,5,6,6,7,9,&q=4,\dots,11,\\ q-3,&q\ge12,\end{cases}\\
E_6(q)&=q+f_6(q\bmod12),\qquad f_6=(-1,-1,-2,-2,-1,-2,-1,-2,-2,-1,-1,-2),\\
E_7(q)&=3\Big\lfloor\frac q3\Big\rfloor,
\end{aligned}$$
and the bound is attained for every $q\ge4$ and every $D\in\{4,5,6,7\}$. Equivalently
$F_{\min}(q,n=3,D)=6(q-1)-qD+3E_D(q)$; at $q=4$ these are $5,4,3,-1$ for $D=4,5,6,7$.

*Proof.* Write $B=\{u,v\}$ ($u<v$). Every decomposable Apéry element is a sum of at least two elements of $B$, and its minimal $B$-word $(\alpha,\beta)\in\mathcal P=\{(a,b)\in\mathbb Z_{\ge0}^2:a+b\ge2\}$ is unique (a same-length coincidence forces $u=v$; a longer word contradicts minimality). The set $W$ of minimal words, $|W|=D$, is a downset in $\mathcal P$: if $x=\alpha u+\beta v\in X$ and $\alpha+\beta\ge3$, then $x-u\in X$ (otherwise $x-m\in S$) and has minimal length $\alpha+\beta-1$. Put $j=\operatorname{lev}(u)$, $k=\operatorname{lev}(v)$, $u+\rho=jm+\theta m$, $v+\rho=km+\varphi m$, $\rho=rm$ with $\theta,\varphi,r\in[0,1)$. Then
$$\operatorname{lev}(\alpha u+\beta v)=\alpha j+\beta k+\lfloor\alpha\theta+\beta\varphi-(\alpha+\beta-1)r\rfloor\in[2,q],$$
so $E=\sum_{(\alpha,\beta)\in W}(q-\operatorname{lev}(\alpha u+\beta v))$ is bounded below by the minimum $R_D(q)$ over all downsets $W$ of size $D$, integers $j,k\ge1$, and carry vectors $e$ that are feasible for the strict rational system $e_w\le\alpha\theta+\beta\varphi-(\alpha+\beta-1)r<e_w+1$, $0\le\theta,\varphi,r<1$. Exact Fourier–Motzkin elimination enumerates all $e$: for $D=4,5,6,7$ there are $13,20,28,40$ ideals and respectively $383,1042,2418,5438$ carry cells (9,281 in total).
Let $Q=\max_wL_w$ with $L_w=\alpha_wj+\beta_wk+e_w$, and pick $w_0$ attaining it. Then $E=D(q-Q)+(DQ-\sum_wL_w)$. With $A=\sum_W\alpha_w$, $B_0=\sum_W\beta_w$, $\Sigma e=\sum_W e_w$, the finite inequality
$$Aj+B_0k+\Sigma e\le DQ-E_D(Q) \tag{3.7}$$
for all integer solutions of the cone $Q\ge L_w$ $(w\in W)$, $L_w\ge2$, $Q\ge4$, is checked exactly: split $j=Px+j_0$, $k=Py+k_0$ by the period $P=6,12,3$ of $E_4,E_6,E_7$ (and $P=1$ with the linear minorant $E_5(Q)\ge Q-3$), round each inequality $(a/g)x+(b/g)y\le\lfloor c/g\rfloor$, and test $F=DQ-E_D(Q)-(Aj+B_0k+\Sigma e)\ge0$ at every rational vertex of each resulting polygon in exact `__int128` arithmetic (`verify_residue.cpp`). The run covers $55,152+5,210+2,089,152+342,594=2,492,108$ cases, with $0$ bad, $0$ unbounded and exact $\max(-F)=0$. For $D=5$ and $Q\le11$ (equivalently $q\le11$), the relaxation is evaluated directly by exact integer enumeration, giving $E_5(4,\dots,11)=2,3,3,5,6,6,7,9$. Passing from $Q$ to $q\ge Q$: $E\ge D(q-Q)+E_D(Q)\ge E_D(q)$ because $E_D(q)-E_D(Q)\le D(q-Q)$ for the formulas; if $Q\le3$, then $E\ge Dq-3D$, which at $q=4$ equals $4,5,6,7$ and dominates $E_D(4)=1,2,3,3$, and both sides are monotone in $q$.
Attainment: Proposition 4.1 of `research/structured-d-2/m3/report.md` builds $S=\langle2h,2a,2b\rangle\cup[c,\infty)$ ($c=2(qh-\tau)$) from two-generator Apéry data $T=\langle h,a,b\rangle$, with $n=3$, $D=|\{r:\ z_r<(q+1)h-\tau\}|$ and $E=\sum\lfloor(z_r+\tau)/h\rfloor$; the explicit families of §4.2 there (one affine family per residue class of $q$ modulo $6,4,12,3$ for $D=4,5,6,7$) attain $E=E_D(q)$ for all $q\ge4$. They are verified symbolically for all parameters (`symbolic_fam.py`: minimality of every residue's word by affine inequalities, Dec membership and coefficient comparison) and directly for $q=4,\dots,100$; 8,903 $n=3$ semigroups in the box $m\le8,q\le7$ are also checked against the parametrization. $\square$

**Closure of the 16 universal-poset misses.** Combining Theorem 3.6 for the 11 cells with $n=3$ and the exact $n=2$ formula of `results/structured-d.md` Theorem 3.4 (via $E_2(q,D)=\frac12(f(q,D)-2(q-1)+qD)$) for the 5 cells with $n=2$ determines every cell globally: the universal poset bound $\max(y_*(n,D),\binom{R_*(n,D)}2)$ is strictly below the global minimum in 15 of the 16 cells; the single global equality is $(q,n,D)=(5,3,4)$ (bound $1$, exact minimum $1$). In the $m\le9$ box all 16 are strict (the minimizer at $(5,3,4)$ has $m=10$ as well as the doubled family $m=20$ of m3). The previous box values are superseded at the six cells listed in the coordinator table below. In particular the provisional values $5,10,15,17,19$ for $D=4,n=3$ at $q=4,\dots,8$ are not the exact minima: the exact values are $5,7,15,17,19$ (only $q=5$ changes, from the box value $10$ to $7$).

**Coordinator checked witnesses.** `research/structured-d-2/coordinator/n3_witnesses.json` records 87 explicit $n=3$ Kunz-vector witnesses (all verified by `verify_n3_witnesses.py`) covering $4\le q\le10$, $1\le D\le13$. They confirm the formulas and lower the six box minima of `research/structured-d/m4/certificate.json`:
$$(q,D)=(4,6):5\to3,\ (5,4):2\to1,\ (5,6):6\to3,\ (6,5):4\to3,\ (6,6):7\to5,\ (7,6):8\to5.$$
The $q=5,m=10,\rho=7,u=17,v=26$ witness $(0,5,5,4,3,4,2,1,4,4)$ has $D=4,E=1,F=7$; the $q=4,m=10,\rho=4$ witness $(0,4,4,1,1,4,2,2,2,3)$ has $D=6,E=3,F=3$. Moreover `verify_n3_attainments.py` verifies concentrated $n=3$ witnesses attaining $B_4(3)=L_4(3)=-1$ at $(q,D)=(4,7)$ (the witness above), $B_5(3)=L_5(3)=-6$ at $(5,12)$ (from $(h,\tau,a,b)=(19,5,26,27)$, $m=38$), $B_6(3)=L_6(3)=-12$ at $(6,18)$ ($(30,14,38,39)$, $m=60$), and $L_7(3)=-19$ at $(7,25)$ ($(37,29,41,44)$, $m=74$).

### 3.7 Applications: sharpened level-gap and completion range (m5 statement; proof by coordinator)

The m5 run ended before writing its report; its exact verifier (`research/structured-d-2/m5/verify.py`, copied from `.ultramath/smxy1odnb/m5/`) checks the following statement on 59,119 semigroups in the boxes $m\le8,q\le7$ and $m\le9,q\le5$ plus 829 deterministic random samples, with 1,076 equality cases. We supply the proof here.

**Theorem 3.7.** Let $q\ge4$, $n=|P\cap L|\ge2$, $D=m-e\ge2$, $s=(q-2)(n-1)-L_p$, $E=qD-J\ge0$ and $\tau=|L|-q$.
1. $s+E\ge q-3$ (`results/structured-d.md` Theorem 3.11).
2. If $s+E=q-3$, then $E=0$ and $D\le\max(3,n-1)$.
3. If $D>\max(3,n-1)$, then $s+E\ge q-2$ and
$$W=n(n-1)+n(s+E)+\rho+p_q\tau-qD\ \ge\ n(n+q-3)-qD+\rho+p_q\tau. \tag{3.8}$$
Hence $W\ge0$ whenever $qD\le n(n+q-3)+\rho+p_q\tau$ (a strict enlargement of the range $qD\le n(n+q-4)+\rho$ of the m8 bound when the extra $p_q\tau$ and the $q-3$ vs $q-4$ term help; in the checked boxes 1,897 cases lie in the unconditional region $qD\le n(n+q-3)$, 2,550 in the $\rho$-region, and 677 are strictly new against the m8 bound).

*Proof.* Write $B=P\cap L\setminus\{m\}$, so $|B|=n-1$, and for $b\in B$ put $\delta_b:=q-1-\operatorname{lev}(b)\ge0$, so $s=\sum_{b\in B}\delta_b$. For a decomposable Apéry element $z$ with a minimal $B$-representation $z=b_1+\dots+b_r$ ($r\ge2$) put $\Delta_z:=\sum\delta_{b_i}$ and $k_z:=q-\operatorname{lev}(z)\ge0$. Writing $b_i+\rho=j_i m+u_i$ gives the level identity
$$\operatorname{lev}(z)=r(q-1)-\Delta_z+f_z,\qquad -(r-1)\le f_z\le r-1,$$
hence
$$\Delta_z=(r-1)q-r+k_z+f_z\ge(r-1)q-2r+1+k_z. \tag{3.9}$$
Also $E=\sum_{z\in X\setminus P,\ \operatorname{lev}(z)<q}(q-\operatorname{lev}(z))\ge k_z$ for every decomposable $z$.

Let $d:=\max_{b\in B}\delta_b$, and take a decomposable $z$ with a shortest representation. If some summand has $\delta<d$ (whether or not another has $\delta=d$), let $d'<d$ be the largest $\delta$ occurring in the representation. Then $\Delta_z\le(r-1)d+d'$ (distribute at most one summand at the smaller value and bound the rest by $d$), so by (3.9)
$d'\ge(r-1)(q-d)-2r+1+k_z$. Since $s\ge d+d'$ (two distinct elements of $B$ realize $d$ and $d'$), using $d\le s\le q-3$ gives
$$s\ge d+(r-1)(q-d)-2r+1+k_z=q-3+k_z+(r-2)(q-d-2)\ge q-3+k_z.$$
For $k_z\ge1$ this gives $s+E\ge(q-3+k_z)+k_z>q-3$; for $k_z=0$ it gives $s\ge q-3$, hence $s+E>q-3$ whenever $E>0$. Thus, assuming $s+E=q-3$ and $E>0$, every shortest representation of every decomposable element uses only elements with $\delta=d$.

Suppose now $s+E=q-3$ and $E>0$; pick a decomposable $z$ with $k_z\ge1$ (such a $z$ exists because $E=\sum k_z>0$), so $\Delta_z=rd$. If $m_d:=|\{b\in B:\delta_b=d\}|\ge2$, then $s\ge2d$, so $d\le s/2=(q-3-E)/2$. From (3.9) and $\Delta_z=rd$ we get $2(r-1)q-4r+2+2k_z\le2rd\le r(q-3-E)$, i.e.
$0\le -(r-2)(q-1)-rE-2k_z$, impossible for $r\ge2$, $k_z\ge1$. If $m_d=1$, let $b_*$ be the unique element with $\delta=d$; then every decomposable element is a power $b_*^r$ (every shortest representation uses only $b_*$). Since $D\ge2$, downward closure (if $b_*^r\in X$ then $b_*^{r'}\in X$ for $1\le r'\le r$) gives $b_*^2,\dots,b_*^R\in X$ with $R\ge3$; their levels $j_2<\dots<j_R\le q$ strictly increase with increments
$\operatorname{lev}(b_*^{r+1})-\operatorname{lev}(b_*^r)\ge\lfloor b_*/m\rfloor\ge\operatorname{lev}(b_*)-1=q-2-d$.
In particular $j_2\le j_3-(q-2-d)\le q-(q-2-d)=d+2$, so $E\ge k_{b_*^2}=q-j_2\ge q-d-2=\operatorname{lev}(b_*)-1$. Since also $s\ge d$, we get $s+E\ge d+(\operatorname{lev}(b_*)-1)=d+(q-1-d)-1=q-2>q-3$, contradiction. Thus $E=0$.

Now $E=0$ means every decomposable Apéry element has level $q$. If a decomposable $z$ had a minimal representation of length $r\ge3$, then the partial sum $z'=b_1+b_2$ would be a decomposable Apéry element (if $z'-m\in S$ then $z-m\in S$), hence at level $q$, while $z=z'+(b_3+\dots+b_r)$ would have level at least $q+1$, a contradiction. Thus every decomposable Apéry element is a sum $b_i+b_j$ (with repetition allowed) of two elements of $B$, and is at level $q$.

Put $j_i=\operatorname{lev}(b_i)=q-1-\delta_i$. For a pair $z=b_i+b_j$ at level $q$, the level formula gives $q=2(q-1)-(\delta_i+\delta_j)+\varepsilon$ with $\varepsilon\in\{-1,0,1\}$, i.e.
$$\delta_i+\delta_j\in\{q-3,q-2,q-1\}. \tag{3.10}$$
Since $s=q-3$ and $\delta\ge0$, for $i\ne j$ one has $\delta_i+\delta_j\le q-3$, so equality (3.10) forces $\delta_i+\delta_j=q-3=s$, and every other $\delta$ vanishes. Count the pairs satisfying (3.10):
* if two distinct elements have positive $\delta$, then either their sum is $s$ (support exactly these two, and at most the three pairs among them satisfy (3.10)) or no cross pair satisfies (3.10), in which case at most one diagonal pair has $2\delta_i\ge q-3$ (two such would force $\delta_i+\delta_j\ge q-3$ again); in both cases there are at most $3$ valid pairs;
* if the support is a single element $b_*$ with $\delta_{b_*}=s=q-3$, then the valid pairs are $\{b_*,b\}$ for the $n-2$ elements $b\ne b_*$ (sum $s$), and possibly the diagonal $\{b_*,b_*\}$ (requiring $2(q-3)\in\{q-3,q-2,q-1\}$, i.e. $q=4$ or $5$). Thus there are at most $n-2+1=n-1$ valid pairs.
Since distinct decomposable elements are distinct sums, $D\le\max(3,n-1)$. This proves (2), and (3) follows from (2) and the identity $W=n(n-1)+n(s+E)+\rho+p_q\tau-qD$. $\square$

---

## 4. Checked cases

| Package | Verifier / certificate | What is checked | Result |
|---|---|---|---|
| coordinator | `research/structured-d-2/coordinator/verify_coordinator2.py` | independent checks of m7 gluing bound (65 components, 3,064 gluings, sharp witness), m2 families (37 pseudo, 296 symmetric D=1), m8 lemma/tables/W0 | PASS |
| coordinator | `research/structured-d-2/coordinator/verify_n3_witnesses.py`, `n3_witnesses.json` | 87 explicit $n=3$ Kunz witnesses for $4\le q\le10$, $1\le D\le13$, with invariants and six box-minimum improvements | PASS |
| coordinator | `research/structured-d-2/coordinator/verify_n3_attainments.py` | concentrated $n=3$ witnesses attaining $B_4(3)=L_4(3)=-1$ at $(4,7)$, $B_5(3)=L_5(3)=-6$ at $(5,12)$, $B_6(3)=L_6(3)=-12$ at $(6,18)$, $L_7(3)=-19$ at $(7,25)$ | PASS |
| coordinator | `research/structured-d-2/coordinator/verify_m6_coordinator.py` | 14,005 semigroups in $m\le7,q\le6$: sharp $n=2$ W bound, $W=1$ classification, $D=0,n\le2,q=2$ strata, sporadics | PASS |
| m7 | `research/structured-d-2/m7/verify.py` | 13,700 proper gluings of 109 components; gluing formulas, $W\ge m+2$, $F\ge3$, nonattainment, sharp $\langle4,6,9\rangle$, 800 band signs, 482 algebra checks | PASS |
| m2 | `research/structured-d-2/m2/verify.py` | 5,373 E/O family instances ($q\le300$), 198 pseudo-symmetric $m=3$ cases, uniqueness boxes, 4,479 symmetric $D=1$ box semigroups, 3,228 identity box | PASS |
| m8 | `research/structured-d-2/m8/verify.py` | 994 closed-form assertions ($q\le500$), 124,747 Lemma-1 pairs, $k\le30$ hit tables with exact quadratic tails (max hit $q=21$), 432 general $W_0=0$ witnesses, 117+117 family cases | PASS |
| m6 | `research/structured-d-2/m6/verify.py` | 256 checks; 155,253 ($m\le8,q\le7$) + 274,205 ($m\le9,q\le6$) semigroups; 655/785 bound cases; 330/444 equalities; two sporadics; 5,310 ceiling sums | PASS |
| m1 | `research/structured-d-2/m1/verify.py` | 2,210 $F_k$ checks, 777 comparison cells (703/701 strict), 63 families, 11,045 minimizer bounds, 19,686 $\rho_S$ checks, 9,505 scalar rows, 44,829 $n=3$ tie checks, 200 concentrated $n=2$ semigroups, hull equality checks | PASS |
| m4 | `research/structured-d-2/m4/audit_clean.py`, `StructuredDArithmetic.lean` | clean-room audit of 180,985 semigroups, 5,081 distinct dual certificates, witnesses and structured classes; Lean proofs of closed forms and all-$q$ near-attainment, standard axioms only | PASS |
| m3 | `research/structured-d-2/m3/run.sh` → `verify_residue.cpp`, `exact_fm.py`, `families.py`, `symbolic_fam.py`, `verifier.py` | 2,492,108 exact residue/cone cases (0 bad, 0 unbounded, exact max(-F)=0); 383+1042+2418+5438 carry cells over 13+20+28+40 ideals; small-$q$ relaxation; 8,903 $n=3$ box semigroups; symbolic families all $q$; 16 misses table | PASS |
| m5 | `research/structured-d-2/m5/verify.py`, `certificate.json` | 59,119 semigroups in $m\le8,q\le7$ and $m\le9,q\le5$ plus 829 random samples: $s+E\ge q-3$, equality $E=0,D\le\max(3,n-1)$, strict rung $s+E\ge q-2$, completion bound, 1,076 equality cases, 1,897 unconditional/$\rho$-region cases, 677 strictly new vs m8; explicit sharp witnesses | checked (proof supplied separately in §3.7) |

---

## 5. Refuted claims, corrections and errata

* **Documentation errata in `results/structured-d.md` (m4).** E1: at $n=2$ one has $a_s/B_s=2s-4-q$, not $2s-2-q$ (the proof only uses strict increase, which remains true). E2: `verify_dual_certificates.py` makes 5,107 check calls but only 5,081 distinct triples $(q,n,D)$ (26 boundary triples with $D_{\max}\le200$ are checked twice). Neither affects a theorem.
* **Erratum in m1's proof (E3).** Lemma 3.1 uses $R(4)=R(3)\frac{2m+3}{m+4}$ and values $33/10,715/189,117/28$; correct are $R(4)=R(3)\frac{2m+2}{m+3}$ and $24/7,55/14,13/3$ at $m=4,5,6$. The inequality $R(4)>3$ holds in all cases, so the lemma stands.
* **Convex-envelope interpolation at all knots is false (m1).** $L_q^{\rm tail}(q,n,D_k)=F_k(q,n)$ holds only at lower-hull points; at $(q,n,k)=(8,2,2)$ one has $D_2=1$, $F_2=16$, $L_8^{\rm tail}(8,2,1)=52/5$. The corrected example for strict chains is $(q,D)=(7,1)$: $F_{\rm band}=5<L_7^{\rm tail}=17/2<F_{\rm conc}=13$.
* **Previous box minima at $n=3$ are not global.** The six witnesses above show the box values (from $m\le9$ or $m\le16$) are lowered at multiplicity $10,13,16$; see Section 3.6.
* **Pseudo-symmetric $n=2$ with $m\ge4$ does not exist (m2).** The open item of `results/structured-d.md` §6.4 is settled negatively for $q\ge4$; the depth-2 exception $k=(0,1,2,1)$ shows $q\ge4$ is necessary.
* **Proper gluings never attain $B_q,B_q+1,L_q,L_q+1$ (m7)** and have $W\ge m+2$, sharpening the previous $W>0$.
* **Minor typos in the m3 report (harmless).** In the $Q\le3$ paragraph, $Dq-3D$ at $q=4$ equals $4,5,6,7$ for $D=4,5,6,7$ (not $3,5,6,7$); and the global equality at $(5,3,4)$ already has the $m=10$ witness $(0,5,5,4,3,4,2,1,4,4)$ in addition to the doubled $m=20$ family witness. Also its list of six superseded box minima matches the coordinator table.
* **Near-attainment beyond $q\le120$ (m8/m4).** No solution of $f\in\{B_q(2),B_q(2)+1,L_q(2),L_q(2)+1\}$ exists for $q>120$; indeed none exists for $q>7$ (B/B+1) or $q>9$ (L/L+1).

---

## 6. Open problems

1. **Exact minima for $D\ge n$, $n\ge3$.** Theorem 3.6 settles $n=3$, $D=4,5,6,7$ for all $q$; $D\ge8$ for $n=3$ and all $D\ge n$ for $n\ge4$ remain open. The lower bound is a machine-verified exact finite computation over carry cells; a human-readable closed-form dual proof of (3.7) for arbitrary $D$ is a natural next step.
2. **Realizability gap and Conjecture L.** The tail-constant scalar obstruction excludes unique-minimizer strict cases, but convex combinations at ties (only $(16,4)$ known in checked ranges) and general non-concentrated profiles remain open; the realizability of band-polytope extremizers for $n\ge3$ is not classified.
3. **Structured classes.** Proportionally modular/compound-sequence classes were not analyzed in this round (m2 open item); symmetric/two-generated classifications beyond the checked boxes and equality $W=0$ for $n\ge3,D\ge1$ remain open.
4. **Applications.** Theorem 3.7 sharpens the completion range to $qD\le n(n+q-3)+\rho+p_q\tau$ when $D>\max(3,n-1)$, but no new frontier cell at $(5,32)$ or $(5,33)$ is excluded by codimension bounds alone: the m8/m5 bounds are vacuous on the top-heavy range (the 5,586 feasible rows at $(5,32)$ have large $D$), and $|L|\le20$ and $(6,35)$ were already proved. The general completion inequality and Wilf's conjecture remain open.
5. **Lean.** The closed forms and all-$q$ near-attainment arithmetic are kernel-checked; the analytic layer (semigroup-to-band-table, exact $n=2$ theorem, $n=3$ layer theorems, gluing) is not formalized over Mathlib/TauCeti in this round.

---

## 7. Reproduction commands

```bash
# Single command (runs coordinator and all accepted member verifiers):
bash research/structured-d-2/run_all.sh

# Coordinator verifiers:
python3 research/structured-d-2/coordinator/verify_coordinator2.py
python3 research/structured-d-2/coordinator/verify_n3_witnesses.py
python3 research/structured-d-2/coordinator/verify_n3_attainments.py
python3 research/structured-d-2/coordinator/verify_m6_coordinator.py

# Accepted member verifiers (copies):
bash research/structured-d-2/m7/run.sh
bash research/structured-d-2/m2/run.sh
bash research/structured-d-2/m8/run.sh
bash research/structured-d-2/m6/run.sh
bash research/structured-d-2/m1/run.sh
bash research/structured-d-2/m4/run.sh
```

---

## 8. Axiom path

Nodes added under the file lock by `research/structured-d-2/coordinator/add_axiom_nodes_structured_d2.py` (13 nodes; statements and Lean references in the script): `thm_structd2_gluing_bound`, `thm_structd2_n2_min_lemma`, `thm_structd2_n2_near_attainment_all_q`, `thm_structd2_n2_W0_minima`, `thm_structd2_pseudo_symmetric_n2`, `thm_structd2_symmetric_D1`, `thm_structd2_equality_defect_strata`, `thm_structd2_band_tail_concentrated`, `thm_structd2_level_gap_sharpened`, `thm_structd2_n3_layers_D4_7`, `thm_structd2_lean_closed_forms`, `check_structd2_coordinator`, `check_structd2_package`. After insertion (at that moment 1234 nodes, 1 missing, 35 refuted, 28 conjectures), the file continued to be edited concurrently by other sessions; the final saved transcripts `results/verification/structured-d-2-axiom-{check,build}.out` report `OK: 1245 nodes, 1 missing, 36 refuted, 28 conjectures` and `BUILT: axiom-path/axiom-path.html (embedded 1245 nodes, 334 Lean code blocks)`. All 13 structured-d-2 nodes are present and validated. The single missing node remains `m8_miss_general_concentrated_completion`.

---

## 9. Files

* Coordinator: `research/structured-d-2/coordinator/{verify_coordinator2.py, verify_n3_witnesses.py, verify_n3_attainments.py, verify_m6_coordinator.py, n3_witnesses.json, make_n3_witnesses.py, add_axiom_nodes_structured_d2.py}`; driver `research/structured-d-2/run_all.sh`.
* Accepted member copies: `research/structured-d-2/m7/`, `m2/`, `m8/`, `m6/`, `m1/`, `m4/`, `m3/` (report, verifier, certificate, run.sh; Lean file under m4; exact C++/Python package under m3) and the m5 verifier/certificate under `m5/`.
* Originals under `.ultramath/smxy1odnb/m*/` (including the m3/m5 workspaces when integrated).
* Logs: `results/verification/structured-d-2-*.out`; prior-package re-run log `results/verification/structured-d-rerun-cont.out`.
