# Member m6 report: audit of the `W<0` constant-3 sharpening evidence, and the exact optimal constant under the weaker condition `W_fake<0`

**Member.** m6, swarm `smxy17cya` (direction d6, Task 4: "sharpen the constant 3 under the additional restriction W<0 ... random sampling found ratios ~1.905").

**Date.** 2026-12-22.

**Arithmetic.** Every assertion in `verify_wneg_constant3.py` and in this report uses exact Python integers and `fractions.Fraction`; floating point occurs only in human-readable display strings after exact comparisons. No prior file or report was modified.

---

## 0. Summary

1. **Correction/refutation of the 40/21 evidence.** The script
   `.ultramath/smxxp4gfx/m2/explore/explore_wneg.py` and the remark in
   `results/topheavy-beyond-4.md` §5.1/§9 that a random sample of
   level-1-concentrated **`W<0`** semigroups gave ratios up to
   $40/21\approx1.905$ are based on a mis-computed quantity. The function
   `semigroup_invariants` in `.ultramath/smxxp4gfx/m2/verify_improved.py`
   computes its set `prim` only over elements below the conductor, so it
   omits the top primitives $P_q$: it sets $e=n$ instead of $e=n+p_q$ and
   reports
   $$\texttt{prior\_W}=n|L|-c=W-p_q|L|=W_0-q\,p_q,$$
   not $W=e|L|-c$. Recomputing from the definitions all 87 valid cases of
   that sample (exactly reproduced with `random.seed(5)`) gives:
   $$\text{prior }W<0:\ 74\ \text{cases},\qquad
     \text{true }W<0:\ 0,\qquad \text{true }W_0<0:\ 0.$$
   The reported best case $(q,m,\rho,\tau,A,\Delta)=(4,48,17,31,4,(22,23,27,28))$ has
   $$|L|=25,\ n=5,\ p_4=25,\ e=30,\ c=175,\ W=575>0,\ W_0=50>0,$$
   while $\texttt{prior\_W}=5\cdot25-175=-50$. The exact identities
   $\texttt{prior\_W}=W-p_q|L|=W_0-q p_q$ hold for all 87 cases (0 failures).

2. **The constant 3 cannot be improved under the natural weak restriction
   `W_fake := (A+1)|L|-c < 0`.** Since $W = W_{\rm fake}+p_q|L|$, actual
   $W<0$ implies $W_{\rm fake}<0$. We prove (Theorem D below) that for every
   $q\ge4$, $A\ge1$ there is an infinite family of level-1-concentrated
   semigroups with $W_{\rm fake}<0$ and ratio exactly
   $$\frac{(N_2-\alpha_2)A}{N_3-\alpha_3+N_2}
     =\frac{3A(A-1)}{A^2+6A-1}
     =3-\frac{3(7A-1)}{A^2+6A-1}\ \longrightarrow\ 3 .$$
   Hence the supremum of the ratio over level-1-concentrated semigroups
   satisfying $W_{\rm fake}<0$ is exactly 3. In particular the supremum
   over actual $W<0$ is at most 3, with equality open; any improvement
   below 3 for actual $W<0$ must genuinely use the stronger inequality
   $p_q|L|<-W_{\rm fake}$.

3. **Status of actual $W<0$.** No actual level-1-concentrated semigroup with
   $W<0$ was found in the exhaustive and random searches recorded below (e.g.
   6,665 exhaustive cases $m\le16$, $q\le10$; 20,196 exhaustive cases
   $\tau\le8,\rho\le150,q\le8$; 152,005 exhaustive cases $A=1$, $m\le50$).
   Existence of such a semigroup is open; when $p_q=0$ it is a subcase of
   Wilf's conjecture for semigroups with maximum primitive $<2m$
   (Problem 1.8 of Delgado-Kumar-Marion, arXiv:2501.04417). Therefore the
   exact optimal constant under actual $W<0$ remains open, and the 40/21
   numerical experimentation does not provide evidence for it.

---

## 1. Definitions and exact identities

Let $S\subseteq\mathbb N$ be a numerical semigroup, $m$ its multiplicity,
$c$ its conductor, $P$ its primitive set, $e=|P|$, $L=S\cap[0,c)$,
$n=|P\cap L|$, $q=\lceil c/m\rceil$, $\rho=qm-c$,
$I_j=[jm-\rho,(j+1)m-\rho)$, $X=\operatorname{Ap}(S,m)$,
$X_j=X\cap I_j$, $\alpha_0=1$, $\alpha_j=|X_j|$ ($1\le j\le q-1$),
$\alpha_q=|X_q\setminus P|$, $d_q=\sum_{i=0}^q\alpha_i=m-p_q$,
$H=\sum_{i=0}^{q-1}\alpha_i$. Then
$$|L|=\sum_{i=0}^{q-1}(q-i)\alpha_i,\qquad m=H+\alpha_q+p_q,\qquad
 e=n+p_q,$$
$$W_0=n|L|-q d_q+\rho,\qquad W=e|L|-c=W_0+p_q(|L|-q).$$
For a **level-1-concentrated** semigroup,
$$P\cap L=\{m\}\cup(m+\Delta),\quad
\Delta\subset[1,\tau-1],\quad \tau=m-\rho,\quad A:=|\Delta|=\alpha_1,$$
so $n=A+1$, $p_1=A+1$, $p_2=\cdots=p_{q-1}=0$, and
$S=\langle m,m+\Delta\rangle\cup[c,\infty)$.

We record the two useful rewritings (both checked in the verifier):
$$W_{\rm fake}:=(A+1)|L|-c=W-p_q|L|=W_0-q\,p_q. \tag{1.1}$$
Indeed $W=e|L|-c=(A+1)|L|-c+p_q|L|$ and
$W_0=(A+1)|L|-q(m-p_q)+\rho=(A+1)|L|-c+q p_q$.

---

## 2. Exact audit of `explore_wneg.py` (Part 1 of the verifier)

The prior function `semigroup_invariants(gens)` in
`.ultramath/smxxp4gfx/m2/verify_improved.py` builds `prim` as the
primitives among the elements of $S\cap[0,c)$ only. Consequently:
* $e$ is set to $n$, not $n+p_q$;
* the assertion `alpha_q == alpha[q]` passes only because $P$ omits $P_q$;
* `W = e*L-c` equals $n|L|-c=(A+1)|L|-c=W_{\rm fake}$.

The verifier reimplements both the prior computation and the true
definition-level computation (Apéry/Dijkstra plus exact primitivity), and
reproduces the prior sample exactly (`random.seed(5)`):
* 87 valid cases, 74 with `prior_W < 0` (matching the prior output),
* maximum prior ratio among those 74: exactly $40/21$,
* **0** cases with true $W<0$ and **0** with true $W_0<0$,
* for all 87 cases, `prior_W = true_W - p_q|L| = true_W0 - q p_q` (0 failures).

For the reported optimum:
$$q=4,\ m=48,\ \rho=17,\ \tau=31,\ A=4,\ \Delta=(22,23,27,28),$$
its generators are $48,70,71,75,76$ together with $[175,223)$. Exact
recomputation gives $c=175$, $q=4$, $\rho=17$, $|L|=25$, $n=5$, $p_4=25$,
$e=30$, $X_4$ size $p_4+\alpha_4=25+9=34$, $W=30\cdot25-175=575>0$,
$W_0=5\cdot25-4\cdot(48-25)+17=50$, while the buggy value is
$5\cdot25-175=-50$. Hence the 40/21 example is not a $W<0$ semigroup; it is
a $W>0$ semigroup whose top level has 25 primitives that the prior script
dropped.

---

## 3. Theorem D: the exact optimal constant under $W_{\rm fake}<0$ is 3

**Theorem D.** For every $q\ge4$ and every integer $A\ge1$, put
$$\tau=(q-1)A+2,\qquad
\mathcal E(A,q):=\left\lfloor\frac{(A+1)\bigl(q+\frac{Aq(q-1)}2\bigr)-q\tau}{q-1}\right\rfloor+1,$$
and for every integer $\rho\ge\max(0,\mathcal E(A,q))$ set
$$m=\tau+\rho,\qquad c=qm-\rho,\qquad
S=S(q,A,\rho):=\langle m,m+1,\dots,m+A\rangle\cup[c,\infty).$$
Then $S$ is level-1 concentrated with
$$|L|=q+\frac{Aq(q-1)}2,\qquad
\alpha_0=1,\quad \alpha_1=\dots=\alpha_{q-1}=A,\quad
\alpha_q=1,\quad p_q=\rho,\quad e=A+1+\rho,$$
$$W_{\rm fake}(S)=(A+1)|L|-c<0,\qquad W(S)>0,$$
and its ratio in (5.1) is
$$\frac{(N_2-\alpha_2)A}{N_3-\alpha_3+N_2}
 =\frac{3A(A-1)}{A^2+6A-1}
 =3-\frac{3(7A-1)}{A^2+6A-1}<3. \tag{3.1}$$
As $A\to\infty$ this ratio tends to $3$. Consequently,
$$\sup\Bigl\{\frac{(N_2-\alpha_2)A}{N_3-\alpha_3+N_2}:
 \text{level-1 concentrated }S,\ W_{\rm fake}(S)<0\Bigr\}=3,$$
and the same supremum over the (possibly empty) class with actual
$W(S)<0$ is at most $3$ (since $W<0$ implies $W_{\rm fake}<0$); whether
it equals $3$ is open and is not claimed here.

**Proof.**

*Conductor.* Let $P_1=\{m,m+1,\dots,m+A\}$. Any element of $\langle P_1\rangle$
has the form $km+s$ with $0\le s\le kA$. Consider
$c-1=(q-1)m+\tau-1=(q-1)m+(q-1)A+1$. A representation needs
$k\le q-1$ because $km\ge qm>c-1$. If $k\le q-2$, then
$km+s\le k(m+A)\le(q-2)(m+A)<(q-1)m+\tau-1$ (the difference is
$2\tau+\rho-1-(q-2)A>0$). If $k=q-1$, then $s=\tau-1=(q-1)A+1>(q-1)A$,
impossible. Hence $c-1\notin S$, while every integer $\ge c$ is in $S$ by
definition; the conductor is exactly $c$. Also $0\le\rho<m$ since
$\tau\ge2$, so $q=\lceil c/m\rceil$.

*Level-1 concentration and Apéry levels.* Elements of $S\cap[0,c)$ are
sums $km+s$ of generators of $P_1$ with $k\le q-1$ and
$0\le s\le kA\le(q-1)A<\tau-1<\tau=m-\rho$. Hence
$(km+s)+\rho\in[km,km+\tau)\subset[km,(k+1)m)$, so these elements lie in
$I_k$. The primitive elements below $c$ are exactly $m,m+1,\dots,m+A$
(each is $<2m$ and primitive; any other element below $c$ is a sum of at
least two generators), so $P\cap L=\{m\}\cup(m+\Delta)$ with
$\Delta=\{1,\dots,A\}$ and $P\cap I_j=\varnothing$ for $2\le j\le q-1$.

For $1\le j\le q-1$, an element $x=jm+s$ ($0\le s\le jA$) is in the
Apéry set iff $x-m=(j-1)m+s\notin S$. If $s\le(j-1)A$, then $x-m$ is a
sum of $j-1$ generators and lies below $c$, hence is in $S$. If
$s>(j-1)A$, no representation $x-m=km+s'$ with $k\le j-1$ and
$0\le s'\le kA$ exists (for $k=j-1$ one needs $s'=s>(j-1)A$; for
$k\le j-2$, $s-(j-1-k)m\le jA-m<0$ because $m>\tau-1\ge(q-1)A\ge jA$),
and $k\ge j$ gives $km+s'\ge jm>x-m$. Thus
$$X_j=\{\,jm+s:\ (j-1)A<s\le jA\,\}\quad(1\le j\le q-1),$$
so $\alpha_j=A$ for $1\le j\le q-1$ and $\alpha_0=1$. Therefore
$|L|=\sum_{j=0}^{q-1}(q-j)\alpha_j=q+\frac{Aq(q-1)}2$.
The remaining $m-H=\rho+1$ Apéry elements lie in $I_q$. We determine
their splitting. A sum of $q$ generators is $qm+s$ with $0\le s\le qA$;
it lies in $I_q$ (hence below $c+m$) iff $s<\tau$, and it is Apéry iff
$(q-1)m+s\notin S$. Since $(q-1)m+s$ is below $c$, it is representable by
$\le q-1$ generators iff $s\le(q-1)A$; hence the only $q$-generator sum
that is Apéry is
$$x^*=qm+\tau-1=qm+(q-1)A+1=c+m-1.$$
Moreover $x^*=(m+1)+((q-1)m+(q-1)A)$ is decomposable (a sum of the
generator $m+1$ and $q-1$ copies of $m+A$), so $x^*\in X_q\setminus P$.
Let now $x\in X_q\setminus\{x^*\}$. Then $x\ge c$ and $x\in[c,c+m)$.
If $x=y+z$ with $y,z\in S^*$, then $y,z<c$ (otherwise the other summand
is $<m$); write $y=k_1m+s_1$, $z=k_2m+s_2$ with $k_i\le q-1$ and
$0\le s_i\le k_iA$. Since $x\ge c=(q-1)m+\tau$ and
$(q-2)(m+A)<c$, we get $k_1+k_2\ge q-1$. If $k_1+k_2=q-1$, then
$x=(q-1)m+s_1+s_2\ge(q-1)m+\tau$ forces
$s_1+s_2\ge\tau=(q-1)A+2>(q-1)A$, impossible. If $k_1+k_2\ge q+1$,
then $x\ge(q+1)m>c+m$, impossible. Thus $k_1+k_2=q$ and
$x=qm+t'$ with $0\le t'<\tau$. Since $x\in X_q$ means
$x-m=(q-1)m+t'\notin S$, we need $t'>(q-1)A$; hence
$t'=\tau-1$ and $x=x^*$, a contradiction. Therefore every element of
$X_q\setminus\{x^*\}$ is primitive. Thus
$$\alpha_q=1,\qquad p_q=\rho,\qquad e=A+1+\rho.$$

*$W_{\rm fake}$ sign.* With $\tau=(q-1)A+2$,
$$W_{\rm fake}=(A+1)\Bigl(q+\frac{Aq(q-1)}2\Bigr)-qm+\rho
=(A+1)\Bigl(q+\frac{Aq(q-1)}2\Bigr)-q\tau-(q-1)\rho,$$
which is $<0$ exactly for
$\rho>\bigl[(A+1)(q+\frac{Aq(q-1)}2)-q\tau\bigr]/(q-1)$, i.e. for
$\rho\ge\max(0,\mathcal E(A,q))$. Note $\mathcal E(A,q)\ge1$: for
$A=1$ one has $(A+1)(q+\frac{Aq(q-1)}2)=q(q+1)=q\tau$ (so
$\mathcal E=1$), while for $A\ge2$
$(A+1)(q+\frac{Aq(q-1)}2)-q\tau=q(A-1)\bigl(1+\frac{A(q-1)}2\bigr)>0$.
Since $p_q=\rho\ge1$ and $W=W_{\rm fake}+\rho|L|$, we have
$W>0$ on the whole stated range (indeed
$W_{\rm fake}+\rho|L|\ge\rho(|L|-(q-1))>0$).

*Ratio.* Since $\alpha_2=\alpha_3=A$,
$$N_2=\frac{A(A+1)}2,\qquad N_3=\frac{A(A+1)(A+2)}6,$$
$$(N_2-\alpha_2)A=\frac{A^2(A-1)}2,\qquad
N_3-\alpha_3+N_2=\frac{A(A^2+6A-1)}6,$$
and (3.1) follows by exact integer algebra. Moreover
$3-\frac{3A(A-1)}{A^2+6A-1}=\frac{3(7A-1)}{A^2+6A-1}>0$ and this is
$<\frac{21}{A}$ because $21(A^2+6A-1)-3A(7A-1)=129A-21>0$; hence the
supremum is 3. $\square$

Explicit exact values checked by the verifier (no floating point in
assertions): e.g. $q=4,A=30,\rho=1879$ gives $m=1971$, $c=6005$, $|L|=184$,
$p_q=1879$, $e=1910$, $W_{\rm fake}=-301<0$, $W=345435>0$ and ratio
$2610/1079>24/10$; the algebra above gives ratios arbitrarily close to 3
(e.g. $R_{1000}=999000/335333>29/10$).

---

## 4. Exact computational records and reproduction

Single reproduction command (from the repository root):

```sh
bash .ultramath/smxy17cya/m6/run.sh
```

It runs `verify_wneg_constant3.py` and checks `SHA256SUMS`. Output ends with
`ALL EXACT CHECKS PASSED`. The verifier contains four parts:
1. exact audit of the 87/74-case `explore_wneg` sample (0 true $W<0$);
2. exact audit of the 40/21 example ($W=575$, prior $W=-50$);
3. exact recomputation for the family $S(q,A,\rho)$ over 93 cases
   ($q=4..6$, $A=1..8$, several $\rho$), plus exact Fraction identities for
   $A\le5000$ and explicit high-ratio certificates;
4. one larger explicit family instance ($q=4,A=30,\rho=1879$).

The reproduction script also compiles and runs the exact integer exhaustive
scan `exhaustive_wneg_scan.cpp` (all level-1 concentrated semigroups in its
ranges, from the definitions): 6,665 cases ($m\le16,q\le10$; 0 with $W<0$,
5 with $W=0$), 16,086 cases ($\tau\le8,\rho\le120,q\le8$; 0 with $W<0$, 7
with $W=0$), and 152,005 cases ($A=1,m\le50,q\le12$; 0 with $W<0$, 18 with
$W=0$). Additional exploratory runs in `work/` (discovery only) found 0 cases
with true $W<0$ among 164,469 random valid cases with $m$ up to ~2600 (1 case
with $W_0<0$, $W>0$).

---

## 5. Proved / checked / refuted / open

**Proved (new, Theorem D).** For every $q\ge4$, $A\ge1$ and every
$\rho\ge\max(0,\mathcal E(A,q))$, the semigroup $S(q,A,\rho)$ is
level-1 concentrated with $W_{\rm fake}<0$ and ratio
$3A(A-1)/(A^2+6A-1)\to3$. Hence the optimal constant in (5.1) restricted
to $W_{\rm fake}<0$ is still 3. Since actual $W<0$ implies $W_{\rm fake}<0$,
the constant over the class with actual $W<0$ is at most 3; equality
(and even non-emptiness of that class) is open.

**Checked and corrected.** The prior random sample of `explore_wneg.py`
contains 0 semigroups with true $W<0$ and 0 with true $W_0<0$; its 74
"$W<0$" cases are artifacts of omitting $P_q$ from $e$. The 40/21 example
has true invariants $|L|=25,n=5,p_4=25,e=30,W=575,W_0=50$.

**Refuted.** The suggestion that level-1-concentrated $W<0$ semigroups have
ratios (only) up to about 1.905, and that the constant 3 can be lowered
using $W_{\rm fake}<0$, is false/unsupported: $W_{\rm fake}<0$ admits ratios
arbitrarily close to 3.

**Open.** The exact optimal constant under actual $W<0$ (equivalently, under
$p_q|L|<-W_{\rm fake}$) remains open; no actual $W<0$ level-1-concentrated
semigroup was found, and settling existence would resolve a subcase of
Wilf's conjecture for maximum primitive $<2m$ (Problem 1.8 of
Delgado-Kumar-Marion, arXiv:2501.04417). The compact-support/translation
constant variants of Task 4 were not reached in this run.

**Files.**
* `verify_wneg_constant3.py` — exact verifier (int/Fraction only in assertions).
* `exhaustive_wneg_scan.cpp` — exact integer exhaustive scan (3 ranges).
* `exhaustive_scan_out.txt` — its saved output.
* `outputs.json` — saved exact outputs of Part 1/3/4.
* `run.sh` — single reproduction command.
* `SHA256SUMS` — checksums.
* `work/` — exploratory search programs and logs (discovery only).
