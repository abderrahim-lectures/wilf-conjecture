# Shallow target IV — member m5: literature transfer, a new target-(T) range at `q=4, n=3`, and two infinite families

**Swarm.** `smxyo5fti`, member `m5` (direction `d9`).  
**Package files.** `report.md`, `verify.py`, `certificate.json`, `verify.out`.  
**Single reproduction command** (from this directory):
```bash
python3 verify.py
```
It uses exact Python integer arithmetic only, writes `certificate.json`, and exits 0
after printing `PASS` for every block. No floating point occurs in any assertion.

---

## 0. Outcome

Let $S\ne\mathbb N$ be a numerical semigroup with the notation of the task
($m,c,P,e,L,\ell,n,q,\rho,p_q,d_q,s=m-e,\Delta=\ell-q$, $W=e\ell-c$,
$W_0=n\ell-q d_q+\rho$).  The target is
$$ (T):\qquad W_0(S)+p_q(S)\ge 0\iff n\Delta-q s+\rho+p_q\ge0 . $$

We prove the following new results.

* **Theorem A (target `(T)` for `q=4, n=3`).** If $q(S)=4$ and
  $n(S)=|P\cap L|=3$, then
  $$\boxed{\ W_0(S)+p_q(S)\ge0\ }.$$
  Moreover $W_0+p_q>0$ except possibly when $p_q=1$ and $W_0=-1$
  (in which case the target holds with equality and one has a nonstandard
  equality $W_0=-p_q$).  Equality is excluded in the already settled layers
  $\Delta\le 8$, so $W_0+p_q>0$ whenever $\Delta\le8$.
  This covers all $s$ and all $\Delta$ in the previously open slice
  $q=4,n=3$; it is new beyond the recorded range $\Delta\le q+2$.

* **Theorem B (target `(T)` on Delgado's full four-parameter family).**
  For every even $p\ge2$ and all integers $i,j,\tau\ge0$, let
  $S^{(i,j)}(p,\tau)$ be the numerical semigroup of Delgado (2017, §5.1),
  recalled in §4 below. Then
  $$\boxed{\ W_0\bigl(S^{(i,j)}(p,\tau)\bigr)+p_q\bigl(S^{(i,j)}(p,\tau)\bigr)
  =p-1+\tau\frac{p+2}{2}+j\frac p2\ \ge 1>0\ }.$$
  In particular the target is strict and equality $W_0=-p_q$ never occurs on
  this infinite four-parameter family.  (Its $i=j=\tau=0$ subfamily is the
  known Delgado $S^{(p)}$ family, where the formula gives $W_0+p_p=p-1$.)

* **Theorem C (target `(T)` on the Eliahou–Fromentin $B_3$ family).**
  For every $n\ge3$, put $r=3^{n-2}-1$ and $A'={3^t-1:0\le t\le n-2}$.
  For every $k\ge r+1$ put
  $$m=3k+6r+2,\qquad a=\frac{3m+k}{2},\qquad
  S=\bigl\langle \{m\}\cup(a+A')\bigr\rangle\cup[4m,\infty).$$
  Then $q=4$, $n=|P\cap L|$ equals the given $n$,
  $W_0(S)=-\binom n3$, $p_q(S)=m-\binom{n+2}3$, and
  $$\boxed{\ W_0(S)+p_q(S)
   =m-\binom{n+2}{3}-\binom n3
   \ge 3^n-4-\frac{n^3+2n}{3}\ >0\ }.$$
  Thus the target is strict on this second infinite family (for every
  $n\ge3$ and every $k\ge r+1$).  

* **Corollaries.**
  * If $p_q=0$ and $n\le4$, then $(T)$ holds (strictly for $n\le3$ and for
    $s=0$; for $n=4$ equality would be an element of the open class $E_0$).
  * Combining the recorded all-profile bounds $W_0\ge\Phi_q(n)$ with the
    preceding results gives, for $3\le n\le4$, the new target ranges listed
    in §6 (for example $q=5,n=3$ holds when $p_q=0$ or $p_q\ge6$;
    $q=6,n=3$ when $p_q=0$ or $p_q\ge12$; $q=7,n=3$ when $p_q=0$ or
    $p_q\ge19$; $q=9,n=3$ when $p_q=0$ or $p_q\ge36$).
  * **Type obstruction for $E_0$.** Every element of
    $E_0=\{S:4\le e<m,\ W=0\}=\{e=4,m>4,p_q=0,W=0\}$ satisfies
    $$\boxed{\ t(S)\ge e(S)=4\ },$$
    where $t(S)$ is the type.  Equivalently, if $p_q=0$ and $W_0=-p_q$
    (i.e. $W=0$) with $t(S)\le e(S)-1$, then $e(S)=2$.

**Honest gaps.** We do not prove $(T)$ or $(E)$ in general and find no
counterexample.  The equality possibility $(q,n,p_q,W_0)=(4,3,1,-1)$ at
$\Delta\ge9$ in Theorem A is not excluded here; it would be a nonstandard
equality semigroup.  For $q=5,n=3$, $p_q\in\{1,\dots,5\}$ remains open
(similarly the other ranges not listed in §6).  The finite computer
assertions of the imported depth-$q$ all-profile theorems are not re-run
here; they are cited from the accepted repository packages and checked
against the primary sources named below.  What `verify.py` checks directly
is every new algebraic identity, all reconstructed family rows, and all
arithmetic tables used in the new statements.

---

## 1. Notation and exact identities used

For a numerical semigroup $S\ne\mathbb N$: $m$ multiplicity, $c$ conductor,
$P$ primitive set (minimal generators), $e=|P|$, $L=S\cap[0,c)$,
$\ell=|L|$, $n=|P\cap L|$, $q=\lceil c/m\rceil$, $\rho=qm-c\in[0,m-2]$,
$p_q=|P\cap I_q|$ with $I_q=[c,c+m)$, $d_q=m-p_q$, $s=m-e$,
$\Delta=\ell-q$, $W=e\ell-c$, $W_0=n\ell-q d_q+\rho$.  We use the standard
exact identities
\begin{equation}\label{w0}
 W=W_0+p_q\Delta,\qquad
 W_0=n\Delta-qs+\rho,\qquad
 W=e\Delta-qs+\rho,
\end{equation}
and $e=n+p_q$, $d_q=n+s$, valid for every numerical semigroup (all are
checked row by row in `verify.py` for every reconstructed semigroup).
Here $p_q=|P\cap I_q|$ counts primitive Apéry elements in the top interval
$I_q=[c,c+m)$; equivalently $d_q=m-p_q$ is the number of non-primitive
elements of $S\cap I_q$ (Eliahou's $d_q$).

We also use the following accepted results.

* **(Q4)** (`results/general-q4-complete.md`, Theorem, lines 20–26; complete
  proof there modulo Eliahou 2018, Prop. 4.5 and Thm. 5.10, checked against
  `sources/eliahou-2018-macaulay.txt`):
  if $q(S)=4$, then
  $$\tag{Q4}\label{Q4} W_0(S)\ \ge\ -\binom n3 .$$
* **(DEPTH)** All-profile bounds $\Phi_q$:
  $$\tag{DEPTH}\label{DEPTH} W_0(S)\ge \Phi_q(n):=n^2-\binom{n+q-2}{q-1}.$$
  They are proved for $q=5$ in `results/depth5-phi5-general.md`
  (lines 1–20; exact certificates and Lean checks), for $q=6,7$ in
  `results/general-profiles.md` (Status and §§2–3), and for $q=9$ in
  `results/depth9-all-profiles.md` (lines 1–12).  We use only
  $q\in\{4,5,6,7,9\}$ and the explicit values computed in
  `verify.py` (`Phi_q(3)` and `Phi_q(4)`).
* **(SVORAY)** (`sources/svoray-2026.txt`):
  * Lemma 2.1 (lines 273–280): $e\le m$, and if $e=m$ then $W\ge0$ with
    equality exactly for $T_{m,k}=m\mathbb N\cup[km,\infty)$;
  * Lemma 2.5 (lines 401–418): if $e=3<m$, then $3\ell>c$, i.e. $W>0$;
  * Theorem A(2)–(3) (lines 110–125, proved at lines 414–425 and
    1468–1470): every numerical semigroup with at most four minimal
    generators below the conductor (i.e. $n\le4$) satisfies $e\ell\ge c$,
    i.e. $W\ge0$.  (For $e=4$ it is Theorem A(3); for $e\le3$ it is
    Lemmas 2.1 and 2.5.)
* **(M1-s0)** (`results/shallow-target-3.md` §4.2, Theorem 1, or
  `research/shallow-target-3/m1/report.md` §4.1): if $s=m-e=0$, then
  $W_0+p_q>0$.
* **(MARASHDEH)** (`sources/marashdeh-2026.txt`): the defect identity (7)
  (Proposition 3.2, lines 271–285),
  $$W(S)=(e-t-1)n_S^{\mathrm{Mar}}+\sigma(S)+\Theta(S),$$
  where $n_S^{\mathrm{Mar}}=|L|$, $\sigma,\Theta\ge0$, and Theorem 6.4
  (lines 633–655): if $e(S)\ge t(S)+1$, then
  $$W(S)=0\iff \bigl(e(S)=2\ \text{or}\ S=T_{m,k}\ \text{for some }m\ge3,\ k\ge1\bigr).$$
  By Lemma 2.3 (lines 218–235), the primitives of $T_{m,k}$ are $m$ together
  with $km+1,\dots,km+m-1$; in particular $p_q(T_{m,k})>0$ in the depth of
  $S$ (for $k\ge2$, $p_q=m-1>0$; for $k=1$, $p_q=m>0$).

---

## 2. Proof of Theorem A: target `(T)` at `q=4, n=3`

Let $q=4$ and $n=3$.  We split according to $p_q$.

### Case 1: $p_q\ge2$

By \eqref{Q4} with $n=3$,
$$W_0\ge-\binom33=-1,$$
hence
$$W_0+p_q\ge -1+p_q\ge1>0.$$

### Case 2: $p_q=1$

Again \eqref{Q4} gives $W_0\ge-1$, so
$$W_0+p_q\ge0.$$
Equality holds exactly when $W_0=-1$; this is precisely the equality
equation $W_0=-p_q$.  (It is excluded by `results/shallow-target-3.md`
Theorem 1.1 when $\Delta\le q+4=8$, so in those layers the inequality is
strict.)

### Case 3: $p_q=0$

Then $e=n+p_q=3$.

* If $m>3$, Svoray's Lemma 2.5 gives $W=3\ell-c>0$.  Since $p_q=0$,
  \eqref{w0} gives $W=W_0+p_q\Delta=W_0$, so $W_0=W>0$ and
  $W_0+p_q>0$.
* If $m=3$, then $e=m$ and $s=m-e=0$, so (M1-s0) gives
  $W_0+p_q>0$.

This proves $W_0+p_q\ge0$ in all cases, with strict inequality except
possibly $(p_q,W_0)=(1,-1)$.  $\square$

> **Remark (status of the equality possibility).**  If
> $q=4,n=p_q=1,W_0=-1$ occurs, then $e=n+p_q=4$, and $W_0=-p_q$, so it is
> a nonstandard equality semigroup (violating $E$) with $q=4,n=3$.
> Equality layers are currently excluded up to $\Delta\le8$
> (`results/shallow-target-3.md`, Theorem A/1.1), so this can occur only
> for $\Delta\ge9$.  No such semigroup is known.

---

## 3. Proof of Theorem C: the Eliahou–Fromentin $B_3$ family

We use the construction and Corollary 3.4 of
`sources/eliahou-fromentin-2019-near-misses.txt` (lines 325–408;
Proposition 3.3 at lines 325–380 and Corollary 3.4 at lines 386–408).

Let $n\ge3$, $r=3^{n-2}-1$, and $A'={3^t-1:0\le t\le n-2}$
(a $B_3$ set of cardinality $n-1$ with $0=\min A'$ and $\max A'=r$;
`verify.py` checks the distinct-$3$-sum property for $3\le n\le6$, and the
source states it in general).  For $k\ge r+1$, put
$$m=3k+6r+2,\qquad a=\frac{3m+k}{2},\qquad
A=a+A',\qquad S=\langle\{m\}\cup A\rangle\cup[4m,\infty).$$
Here $m\equiv k\pmod2$ so $a\in\mathbb Z$, and the hypotheses of
Corollary 3.4 are satisfied ($k\ge r+1$, $m\ge3k+6r+2$).

By Proposition 3.3 and its proof (lines 354–381),
$$\tag{C1}\label{C1} W_0(S)=-\binom n3,\qquad |D_4|=\binom{n+2}{3},$$
where $D_4$ is the set of non-primitive elements in the threshold interval
$I_4=[4m,5m)$, so $|D_4|=m-p_q$ and therefore
$$\tag{C2}\label{C2} p_q(S)=m-\binom{n+2}{3}.$$
(Indeed $S\cap I_4$ has $m$ elements, partitioning into the $p_q$ primitive
ones and the $m-p_q$ non-primitive ones.)  Consequently
$$W_0+p_q=m-\binom{n+2}{3}-\binom n3.$$
Using $m=3k+6r+2$ and $r=3^{n-2}-1$,
$$m=3k+6(3^{n-2}-1)+2\ge 3(r+1)+6r+2=9r+5=3^n-4.$$
Hence, since $k\ge r+1$,
$$W_0+p_q\ge 3^n-4-\binom{n+2}{3}-\binom n3
=3^n-4-\frac{n^3+2n}{3}.$$
We claim this is positive for all $n\ge3$.  For $n=3$ it equals
$27-4-11=12>0$.  If $3^n-4>(n^3+2n)/3$, then
$$3^{n+1}-4-\frac{(n+1)^3+2(n+1)}{3}
=3\left(3^n-4-\frac{n^3+2n}{3}\right)
 +\frac{2n^3-3n^2+n+21}{3}>0,$$
because $3^n-4>(n^3+2n)/3$ and $2n^3-3n^2+n+21>0$ for $n\ge1$
(e.g. $2n^3-3n^2+n=n(2n^2-3n+1)=n(n-1)(2n-1)\ge0$).
Thus $W_0+p_q>0$ for every $n\ge3$ and $k\ge r+1$.  $\square$

`verify.py` reconstructs 12 actual semigroups of this family
($3\le n\le6$, three values of $k$ each) from their generators, recomputes
Apéry sets, conductors, minimal generators, $p_q,W_0$ from definition, and
confirms \eqref{C1}–\eqref{C2} and $W_0+p_q>0$; it also checks
$3^n-4>(n^3+2n)/3$ for $3\le n\le80$.

---

## 4. Proof of Theorem B: Delgado's four-parameter family

We use `sources/delgado-2017-eliahou-question.txt`:
Section 4.1 (definitions of $S(p,\tau)$, lines 668–687), Corollary 25 (line 582), Corollaries 29–31 (lines 689–691), Theorem 34
(lines 724–733), Remarks 38–39 (lines 742–752), and Section 5.1 with
Theorem 54 (lines 1014–1035), Lemma 47 (lines 922–928) and Lemma 51
(lines 989–995).

For an even integer $p\ge2$ put
$$\mu=\frac{p^2}{4}+2p+2,\qquad \gamma=\frac{p(p+7)}2 .$$
For $\tau\ge0$ define
$$m_0=\mu+\tau\frac p2,\qquad
g_0=\gamma+\tau(p-1),\qquad
c_0=p\,m_0-\tau .$$
For integers $i,j\ge0$ define
$$\begin{aligned}
m_{i,j}&=m_0+j\frac p2,\\
g_{i,j}&=g_0+j(p-1)+i\,m_{i,j},\\
c_{i,j}&=c_0+j\frac{p^2}{2}+i\Bigl(\frac p2+1\Bigr)m_{i,j},
\end{aligned}$$
and
$$S^{(i,j)}(p,\tau)=\bigl\langle m_{i,j},\,g_{i,j},\,g_{i,j}+1\bigr\rangle
\cup[c_{i,j},\infty).$$
The source proves:
$$\tag{D1}\label{D1}
q=p+i\Bigl(\frac p2+1\Bigr),\qquad
\rho=\tau,\qquad n=3,
$$
(Corollaries 29–30, Lemma 47, Theorem 54 proof and Corollary 31);
$$\tag{D2}\label{D2}
|P(S(p,\tau))|=\frac{p^2}{8}+\frac{(3+2\tau)p}{4}+2,
\qquad
|P(S^{(i,j)}(p,\tau))|=|P(S(p,\tau))|+j\frac p2
$$
(Corollary 25, Remark 39, Lemma 51);
$$\tag{D3}\label{D3}
W_0(S^{(i,j)}(p,\tau))=E(S^{(i,j)}(p,\tau))=E(S(p,\tau))
=\frac p4-\frac{p^2}{8}+\tau
$$
(Theorem 23 and Theorem 34; the $i,j$-invariance is Theorem 54).
Since $e=n+p_q=3+p_q$, (D2) gives
$$p_q=\frac{p^2}{8}+\frac{(3+2\tau)p}{4}-1+j\frac p2,$$
and adding (D3) yields
$$\begin{aligned}
W_0+p_q
&=\Bigl(\frac p4-\frac{p^2}{8}+\tau\Bigr)
 +\Bigl(\frac{p^2}{8}+\frac{(3+2\tau)p}{4}-1+j\frac p2\Bigr)\\
&=p-1+\tau\frac{p+2}{2}+j\frac p2 .
\end{aligned}$$
For $p\ge2$ even and $\tau,j\ge0$ this is at least $p-1\ge1>0$.
(All fractions are integers for even $p$; see the integer forms used in
`verify.py`.)  $\square$

`verify.py` reconstructs 135 semigroups $S^{(i,j)}(p,\tau)$ from these
generators for $p\in\{2,4,6,8,10\}$, $i,j,\tau\in\{0,1,2\}$ (skipping only
rows with $m>220$), and checks $q,\rho,n,e,W_0,p_q$ and
$W_0+p_q=p-1+\tau(p+2)/2+jp/2>0$ directly from the Apéry set.

> **Remark.** The special subfamily $S^{(p)}=S^{(0,0)}(p,0)$ is Delgado's
> even-depth example already studied in the repository
> (`results/near-miss-topheavy.md`, Theorem 3.2): there $r=p/2$,
> $W_0=-\binom r2$, $p_p=\binom{r+2}2-2$, hence $W_0+p_p=2r-1=p-1$,
> agreeing with the formula above.

---

## 5. Consequences for $p_q=0$ and for the class $E_0$

### 5.1 Proposition ($p_q=0$ and $n\le4$)

If $p_q=0$ and $n=|P\cap L|\le4$, then $(T)$ holds.  More precisely:
$W_0=W$; $W\ge0$; and $W>0$ except possibly when $e=n=4$ (the class $E_0$)
or when $e=2$ (the standard two-generated equality family).

**Proof.** Since $e=n+p_q$ and $p_q=0$, we have $e=n\le4$ and
$W_0=W$ by \eqref{w0}.  Svoray's Theorem A(3), together with Lemma 2.1
and Lemma 2.5, gives $W\ge0$ whenever $n\le4$.  Strictness: if $e=3<m$,
Lemma 2.5 gives $W>0$; if $e=m\le3$, then $s=0$ and (M1-s0) gives
$W_0+p_q>0$ (and $p_q=0$ gives $W_0=W$); if $e=4<m$, Svoray gives $W\ge0$,
with equality exactly the open set $E_0$.  $\square$

### 5.2 Target ranges from the all-profile bounds

Combining \eqref{DEPTH} with Theorem A and the trivial lower bound
$W_0+p_q\ge\Phi_q(n)+p_q$ gives the following new ranges (all
$q\in\{4,5,6,7,9\}$ bounds are proved in the accepted packages cited in
§1; `verify.py` checks the displayed values of $\Phi_q(3)$).

* **$q=4$, $n=3$:** all $p_q$ (Theorem A).
* **$q=5$, $n=3$:** $W_0\ge-6$; hence $(T)$ holds when $p_q=0$ (§5.1) or
  $p_q\ge6$ (strict if $p_q\ge7$).  Remaining open: $p_q\in\{1,\dots,5\}$.
* **$q=6$, $n=3$:** $W_0\ge-12$; holds when $p_q=0$ or $p_q\ge12$
  (strict for $p_q\ge13$).  Open: $1\le p_q\le11$.
* **$q=7$, $n=3$:** $W_0\ge-19$; holds when $p_q=0$ or $p_q\ge19$
  (strict for $p_q\ge20$).  Open: $1\le p_q\le18$.
* **$q=9$, $n=3$:** $W_0\ge-36$; holds when $p_q=0$ or $p_q\ge36$
  (strict for $p_q\ge37$).  Open: $1\le p_q\le35$.
* For $n=4$: $W_0\ge-4$ at $q=4$ and $W_0\ge-19$ at $q=5$; hence
  $(T)$ holds at $q=4,n=4$ when $p_q=0$ or $p_q\ge4$ (strict for
  $p_q\ge5$), and at $q=5,n=4$ when $p_q=0$ or $p_q\ge19$ (strict for
  $p_q\ge20$).

More generally, for every $q\in\{4,5,6,7,9\}$, every $n\le4$, and every
semigroup with $p_q\ge-\Phi_q(n)$ one has $W_0+p_q\ge0$; if
$p_q\ge1-\Phi_q(n)$ the inequality is strict.

### 5.3 Corollary (type obstruction for $E_0$)

Every element of $E_0=\{S:4\le e<m,\ W=0\}=\{e=4,m>4,p_q=0,W=0\}$ has
$t(S)\ge4$.

**Proof.** Let $S\in E_0$.  Then $p_q=0$, $e=4$, and
$W=0=W_0$.  Suppose for contradiction that $t(S)\le e(S)-1=3$, i.e.
$e=t+1$ with $e\ge t+1$.  By Marashdeh's Theorem 6.4,
$W(S)=0$ implies $e(S)=2$ or $S=T_{m,k}$ ($m\ge3$).  The first contradicts
$e=4$.  The second contradicts $p_q=0$, since for $S=T_{m,k}$ the primitives
are $m$ together with $km+1,\dots,km+m-1$, giving $p_q=m-1>0$ when
$k\ge2$ and $p_q=m>0$ when $k=1$.  Hence $t\ge4$.  $\square$

Equivalently, for any numerical semigroup with $p_q=0$ and
$W_0=-p_q$ (hence $W=0$), if $t(S)\le e(S)-1$ then $e(S)=2$ and $S$ is
two-generated.

---

## 6. Exact verification: what was checked and what was not

`python3 verify.py` performs (all exact integers; see `certificate.json`):

1. **Invariants from definition.**  For every reconstructed semigroup the
   verifier computes the Apéry set with respect to $m$ from the presented
   generators (Dijkstra on residues), verifies that the stated $c$ is the
   exact conductor ($c-1\notin S$), computes $|L|$, finds all primitive
   Apéry elements to obtain $P,e,n,p_q$ and the type, and checks
   \eqref{w0} and $e=n+p_q$, $d_q=n+s$.
2. **Delgado family:** 135 rows ($p=2,4,6,8,10$; $i,j,\tau\in\{0,1,2\}$;
   $m\le220$) confirm $q=p+i(p/2+1)$, $\rho=\tau$, $n=3$,
   $W_0=p/4-p^2/8+\tau$ and
   $W_0+p_q=p-1+\tau(p+2)/2+jp/2>0$.
3. **Eliahou–Fromentin family:** the $B_3$ property of $A'$ for
   $3\le n\le6$; 12 reconstructed semigroups ($3\le n\le6$, $k=r+1,r+2,r+3$)
   confirm $q=4$, $W_0=-\binom n3$, $p_q=m-\binom{n+2}3$ and
   $W_0+p_q>0$; the positivity inequality is checked for $3\le n\le80$.
4. **Threshold arithmetic:** $\Phi_4(3)=-1$, $\Phi_5(3)=-6$,
   $\Phi_6(3)=-12$, $\Phi_7(3)=-19$, $\Phi_9(3)=-36$, and the
   corresponding $n=4$ values.
5. **Marashdeh corollary ingredient:** 40 reconstructed semigroups
   $T_{m,k}$ ($3\le m\le12$, $1\le k\le4$) confirm $q=k$, $\rho=0$ and
   $p_q>0$.
6. **Illustrations:** the four $q=4,n=3$ Fromentin examples
   $\langle14,22,23\rangle_{56}$, $\langle16,25,26\rangle_{64}$,
   $\langle17,26,28\rangle_{68}$, $\langle17,27,28\rangle_{68}$ have
   $W_0\ge-1$ and $W_0+p_q\ge1$, consistent with Theorem A.

**Not re-proved here.**  The q=$4$ all-profile bound \eqref{Q4} and the
depth-$q$ bounds \eqref{DEPTH} are imported from the accepted packages
listed in §1; their external ingredients (Eliahou 2018 Prop. 4.5/Thm. 5.10,
and the exact certificates in those packages) are cited there.  The
semigroup identities of Delgado (2017) and of Eliahou–Fromentin (2019)
are quoted with their source locations and independently checked on the
reconstructed rows above.  No claim is made about the general target,
general equality, or Wilf's conjecture.  No counterexample was found.
