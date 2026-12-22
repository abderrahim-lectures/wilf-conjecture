# Member m8 report — closing the finite boundary layers and the full diagonal $u=8$ for equality $W_0=-p_q$

**Swarm.** `smxyo5fti`, member `m8`, registered direction `d1` (exact finite
enumeration of the open equality layers and structural extension to $u\ge8$).
**Files.** `report.md`, `verify.py`, `layer_search.cpp`, `certificate.json`,
`verify.out`.
**Single exact reproduction command** (from this directory):
```bash
python3 verify.py
```
It uses exact integer arithmetic only (Python `int`, C++ `int`/`long long`;
no floating point occurs in any assertion), writes `certificate.json`, and
prints `ALL CHECKS PASSED` (about 2.5 minutes wall on the current loaded VM,
~22 s CPU).

---

## 0. Outcome

Let $S\ne\mathbb N$ be a numerical semigroup with the notation of the task:
$m$ multiplicity, $c$ conductor, $q=\lceil c/m\rceil$, $m-1-\rho=M$ with
$0\le\rho\le m-2$, $\ell=|S\cap[0,c)|$, $\Delta=\ell-q$,
$n=|P\cap L|$, $p_q=|P_q|$, and
\[
 W_0=n\Delta-qs+\rho,\qquad W_0=-p_q\iff qs=n\Delta+\rho+p_q,
\]
where $s=m-e$.  The Kunz deficits are $d_r=b_r-k_r$ with
$b_r=q$ for $r\le M$ and $b_r=q-1$ for $r>M$, and
$d_r=b_r-k_r\ge0$, $\sum_{r=1}^{m-1}d_r=\Delta$.  In particular
$d_M=0$ (since the last $r$ with $k_r=q$ equals $M$), so $M$ never carries
a positive deficit.

We prove two new results:

1. **Finite layers (Theorem 1).** Exact exhaustive computation excludes
   equality $W_0=-p_q$ with $n\ge3$ in the 19 layers
   \[
   \begin{gathered}
   (q,\Delta)=(4,9),(5,10),\\
   (4,10),(5,11),(6,12),\\
   (q,q+7)\quad\text{for }4\le q\le17 .
   \end{gathered}
   \tag{1}
   \]
   In fact the search shows a stronger statement: in every one of these
   layers **no residue placement realises the exact pair of counts
   $(T,\alpha_q)$ of any admissible equality profile at all** (zero
   `profile_matches`); no Kunz check is even reached.  The four layers
   requested in the task, $(4,9),(5,10),(6,12),(7,14)$, are included.

2. **The whole diagonal $u=8$, i.e. $\Delta=q+7$ (Theorem 2).**
   For every numerical semigroup with $n\ge3$, $q\ge18$ and
   $\Delta=q+7$, equality $W_0=-p_q$ is impossible.  Together with
   Theorem 1 the diagonal $\Delta=q+7$ is excluded for every $q\ge4$.

Combining Theorem 1, Theorem 2 and prior packages
(`results/shallow-target-2.md`, `results/shallow-target-3.md`) yields:

> **Corollary.** For $q\ge4$ and $n=|P\cap L|\ge3$, equality
> $W_0(S)=-p_q(S)$ is impossible whenever
> \[
> \Delta\le q+7.
> \tag{2}
> \]
> Hence the equality conjecture (E) holds in the range
> $q\le3$, or $n\le2$, or $q\ge4,n\ge3,\Delta\le q+7$; in this range the
> equality semigroups remain exactly the two-generated
> $\langle m,a\rangle$ with $m\ge3$, $\gcd(m,a)=1$ (which have $n=2$).

The previous package gave $\Delta\le q+4$ uniformly for $q\ge4$,
$\Delta\le q+5$ for $q\ge6$ and $\Delta\le q+6$ for $q\ge7$.
The new exclusions fill $u=6$ at $q=4,5$, $u=7$ at $q=4,5,6$ (making
$\Delta\le q+6$ uniform for all $q\ge4$), and all of $u=8$ for
$q=4,\dots,17$ (finite part) and $q\ge18$ (analytic part, raising the
uniform bound to $\Delta\le q+7$).

We do **not** claim the target (T) in the open range, nor the general
equality conjecture (E), nor anything about $E_0$ or $u\ge9$; see §5.

---

## 1. Exact finite search (Theorem 1)

### 1.1 Profiles and why exact $(T,\alpha_q)$ search suffices

Put $t=q-1$, let $\lambda$ be the partition of $\Delta$ formed by the
positive Kunz deficits $d_r>0$, let $h$ be its number of parts, let $T$ be
the number of decomposable nonzero Apéry elements with $d_r>0$ (positive
deficit), and let $\alpha_q$ be the number of decomposable Apéry elements
with $d_r=0$ (level $q$).  The exact identities from prior packages are
\[
 n=1+h-T,\qquad s=T+\alpha_q,\qquad m=1+h+p_q+\alpha_q .
 \tag{1.1}
\]
The strict-parent lemma says that if $w_r=w_i+w_j$ is a decomposition of a
nonzero Apéry element (indices nonzero), then
\[
 d_i,d_j\ge d_r+1,\qquad
 d_i+d_j-d_r\in
 \begin{cases}
 \{q-1,q,q+1\},&\rho>0,\\
 \{q,q+1\},&\rho=0.
 \end{cases}
 \tag{1.2}
\]
Consequently, for fixed $(q,\Delta)$ every equality semigroup with $n\ge3$
gives an admissible profile as enumerated in m6/`prof_check.cpp`:
a partition $\lambda\vdash\Delta$ with parts $\le q-1$, a regime
($\rho=0$ or $\rho>0$), integers $T_v$ counting decomposable elements of
each positive deficit $v$, $\alpha_q$, $\rho,p_q,m$ such that:
* $0\le T_v\le m_v(\lambda)$, $T=\sum_v T_v$, $n=1+h-T\ge3$,
  $s=T+\alpha_q$;
* all Hall inequalities hold for the family of admissible pairs
  (including zero target; pairs are unordered pairs of part occurrences,
  loops allowed);
* $q s=n\Delta+\rho+p_q$, $p_q\ge0$, $m=1+h+p_q+\alpha_q$,
  $\rho\in[0,m-2]$, range of $\rho$ compatible with the regime.

The C++ program `layer_search.cpp` enumerates exactly these candidates
(porting `prof_check.cpp` line by line; its candidate counts agree with the
prior package on the layers where m6 reported them: $(4,9)$ has 323
candidates with $\max m=42$, $(5,10)$ has 351 with $\max m=35$; our
independent Python re-enumeration in `verify.py` agrees on all four
requested layers, including $(6,12)$: 230 candidates, $\max m=32$, and
$(7,14)$: 346 candidates, $\max m=32$).

For a fixed group $(m,\rho,\lambda)$ and candidate pair $(T,\alpha_q)$,
equality would require a placement of the multiset $\lambda$ on distinct
residues $H\subset\{1,\dots,m-1\}$, with $M\notin H$ and
$d_r\le b_r-1$ (i.e. a part equal to $q-1$ can only be placed on $r\le M$),
whose **actual** decomposability counts equal $(T,\alpha_q)$.  If no such
placement exists, the whole candidate is impossible regardless of Kunz
inequalities.  This is what happens in all 19 layers.

### 1.2 Exhaustive level-by-level placement search

The program groups candidates by $(m,\rho,\lambda)$ (deduplicating
$(T,\alpha_q)$ pairs allowed for that group).  For a placement, the actual
decomposability is computed exactly by the identity
\[
 w_i+w_j=w_\tau \iff
 d_\tau=d_i+d_j-q-c+s_i+s_j-s_\tau,
 \tag{1.3}
\]
where $r_i,r_j$ are residues, $c=0$ if $r_i+r_j<m$, $c=1$ if $r_i+r_j>m$
(if $r_i+r_j=m$ the residue is $0$, not an Apéry element, and the pair is
discarded), $\tau$ is the residue of $r_i+r_j$ mod $m$, and
$s_x=\mathbf 1_{x>M}$ (since $k_x=q-s_x-d_x$).  Equation (1.3) follows by
substituting $w_x=x+m(q-s_x-d_x)$.

For a fixed placement, decomposable positive targets of deficit $v$ can only
be witnessed by pairs whose two parents have deficits strictly larger than
$v$ (strict-parent (1.2)).  Hence the search processes the distinct values
of $\lambda$ in descending order.  After all higher levels are placed:
* compute the set $S_v$ of residue classes $\tau$ at which a pair of
  already placed higher-level occurrences satisfies (1.3) with target
  value $v$, excluding $\tau=0,M$, occupied residues, and (when $v=q-1$)
  residues $\tau>M$ which cannot carry $q-1$;
* every level-$v$ occurrence placed in $S_v$ is decomposable and every
  level-$v$ occurrence placed outside $S_v$ is not.  Thus choose
  $c_v\in[0,\min(m_v,|S_v|)]$ target residues from $S_v$ and the remaining
  $m_v-c_v$ residues from the complement (excluding $M$, used residues,
  $S_v$, and the $q-1$ restriction).

At the leaf the program recomputes both $T$ and $\alpha_q$ over **all**
pairs of the $h$ occurrences using (1.3), checks internal consistency with
the accumulated level count, and tests whether $(T,\alpha_q)$ is one of
the group's allowed candidate pairs.  Only on such a profile match would it
then check all Kunz inequalities and recompute all semigroup invariants
from the definition.  A sound branch bound (`canReachAllowedT`) also prunes
a partial placement when the number of possible remaining decomposable
targets cannot reach any allowed $T$; its bound is simply the sum over
future levels $j$ of $\min(m_j,\binom{P_j+1}{2})$, where $P_j$ is the
number of occurrences in higher levels, which is a valid upper bound on
the number of distinct pair-sum targets available to level $j$.  It never
removes a placement realising an allowed $(T,\alpha_q)$.

The search is complete over all residue placements: top level combinations
from all residues excluding $M$ (and $>M$ for value $q-1$), then exact
subsets of $S_v$ and of the complement at each lower level.  Repeated
deficit values are represented by sets of residues, so no multiset
over/under-counting occurs.

### 1.3 The 19 exact layers

The following table is the deterministic output of `layer_search.cpp`
recorded in `certificate.json` (`profile_matches=0`, `eq=0` in every
layer; `leaves` counts all placements that pass the $T$ branch bound and
receive the exact $(T,\alpha_q)$ leaf check).

\[
\begin{array}{c|r|r|r|r|r}
q&\Delta&\text{candidates}&\max m&\text{groups}&\text{leaves}\\ \hline
4&9&323&42&284&718\,204\\
5&10&351&35&296&1\,853\,608\\
4&10&717&53&627&9\,737\,264\\
5&11&704&41&502&2\,926\,346\\
6&12&230&32&169&16\,905\\
6&13&494&40&373&105\,683\\
7&14&346&32&195&26\,403\\
8&15&120&20&69&525\\
9&16&88&24&82&33\,953\\
10&17&8&17&8&0\\
11&18&4&8&3&3\\
12&19&3&10&3&5\\
13&20&5&12&5&13\\
14&21&1&10&1&56\\
15&22&2&11&2&420\\
16&23&0&0&0&0\\
17&24&6&15&6&931\\
4&11&1624&64&820&119\,596\,258\\
5&12&1753&56&1217&102\,188\,290
\end{array}
\tag{1.4}
\]

All 19 layers have zero profile matches; this proves Theorem 1.  (For
$(q,\Delta)=(16,23)$ the candidate list is empty already at the profile
stage.)  The two large layers $(4,11)$ and $(5,12)$ have $\max m=64,56$;
the exhaustive level search still visits at most $1.2\times10^8$ pruned
leaves each and finishes in seconds of CPU time.

---

## 2. Analytic exclusion of the $u=8$ diagonal for $q\ge18$ (Theorem 2)

Let $u=8$, so $\Delta=t+u=q+7$ with $t=q-1$, and recall the structural
method of m6 (whose Lemmas 1–2 are restated below and re-checked for
$u=8$ in `verify.py`).

### 2.1 Structural reduction

For a partition $\lambda\vdash \Delta$ with parts $\le t$, let
$N_t(\lambda)$ be the number of unordered pairs of part occurrences
(loops allowed) with sum $\ge t$.

> **Lemma 1 (m6).** Let $u\ge2$, $t\ge2u+1$, and let $\lambda\vdash t+u$
> with parts $\le t$.  Then $N_t(\lambda)\ge4$ iff
> \[
>  \lambda=(t-d)\cup\mu,\qquad
>  0\le d\le\lfloor u/2\rfloor,\quad
>  \mu\vdash u+d,\quad \#\{i:\mu_i\ge d\}\ge3,
> \tag{2.1}
> \]
> and then $N_t(\lambda)=1+\#\{i:\mu_i\ge d\}$ and all parts of $\mu$ are
> $<t/2$ and $<t-d$.

> **Lemma 2 (m6).** For $u\ge3$, $t\ge 2u+1$ and
> $\lambda=(t-d)\cup\mu\ge(2.1)$, put $D_\rho=\{1,2\}$ if $\rho=0$ and
> $\{0,1,2\}$ if $\rho>0$.  The self-pair of $t-d$ is inadmissible, and a
> cross-pair $(t-d,\mu_i)$ is admissible precisely for target deficits
> \[
>  v=\mu_i-d-\delta,\qquad \delta\in D_\rho,
> \tag{2.2}
> \]
> with $v\ge0$ and ($v=0$ or ($v>0$, $v\in\mu$, $d+\delta\ge1$)).

For $q\ge18$ we have $t=q-1\ge17=2u+1$.  If $N_t(\lambda)\le3$, then
$s\le N_t(\lambda)\le3$ (strict-parent gives witness part sums $\ge t$),
hence $qs\le3q<3\Delta\le n\Delta$ since $n\ge3$, so equality
($qs=n\Delta+\rho+p_q>n\Delta$) is impossible.

If $N_t(\lambda)\ge4$, write $\lambda=(t-d)\cup\mu$ as in (2.1).  For
fixed $(d,\mu)$ and regime, let $A(d,\mu)$ be the number of admissible
cross pairs (2.2) (a pair is counted once even if admissible for several
$v$), and let $T_{\max}(d,\mu)$ be the maximum of
$\sum_{v>0}T_v$ over $0\le T_v\le m_v(\mu)$ satisfying all positive Hall
inequalities $\sum_{v\in\mathcal S}T_v\le\#\{\text{pairs admissible for
some }v\in\mathcal S\}$.  Exact enumeration over the finite set
\[
 \{(d,\mu):0\le d\le4,\ \mu\vdash8+d,\ \#\{i:\mu_i\ge d\}\ge3\}
\]
gives 64 shapes and 128 profiles ($\rho=0$ or $>0$).

**Finite symbolic statement verified in `verify.py`.**
For every one of these 128 profiles except two, and for every
$0\le T\le T_{\max}$ with $n=1+h-T\ge3$, one has
\[
 A(d,\mu)\le n .
\tag{2.3}
\]
The only exceptions are both in the $\rho>0$ regime:
\[
\begin{array}{c|c|c|c|c|c}
d&\mu&h&A&T_{\max}&\text{failing }T\ (n)\\ \hline
1&(3,2,2,1,1)&6&5&3&3\ (n=4)\\
1&(2,2,2,1,1,1)&7&6&3&3\ (n=5).
\end{array}
\tag{2.4}
\]
Whenever (2.3) holds, the actual counts satisfy $T\le T_{\max}$ and
$s\le A(d,\mu)$ (distinct decomposable targets choose distinct admissible
pairs), so
\[
 qs\le qA\le qn<n\Delta
\]
because $\Delta=q+7>q$; equality is impossible.  It remains to exclude the
two profiles (2.4).

### 2.2 Exclusion of the two exceptional profiles

In both cases $q\ge18$, $d=1$ and the largest deficit is
$q-2=t-1$; denote its residue by $r_0$.  The other parts of $\mu$ are at
most $3$ (first case) or $2$ (second case).  In the $\rho>0$ regime
$s_x=\mathbf 1_{x>M}$ and $b_x=q-s_x$.

Let a cross pair consist of the big part $q-2$ at residue $r_0$ and a part
$a=\mu_i$ at residue $r$, with target residue $\tau$ and target deficit
$v$.  From (1.3),
\[
 v=a-2-c+s_0+s_r-s_\tau,
\tag{2.5}
\]
where $c=0$ if $r_0+r<m$, $c=1$ if $r_0+r>m$ (the case $r_0+r=m$ gives
target residue $0$ and is not an Apéry target).  Equivalently
\[
 c+s_\tau-s_0-s_r=a-v-2.
\tag{2.6}
\]

For $q\ge18$, pairs of two small parts (deficit sum $\le6$) violate
(1.2) since $q-1\ge17$, and the big self-pair is inadmissible by Lemma 2;
thus every decomposable Apéry element is witnessed by one of the
$A$ cross pairs $(r_0,\mu_i)$, and each cross pair can witness at most one
target.  Since equality requires $qs>n\Delta$ and $s\le A$, the two
exceptional profiles are already impossible for small $q$ and force
saturated counts for larger $q$:
* first profile ($h=6,A=5,T_{\max}=3,n=7-T$): if $T\le2$ then
  $n\ge5$ and $qs\le5q<5\Delta\le n\Delta$; if $T=3$ and $s\le4$ then
  $qs\le4q<4(q+7)=n\Delta$.  Hence equality forces $T=3$, $s=5$,
  $\alpha_q=2$, which also implies $q\ge29$.  All five cross pairs are
  valid with distinct targets; positive targets are forced by
  multiplicities of parts (verified by exact enumeration in `verify.py`):
  the pair with part $a=3$ targets a part $v=2$, the two pairs with $a=2$
  target the two parts $v=1$, and the two pairs with $a=1$ target zeros
  ($v=0$); equivalently $(a,v)\in\{(3,2),(2,1),(1,0)\}$ on all five pairs;
* second profile ($h=7,A=6,T_{\max}=3,n=8-T$): if $T\le2$ then $n\ge6$
  and $qs\le6q<6(q+7)\le n\Delta$; if $T=3$ and $s\le5$ then
  $qs\le5q<5(q+7)=n\Delta$.  Hence equality forces $T=3$, $s=6$,
  $\alpha_q=3$, which implies $q\ge36$.  All six cross pairs are valid
  with distinct targets; the three pairs with $a=2$ target the three
  parts $v=1$, and the three pairs with $a=1$ target zeros: again
  $(a,v)\in\{(2,1),(1,0)\}$ on all six pairs.

In both cases $a-v-2=-1$ for every cross pair.  Put $A=5$ or $6$ and sum
(2.6) over all cross pairs.  The partners are all parts of $\mu$; the
targets are the positive target parts (the two $v=1$ parts and one $v=2$
part in case 1; the three $v=1$ parts in case 2) plus zero targets.  All
positive target parts are themselves occurrences of $\mu$, so their
$s$-terms cancel the corresponding partner $s$-terms.  This yields
\[
 s_a+s_b=A+\sum c+\sum_{\text{zero targets}}s_z-A s_0
\tag{2.7}
\]
where $\{s_a,s_b\}$ are the $s$-values of the two remaining partners
($3$ and the non-targeted $2$ in case 1; all three $2$-partners sum in
case 2, LHS $\le3$).  Since the left side is at most $2$ (case 1) or $3$
(case 2) and the right side is $\ge A>0$ if $s_0=0$, we must have $s_0=1$,
i.e. $r_0\in B:=\{M+1,\dots,m-1\}$.  Then (2.6) becomes
\[
 s_r=c+s_\tau\qquad\text{for every cross pair,}
\tag{2.8}
\]
because $s_0=1$ and $a-v-2=-1$ give $s_r=1+c+s_\tau-1=c+s_\tau$.

Now if a cross pair has $c=0$, then $\tau=r_0+r>r_0>M$ (since $r\ge1$ and
$r_0>M$), so $s_\tau=1$; then (2.8) gives $s_r=1$.  If $c=1$, then (2.8)
forces $s_\tau=0$ and $s_r=1$.  Hence **every partner residue $r$ of
$\mu$ lies in $B$** ($s_r=1$).

*First profile.*  Let $u$ be the 2-occurrence which is the target of the
pair with part $a=3$ (it exists by the forced targets above).  The cross
pair with partner $u$ targets a $1$-part, which is a partner and hence
lies in $B$: $s_\tau=1$.  Equation (2.8) for the partner $u$ gives
$s_u=c_u+s_\tau=c_u+1\le1$, so $c_u=0$; therefore $r_0+u<m$.  Next,
$u$ itself is a partner and lies in $B$, so $s_u=1$; equation (2.8) for
the pair with part $a=3$ (whose target is $u$) gives
$s_3=c_3+1\le1$ and $c_3=0$.  Hence $u=r_0+r_3$ with $r_3\ge1$, so
$u>r_0$, and $r_0+u<m$ gives
\[
 2r_0<r_0+u<m.
\]
Now $r_0\in B$, so $k_{r_0}=b_{r_0}-d_{r_0}=(q-1)-(q-2)=1$.  Put
$\tau_0=2r_0$; it is a nonzero residue $<m$ (and $\tau_0\ne r_0$).
Since $\tau_0\ne r_0$, its deficit is $0$ or one of the $\mu$-parts, hence
$d_{\tau_0}\le3$, while $b_{\tau_0}\ge q-1$.  Thus
\[
 k_{\tau_0}=b_{\tau_0}-d_{\tau_0}\ge q-4\ge14.
\]
The Kunz inequality for the target $\tau_0$ and the pair
$(i,j)=(r_0,r_0)$ (carry $0$, since $2r_0<m$) reads
\[
 k_{\tau_0}\le 2k_{r_0}=2,
\]
a contradiction.

*Second profile.*  The three targets of the $a=2$ pairs are the three
$1$-parts, which are partners and hence lie in $B$.  Equation (2.8) for
the three 2-partners $u_i$ gives $s_{u_i}=c_{u_i}+1\le1$, so all three
$c_{u_i}=0$ (hence $r_0+u_i=w_i<m$).  Consider the big self-pair at
$\tau_0=2r_0\bmod m$.
* If $2r_0<m$, then $\tau_0=2r_0\ne0$; since $\tau_0\ne r_0$, its deficit
  is at most $2$, so $k_{\tau_0}\ge q-3\ge15$, while the Kunz inequality
  for $(r_0,r_0)$ with carry $0$ gives $k_{\tau_0}\le2k_{r_0}=2$,
  contradiction.
* If $2r_0>m$, then $\tau_0=2r_0-m\ne0$ and $k_{\tau_0}\ge q-3\ge15$,
  while the Kunz inequality with carry $1$ gives
  $k_{\tau_0}\le2k_{r_0}+1=3$, contradiction.
* If $2r_0=m$, then $r_0=m/2$.  For each $i$, $c_{u_i}=0$ gives
  $w_i=r_0+u_i$ for the target $1$-part $w_i$; hence
  \[
   r_0+w_i \equiv m/2+(m/2+u_i)\equiv u_i\pmod m.
  \]
  For this pair $(r_0,w_i)$ we have $c=1$ and $s_0=s_{w_i}=s_{u_i}=1$,
  so (2.5) with $a=1$ gives $v=1-2-1+1+1-1=-1$, impossible.  Thus the
  three pairs with $a=1$ cannot be valid zero-target witnesses,
  contradicting $s=6=\alpha_q+T$ (all six cross pairs required).

This excludes the second profile for all $q\ge18$ as well, proving
Theorem 2.

---

## 3. Combining with prior results: Corollary (2)

Prior packages prove equality exclusion for $q\le3$, for $n\le2$ (with
two-generated equality cases), and in the layers $u=4,5$ completely,
$u=6$ for $q\ge6$ (finite $6\le q\le13$ in m6 plus analytic $q\ge14$), and
$u=7$ for $q\ge7$ (finite $7\le q\le15$ in m6 plus analytic $q\ge16$),
where $u=\Delta-q+1$.  Our contributions:
* $u=6$ ($\Delta=q+5$) at $q=4,5$: layers $(4,9),(5,10)$ (Theorem 1);
* $u=7$ ($\Delta=q+6$) at $q=4,5,6$: layers $(4,10),(5,11),(6,12)$
  (Theorem 1);
* $u=8$ ($\Delta=q+7$) for all $q\ge4$: finite $4\le q\le17$ (Theorem 1)
  and analytic $q\ge18$ (Theorem 2).

Thus equality is excluded for all $q\ge4$, $n\ge3$ with
$u\le8$, i.e. $\Delta\le q+7$.  Together with $u\le3$ handled by
Shallow target II/III ($\Delta\le q+2$) and previous $u=4,5$ results, this
proves (2).  Two-generated semigroups $\langle m,a\rangle$ remain the only
equality examples in the stated range by the prior classification.

---

## 4. Verification details

`python3 verify.py` performs:
1. compiles `layer_search.cpp` (`g++ -O3 -std=c++17`) into `build/`;
2. runs the exact search on all 19 layers of table (1.4), asserting
   `profile_matches=0` and `eq=0` (and printing candidate counts, max $m$,
   groups, leaves);
3. independently re-enumerates candidates in Python for the four requested
   layers $(4,9),(5,10),(6,12),(7,14)$ and checks count/$m_{\max}$ agreement
   with C++ and all identities $m=1+h+p_q+\alpha_q$,
   $n=1+h-T$, $s=T+\alpha_q$, $qs=n\Delta+\rho+p_q$;
4. brute-checks structural Lemma 1 and admissibility Lemma 2 for $u=8$
   against direct partition/admissibility enumeration at $t=17,18,19$, and
   verifies the exact 64-shape/128-profile symbolic statistics including
   the identity of the two failures (2.4);
5. checks the forced positive-target choices for the two failures
   ($(2,1,1,0,0)$ and $(1,1,1,0,0,0)$) and the identity $a-v-2=-1$;
6. runs the supplementary exact search on the two $u=8$ fail profiles for
   $q=29,\dots,60$: profile matches occur (2,814 placements) but every one
   fails the Kunz inequalities (`kunz_valid=0`, `eq=0`), agreeing with the
   analytic Kunz obstruction of §2.2;
7. writes `certificate.json`.

All arithmetic is exact integer; there is no floating point anywhere.

---

## 5. Scope limits and open parts

* **Not proved:** the target (T) $W_0+p_q\ge0$, Wilf's conjecture, the
  general equality conjecture (E), the $p_q=0$ class $E_0$, and the
  diagonals $u\ge9$.  Theorem 2 excludes equality on $u=8$; for the two
  exceptional profiles it shows no valid Kunz vector realizes the required
  profile counts, not strict positivity of $W_0+p_q$.
* **Dependencies:** the finite search relies on the strict-parent lemma
  and the profile/Hall necessary conditions established and verified in
  prior accepted packages (`results/shallow-target-3.md` and m6).  The
  analytic $u=8$ proof also uses m6 Lemmas 1–2; `verify.py` re-checks these
  lemmas and the $u=8$ symbolic profile table directly at small $t$ and
  symbolically.
* **Unexplored:** $u\ge9$ (where m6 records 9 failing profiles at $u=9$
  and 20 at $u=10$); the finite layers $(q,\Delta)$ beyond the 19 listed
  are not certified here.
