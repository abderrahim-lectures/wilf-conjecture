# Member m6 report — equality $W_0=-p_q$ beyond $\Delta\le q+2$: the diagonal layers $\Delta=q+3$, $q+4$ and further target positivity

**Swarm.** `smxyih9bx`, member `m6`, registered direction `d2` (Goal 1, equality layers).
**Files.** `report.md`, `verify.py`, `prof_check.cpp` (copied verbatim from
`research/shallow-target-2/m5/prof_check.cpp`), `certificate.json` (written by
`verify.py`).
**Single exact reproduction command** (from this directory):
```bash
python3 verify.py
```
It uses exact integers only (Python `int` and C++ `int`/`long long`; no floating
point occurs in any assertion), compiles `prof_check.cpp` into `build/prof_check`,
runs all finite layers and all symbolic/structural checks, writes
`certificate.json`, and prints `ALL CHECKS PASSED` (about two minutes on the
current VM; the slowest single layer is $(q,\Delta)=(4,8)$).

---

## 0. Outcome

Let $S\ne\mathbb N$ be a numerical semigroup with the notation of the task
($q\ge2$, $\Delta=\ell-q$, $n=|P\cap L|$, etc.). Combining the already
established layers $\Delta\le q+2$ (`results/shallow-target-2.md` Theorem 1.1,
proved by m5, m7 and the coordinator) and the cases $q\le3$, $n\le2$ (m5 §2)
with the new results below gives:

> **Theorem A (equality layers beyond $\Delta\le q+2$).** For $q\ge4$ and
> $n=|P\cap L|\ge3$, equality $W_0(S)=-p_q(S)$ is impossible whenever
> \[
> \Delta\le q+4\quad(q\ge4),\qquad
> \Delta\le q+5\quad(q\ge6),\qquad
> \Delta\le q+6\quad(q\ge7).
> \tag{0.1}
> \]
> Equivalently, no equality occurs in the layers
> \[
> \Delta=q+3\ (q\ge4),\quad \Delta=q+4\ (q\ge4),\quad
> \Delta=q+5\ (q\ge6),\quad \Delta=q+6\ (q\ge7).
> \tag{0.2}
> \]

Consequently the equality conjecture (E) is now proved on the following
strictly larger range: $q\le3$; or $n\le2$; or $q\ge4$, $n\ge3$ and
$\Delta\le q+4$; or $q\ge6$, $n\ge3$ and $\Delta\le q+5$; or $q\ge7$, $n\ge3$
and $\Delta\le q+6$. In this range the equality semigroups are exactly the
two-generated semigroups $\langle m,a\rangle$ with $m\ge3$, $\gcd(m,a)=1$
(as established in m5 §2; nothing new is needed for the converse).

The genuinely new layers are proved in two ways:
* **Analytic diagonal argument** for $u:=\Delta-q+1\in\{4,5,6,7\}$ and
  $q\ge 2u+2$ (i.e. $(u,q)=(4,\ge10),(5,\ge12),(6,\ge14),(7,\ge16)$):
  the structural Lemma 1 below shows that any positive-deficit partition
  $\lambda$ with at least four pairs of parts summing to $\ge q-1$ has the
  shape $(t-d,\mu)$ with $t=q-1$, $0\le d\le\lfloor u/2\rfloor$ and
  $\mu\vdash u+d$ having at least three parts $\ge d$. Lemma 2 gives the
  exact admissible pairs in terms of $(d,\mu)$. An exact finite check over
  all $(d,\mu)$ for these four $u$ then gives $s\le A\le n$ (or $s\le3\le n$
  if there are at most three qualifying pairs). Since $\Delta>q$, this
  yields the **strict target inequality**
  \[
  qs<n\Delta,\qquad\text{hence}\qquad W_0(S)+p_q(S)>0,
  \tag{0.3}
  \]
  in these analytic ranges. In particular equality is impossible there.
* **Exact finite profile/Kunz verification** for the remaining small $q$ in
  each diagonal: $(q,q+3)$ for $4\le q\le9$; $(q,q+4)$ for $4\le q\le11$;
  $(q,q+5)$ for $6\le q\le13$; $(q,q+6)$ for $7\le q\le15$. These are the
  `prof_check.cpp` outputs listed in §4 (all `eq_nonstd=0`).

The smallest layers not excluded by this package are, for $n\ge3$:
\[
(q=4,\Delta\ge9),\qquad(q=5,\Delta\ge10),\qquad
(q=6,\Delta\ge12),\qquad(q=7,\Delta\ge14),\qquad
q\ge8,\ \Delta\ge q+7 .
\tag{0.4}
\]
(For $q=4,\Delta=9$ and $q=5,\Delta=10$ the profile enumeration has
respectively 323/351 candidates with max $m=42/35$; the $q=5,\Delta=10$
enumeration did not finish in 60 s and was not included. For $q\ge8$ and
$\Delta=q+7$ the symbolic profile stage has $n<A$ shapes for large $q$,
so a different argument is needed; see §6.)

---

## 1. Exact identities and the profile reduction (recalled)

For a numerical semigroup $S\ne\mathbb N$ put $t:=q-1$. The Kunz deficits
$d_r=b_r-k_r$ are nonnegative with sum $\Delta$, and every part satisfies
$d_r\le q-1=t$. Let $h$ be the number of positive parts, let $\lambda$ be
the partition of $\Delta$ formed by the positive deficits, let $T$ be the
number of positive-deficit decomposable nonzero Apéry elements, and let
$\alpha_q$ be the number of decomposable Apéry elements in level $q$
(deficit $0$). Then (m5 §3.1, equations (3.1)–(3.2)):
\[
 n=1+h-T,\qquad s=T+\alpha_q,\qquad m=1+h+p_q+\alpha_q,
\tag{1.1}
\]
and the identity $W_0=n\Delta-qs+\rho$ gives
\[
 W_0=-p_q\quad\Longleftrightarrow\quad q\,s=n\Delta+\rho+p_q,
\qquad
W_0+p_q=n\Delta-qs+\rho+p_q.
\tag{1.2}
\]
The strict-parent lemma (m5 §3.2) says that if $w_r=w_i+w_j$ is a
decomposition of a nonzero Apéry element of deficit $v=d_r$ with parent
deficits $a=d_i$, $b=d_j$, then
\[
 a,b\ge v+1,\qquad a+b-v\in C_\rho,\qquad
 C_\rho=\begin{cases}
 \{q,q+1\},&\rho=0,\\
 \{q-1,q,q+1\},&\rho>0.
 \end{cases}
\tag{1.3}
\]
In terms of $t=q-1$, write $C=t+\delta$ with
\[
 \delta\in D_\rho:=\begin{cases}\{1,2\},&\rho=0,\\
 \{0,1,2\},&\rho>0.\end{cases}
\tag{1.4}
\]
A pair of part occurrences $(a,b)$ (with $a=b$ allowed, using one occurrence
twice) is **admissible** for a target deficit $v$ if there is
$\delta\in D_\rho$ with
\[
 v=a+b-t-\delta,\qquad 0\le v\le q-2=t-1,\qquad a,b\ge v+1,
\tag{1.5}
\]
and $v=0$ or $v$ is a part (value) of $\lambda$. Every decomposable nonzero
Apéry element chooses a witness pair (1.3), and distinct targets have
distinct unordered pairs of residues, hence distinct part-occurrence pairs;
therefore
\[
 s\le A:=\#\{\text{admissible pairs of part occurrences of }\lambda\}.
\tag{1.6}
\]
Moreover, if $T_v$ denotes the number of positive-deficit decomposable
elements of deficit $v>0$, then $T=\sum_{v>0}T_v$, $T_v\le m_v(\lambda)$
(the multiplicity of the part $v$), and for every subset $\mathcal S$ of
positive values present in $\lambda$,
\[
 \sum_{v\in\mathcal S}T_v
 \ \le\
 \#\{\text{pairs admissible for some }v\in\mathcal S\}.
\tag{1.7}
\]
Indeed the witnesses for distinct positive targets are distinct pairs.
Condition (1.7) is the positive part of the Hall necessary condition.

---

## 2. Structural Lemma for large $t$

Throughout this section $u\ge2$ and $\Delta=t+u$ with $t=q-1$. For a
partition $\lambda=(\lambda_1\ge\cdots\ge\lambda_h\ge1)$ of $t+u$ with
parts $\le t$, put
\[
 N_t(\lambda):=\#\{(i,j):1\le i\le j\le h,\ \lambda_i+\lambda_j\ge t\}.
\tag{2.1}
\]
(The pair $(i,i)$ means using the one occurrence $\lambda_i$ twice.)

> **Lemma 1 (structure of $N_t\ge4$).** Let $u\ge2$, $t\ge2u+1$, and let
> $\lambda$ be a partition of $t+u$ with all parts $\le t$. Then
> $N_t(\lambda)\ge4$ if and only if there are an integer
> $d\in\{0,1,\dots,\lfloor u/2\rfloor\}$ and a partition $\mu$ of $u+d$
> such that
> \[
> \lambda=(t-d)\cup\mu,\qquad
> \#\{i:\mu_i\ge d\}\ge3,
> \tag{2.2}
> \]
> and $t-d\ge\max\mu$ (automatic for $t\ge2u+1$, $d\le u/2$). In this case
> no part of $\mu$ is $\ge t/2$, all parts of $\mu$ are $<t/2$, and
> \[
> N_t(\lambda)=1+\#\{i:\mu_i\ge d\}.
> \tag{2.3}
> \]

**Proof.** Assume $N_t(\lambda)\ge4$.
*If $h\le2$*, there are at most three unordered pairs of occurrences
(two self-pairs and one cross-pair), so $h\ge3$.

We first claim that no qualifying pair $(i,j)$ can have $2\le i\le j\le h$
with $i<j$. Indeed, for a pair of two distinct occurrences among
$\lambda_2,\dots,\lambda_h$, its complement has sum
$t+u-(\lambda_i+\lambda_j)\le u$ and contains $\lambda_1$ and $h-3$
further positive parts, so $\lambda_1+h-3\le u$; in particular
$\lambda_1\le u$. Then all parts are $\le u$, so
$\lambda_i+\lambda_j\le2u<t$, contradiction.

Put $d:=t-\lambda_1\ge0$ (as $\lambda_1\le t$). Let
\[
 c:=\#\{i\ge2:\lambda_i\ge d\},\qquad
 s_0:=\#\{i\ge2:\lambda_i\ge t/2\}.
\]
The cross-pairs $(\lambda_1,\lambda_i)$ qualifying are exactly the $c$ ones
with $\lambda_i\ge d$ (since $\lambda_1+\lambda_i\ge t\iff\lambda_i\ge d$).
By the claim, any other qualifying pair is a self-pair.
If $\lambda_1<t/2$, then all parts are $<t/2$ and there is no qualifying
pair, contrary to $N_t\ge4$; hence $\lambda_1\ge t/2$, so the self-pair
$(1,1)$ qualifies. Two parts of $\mu$ cannot both be $\ge t/2$, since their
cross-pair would be a qualifying pair among $\lambda_2,\dots,\lambda_h$,
violating the claim. Hence $s_0\in\{0,1\}$, and
\[
 N_t(\lambda)=1+c+s_0.
\tag{2.4}
\]
If $c\le2$, then $N_t\le4$, and $N_t=4$ would require $c=2$, $s_0=1$.
But $s_0=1$ means some $\lambda_i\ge t/2$; since $d=t-\lambda_1\le t/2$,
this $\lambda_i$ is one of the $c$ parts $\ge d$, and there is another
part of $\mu$ which is $\ge d$. Thus
\[
 u+d=\sum_{i\ge2}\lambda_i\ \ge\ t/2+d,
\]
so $t\le2u$, contradicting $t\ge2u+1$. Hence $c\ge3$.

It follows that $\sum_{i\ge2}\lambda_i=u+d\ge c\,d\ge3d$, so
$d\le u/2$. If $s_0=1$, choose $\lambda_i\ge t/2$; since $c\ge3$, there
are two further parts of $\mu$ which are $\ge d$, and then
\[
 u+d\ge t/2+2d,\qquad\text{so}\qquad u\ge t/2+d>u,
\]
a contradiction (using $t>2u$). Therefore $s_0=0$. Then (2.4) gives
$N_t=1+c\ge4$ and $c\ge3$.

Finally, every part of $\mu$ satisfies $\mu_i\le
\sum_{j\ge2}\lambda_j-2d=u-d$ (because at least two other parts of $\mu$
are $\ge d$; also $d\le u/2$ lets us subtract $2d$ from $u+d$). For
$t\ge2u+1$ this gives $2\mu_i\le2u-2d<t$, so no self-pair of $\mu$
qualifies; cross-pairs of two $\mu$ parts have sum at most
$\sum\mu=u+d\le3u/2<t$. Thus the only qualifying pairs are $(1,1)$ and
the $c$ pairs $(1,i)$ with $\mu_i\ge d$, proving
$N_t=1+c=1+\#\{i:\mu_i\ge d\}$. Also
$t-d\ge 2u+1-u/2\ge u+d\ge\max\mu$ because
$t-d-(u+d)=t-u-2d\ge2u+1-u-2d\ge1$ for $d\le u/2$. This establishes
(2.2) and (2.3).

Conversely, if $\lambda=(t-d)\cup\mu$ with $d\le u/2$, $\mu\vdash u+d$,
and $c:=\#\{i:\mu_i\ge d\}\ge3$, then $t-d\ge\max\mu$ as just checked (so
this is a valid nonincreasing partition), $2(t-d)\ge t$, and
$(t-d)+\mu_i\ge t\iff\mu_i\ge d$. Moreover, as above each $\mu_i\le u-d$
so $2\mu_i<t$ and any two parts of $\mu$ sum to at most $u+d<t$.
Hence $N_t=1+c\ge4$. $\square$

---

## 3. Admissible pairs and profile elimination in the structured range

> **Lemma 2 (admissibility for $(t-d,\mu)$).** Assume $u\ge3$,
> $t\ge2u+1$, and $\lambda=(t-d)\cup\mu$ satisfies Lemma 1 with
> $0\le d\le\lfloor u/2\rfloor$. Then:
> 1. the self-pair $(t-d,t-d)$ is not admissible;
> 2. a pair $(t-d,\mu_i)$ is admissible precisely for the deficits
>    \[
>    v=\mu_i-d-\delta,\qquad \delta\in D_\rho,
>    \tag{3.1}
>    \]
>    satisfying
>    \[
>    v\ge0,\qquad
>    \bigl(v=0\bigr)\ \text{or}\ \bigl(v>0,\ v\in\mu,\ d+\delta\ge1\bigr).
>    \tag{3.2}
>    \]
>    (The condition $v\le q-2$ is automatic here; so is the parent
>    condition for the first parent $t-d$.)
> 3. Consequently the admissible-pair set and the multiplicities of all
>    positive target deficits depend only on $(u,d,\mu)$ and on whether
>    $\rho=0$ or $\rho>0$, not on $t$.

**Proof.** Every admissible pair has sum $\ge C\ge t$ by (1.5), so by
Lemma 1 it is either the self-pair of $t-d$ or one of the cross-pairs
$(t-d,\mu_i)$.

*Self-pair.* Its sum is $2(t-d)=2t-2d$, so (1.5) gives
\[
 v=2(t-d)-C=t-2d-\delta,\qquad \delta\in D_\rho\subseteq\{0,1,2\}.
\]
If $v<0$ or $v>t-1$ it is inadmissible. Otherwise
$v\ge t-2d-2=2u+1-2d-2=2u-2d-1$. On the other hand, since at least two
parts of $\mu$ besides a largest part are $\ge d$,
$\max\mu\le u+d-2d=u-d$. Because $u\ge3$ and $d\le u/2$,
\[
 v\ge2u-2d-1>u-d=\max\mu
\]
(as $u-d-1\ge u/2-1>0$ for $u\ge3$, except that for $d=u/2$ one has
$u-d-1=u/2-1\ge0.5$ for $u\ge3$). Also $v>0$ in this range (at
$u=3,d=1$: $v\ge2u-2d-1=3>0$), and $v< t-d$ because
$v=t-2d-\delta<t-d$ unless $d=\delta=0$; when $d=\delta=0$ one has
$v=t>t-1$, already excluded. Thus a positive admissible $v$ would have
to be a part of $\lambda$, but it exceeds every part of $\mu$ and is
strictly smaller than $t-d$, impossible. Since $v>0$, it is also not
$0$. Hence the self-pair is inadmissible.

*Cross-pair.* Its sum is $t-d+\mu_i$, so (1.5) gives
$v=\mu_i-d-\delta$. The bounds are:
$\mu_i\le u-d$ (as above), so
$0\le v\le\mu_i\le u-d\le3u/2\le q-2=t-1$ for $t\ge2u+1$ and $u\ge1$
(actually $u-d\le u\le t-1$). The first parent satisfies
$t-d\ge v+1$ because $t-d-(v+1)=t-\mu_i+\delta-1\ge t-(u-d)-1\ge
u+d>0$. The second parent condition is $\mu_i\ge v+1$, i.e.
\[
 \mu_i\ge\mu_i-d-\delta+1\iff d+\delta\ge1.
\]
For $v=0$ this condition is automatic since then $\mu_i=d+\delta\ge1$.
Finally $v=0$ or $v$ must be a part of $\lambda$; since
$v\le\mu_i\le u-d<t-d$, this means $v=0$ or $v\in\mu$ (with its
multiplicity). This is exactly (3.2). $\square$

### Exact finite profile computation

For each $u\in\{4,5,6,7\}$ define the finite set of structured shapes
\[
 \mathcal P_u:=\Bigl\{(d,\mu):\ 0\le d\le\lfloor u/2\rfloor,\ 
 \mu\vdash u+d,\ \#\{i:\mu_i\ge d\}\ge3\Bigr\}.
\tag{3.3}
\]
(Lengths $|\mu|\le u+1$ are automatic for these parameters; see Lemma 1.)
Their counts are
\[
 |\mathcal P_4|=7,\qquad |\mathcal P_5|=13,\qquad
 |\mathcal P_6|=24,\qquad |\mathcal P_7|=39,
\tag{3.4}
\]
matching the brute-force partition lists at $t=2u+1$ (checked in
`verify.py` for $2u+1\le t\le2u+6$ against direct partition enumeration
and against the direct admissibility definition (1.5)).

For a fixed $u,d,\mu$ and $\rho$-regime, let $P(d,\mu)$ be the set of
cross pairs (3.1)–(3.2), and put
\[
 A(d,\mu):=|P(d,\mu)|,\qquad h:=1+|\mu|.
\tag{3.5}
\]
For a positive value $v$ occurring in $\mu$, let
$m_v$ be its multiplicity in $\mu$. Let $T_{\max}(d,\mu)$ be the maximum
of $\sum_{v>0}T_v$ over all integer vectors with
$0\le T_v\le m_v$ satisfying the positive Hall inequalities
\[
 \sum_{v\in\mathcal S}T_v
 \le \#\{\,\text{pairs in }P(d,\mu)\text{ admissible for some }v\in\mathcal S\,\}
 \quad\text{for all }\mathcal S\subseteq\{v>0\}.
\tag{3.6}
\]
(Clearly $T_{\max}$ is finite and computable exactly.) The exact
enumeration in `verify.py` gives the following table for $u=4,5,6,7$:
\[
\begin{array}{c|cccccc}
u & |\mathcal P_u| & \#(d,\mu,\text{regime}) &
 \max A & \max T_{\max} & \min_{T\le T_{\max},\,1+h-T\ge3}(1+h-T-A)
\\ \hline
4 & 7 & 14 & 5 & 1 & 1\\
5 & 13 & 26 & 6 & 2 & 0\\
6 & 24 & 48 & 7 & 2 & 0\\
7 & 39 & 78 & 8 & 2 & 0
\end{array}
\tag{3.7}
\]
In particular, for every $(d,\mu)$ and every regime, and every integer
$T$ with $0\le T\le T_{\max}$ and $1+h-T\ge3$, one has
\[
 A(d,\mu)\le 1+h-T.
\tag{3.8}
\]

> **Theorem B (analytic positivity).** Let $u\in\{4,5,6,7\}$ and
> $q\ge2u+2$ (so $t=q-1\ge2u+1$), and let $S$ be a numerical semigroup
> with $q=q(S)$, $n=|P\cap L|\ge3$, and $\Delta=t+u$.
> Then
> \[
> q\,s<n\,\Delta,\qquad\text{hence}\qquad W_0(S)+p_q(S)>0.
> \tag{3.9}
> \]
> In particular $W_0(S)\ne-p_q(S)$.

**Proof.** Let $\lambda$ be the positive-deficit partition of $\Delta$
(parts $\le t$). If $N_t(\lambda)\le3$, then by (1.6) $s\le N_t\le3$.
Since $n\ge3$ and $\Delta>q$ (as $u\ge2$),
\[
 qs\le3q<3\Delta\le n\Delta,
\]
giving (3.9).
Otherwise $N_t(\lambda)\ge4$. By Lemma 1,
$\lambda=(t-d)\cup\mu$ with $(d,\mu)\in\mathcal P_u$. Put $h=1+|\mu|$,
let $T$ be the actual number of positive-deficit decomposable elements,
and let $T_v$ be the numbers by deficit. Then $T=\sum_{v>0}T_v$. Since
positive target deficits are parts of $\mu$ (Lemma 2) and the witnesses
satisfy (1.7), we have $0\le T_v\le m_v$ and (3.6), so
$T\le T_{\max}(d,\mu)$. By (1.1), $n=1+h-T\ge3$, and by (3.8)
$A(d,\mu)\le n$. By (1.6), $s\le A(d,\mu)\le n$. Since $\Delta>q$,
\[
 qs\le qn<n\Delta,
\]
proving (3.9). $\square$

---

## 4. Exact finite layers

`prof_check.cpp` is the exact profile/Kunz verifier of m5 (copied verbatim).
For fixed $(q,\Delta)$ it:
1. enumerates all partitions $\lambda\vdash\Delta$ with parts $\le q-1$;
2. for both $\rho$-regimes, all $T_v\le m_v(\lambda)$ with
   $T=\sum T_v\le h-2$ (i.e. $n\ge3$), and all $\alpha_q\ge0$, keeps those
   satisfying all Hall inequalities (1.7) (including $v=0$);
3. solves $q(T+\alpha_q)=n\Delta+\rho+p_q$ for all $\rho\ge0$ in the
   prescribed regime, sets $p_q=q(T+\alpha_q)-n\Delta-\rho$ requiring
   $p_q\ge0$, $m=1+h+p_q+\alpha_q$, and keeps $\rho\le m-2$;
4. for every candidate, enumerates all injective residue placements of the
   multiset $\lambda$ in $\{1,\dots,m-1\}$, forms the Kunz vector
   $k_r=b_r-d_r$ (requiring $k_r\ge1$), checks all Kunz inequalities
   $k_r\le k_i+k_j+\lceil (i+j)/m\rceil$, and recomputes all invariants
   $(w_r,c,q,\rho,e,s,n,p_q,\ell,W_0,W)$ from the definition, testing
   $W_0=-p_q$.

The exact outputs on all finite layers used are below (all with
`eq_std=0` and `eq_nonstd=0`; the only equality semigroups in the whole
range are the standard two-generated ones with $n=2$, which are not in the
$n\ge3$ candidate search).

\[
\begin{array}{c|c|r|r|r|r}
u & q & \Delta & \text{candidates} & \max m & \text{valid Kunz vectors}\\ \hline
4&4&7&82&26&2\,108\,371\\
4&5&8&71&24&128\,588\\
4&6&9&13&10&536\\
4&7&10&12&12&752\\
4&8&11&0&0&0\\
4&9&12&6&15&931\\ \hline
5&4&8&168&31&14\,789\,685\\
5&5&9&165&29&2\,630\,391\\
5&6&10&43&14&18\,305\\
5&7&11&22&17&1\,009\\
5&8&12&9&11&233\\
5&9&13&8&13&298\\
5&10&14&0&0&0\\
5&11&15&6&15&931\\ \hline
6&6&11&123&32&270\,724\\
6&7&12&90&24&92\,017\\
6&8&13&15&17&2\,047\\
6&9&14&24&20&832\\
6&10&15&1&10&56\\
6&11&16&2&11&226\\
6&12&17&0&0&0\\
6&13&18&6&15&931\\ \hline
7&7&13&167&27&400\,498\\
7&8&14&42&14&9\,312\\
7&9&15&24&17&11\,982\\
7&10&16&4&9&80\\
7&11&17&4&11&135\\
7&12&18&1&10&56\\
7&13&19&2&11&226\\
7&14&20&0&0&0\\
7&15&21&6&15&931
\end{array}
\tag{4.1}
\]

All runs reported here are generated by `python3 verify.py`; it parses the
program output, asserts `eq_std=0` and `eq_nonstd=0` on every line, and
writes the full record into `certificate.json`.

---

## 5. Completing the proof of Theorem A

For $\Delta\le q+2$ and $q\ge4$, $n\ge3$, equality is impossible by
`results/shallow-target-2.md` Theorem 1.1 (m5/m7/coordinator). The cases
$q\le3$ and $n\le2$ are settled in m5 §2 (and the citations there), with
the equality semigroups exactly the two-generated $\langle m,a\rangle$,
$m\ge3$, $\gcd(m,a)=1$.

For the layers beyond $\Delta\le q+2$:
* $\Delta=q+3$ ($u=4$): $q\ge10$ by Theorem B; $4\le q\le9$ by table (4.1).
* $\Delta=q+4$ ($u=5$): $q\ge12$ by Theorem B; $4\le q\le11$ by table (4.1).
* $\Delta=q+5$ ($u=6$): $q\ge14$ by Theorem B; $6\le q\le13$ by table (4.1).
* $\Delta=q+6$ ($u=7$): $q\ge16$ by Theorem B; $7\le q\le15$ by table (4.1).

Taking the union over $\Delta$ gives (0.1) and Theorem A. $\square$

In particular, for $q\ge4$ the equality conjecture (E) is proved for all
$n\ge3$ with $\Delta\le q+4$; for $q=6$ this covers $\Delta\le11$; for
$q=7$ it covers $\Delta\le13$; for $q\ge8$ it covers $\Delta\le q+6$.

---

## 6. Scope limits and remaining open layers

This package does **not** prove the general equality conjecture (E), nor
Wilf's conjecture, nor any C1/C3 claim. Specifically:
1. **Open finite layers at $q=4,5,6,7$.** Table (4.1) leaves
   $(4,\Delta\ge9)$ and $(5,\Delta\ge10)$ untouched, and for $q=6$ the
   first open layer is $\Delta=12$, for $q=7$ it is $\Delta=14$. At
   $(q,\Delta)=(5,10)$ the exact profile enumeration has 351 candidates
   with $\max m=35$; our run did not finish within 60 s. At
   $(q,\Delta)=(4,9)$ there are 323 candidates with $\max m=42$; it was
   not attempted.
2. **Open diagonal $u\ge8$.** The structural lemma only gives
   $d\le u/2$ and a finite set of $(d,\mu)$; for $u=8$ the exact symbolic
   profile check produces two structured profiles with $1+h-T_{\max}<A$
   (namely $(d,\mu)=(1,(3,2,2,1,1))$ and $(1,(2,2,2,1,1,1))$ in the
   $\rho>0$ regime), so inequality $A\le n$ can fail at profile level for
   large $q$. (`verify.py` records these two profiles; they are not used in
   any theorem here.) For $u\ge9$ more such profiles exist. A different
   argument is required to extend the diagonal beyond $u=7$.
3. **$p_q>0$ and $p_q=0$ slices.** The equality question for arbitrary
   $\Delta$ (and the Wilf-equality set $E_0$ in the $p_q=0$ slice) remains
   open as described in prior reports; our exclusion is only in the
   stated layers.

---

## 7. Files and verification

* `report.md` — this report.
* `verify.py` — single exact reproduction command (`python3 verify.py`).
  It: (a) checks Lemma 1 and Lemma 2 against direct partition and
  admissibility enumeration for $u\in\{4,5,6,7\}$ and
  $2u+1\le t\le2u+6$; (b) computes the finite sets $\mathcal P_u$, the
  numbers $A$, $T_{\max}$ by exact integer Hall enumeration, and asserts
  (3.8) for all four $u$; (c) compiles `prof_check.cpp` with
  `g++ -O2 -std=c++17` into `build/prof_check` and runs all 31 finite
  layers of table (4.1), parsing and asserting `eq_std=0`,
  `eq_nonstd=0`; (d) writes `certificate.json` and prints
  `ALL CHECKS PASSED`.
* `prof_check.cpp` — verbatim copy of
  `research/shallow-target-2/m5/prof_check.cpp` (exact integer C++
  profile/Kunz verifier; provenance noted in the header of this report).
* `certificate.json` — deterministic output written by `verify.py`.
