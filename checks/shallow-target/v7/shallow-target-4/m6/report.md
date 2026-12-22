# Member m6 report — dominant-part doubling and strict target positivity for all diagonal layers $u\ge 5$

**Swarm.** `smxyo5fti`, member `m6`, registered direction `d5` (equality with $p_q>0$).  
**Files.** `report.md`, `verify.py`, `certificate.json`, `verify.out`.  
**Single exact reproduction command** (from this directory):
```bash
python3 verify.py
```
It uses Python integer arithmetic only, checks the finite audit assertions described in §5, writes `certificate.json`, and prints `ALL CHECKS PASSED`.

---

## 0. Outcome

Let $S\ne\mathbb N$ be a numerical semigroup with the notation of the task:
multiplicity $m$, conductor $c$, depth $q=\lceil c/m\rceil\ge2$,
$\rho=qm-c$, $n=|P\cap L|$, $s=m-|P|$, $\Delta=\ell-q$, and
\[
 W_0=n\Delta-qs+\rho,\qquad W_0+p_q=n\Delta-qs+\rho+p_q .
\]
Put $t:=q-1$ and
\[
 u:=\Delta-t=\Delta-q+1,
\]
so that $\Delta=t+u$.

> **Main Theorem (strict target positivity in the full diagonal $u\ge5$).**
> Assume $n\ge3$, $u\ge5$ and
> \[
> t\ge 2u+1\qquad\Longleftrightarrow\qquad q\ge 2u+2
> \qquad\Longleftrightarrow\qquad 3q\ge 2\Delta+4 .
> \tag{0.1}
> \]
> Then
> \[
> \boxed{\ q\,s<n\,\Delta\ }
> \tag{0.2}
> \]
> and consequently
> \[
> \boxed{\ W_0(S)+p_q(S)=n\Delta-qs+\rho+p_q>0\ } .
> \tag{0.3}
> \]
> In particular, equality $W_0(S)=-p_q(S)$ is impossible in this range,
> **regardless of the value of $p_q$** (so in particular also for $p_q>0$).

This extends the accepted m6 diagonal theorem of Shallow Target III
(`research/shallow-target-3/m6/report.md`, Theorem B), which covered
$u\in\{4,5,6,7\}$ and $q\ge2u+2$, to **every** $u\ge5$. Thus, together with
the prior $u=4$ case, the analytic diagonal now covers all $u\ge4$ in the
range $q\ge2u+2$. In particular the two previously exceptional $u=8$
profiles
\[
 (d,\mu)=(1,(3,2,2,1,1)),\qquad (1,(2,2,2,1,1,1))
\]
are eliminated analytically, as are all profiles for $u\ge9$ in the same
diagonal.

The new ingredient is a **dominant-part doubling lemma** (§3): when the
largest positive deficit is sufficiently dominant, Kunz closure for the
self-sum $w_a+w_a$ forces $2a\equiv0\pmod m$. The map $x\mapsto a+x$ is then
a fixed-point-free involution on nonzero residues; admissible witness pairs
are only cross-pairs with the dominant residue, and each positive target
consumes two distinct parts of the remaining partition while each zero
target consumes one. This gives the strong bound $2T+\alpha_q\le|\mu|$,
hence $s\le n-2$.

**Honest scope.** The report does not prove the general equality conjecture
$(E)$ outside the stated diagonal, does not prove that equality with
$p_q>0$ forces $p_q=0$ outside it, and does not settle the open finite
layers $(q,\Delta)=(4,9),(5,10),(6,12),(7,14)$. No counterexample to
target $(T)$, equality $(E)$, or Wilf's conjecture is claimed or found.

---

## 1. Notation and exact identities

For $S\ne\mathbb N$ let $m$ be its multiplicity, $c$ its conductor,
$q=\lceil c/m\rceil\ge2$ its depth, and $\rho=qm-c\in[0,m-2]$.
Write the Ap\'ery set with respect to $m$ as
\[
 \operatorname{Ap}(S,m)=\{w_0=0,w_1,\dots,w_{m-1}\},\qquad
 w_r=r+m k_r\quad(1\le r\le m-1),\ k_r\ge1,
\]
and set
\[
 b_r=\begin{cases}
 q,&1\le r\le m-1-\rho,\\
 q-1,&m-\rho\le r\le m-1,
 \end{cases}
 \qquad d_r:=b_r-k_r\ge0,\qquad
 \Delta:=\sum_{r=1}^{m-1}d_r=\ell-q .
\tag{1.1}
\]
(Equivalently, $d_r=q-\lfloor(w_r+\rho)/m\rfloor$.)

Let $H=\{r:d_r>0\}$, $h=|H|$, $P$ the primitive set, $e=|P|=n+p_q$,
$s=m-e$, $T$ the number of decomposable nonzero Ap\'ery elements with
$d_r>0$, and $\alpha_q$ the number of decomposable nonzero Ap\'ery
elements with $d_r=0$. Then the standard partition of the nonzero Ap\'ery
elements gives
\[
 s=T+\alpha_q,\qquad n=1+h-T,\qquad m=1+h+p_q+\alpha_q,
\tag{1.2}
\]
and
\[
 W_0=n\Delta-qs+\rho,\qquad
 W_0+p_q=n\Delta-qs+\rho+p_q .
\tag{1.3}
\]
The target is $(T):W_0+p_q\ge0$, i.e. $qs\le n\Delta+\rho+p_q$; equality
$W_0=-p_q$ is $qs=n\Delta+\rho+p_q$.

Let
\[
 \lambda=(\lambda_1\ge\lambda_2\ge\cdots\ge\lambda_h>0)
\tag{1.4}
\]
be the partition of $\Delta$ formed by the positive deficits $\{d_r>0\}$;
here every part is $\le q-1=t$ because $k_r\ge1$. For $t=q-1$, define
\[
 N_t(\lambda):=\#\{(i,j):1\le i\le j\le h,\ \lambda_i+\lambda_j\ge t\}.
\tag{1.5}
\]

Throughout, if $w_r=w_i+w_j$ is a decomposition into nonzero Ap\'ery
elements, call $\{i,j\}$ a witness pair.

---

## 2. Two preliminary lemmas

### 2.1 Strict-parent lemma (recalled and proved)

> **Lemma 1 (strict-parent).** If $w_r=w_a+w_b$ with $a,b\in\{1,\dots,m-1\}$, then
> \[
>  d_a,d_b\ge d_r+1,\qquad
>  d_a+d_b-d_r\in
>  \begin{cases}
>  \{q,q+1\},&\rho=0,\\
>  \{q-1,q,q+1\},&\rho>0.
>  \end{cases}
> \tag{2.1}
> \]

**Proof.** Put $j_s:=\lfloor(w_s+\rho)/m\rfloor=q-d_s$ and
$u_s:=w_s+\rho-j_sm\in[0,m)$. Since
$w_r+\rho=(w_a+\rho)+(w_b+\rho)-\rho$, we get
\[
 j_r=j_a+j_b+\kappa,\qquad
 \kappa:=\Bigl\lfloor\frac{u_a+u_b-\rho}{m}\Bigr\rfloor\in\{-1,0,1\}.
\]
Every nonzero Ap\'ery element is $\ge m$, so
$w_r=w_a+w_b\ge w_a+m$. The intervals of equal $j$-value have length $m$,
hence $j_r\ge j_a+1$ and $j_r\ge j_b+1$. Thus
$d_a=q-j_a\ge q-j_r+1=d_r+1$, and similarly $d_b\ge d_r+1$. Also
\[
 d_a+d_b-d_r=q-(j_a+j_b-j_r)=q+\kappa\in\{q-1,q,q+1\}.
\]
If $\rho=0$, then $u_a,u_b\ge0$, so $\kappa\in\{0,1\}$. $\square$

Immediate consequence: every witness pair $(a,b)$ for any decomposable
$w_r$ satisfies
\[
 d_a+d_b\ge d_r+q-1\ge q-1=t .
\tag{2.2}
\]
Distinct decomposable Ap\'ery elements have distinct witness pairs: if
the same unordered pair $\{a,b\}$ gave both $w_r$ and $w_{r'}$, then
$w_r=w_a+w_b=w_{r'}$, so $r=r'$ (Ap\'ery elements have distinct residues
modulo $m$). Therefore
\[
 \boxed{\ s\le N_t(\lambda).\ }
\tag{2.3}
\]

### 2.2 Largest-part consequence of the structural lemma

We use the following consequence of the structural Lemma 1 of Shallow
Target III (`research/shallow-target-3/m6/report.md`, §2); a short proof
is included for completeness.

> **Lemma 2 (largest part under $N_t\ge4$).** Let $u\ge2$, $t\ge2u+1$, and
> let $\lambda$ be a partition of $\Delta=t+u$ with all parts $\le t$.
> If $N_t(\lambda)\ge4$, and $\lambda_1$ is the largest part, then
> \[
>  0\le d_0:=t-\lambda_1\le \Bigl\lfloor\frac u2\Bigr\rfloor .
> \tag{2.4}
> \]
> In particular
> \[
>  \lambda_1=t-d_0\ge t-\Bigl\lfloor\frac u2\Bigr\rfloor .
> \tag{2.5}
> \]

**Proof.** Write $\lambda_1\ge\cdots\ge\lambda_h$.

First $h\ge3$, because with $h\le2$ there are at most the three unordered
pairs $(1,1),(1,2),(2,2)$.

No pair of two distinct occurrences among $\lambda_2,\dots,\lambda_h$ can
qualify. Indeed, if $2\le i<j\le h$ had $\lambda_i+\lambda_j\ge t$,
then the complementary sum would be
\[
 \Delta-(\lambda_i+\lambda_j)\le(t+u)-t=u.
\]
The complement contains $\lambda_1$, so $\lambda_1\le u$; then every part
is $\le u$, hence every pair sum is at most $2u<t$, contradicting
$N_t\ge4$.

Put $d_0:=t-\lambda_1\ge0$, let
\[
 c:=\#\{i\ge2:\lambda_i\ge d_0\},\qquad
 s_0:=\#\{i\ge2:\lambda_i\ge t/2\}.
\]
The cross-pairs with the first occurrence that qualify are exactly the
$c$ pairs with $\lambda_i\ge d_0$. Also $s_0\le1$: two such parts would
have sum $\ge t$ and form a prohibited distinct pair among
$\lambda_2,\dots,\lambda_h$. If $\lambda_1<t/2$, then every part is
$<t/2$, so no pair qualifies, contradiction. Hence $\lambda_1\ge t/2$
and $(1,1)$ qualifies. Thus
\[
 N_t(\lambda)=1+c+s_0.
\tag{2.6}
\]
If $c\le2$, then $N_t\ge4$ forces $c=2$ and $s_0=1$. Pick
$\lambda_i\ge t/2$; since $d_0=t-\lambda_1\le t/2\le\lambda_i$, this
part is among the $c$ parts counted by $c$, and there is at least one
further part $\ge d_0$. Therefore
\[
 u+d_0=\sum_{i\ge2}\lambda_i\ge t/2+d_0,
\]
so $t/2\le u$, contradicting $t\ge2u+1$. Hence $c\ge3$.

Now
\[
 u+d_0=\sum_{i\ge2}\lambda_i\ge c\,d_0\ge3d_0,
\]
so $2d_0\le u$, i.e. $d_0\le\lfloor u/2\rfloor$. This proves (2.4). (In
fact, the same sum argument with $s_0=1$ gives
$u+d_0\ge t/2+2d_0$, hence $u\ge t/2+d_0>u$, contradiction; so actually
$s_0=0$, though we do not need this here.) $\square$

---

## 3. New dominant-part doubling lemma

> **Lemma 3 (dominant part forces an involution).** Assume $u\ge2$,
> $t\ge2u+1$, and let $\lambda$ be a partition of $\Delta=t+u$ with
> largest part $\lambda_1=t-d_0$ (so $0\le d_0\le t$). Suppose
> $N_t(\lambda)\ge4$ and
> \[
>  \lambda_1>u+3.
> \tag{3.1}
> \]
> Let $a\in\{1,\dots,m-1\}$ be the Ap\'ery residue carrying the unique
> part $\lambda_1$, so $d_a=\lambda_1$. Then:
> 1. all qualifying pairs counted by $N_t(\lambda)$ are the self-pair
>    $(a,a)$ and the cross-pairs $(a,r_i)$ with residues $r_i$ of parts
>    of $\mu:=(\lambda_2,\dots,\lambda_h)$, and at least three such cross
>    pairs qualify;
> 2. $2a\equiv0\pmod m$;
> 3. if $T$ is the number of positive-deficit decomposable nonzero Ap\'ery
>    elements and $\alpha_q$ the number of zero-deficit decomposable ones
>    in $S$, then
>    \[
>     2T+\alpha_q\le h-1.
>    \tag{3.2}
>    \]
>    Consequently $s=T+\alpha_q\le n-2$.

**Proof.** Let $\mu=(\mu_1,\dots,\mu_{h-1})$ be the parts after
$\lambda_1$ (multiplicity retained), and put $d_0=t-\lambda_1$.

**(1) Qualifying pairs.** First, no pair of two distinct parts of $\mu$
can qualify, nor can a loop of a part of $\mu$ qualify. For a distinct
pair $\mu_i,\mu_j$ with $i<j$, qualification $\mu_i+\mu_j\ge t$ would
give complement sum $\le u$ containing $\lambda_1$, so
$\lambda_1\le u$, contradicting (3.1). For a loop
$2\mu_i\ge t$, we have $\lambda_1\ge\mu_i$ and hence
$\lambda_1+\mu_i\ge2\mu_i\ge t$; we will see below $s_0=0$ under
$t\ge2u+1$ and (3.1). More directly now:
if $s_0:=\#\{i\ge2:\lambda_i\ge t/2\}$, two such parts would be a
prohibited distinct qualifying pair, so $s_0\le1$. If $\lambda_1<t/2$,
then every part is $<t/2$ and no pair qualifies; hence $\lambda_1\ge t/2$
and $(a,a)$ qualifies. Let $c:=\#\{i\ge2:\lambda_i\ge d_0\}$, the number
of cross-pairs $(a,\mu_i)$ with $\lambda_1+\mu_i\ge t$. Then
$N_t=1+c+s_0\ge4$. Since $c\ge2$ if $s_0=1$, we get, exactly as in
Lemma 2, $u+d_0=\sum\mu_i\ge t/2+d_0$, contradicting $t/2>u$ (which
follows from $t\ge2u+1$). Thus $s_0=0$. Hence $N_t=1+c\ge4$ and $c\ge3$.
So the only qualifying pairs are $(a,a)$ and the $c\ge3$ cross-pairs
$(a,r_i)$ with $\mu_i\ge d_0$. This proves (1).

For later use, since at least three parts of $\mu$ are $\ge d_0$ and
\[
 \sum_i\mu_i=\Delta-\lambda_1=t+u-(t-d_0)=u+d_0,
\tag{3.3}
\]
any part of $\mu$ satisfies
\[
 \mu_i\le (u+d_0)-2d_0=u-d_0.
\tag{3.4}
\]
(Indeed, if $\mu_i$ is one of the parts $\ge d_0$, the other two such
parts contribute at least $2d_0$; if $\mu_i<d_0$, then
$\mu_i<d_0\le u/2\le u-d_0$ because $3d_0\le u+d_0$ gives
$d_0\le u/2$.)

**(2) The doubling congruence.** Let $k_a$ be the Kunz coordinate of
$w_a$. Since $d_a=\lambda_1=t-d_0$ and $b_a\le q=t+1$,
\[
 k_a=b_a-d_a\le q-(t-d_0)=1+d_0.
\tag{3.5}
\]
Suppose $r:=(2a\bmod m)\in\{1,\dots,m-1\}$ is nonzero. Write
$2a=r+\sigma m$ with $\sigma\in\{0,1\}$. Since $w_a+w_a\in S$ has
residue $r$, Ap\'ery minimality gives $w_a+w_a\ge w_r$, i.e.
\[
 k_r\le 2k_a+\sigma\le 2(1+d_0)+1=2d_0+3.
\]
Using $k_r=b_r-d_r\ge(q-1)-d_r$ we obtain
\[
 d_r\ge (q-1)-(2d_0+3)=q-2d_0-4=t-2d_0-3.
\tag{3.6}
\]
Now
\[
 t-2d_0-3=(t-d_0)-d_0-3=\lambda_1-d_0-3
 >u-d_0
\tag{3.7}
\]
by (3.1). By (3.4), no part of $\mu$ has deficit larger than $u-d_0$,
and $d_r=0$ is also smaller. Also $r\ne a$ (otherwise $a\equiv0\pmod m$,
impossible), and the only residue carrying the largest part $\lambda_1$
is $a$ itself. Thus (3.6) contradicts (3.7). Hence $r=0$, i.e.
\[
 2a\equiv0\pmod m.
\tag{3.8}
\]
In particular $m$ is even and $a=m/2$.

**(3) The involution and the count $2T+\alpha_q\le h-1$.** On nonzero
residues, define
\[
 \varphi(x):=a+x\pmod m.
\]
By (3.8), $\varphi(\varphi(x))=x$; $\varphi$ has no fixed point because
$a\not\equiv0\pmod m$; and for any residue $r_i$ of a part of $\mu$,
$\varphi(r_i)\ne0$ because $\varphi(r_i)=0$ would give $r_i=a$.
Moreover, if an actual witness pair for a decomposable $w_r$ is
$(a,r_i)$ then necessarily
\[
 r\equiv a+r_i\equiv\varphi(r_i)\pmod m.
\tag{3.9}
\]
By part (1) and Lemma 1, every decomposable nonzero Ap\'ery element has
a witness pair of the form $(a,r_i)$ (the self-pair $(a,a)$ has residue
$0\bmod m$ by (3.8) and cannot equal a positive Ap\'ery element $w_r$).
Distinct decomposable elements use distinct pairs, hence distinct
indices $i$.

For each of the $T$ positive-deficit decomposable elements choose one
witness pair $(a,r_i)$; call the set of indices $I_+$, so $|I_+|=T$.
For each of the $\alpha_q$ zero-deficit decomposable elements choose one
witness pair $(a,r_i)$; call the set $I_0$, so $|I_0|=\alpha_q$.
The two sets are disjoint (same pair has a unique sum).

If $i\in I_+$, then $\varphi(r_i)$ carries a positive deficit, hence is
the residue $r_j$ of some part $\mu_j$ of $\mu$. Lemma 1 gives
\[
 \mu_j=d_a+d_{\mu_i}-C
 =(t-d_0)+\mu_i-(t+\delta)
 =\mu_i-d_0-\delta <\mu_i,
\tag{3.10}
\]
where $\delta\in\{0,1,2\}$ (or $\{1,2\}$ if $\rho=0$) and
$d_0+\delta\ge1$ (the strict parent inequality
$\mu_i\ge\mu_j+1$). In particular $r_j\ne r_i$.

We claim that the target index $j$ cannot itself be active (i.e. cannot
be in $I_+\cup I_0$). Indeed, if $j$ were active, its target residue
would be $\varphi(r_j)=r_i$ by the involution (3.8). A strict-parent
pair at $(a,r_j)$ would then give
\[
 d_{r_i}=\mu_i=\mu_j-d_0-\delta'<\mu_j,
\]
contradicting (3.10) ($\mu_j<\mu_i$). So $j$ is inactive.

Let $J_+$ be the set of target indices $j$ arising from $I_+$. It has
size $T$ (distinct targets give distinct residues and hence distinct
indices) and is disjoint from $I_+\cup I_0$. For $i\in I_0$, the target
residue $\varphi(r_i)$ has zero deficit, so it is not any $\mu_j$ index,
hence $I_0$ is also disjoint from $J_+$. Therefore the three disjoint
sets $I_+$, $J_+$, $I_0$ of indices in $\{1,\dots,h-1\}$ have total size
\[
 2T+\alpha_q\le h-1.
\tag{3.11}
\]
Finally, from (1.2),
$n=1+h-T=2+(h-1)-T$, while $s=T+\alpha_q$. By (3.11),
\[
 s=T+\alpha_q\le T+\bigl((h-1)-2T\bigr)=(h-1)-T=n-2.
\tag{3.12}
\]
This completes the proof of Lemma 3. $\square$

---

## 4. Proof of the Main Theorem

Let $n\ge3$, $u\ge5$ and $t\ge2u+1$ (equivalently $q\ge2u+2$). Let
$\lambda$ be the partition of positive deficits of $\Delta=t+u$.

### Case 1: $N_t(\lambda)\le3$

By (2.3), $s\le N_t(\lambda)\le3$. Since $n\ge3$ and
$\Delta=t+u\ge t+5=q+4>q$, we have
\[
 qs\le3q<3\Delta\le n\Delta .
\tag{4.1}
\]

### Case 2: $N_t(\lambda)\ge4$

By Lemma 2, the largest part $\lambda_1=t-d_0$ satisfies
$d_0\le\lfloor u/2\rfloor$. Hence
\[
 \lambda_1\ge 2u+1-\Bigl\lfloor\frac u2\Bigr\rfloor
 =u+3+\Bigl(\Bigl\lceil\frac u2\Bigr\rceil-2\Bigr)
 >u+3,
\tag{4.2}
\]
because $u\ge5$ gives $\lceil u/2\rceil-2\ge1$. Thus the hypotheses of
Lemma 3 hold. Its conclusion gives $s\le n-2$. Since $n\ge3$ and
$\Delta>q$,
\[
 qs\le q(n-2)<qn<n\Delta .
\tag{4.3}
\]
In both cases $qs<n\Delta$. Therefore
\[
 W_0+p_q=n\Delta-qs+\rho+p_q\ge(n\Delta-qs)>0,
\tag{4.4}
\]
which proves (0.2)–(0.3). Equality $W_0=-p_q$ would give
$W_0+p_q=0$, impossible. $\square$

### Corollary (u=8 exceptional profiles eliminated)

For $u=8$ and $t\ge17$ ($q\ge18$), the Main Theorem applies and rules out
all structured profiles, including the two profiles
$(d,\mu)=(1,(3,2,2,1,1))$ and $(1,(2,2,2,1,1,1))$ that survived the
profile-level Hall inequality $A\le n$ in Shallow Target III. Explicitly,
in those two cases equality with $n<s$ required $T=3$ and respectively
$\alpha_q=2$ or $3$, so $2T+\alpha_q$ equals $8>|\mu|=5$ or $9>|\mu|=6$,
contradicting (3.11). This is recorded in `certificate.json`.

---

## 5. Verification and finite audit

The theorem itself is analytic and does not depend on any finite search.
`verify.py` performs the following exact integer checks:

1. **Kunz-box audit.** It enumerates every valid Kunz vector with
   $2\le m\le6$ and $1\le k_r\le12$ (61,525 rows), recomputes
   $w_r,c,q,\rho,\Delta,\ell,e,s,n,p_q,T,\alpha_q,h,W_0,W$ from the
   definitions, and checks:
   - the exact identities (1.2)–(1.3) for all $q\ge2$ rows;
   - the strict-parent Lemma 1 on every witness pair (0 failures);
   - on all 1,382 rows satisfying $n\ge3$, $u\ge5$, $t\ge2u+1$:
     $W_0+p_q>0$ in every row and $s\le n$ in every row (0 violations);
   - across all $q\ge2$ rows in the box there are 0 target-negative rows
     and every target-equality row has the known two-generated shape
     $n=2$, $p_q=0$.
2. **Dominant-part arithmetic.** For every $5\le u\le500$ and
   $0\le d_0\le\lfloor u/2\rfloor$, it verifies exactly the strict
   inequality
   \[
    t_{\min}-2d_0-3>u-d_0,\qquad t_{\min}=2u+1,
   \]
   and $\lambda_1=t_{\min}-d_0>u+3$ (62,992 pairs), plus the counting
   implication $2T+\alpha\le|\mu|\Rightarrow s\le n-2$ on all small
   integer combinations (45,100 checks).
3. **Partition consequence.** It independently enumerates all partitions
   of $t+u$ with parts $\le t$ for $u\in\{5,6,7,8\}$ and
   $t\in\{2u+1,2u+2\}$, and verifies that every partition with
   $N_t(\lambda)\ge4$ has largest part $>u+3$ (8,084 partitions, 280 with
   $N_t\ge4$, 0 failures).
4. **u=8 exceptional profiles.** It verifies the two counting violations
   $2T+\alpha_q>|\mu|$ described above.

Saved output (`verify.out`):
```
[1] Kunz box audit: rows=61525 covered=1382 strict_parent_fail=0 theorem_viol=0
[2] Dominant-part arithmetic: pairs=62992 all_strict=True counting_checks=45100
[3] Partition consequence: u=[5, 6, 7, 8] partitions=8084 N>=4=280 failures=0
[4] u=8 exceptional profiles: ['2T+alpha=8>|mu|=5', '2T+alpha=9>|mu|=6']
ALL CHECKS PASSED
```

---

## 6. Scope, relation to prior results, and open gaps

1. **What is proved.** The Main Theorem proves strict target inequality
   $W_0+p_q>0$ (and hence excludes equality $W_0=-p_q$) for all
   $n\ge3$ semigroups in the diagonal range $u\ge5$, $q\ge2u+2$. Together
   with prior Shallow Target III results (which cover $u\le7$) and the
   $u=4$ case, this covers every $u\ge4$ for $q\ge2u+2$. It is independent
   of $p_q$.
2. **What is not proved.** The general equality conjecture $(E)$ remains
   open outside the proved layers. In particular, it is still not proved
   that every equality $W_0=-p_q$ with $p_q>0$ is impossible in the
   complementary wedge ($q<2u+2$, or $u\le3$ with large $q$), nor that
   equality forces $p_q=0$ and the semigroup two-generated. The finite
   layers $(q,\Delta)=(4,9),(5,10),(6,12),(7,14)$ and the $p_q=0$ class
   $E_0$ are untouched here.
3. **No counterexample.** No counterexample to $(T)$, $(E)$ or Wilf's
   conjecture was found. Exact box checks are corroborating evidence
   only, not a proof of the general conjectures.
