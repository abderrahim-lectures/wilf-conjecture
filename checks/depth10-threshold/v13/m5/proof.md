# Boolean truncation-defect for q > 60: analytic large-n and interval theorems

Member m5, swarm `smxyigmus`, direction d6 (refutation-first exact
Kunz-coordinate enumeration).  Every assertion below is exact integer
algebra; the finite range is checked by `verify.py` with Python `int`
only.  Reproduction: `bash run.sh` in this directory.

## 1. Definitions

For integers q >= 4 and n >= 1 put
$$
B_q^{(k)}(n)=(q-k)\Bigl(n^2-\binom{n+k-1}{k}\Bigr),\qquad
B_q(n)=\min_{1\le k\le q} B_q^{(k)}(n),
$$
$$
\Phi_q(n)=B_q^{(q-1)}(n)=n^2-\binom{n+q-2}{q-1},\qquad
\Delta_q(n)=\Phi_q(n)-B_q(n),
$$
$$
\operatorname{Slack}_q(n)=\Delta_q(n)-\Delta_{q-1}(n).
$$
The Boolean truncation-defect condition of `results/corrected-q1112-3.md`
Sec. 8 is
$$
\max\Bigl\{\max_{2\le k\le q}F_q^{(k)}(n),\;M^{\mathrm{noB}}_q(n)\Bigr\}
\ \le\ \operatorname{Slack}_q(n),
\tag{BT}
$$
where
$$
F_q^{(k)}(n)=q\binom{n+k-2}{k}-(n-1)\binom{n+k-2}{k-1}
 -\binom{n+q-3}{q-1},\qquad
M^{\mathrm{noB}}_q(n)=-(n-1)n-\binom{n+q-3}{q-1}.
$$
Using $(n-1)\binom{n+k-2}{k-1}=k\binom{n+k-2}{k}$ (valid for all
$k\ge1$), we have the useful exact simplification
$$
F_q^{(k)}(n)=(q-k)\binom{n+k-2}{k}-\binom{n+q-3}{q-1}.
\tag{1}
$$
Put $T_k=\binom{n+k-1}{k}$ (with $T_0=1$) and
$U_k=\binom{n+k-2}{k}$ (with $U_1=n-1$).

## 2. Theorem 1 (large n, all q)

**Theorem 1.**  For all integers $q\ge5$ and $n\ge q+1$, the condition
(BT) holds with both sides equal to $0$.  (For $q=4$ and $n\ge5$ the
condition fails: $\Delta_4(n)=0$ while $B_3(n)=0<\Phi_3(n)=n(n-1)/2$,
so $\operatorname{Slack}_4(n)=-n(n-1)/2<0$.)

*Proof.*  By the criterion of `results/closest-key-lemmas.md` Lemma 1.2
(proved there), $B_q(n)=\Phi_q(n)$ whenever $n\ge q$ (and $q\ge7$; for
$4\le q\le6$ the criterion gives it for all $n$), and
$B_{q-1}(n)=\Phi_{q-1}(n)$ whenever $q-1\in\{4,5,6\}$ or $n\ge q-1$.
For $q\ge5$ and $n\ge q+1$: if $q\ge7$ then $n\ge q+1>q-1$; if
$5\le q\le6$ then $q-1\in\{4,5\}$.  In all cases both equalities hold,
so $\Delta_q(n)=\Delta_{q-1}(n)=0$ and
$\operatorname{Slack}_q(n)=0$.

Clearly $M^{\mathrm{noB}}_q(n)<0$.  Let $2\le k\le q-1$.  By (1),
$F_q^{(k)}(n)\le0$ is equivalent to
$(q-k)U_k\le V:=\binom{n+q-3}{q-1}$.  Since $U_k=\binom{n+k-2}{n-2}$
and $V=\binom{n+q-3}{n-2}$,
$$
\frac{V}{U_k}
 =\prod_{j=k+1}^{q-1}\frac{n+j-2}{j}.
$$
For every $j\le q-1$ we have $j\le q-1\le n-2$, hence
$(n+j-2)/j\ge 2$.  Therefore
$V/U_k\ge 2^{q-1-k}$.  Writing $r=q-k\ge1$, the elementary inequality
$2^{r-1}\ge r$ (true for $r=1,2$ and, inductively, for $r\ge3$) gives
$V/U_k\ge r=q-k$.  Hence $F_q^{(k)}(n)\le0$.  For $k=q$,
$F_q^{(q)}(n)=-V<0$.  Thus all terms in (BT) are $\le0$, and (BT)
holds. $\square$

## 3. Lemma 2 (where $B_Q$ is minimised in the interval)

**Lemma 2.**  Let $Q\ge16$ and
$\lceil (Q+2)/2\rceil\le n\le Q-1$.  Then
$$
B_Q(n)=B_Q^{(Q-2)}(n)=2\Bigl(n^2-\binom{n+Q-3}{Q-2}\Bigr).
$$

*Proof.*  Write $D_Q(k)=(Q-k)(n^2-T_k)$ with $T_k=\binom{n+k-1}{k}$.
We show $D_Q(k)\ge D_Q(Q-2)$ for $1\le k\le Q$.

(i) $k\le Q-3$.  Put $r=Q-k\ge3$.  We have
$$
\frac{T_{Q-2}}{T_k}=\prod_{i=k+1}^{Q-2}\frac{n+i-1}{i}.
$$
Since $i\mapsto (n+i-1)/i=1+(n-1)/i$ is decreasing,
every factor is at least the last one
$c=(n+Q-3)/(Q-2)$.  If $Q=2t$ then $n\ge t+1$ gives
$c\ge (3t-2)/(2t-2)=\frac32+\frac1{2t-2}>\frac32$;
if $Q=2t+1$ then $n\ge t+2$ gives
$c\ge 3t/(2t-1)=\frac32+\frac1{2(2t-1)}>\frac32$.
Hence $T_{Q-2}/T_k>(3/2)^{r-2}$.  The elementary inequality
$(3/2)^{r-2}\ge r/2$ holds for $r=3$ (equality) and is preserved on
increasing $r$ because $\frac{(3/2)^{r-1}/((r+1)/2)}
{(3/2)^{r-2}/(r/2)}=\frac{3r}{2(r+1)}>1$.  Therefore
$(Q-k)T_k=rT_k<2T_{Q-2}$.  Since $Q-k\ge3\ge2$,
$$
D_Q(k)=(Q-k)n^2-(Q-k)T_k>(Q-k)n^2-2T_{Q-2}\ge 2n^2-2T_{Q-2}=D_Q(Q-2).
$$

(ii) $k=Q-1$.  Here $D_Q(Q-1)=n^2-T_{Q-1}$ and
$T_{Q-1}/T_{Q-2}=(n+Q-2)/(Q-1)$, so
$$
2T_{Q-2}-T_{Q-1}=T_{Q-2}\frac{Q-n}{Q-1}\ge\frac{T_{Q-2}}{Q-1}.
$$
We claim $T_{Q-2}\ge(Q-1)n^2$.  Indeed $n\ge\lceil(Q+2)/2\rceil\ge9$,
so $N:=n+Q-3\ge Q+6$ and $N/2\ge n-1\ge8$ (the inequality
$2(n-1)\le N$ is $n\le Q-1$).  Binomial coefficients increase up to
the middle, hence
$$
T_{Q-2}=\binom{N}{n-1}\ge\binom{N}{8}\ge\binom{Q+6}{8}
 \ge\frac{(Q-1)^8}{8!}\ge(Q-1)^3\ge(Q-1)n^2,
$$
where $(Q-1)^8/8!\ge(Q-1)^3$ is $(Q-1)^5\ge8!$, valid for $Q\ge16$
($15^5=759375>40320$).  Thus
$2T_{Q-2}-T_{Q-1}\ge n^2$, which is exactly $D_Q(Q-2)\le D_Q(Q-1)$.

(iii) $k=Q$ gives $D_Q(Q)=0$; and $T_{Q-2}\ge(Q-1)n^2\ge n^2$ gives
$D_Q(Q-2)\le0$.

All cases $1\le k\le Q$ are covered. $\square$

## 4. Theorem 3 (the interval for all q >= 17)

**Theorem 3.**  For every integer $q\ge17$ and every integer $n$ with
$$
\left\lceil\frac{q+2}{2}\right\rceil\ \le n\ \le\ q-2,
$$
the condition (BT) holds, and in fact both sides equal
$F_q^{(q-2)}(n)=2\binom{n+q-4}{q-2}-\binom{n+q-3}{q-1}$.

*Proof.*  Apply Lemma 2 twice: with $Q=q$ (valid since
$\lceil(q+2)/2\rceil\le n\le q-2\le Q-1$) and with $Q=q-1$ (valid
because $q-1\ge16$, $\lceil((q-1)+2)/2\rceil\le\lceil(q+2)/2\rceil\le n$
and $n\le q-2=Q-1$).  We get
$$
B_q(n)=2\Bigl(n^2-\binom{n+q-3}{q-2}\Bigr),\qquad
B_{q-1}(n)=2\Bigl(n^2-\binom{n+q-4}{q-3}\Bigr).
$$
Consequently
$$
\Delta_q(n)=-n^2+\binom{n+q-3}{q-2}-\binom{n+q-3}{q-1},
$$
$$
\Delta_{q-1}(n)=-n^2+\binom{n+q-4}{q-3}-\binom{n+q-4}{q-2},
$$
and subtracting (using
$\binom{n+q-3}{q-2}=\binom{n+q-4}{q-2}+\binom{n+q-4}{q-3}$)
$$
\operatorname{Slack}_q(n)
 =2\binom{n+q-4}{q-2}-\binom{n+q-3}{q-1}
 =F_q^{(q-2)}(n)
\tag{2}
$$
by (1).

It remains to show $\max_{2\le k\le q}F_q^{(k)}(n)=F_q^{(q-2)}(n)$
and that $M^{\mathrm{noB}}_q(n)\le F_q^{(q-2)}(n)$.  By (1), $F_q^{(k)}$
and $F_q^{(q-2)}$ share the subtracted term
$V=\binom{n+q-3}{q-1}$, so we must maximise
$A_k=(q-k)\binom{n+k-2}{k}=(q-k)U_k$.
For $2\le k\le q-3$,
$$
\frac{A_{k+1}}{A_k}
 =\frac{q-k-1}{q-k}\cdot\frac{n+k-1}{k+1}.
$$
This ratio is $\ge1$ exactly when
$(q-k-1)(n+k-1)\ge(q-k)(k+1)$.  With $d=q-k-1\ge2$ (so $k=q-d-1$)
this inequality rearranges to $dn\ge 2d+k+1=2q-k-1$, equivalently
$(n-1)d\ge q$.  Since $d\ge2$ and $n\ge\lceil(q+2)/2\rceil\ge q/2+1$,
we have $(n-1)d\ge2(n-1)\ge q$.  Hence $A_2\le A_3\le\cdots\le A_{q-2}$.
For $k=q-2$ to $q-1$,
$$
\frac{A_{q-1}}{A_{q-2}}=\frac12\cdot\frac{n+q-3}{q-1}<1
$$
because $n\le q-2$ gives $n+q-3\le2q-5<2q-2$.  Finally $A_q=0<A_{q-2}$.
Thus $A_k\le A_{q-2}$ for all $2\le k\le q$, and
$\max_k F_q^{(k)}(n)=F_q^{(q-2)}(n)=\operatorname{Slack}_q(n)$ by (2).

Finally $M^{\mathrm{noB}}_q(n)=-n(n-1)-V\le -V <
2\binom{n+q-4}{q-2}-V=F_q^{(q-2)}(n)$, since
$\binom{n+q-4}{q-2}>0$.  Hence (BT) holds. $\square$

**Corollary (q > 60).**  For every $q>60$:
* (BT) holds for all $n\ge q+1$ (Theorem 1);
* (BT) holds on the whole interval
  $\lceil(q+2)/2\rceil\le n\le q-2$ (Theorem 3, valid for all $q\ge17$).

## 5. Fixed-n asymptotics as $q\to\infty$

**Lemma 4 (polynomial maximum).**  Fix an integer $r\ge1$ and put
$c_r=\dfrac{r^r}{(r+1)^{r+1}r!}$.  As $q\to\infty$,
$$
\max_{1\le k\le q-1}(q-k)\binom{k+r}{r}\ =\ c_r q^{r+1}+o(q^{r+1}).
$$
More precisely the maximum equals
$c_r q^{r+1}(1+O(1/\sqrt q))$ for all sufficiently large $q$.

*Proof.*  Since $C(k+r,r)=k^r/r!\,(1+O(1/k))$ uniformly for
$k\ge\sqrt q$ and $C(k+r,r)=O(k^r)$ for $k\ge1$, split at
$k=\sqrt q$: for $k\le\sqrt q$,
$(q-k)C(k+r,r)=O(q^{1+r/2})=o(q^{r+1})$ because $r\ge1$; for
$k\ge\sqrt q$,
$(q-k)C(k+r,r)=(q-k)k^r/r!\,(1+O(q^{-1/2}))$.
The real function $(q-x)x^r$ on $[0,q]$ is unimodal with maximum at
$x_0=rq/(r+1)$, value
$q^{r+1}r^r/(r+1)^{r+1}$.  The integer maximum differs from this by a
factor $1+O(1/q)$ (take $k_0=\lfloor x_0\rfloor$; the relative loss is
$O(1/x_0)=O(1/q)$).  Multiplying by $1/r!$ and the $1+O(q^{-1/2})$
factor gives the claim. $\square$

**Theorem 5 (asymptotics and eventual failure for fixed $n$).**  Fix
$n\ge2$ and let $q\to\infty$.  Then
$$
B_q(n)\sim-\frac{(n-1)^{n-1}}{n^n(n-1)!}\,q^n,\qquad
\Phi_q(n)\sim-\frac{q^{n-1}}{(n-1)!},\qquad
\Delta_q(n)\sim\frac{(n-1)^{n-1}}{n^n(n-1)!}\,q^n,
$$
$$
\operatorname{Slack}_q(n)\sim
\frac{(n-1)^{n-1}}{n^{n-1}(n-1)!}\,q^{n-1},
\qquad
M^{\mathrm{noB}}_q(n)=O(q^{n-2}),
$$
and
$$
\max_{2\le k\le q}F_q^{(k)}(n)\sim
\begin{cases}
q, & n=2,\\[2mm]
\dfrac{(n-2)^{n-2}}{(n-1)^{n-1}(n-2)!}\,q^{n-1}, & n\ge3.
\end{cases}
\tag{5.1}
$$
Consequently, for every fixed $n\ge2$, condition (BT) **fails for all
sufficiently large $q$**.

*Proof.*  For $n\ge2$, $T_k=C(n+k-1,k)=C(k+n-1,n-1)=C(k+r,r)$ with
$r=n-1\ge1$.  By Lemma 4,
$\max_{1\le k\le q}(q-k)T_k\sim c_r q^{r+1}
=\frac{(n-1)^{n-1}}{n^n(n-1)!}q^n$.
Since
$$
B_q(n)=\min_{1\le k\le q}\bigl((q-k)n^2-(q-k)T_k\bigr)
      =-\max_{1\le k\le q}\bigl((q-k)(T_k-n^2)\bigr),
$$
and $0\le(q-1)n^2=O(q)=o(q^n)$, replacing $T_k$ by $T_k-n^2$ changes
the maximum by $o(q^n)$; hence the first asymptotic holds.  Next
$\Phi_q(n)=n^2-C(n+q-2,n-1)=n^2-C(q+n-2,n-1)$ and
$C(q+n-2,n-1)\sim q^{n-1}/(n-1)!$, giving the second.  Subtracting and
using $q^n-(q-1)^n\sim n q^{n-1}$ gives the asymptotics of
$\Delta_q$ and $\operatorname{Slack}_q$.  Trivially
$M^{\mathrm{noB}}_q(n)=-(n-1)n-C(n+q-3,n-2)=O(q^{n-2})$.

For $n=2$, $F_q^{(k)}=q-k-1$, whose maximum over $2\le k\le q$ is
$q-3\sim q$.  For $n\ge3$, write $U_k=C(n+k-2,k)=C(k+n-2,n-2)$,
$r'=n-2\ge1$.  By Lemma 4,
$\max_{2\le k\le q}(q-k)U_k\sim c_{r'}q^{r'+1}
=\frac{(n-2)^{n-2}}{(n-1)^{n-1}(n-2)!}q^{n-1}$;
the omitted $k=1$ term is $O(q)=o(q^{n-1})$, and
$\binom{n+q-3}{q-1}=\binom{n+q-3}{n-2}=O(q^{n-2})=o(q^{n-1})$.
Since $F_q^{(k)}=(q-k)U_k-\binom{n+q-3}{q-1}$ by (1), (5.1) follows.

Finally compare constants.  For $n=2$ the ratio of the constant in
(5.1) to that of $\operatorname{Slack}_q$ is $1/(1/2)=2>1$.  For
$n\ge3$, with $m=n-1\ge2$, the ratio is
$$
R_n=\frac{(n-2)^{n-2}\,n^{n-1}}{(n-1)^{2n-3}}
   =\Bigl(1+\frac1m\Bigr)^m\Bigl(1-\frac1m\Bigr)^{m-1}.
$$
We have $\log(1+1/m)>1/m-1/(2m^2)$ and
$\log(1-1/m)<-1/m-1/(2m^2)$ (from the alternating Taylor series of
$\log(1-x)=-\sum_{j\ge1}x^j/j$).  Hence
$$
\begin{aligned}
\log R_n
&> m\Bigl(\frac1m-\frac1{2m^2}\Bigr)
   -(m-1)\Bigl(\frac1m+\frac1{2m^2}\Bigr)\\
&=1-\frac1{2m}-\frac{m-1}{m}-\frac{m-1}{2m^2}
 =\frac1{2m^2}>0 .
\end{aligned}
$$
Therefore $R_n>e^{1/(2m^2)}>1$, so maxF/Slack→R_n>1 and maxF>Slack
for all large q; since noB/Slack→0, (BT) fails. $\square$

**Remark.**  Thus the "sporadic small-$n$ holds" of the finite table
are genuinely transient in $q$: for each fixed $n\ge2$ there is a
threshold $q_0(n)$ after which (BT) fails forever.  The finite
certificate below records the exact hold sets for $q=61,\dots,200$.

## 6. Finite exact extension and remaining observations (q = 61..200)

`verify.py` evaluates (BT) in exact Python integers for every
$17\le q\le200$ and $2\le n\le q+5$ (the boundary values $n=q-1,q$
included).  It certifies, matching `certificate.json` (SHA-256 in
`SHA256SUMS.txt`):

1. (BT) holds for every $17\le q\le200$ and every
   $\lceil(q+2)/2\rceil\le n\le q-2$ (a finite re-check of Theorem 3).
2. (BT) holds for every $17\le q\le200$ and every $q+1\le n\le q+5$
   (a finite re-check of Theorem 1).
3. For every $17\le q\le200$, (BT) fails at both $n=q-1$ and $n=q$.
4. For $61\le q\le200$ the exact set of $n\in[2,\lceil(q+2)/2\rceil-1]$
   where (BT) holds is recorded in `certificate.json` (sporadic small-n
   holds remain; they are neither monotone nor empty).

Thus the previously tabulated range $q\le60$ is extended by exact
certificate to $q\le200$, and the two infinite ranges $n\ge q+1$ and
$\lceil(q+2)/2\rceil\le n\le q-2$ are proved analytically for all
$q>60$.  What remains unproved is only the sporadic small-$n$ strip
$2\le n\le\lceil(q+2)/2\rceil-1$ for $q>60$ (outside the theorem
claims), where failures occur infinitely often as far as the table
shows.

## 7. Reproduction

```sh
bash run.sh
```

This runs `verify.py` (pure exact integers), checks `SHA256SUMS.txt`,
prints the counts and ends with
`ALL BOOLEAN TRUNCATION-DEFECT CHECKS PASSED`.
