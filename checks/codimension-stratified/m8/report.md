# n=2 codimension strata: all-q near-attainment, arbitrary fixed excess, and exact W_0 minima

**Member.** m8 (swarm `smxy1odnb`).
**Direction.** d2 / task 3(a) of `results/structured-d.md` §6: near-attainment beyond
$q\le 120$ from the closed form $f(q,D)$, and the exact $W_0$ minima for $n=2$.
**Arithmetic.** Every assertion in `verify.py` is an exact Python integer
assertion. No floating point is used in any check. Files are only written in
`.ultramath/smxy1odnb/m8/`; no existing `results/`, `paper/`, or other member
directory is modified.

**Single reproduction command** (from the repository root):

```bash
bash .ultramath/smxy1odnb/m8/run.sh
```

It runs `verify.py`, which writes `certificate.json` and prints
`N2 NEAR-ATTAINMENT EXTENSION: ALL EXACT CHECKS PASSED`.

---

## 0. Inputs used

* `results/structured-d.md` Theorem 3.4 (exact $n=2$ stratum):
  for $q\ge4$, $n=|P\cap L|=2$ and $D=m-e\ge1$, one has $1\le D\le q-1$ and
  $$F=W_0-\rho+2L_p\ \ge\ f(q,D):=2\Bigl\lceil\frac q{D+1}\Bigr\rceil-D-3+\gcd(q,D+1),\tag{0.1}$$
  attained for every $q\ge4$, $1\le D\le q-1$. For $D=0$, $F_{\min}=2(q-1)$.
* `results/structured-d.md` Theorem 3.5: the $q\le120$ lists of
  $f(q,D)\in\{B_q(2)+k,L_q(2)+k\}$ for $k=0,1$.
* Closed forms (proved in `results/proof-patterns-2.md` Corollary B and
  `results/bacher-farey-2.md` Theorem 3.10 proof):
  $$B_q(2)=-\Bigl\lfloor\frac{(q-3)^2}{4}\Bigr\rfloor,\qquad
    L_q(2)=-\Bigl\lfloor\frac{(q-2)^2}{8}\Bigr\rfloor.\tag{0.2}$$
* `results/wilf-completion.md` Theorem 2.1 and its equality classification:
  for $n=2$ and every $q\ge2$, $W_0\ge0$; equality $W_0=0$ forces the top case
  $ux\in I_q$, $u\ge2$, $b_u=q-u$, and either
  $$\text{(i) }\rho=0,\ R_r+R_{u-r}=R_u\ (1\le r\le u-1),\qquad
    \text{(ii) }R_u=m-1,\ \{0,\ldots,\rho-1\}\subseteq\{R_1,\ldots,R_{u-1}\},\tag{0.3}$$
  where $x=m+a$, $R_r=(ra+\rho)\bmod m$ and $b_r=\lfloor(ra+\rho)/m\rfloor$.
  We also use the elementary Apéry-chain structure recalled there: if
  $d=m/\gcd(m,a)>u$ and $ux\in I_q$, then
  $\operatorname{Ap}(S,m)\cap[0,c+m)=\{0,x,\ldots,ux\}\cup P_q$.

We verify (0.2) against the definitions of $B_q(2)$ and $L_q(2)$ for
$4\le q\le500$ in `verify.py` (994 exact assertions).

---

## 1. An elementary all-$q$ lower bound for the $n=2$ minimum

**Lemma 1.** For every $q\ge4$ and $1\le D\le q-1$,
$$f(q,D)\ \ge\ 4-q,\tag{1.1}$$
with equality iff $D=q-2$, or $(q,D)=(4,3)$.

*Proof.* Put $d=D+1\in[2,q]$. Then
$$f(q,D)-(4-q)=2\Bigl\lceil\frac qd\Bigr\rceil+(q-d)-6+\gcd(q,d).$$
If $d\le q-2$, then $q-d\ge2$, $\lceil q/d\rceil\ge2$ and $\gcd(q,d)\ge1$,
so the right-hand side is at least $4+2-6+1=1$.
If $d=q-1$, then $\lceil q/(q-1)\rceil=2$, $\gcd(q,q-1)=1$, so
$f(q,D)=4-q$.
If $d=q$, then $\lceil1\rceil=1$, $\gcd(q,q)=q$, so $f(q,D)=0$, which equals
$4-q$ exactly when $q=4$. $\square$

This is the all-$q$ sharp lower bound $4-q$ for the $n=2$ minimum of $F$
(attained at $D=q-2$), and it is the key to the finite thresholds below.

---

## 2. Near-attainment for all $q$ and arbitrary fixed excess

For $q\ge4$ define the gaps above the sharp line:
$$g_B(q):=(4-q)-B_q(2)=4-q+\Bigl\lfloor\frac{(q-3)^2}{4}\Bigr\rfloor,\qquad
  g_L(q):=(4-q)-L_q(2)=4-q+\Bigl\lfloor\frac{(q-2)^2}{8}\Bigr\rfloor.\tag{2.1}$$

**Lemma 2 (monotonicity).**
1. $g_L(q)$ is strictly increasing for $q\ge10$, with $g_L(9)=1$, $g_L(10)=2$.
2. $g_B(q)$ is strictly increasing for $q\ge7$, with $g_B(7)=1$, $g_B(8)=2$.

*Proof.* For $q\ge10$, writing $m=q-2\ge8$,
$$g_L(q+1)-g_L(q)=-1+\Bigl\lfloor\frac{(m+1)^2}{8}\Bigr\rfloor-\Bigl\lfloor\frac{m^2}{8}\Bigr\rfloor
\ge -1+\Bigl\lfloor\frac{2m+1}{8}\Bigr\rfloor\ge1.$$
The case of $g_B$ is identical modulo $4$: with $m=q-3\ge4$,
$$g_B(q+1)-g_B(q)=-1+\Bigl\lfloor\frac{(m+1)^2}{4}\Bigr\rfloor-\Bigl\lfloor\frac{m^2}{4}\Bigr\rfloor
\ge -1+\Bigl\lfloor\frac{2m+1}{4}\Bigr\rfloor\ge1.$$
The initial values are direct. $\square$

**Theorem 2 (all-$q$ near-attainment).** Let $n=2$, $q\ge4$, $1\le D\le q-1$.
1. For every $q\ge8$, $f(q,D)\ge B_q(2)+2$; hence
   $f(q,D)\notin\{B_q(2),B_q(2)+1\}$.
   For every $q\ge10$, $f(q,D)\ge L_q(2)+2$; hence
   $f(q,D)\notin\{L_q(2),L_q(2)+1\}$.
   In particular no solution of either equality exists for $q>120$ (indeed
   none exists beyond $q=7$ for $B/B+1$ and beyond $q=9$ for $L/L+1$).
2. For all $q\ge4$ and $1\le D\le q-1$, the complete $k=0,1$ tables are
   $$
   \begin{aligned}
   f(q,D)=B_q(2)&\iff (q,D)\in\{(4,2),(4,3),(5,3),(6,4)\},\\
   f(q,D)=B_q(2)+1&\iff (q,D)\in\{(5,2),(5,4),(7,5)\},\\
   f(q,D)=L_q(2)&\iff (q,D)\in\{(4,2),(4,3),(5,3),(6,4),(7,5),(8,6)\},\\
   f(q,D)=L_q(2)+1&\iff (q,D)\in\{(5,2),(5,4),(7,4),(9,7)\}.
   \end{aligned}\tag{2.2}
   $$
   These reproduce the $q\le120$ lists of `results/structured-d.md`
   Theorem 3.5 and show that they are complete for every $q\ge4$.
3. For every fixed integer $k\ge0$, put
   $$Q_B(k):=\min\{q\ge4:g_B(q)>k\},\qquad Q_L(k):=\min\{q\ge4:g_L(q)>k\}.\tag{2.3}$$
   Both sets are nonempty (the gaps tend to $+\infty$). For every
   $q\ge Q_B(k)$ one has $f(q,D)>B_q(2)+k$, and for every $q\ge Q_L(k)$ one
   has $f(q,D)>L_q(2)+k$. Consequently the solution set of either equality
   $f(q,D)=B_q(2)+k$ or $f(q,D)=L_q(2)+k$ is finite and lies in
   $4\le q<Q_B(k)$ or $4\le q<Q_L(k)$ respectively; it is exactly recorded
   in `certificate.json` for every $0\le k\le30$.

*Proof.* By Lemma 1, $f(q,D)\ge4-q$.
For $q\ge8$, Lemma 2 gives $g_B(q)\ge g_B(8)=2$, i.e.
$4-q\ge B_q(2)+2$. For $q\ge10$, Lemma 2 gives $g_L(q)\ge g_L(10)=2$, i.e.
$4-q\ge L_q(2)+2$. Part 1 follows because $f(q,D)\ge4-q$.
For part 2, the upper bounds $q\le7$ (for $B$) and $q\le9$ (for $L$) reduce
the check to finitely many pairs; they are checked exactly in
`verify.py` and stored in `certificate.json`. The $k=0,1$ lists agree with
the six/four/eight/four pairs above (and with Theorem 3.5).
Part 3 is immediate from (2.1), (2.3) and Lemma 2: $g_L(q)>k$ is
$4-q>L_q(2)+k$, and $g_B(q)\ge g_L(q)$ because $B_q(2)\le L_q(2)$
(verified for $4\le q\le500$ and immediate from the real inequality
$(q-3)^2/4\ge(q-2)^2/8$ for all $q\ge4$). $\square$

**Exact certificate data for $k\le30$.** `verify.py` machine-checks the
infinite tail $q\ge Q(k)$ by splitting $q$ into residue classes modulo $8$
(for $g_L$) and modulo $4$ (for $g_B$): in each class the gap is an exact
integer quadratic in $t=(q-r)/8$ (resp. $t=(q-r)/4$) with positive leading
coefficient, and the script checks its integer minimum over $t\ge t_{\min}$.
For $0\le k\le30$ the maximal hit depth is $q=21$. The complete lists are in
`certificate.json` under `near_attainment.hits_B_plus_k` and
`near_attainment.hits_L_plus_k`; the thresholds and counts are under
`near_attainment.thresholds` and `near_attainment.counts`. For example:

| $k$ | $Q_B(k)$ | $Q_L(k)$ | hits of $B_q(2)+k$ | hits of $L_q(2)+k$ |
|---:|---:|---:|---|---|
| 0 | 7 | 9 | $(4,2),(4,3),(5,3),(6,4)$ | $(4,2),(4,3),(5,3),(6,4),(7,5),(8,6)$ |
| 1 | 8 | 10 | $(5,2),(5,4),(7,5)$ | $(5,2),(5,4),(7,4),(9,7)$ |
| 2 | 9 | 11 | $(4,1),(6,3),(6,5),(7,4),(8,6)$ | $(4,1),(6,3),(6,5),(7,3),(8,4),(8,5),(9,6),(10,8)$ |
| 3 | 9 | 12 | $(7,3)$ | $(7,6),(11,9)$ |
| 4 | 10 | 13 | $(5,1),(6,2),(7,6),(8,4),(8,5),(9,7)$ | $(5,1),(6,2),(8,7),(9,4),(10,6),(10,7),(11,8),(12,10)$ |
| 5 | 10 | 13 | $(9,6)$ | $(7,2),(9,5),(11,7)$ |

The remaining $6\le k\le30$ rows are in `certificate.json`; they contain
between 0 and 11 pairs each and all have $q\le21$.

**Consequence for individual semigroups.** If $q\ge10$, then every $n=2$
semigroup has $F\ge f(q,D)\ge L_q(2)+2$ for $D\ge1$ (and $D=0$ has
$F=2(q-1)>L_q(2)+2$), so no $n=2$ semigroup of depth $q\ge10$ attains
$L_q(2)$ or $L_q(2)+1$. Similarly, no $n=2$ semigroup of depth $q\ge8$
attains $B_q(2)$ or $B_q(2)+1$. This is stronger than merely saying that the
minimum $f$ avoids those values.

---

## 3. Exact $W_0$ minima for $n=2$

**Theorem 3 (exact $W_0$ stratification for $n=2$).** Let $S$ have depth
$q\ge4$ and $|P\cap L|=2$.
1. If $D=0$, then $W_0(S)\ge2$, and the bound is attained for every $q\ge4$:
   $$X=\{0,\,3q-2,\,3q+2\},\quad m=3,\quad \rho=0\tag{3.1}$$
   is the Apéry set of a semigroup with $n=2$, $D=0$, $c=3q$, $W_0=2$
   (and $F=2q-2$).
2. If $1\le D\le q-1$, then $W_0(S)\ge0$ (proved in
   `results/wilf-completion.md` Theorem 2.1), and for every $q\ge4$ and
   every $D\in\{1,\ldots,q-1\}$ there exists an $n=2$ semigroup of depth
   $q$ and codimension $D$ with $W_0=0$. Hence
   $$\min\{W_0(S):q(S)=q,\ |P\cap L|=2,\ D(S)=D\}=0
   \qquad(4\le q,\ 1\le D\le q-1).\tag{3.2}$$

*Proof of (1).* If $D=0$, then $e=m$, so all $m-1$ nonzero Apéry
elements are primitive. Since $n=2$, exactly one nonzero Apéry element $u$
lies below $c$; write its level $j=\lfloor(u+\rho)/m\rfloor\in[1,q-1]$.
The other $m-2$ nonzero Apéry elements lie in $I_q$. Hence
$p_q=m-2$, $d_q=m-p_q=2$, and
$$|L|=\sum_{x\in X}\max(0,q-\operatorname{lev}(x))=q+(q-j)=2q-j.$$
Therefore
$$W_0=2|L|-q d_q+\rho=2(2q-j)-2q+\rho=2q-2j+\rho\ge2,$$
because $j\le q-1$ and $\rho\ge0$. For the family (3.1), residues are
$0,1,2$, $\max X=3q+2$ gives $c=3q$ and $\rho=0$, and any sum of two
nonzero Apéry elements is at least $2(3q-2)>3q+2$ for $q\ge3$, so $X$ is
closed and all its nonzero elements are primitive. Thus $D=0$, $n=2$,
and $j=q-1$ gives $W_0=2$.

*Proof of (2): construction.* Write $u:=D+1\in\{2,\ldots,q\}$ and
$B:=q-u+1\ge1$. We build integers $m,a>0$, $\rho\in[0,m-1]$ and
$x:=m+a$ such that the Apéry set is
$$X=\{rx:0\le r\le u\}\ \cup\ \{\,c+((s-c)\bmod m): s\notin\{rx\bmod m:0\le r\le u\}\,\},\tag{3.3}$$
with $c=qm-\rho$, and such that one of the two equality conditions (0.3)
holds. Set
$$R_r:=(ra+\rho)\bmod m,\qquad b_r:=\Bigl\lfloor\frac{ra+\rho}{m}\Bigr\rfloor,\qquad d:=\frac m{\gcd(m,a)}.$$
We will ensure
$$d>u,\qquad b_u=q-u,\qquad ux\in I_q,\tag{3.4}$$
and either (0.3)(i) or (0.3)(ii). Then the Apéry-chain lemma and the
equality classification of `results/wilf-completion.md` Theorem 2.1 give
$W_0=0$ (and (3.3) has $n=2$, $D=u-1$).

*Case A: $g:=\gcd(q+1,u)=1$.* Here we take $\rho=0$ and build a rational
$\alpha=a/m$ satisfying, for $b:=q-u$,
$$\Bigl\lfloor\frac{ra}{m}\Bigr\rfloor+\Bigl\lfloor\frac{(u-r)a}{m}\Bigr\rfloor=b
\quad(1\le r\le u-1),\qquad \Bigl\lfloor\frac{ua}{m}\Bigr\rfloor=b,\tag{3.5}$$
with reduced denominator $d>u$. Let $s_r:=rb\bmod u\in\{0,\ldots,u-1\}$.
Because $\gcd(b+1,u)=\gcd(q+1,u)=1$, we never have $s_r=u-r$ for
$1\le r\le u-1$: that congruence would give $u\mid r(b+1)$ and hence
$u\mid r$, impossible. For $s_r\ne0$ define
$c_r:=\min\{(u-s_r)/r,\ s_r/(u-r)\}\in(0,1)$, and let
$M:=\max\{c_r:s_r\ne0\}<1$. Choose a rational $\theta\in(M,1)$ whose
denominator is large (more precisely, choose $\theta=p/q$ with $q>u$ prime
and $0<p<q$), and put $\alpha=(b+\theta)/u$. In lowest terms $\alpha=a/m$,
with reduced denominator $d$ divisible by $q$, hence $d>u$. For
$s_r\ne0$ one computes
$$\Bigl\lfloor\frac{ra}{m}\Bigr\rfloor
=k_r+\mathbf 1_{\{\theta\ge(u-s_r)/r\}},\qquad
\Bigl\lfloor\frac{(u-r)a}{m}\Bigr\rfloor
=b-k_r-1+\mathbf 1_{\{\theta\ge s_r/(u-r)\}},$$
where $k_r=\lfloor rb/u\rfloor$; by $\theta\ge M$ at least one of the two
indicators is $1$, and they cannot both be $1$ because $\theta<1$ and the
two thresholds cannot both be $<1$ (the first requires $s_r>u-r$ to be
$<1$, the second requires $s_r<u-r$), so the sum is $b$. When $s_r=0$ the sum is $b$
automatically. Also $\lfloor u\alpha\rfloor=b$. Thus (3.5) holds. It
implies $R_r+R_{u-r}=R_u$ for all $r$, i.e. (0.3)(i),
and $b_u=b=q-u$.
We have reached (3.4).

*Case B: $g:=\gcd(q+1,u)\ge2$.* (Note $g=\gcd(B,u)$ because
$B=q-u+1\equiv q+1\pmod u$.) Choose an integer
$$m>ug,\qquad mB\equiv g\pmod u,\qquad \gcd(m,g)=1.\tag{3.6}$$
Such $m$ exist: since $\gcd(B/g,u/g)=1$, the congruence
$m(B/g)\equiv1\pmod{u/g}$ determines a residue class $m_0\bmod(u/g)$
coprime to $u/g$; by avoiding finitely many residue classes modulo primes
dividing $g$ (using the Chinese remainder theorem) and taking $m$ large
in that progression, we also achieve $\gcd(m,g)=1$. Then
$\gcd(m,u)=1$ (primes dividing $u$ divide $g$ or $u/g$). Put
$$\rho:=g-1,\qquad a:=\frac{mB-g}{u}\in\mathbb Z_{>0}.\tag{3.7}$$
Then $ua+\rho=mB-1$, so
$$b_u=\Bigl\lfloor\frac{mB-1}{m}\Bigr\rfloor=B-1=q-u,\qquad R_u=m-1.\tag{3.8}$$
Also $\gcd(m,a)=1$: if $p\mid m$ and $p\mid a$, then $p\mid ua$ and
$p\mid mB$, hence $p\mid g$, contradicting $\gcd(m,g)=1$. Thus
$d=m>ug\ge u+1>u$.
For $t=0,\ldots,g-2$ put $r_t:=(u/g)(g-1-t)\in\{1,\ldots,u-1\}$. Then
$r_tg=u(g-1-t)$ and, using $ua=mB-g$,
$$u(r_ta+\rho)\equiv -r_tg+u(g-1)
=-u(g-1-t)+u(g-1)=ut\pmod m.$$
Since $\gcd(u,m)=1$, we get $R_{r_t}\equiv t\pmod m$, i.e. $R_{r_t}=t$.
Thus
$$\{0,\ldots,\rho-1\}=\{0,\ldots,g-2\}\subseteq\{R_1,\ldots,R_{u-1}\},$$
which is (0.3)(ii). Together with (3.8) this gives (3.4).

Finally, in both cases (3.4) implies the residues $rx\bmod m$
($0\le r\le u$) are distinct, $ux\in I_q$, and $(u+1)x>c+m$ (since
$ux\ge c$ and $x\ge m+1$). The set (3.3) is closed under addition
(sums of two chain elements with $r+s>u$, or involving a lift, exceed
$c+m-1$), has maximum $c+m-1$ (in Case B, $ux=c+m-1$ because
$R_u=m-1$; in Case A, either $R_u=m-1$ and $ux=c+m-1$, or the residue
$m-1$ is not in the chain and the lift $c+m-1$ occurs), and all its lifts
are primitive; the decomposable nonzero Apéry elements are precisely
$2x,\ldots,ux$, so $D=u-1$ and $n=2$. The equality classification
(0.3) now gives $W_0=0$. $\square$

**Finite exact corroboration.** `verify.py` validates (3.1) for
$4\le q\le120$, validates the explicit $D=q-1$ family
$m=q+2$, $X=\{r(m+1):0\le r\le q\}\cup\{qm+m-1\}$ (also $W_0=0$) for
$4\le q\le120$, and validates the general construction above for all
$4\le q\le30$ and all $2\le u\le q$ (432 pairs), checking the Apéry
closure, $c=qm-\rho$, $q$-depth, $n=2$, $D=u-1$ and $W_0=0$ directly.
The 432 triples $(m,a,\rho)$ are stored as `w0_families.general_witnesses`
in `certificate.json`.

---

## 4. Verifier, certificate, and reproduction

Files in `.ultramath/smxy1odnb/m8/`:

* `verify.py` — exact integer verifier (standard library only). It checks:
  * closed forms (0.2) against the definitions for $4\le q\le500$;
  * Lemma 1 on all $124{,}747$ pairs $(q,D)$ with $4\le q\le500$,
    $1\le D\le q-1$, plus the two boundary formulas up to $q=1000$;
  * the all-$q$ quadratic gap certificates (2.3) and the complete hit
    tables for $0\le k\le30$ (maximal hit depth $q=21$), including the
    $k=0,1$ sets (2.2);
  * the $W_0$ families (3.1), the $D=q-1$ family, and the general
    construction for $4\le q\le30$ ($432$ cases);
  * the lower-bound algebra $2q-2j+\rho\ge2$ for $D=0$.
* `certificate.json` — the complete exact data (thresholds, all hit lists
  for $k\le30$, witnesses, counts).
* `run.sh` — runs `verify.py` from any directory.

Status statement: The all-$q$ classification (2.2) and the finite-excess
tables for $k\le30$ are proved analytically (Lemmas 1–2 and Theorem 2),
with the finite residue checks saved exactly. The $W_0$ minima (Theorem 3)
are proved for all $q\ge4$ and all $D$; finite corroboration is saved for
$q\le30$. Nothing in this direction is refuted; the only items not settled
here are the semigroup-level near-attainment lists inside the finitely many
small $(q,D)$ cells (where $f(q,D)$ can equal several of the values
$B_q(2)+k$, $L_q(2)+k$ for different $k$), and the usual open $n\ge3$
codimension layers of `results/structured-d.md` §6.
