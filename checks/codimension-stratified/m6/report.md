# Equality and defect-one classification in the codimension stratification (n <= 2), and a sharp n = 2 lower bound for W

**Member.** m6 (swarm smxy1odnb, direction d8).
**Date.** 2026-12-22.
**Arithmetic.** Every assertion in the proofs is exact integer arithmetic; every
finite assertion is checked by `verify.py` in Python `int` arithmetic only
(no floating point) and recorded in `certificate.json`.  This report does not
modify `results/`, `paper/`, or any other member's files.

**Single command (from this directory):**

```bash
bash run.sh
```

It runs `verify.py`, writes `verification.log` (stdout) and `certificate.json`,
and prints `ALL EXACT CHECKS PASSED`.

---

## 1. Headline results

Recall (from `results/structured-d.md` §2 and `results/proof-patterns.md` §2.1)
the notation: \(m\) multiplicity, \(c\) conductor, \(q=\lceil c/m\rceil\),
\(\rho=qm-c\), \(L=S\cap[0,c)\), \(P\) minimal generators, \(e=|P|\),
\(n=|P\cap L|\), \(p_q=|P\cap I_q|\) where \(I_q=[c,c+m)\),
\(\tau=|L|-q\), \(D=m-e\), and the Wilf number
\[
 W:=e|L|-c=e\,\tau-qD+\rho . \tag{1.1}
\]
Also \(T_{m,q}:=\{0,m,\dots,(q-1)m\}\cup[qm,\infty)=m\mathbb N\cup(qm+\mathbb N)\)
(\(m\ge2\), \(q\ge1\)) and
\(T'_{m,q}:=\{0,m,\dots,(q-1)m\}\cup[qm-1,\infty)\) (\(m\ge3\), \(q\ge2\)).

### Theorem 1 (sharp \(n=2\) bound and defect one)

Let \(S\) be a numerical semigroup with \(n=|P\cap L|=2\) and \(D=m-e\ge1\).
Put \(R:=D+1\), \(g:=\gcd(q,R)\) and
\[
 \tau_{\min}(q,R):=\frac{q(R-1)-R+g}{2}
   =Rq-\sum_{r=1}^{R}\Bigl\lceil\frac{rq}{R}\Bigr\rceil\in\mathbb Z_{\ge0}.
 \tag{1.2}
\]
Then
\[
 W(S)\ \ge\ p_q\,\tau_{\min}(q,D+1)+\rho-(D+1)+\gcd(q,D+1). \tag{1.3}
\]
Consequences:
1. If \(e=2\) then \(S\) is two-generated and \(W(S)=0\).
2. If \(e\ge3\) then \(W(S)\ge1\).
3. \(W(S)=1\) if and only if
   \[
   S\in\{\langle4,5,11\rangle,\ \langle4,7,13\rangle\}. \tag{1.4}
   \]
   More precisely \(S=\langle4,5,11\rangle\) is the unique case with
   \((q,R,p_q,\rho)=(2,2,1,0)\), and \(S=\langle4,7,13\rangle\) is the unique
   case with \((q,R,p_q,\rho)=(3,2,1,1)\).

### Theorem 2 (equality and defect one in the strata \(D=0\), \(n\le2\), \(q=2\))

Let \(S\ne\mathbb N\) be a numerical semigroup.
1. *(\(D=0\).)* If \(D=m-e=0\), then
   \[
   W=0\iff S=T_{m,q}\ (m\ge2,\ q\ge1),\qquad
   W=1\iff S=T'_{m,q}\ (m\ge3,\ q\ge2). \tag{1.5}
   \]
2. *(\(n\le2\).)* If \(n=|P\cap L|\le2\), then
   \[
   W=0\iff S\text{ is two-generated}\ \text{ or }\ S=T_{m,q}\ (m\ge2,\ q\ge1),
   \tag{1.6}
   \]
   \[
   W=1\iff S\in\{\langle4,5,11\rangle,\langle4,7,13\rangle\}
     \ \text{ or }\ S=T'_{m,q}\ (m\ge3,\ q\ge2). \tag{1.7}
   \]
3. *(\(q=2\).)* If \(q=2\), then \(W=1\) if and only if
   \(S=T'_{m,2}\) (\(m\ge3\)) or \(S=\langle4,5,11\rangle\).  (The \(W=0\) case
   at \(q=2\) is Theorem 3.9 of `results/structured-d.md`: \(T_{m,2}\) or
   \(\langle3,4\rangle\).)

In particular, the equality case \(W=0\) of Wilf's conjecture (Moscariello--
Sammartano) is settled here in the strata \(n\le2\) and \(D=0\) for all
multiplicities and depths; the defect-one classification is new in these
strata and extends the \(q=4\), \(|P\cap L|\le2\) hand classification
recalled in `results/FINAL-REPORT.md` §8 to all depths \(q\).

### Explicit small values (certified)

\(T_{m,q}\) has \((c,q,\rho,e,D,n,\tau,W)=(qm,q,0,m,0,0\text{ if }q=1\text{ else }1,0,0)\).
\(T'_{m,q}\) has \((c,q,\rho,e,D,n,\tau,W)=(qm-1,q,1,m,0,1,0,1)\).
\(\langle4,5,11\rangle\) has \((m,c,q,\rho,e,n,p_q,D,\tau,W)=(4,8,2,0,3,2,1,1,1,1)\);
\(\langle4,7,13\rangle\) has \((m,c,q,\rho,e,n,p_q,D,\tau,W)=(4,11,3,1,3,2,1,1,1,1)\).

---

## 2. Recalled identities and two elementary lemmas

We use the exact identities (I1)--(I12) of `results/proof-patterns.md` §2.1 as
recorded in `results/structured-d.md` §2:
\[
 D=m-e,\qquad W=e\tau-qD+\rho,\qquad
 |L|=1+(q-1)n-L_p+E,\qquad \tau=(q-1)(n-1)-L_p+E,
 \tag{2.1}
\]
with \(L_p=\sum_{j=1}^{q-1}(j-1)p_j\) and
\(E=qD-J=\sum_{j=2}^{q-1}(q-j)b_j\ge0\), where \(b_j=\sum_{r\ge2}\beta_{j,r}\)
and \(J=\sum_{j=2}^q j\,b_j\).  We shall also use the following standard fact
(proved, e.g., as part of `results/structured-d.md` Theorem 3.7): every
two-generated numerical semigroup is symmetric, hence \(c=2g\), \(|L|=c/2\),
and \(W=2(c/2)-c=0\).

### Lemma 2.1 (Apéry decomposability criterion)

Let \(X=\operatorname{Ap}(S,m)\), \(X\ne\{0\}\).  A nonzero \(x\in X\) is
decomposable (i.e. \(x\notin P\)) if and only if there exist nonzero
\(y,z\in X\) with \(x=y+z\).

*Proof.* If \(x=y+z\) with \(y,z\in X\setminus\{0\}\), then \(x\notin P\)
because \(x\) is a sum of two positive elements of \(S\).  Conversely, let
\(x\in X\setminus(\{0\}\cup P)\).  Write \(x=a+b\) with \(a,b\in S\)
positive.  Write \(a=w_a+k_am\), \(b=w_b+k_bm\) with \(w_a,w_b\in X\),
\(k_a,k_b\ge0\).  Then \(w_a+w_b\in S\) is congruent to \(x\bmod m\), so by
Apéry minimality \(x\le w_a+w_b\); but
\(x=w_a+w_b+(k_a+k_b)m\), so \(k_a=k_b=0\) and \(x=w_a+w_b\).  Neither
\(w_a\) nor \(w_b\) is \(0\): if \(w_a=0\), then \(a=k_am\) and
\(x=w_b+k_bm\); minimality gives \(k_b=0\), whence \(a=0\), contradiction.
\(\square\)

### Lemma 2.2 (the strata \(n=0\) and \(n=1\))

Let \(S\ne\mathbb N\) be a numerical semigroup.
1. If \(n=|P\cap L|=0\), then \(q=1\), \(c=m\), \(S=T_{m,1}=\{0\}\cup[m,\infty)\),
   \(e=m\), \(D=0\), \(\tau=\rho=W=0\).
2. If \(n=1\), then \(D=0\).

*Proof.* (1) Since \(m\in P\) and \(m\in S\), the condition \(P\cap L=\emptyset\)
forces \(m\ge c\), hence \(c=m\) (as \(c\ge m\) for every proper numerical
semigroup), \(q=1\), \(L=\{0\}\), and \(S=\{0\}\cup[m,\infty)\).  Its Apéry
set is \(\{0,m+1,\dots,2m-1\}\cup\{0\}\), whose nonzero elements are all
primitive; so \(P=\{m,m+1,\dots,2m-1\}\), \(e=m\), \(D=0\), and
\(\tau=|L|-q=0\), \(\rho=qm-c=0\), \(W=e\tau-qD+\rho=0\).

(2) Now \(n=1\), so \(P\cap L=\{m\}\) and \(B:=P\cap L\setminus\{m\}=\emptyset\).
Suppose \(x\in X\setminus(\{0\}\cup P)\).  By Lemma 2.1, \(x\) is a sum of
positive elements of \(S\), hence a sum of elements of \(P\).  Since
\(x\in X\subset[0,c+m)\), no summand \(p\in P\cap[c,\infty)\) can occur: the
other summand is at least \(m\), so the sum would be at least \(c+m>x\).
Thus all summands lie in \(P\cap L=\{m\}\), making \(x\) a multiple of \(m\),
impossible for a nonzero Apéry element.  Hence every nonzero Apéry element is
primitive, so \(P=\{m\}\cup(X\setminus\{0\})\), \(e=m\), and \(D=m-e=0\).
\(\square\)

---

## 3. Proof of Theorem 2(1) (\(D=0\))

By (2.1), when \(D=0\) we have \(e=m\) and
\[
 W=e\tau-qD+\rho=m\tau+\rho,\qquad \tau\ge0,\quad 0\le\rho<m. \tag{3.1}
\]
Since \(m\ge2\), \(W=0\) is equivalent to \(\tau=0,\rho=0\), and \(W=1\) is
equivalent to \(\tau=0,\rho=1\) (if \(\tau\ge1\), then \(m\tau+\rho\ge2\)).

**Case \(\tau=0,\rho=0\).**  Then \(c=qm\) and \(|L|=q\).  Since
\((q-1)m=qm-m<c\) and \(0,m,\dots,(q-1)m\in S\), the set \(L\) contains the
\(q\) distinct elements \(0,m,\dots,(q-1)m\); as \(|L|=q\),
\(L=\{0,m,\dots,(q-1)m\}\).  Hence
\(S=L\cup[c,\infty)=T_{m,q}\).  Conversely \(T_{m,q}\) has conductor \(qm\),
\(|L|=q\), \(e=m\) (its Apéry set is
\(\{0\}\cup\{qm+r:1\le r\le m-1\}\), all nonzero elements primitive), hence
\(\tau=\rho=0\) and \(W=0\).

**Case \(\tau=0,\rho=1\).**  Then \(c=qm-1\) and \(|L|=q\).  Since \(c\ge m\)
and \(c=qm-1\), we must have \(q\ge2\).  The \(q\) elements
\(0,m,\dots,(q-1)m\) lie in \(S\) and are \(<c=qm-1\) (as
\((q-1)m=qm-m\le qm-2\)), so \(L=\{0,m,\dots,(q-1)m\}\).  If \(m=2\), then
\((q-1)m=qm-2=c-1\in L\subset S\), contradicting \(c-1\notin S\) (minimality
of the conductor); hence \(m\ge3\).  Thus
\(S=L\cup[c,\infty)=T'_{m,q}\).  Conversely, for \(m\ge3,q\ge2\), the set
\(T'_{m,q}\) is closed under addition, has conductor \(qm-1\),
\(L=\{0,m,\dots,(q-1)m\}\), \(e=m\), \(\tau=0\), \(\rho=1\), hence \(W=1\).
This proves (1.5). \(\square\)

---

## 4. The \(n=2\) structure and the lower bound (Theorem 1)

### 4.1 Exact \(n=2\) Apéry structure

Let \(n=2\) and \(D\ge1\).  Then \(P\cap L=\{m,u\}\) for a unique \(u>m\);
in particular \(B=\{u\}\), \(u\in X\), and \(u\ge m+1\).  Put
\[
 R:=\max\{r\ge1:ru\in X\}.
\]
The maximum exists since \(X\) is finite and \(u\in X\).  We claim:

* **(a)** \(ru\in X\) for every \(1\le r\le R\); if \(r\ge1\), \(ru\in X\)
  and \(1\le r'<r\), then \(r'u\in X\) (otherwise \(r'u-m\in S\), whence
  \(ru-m=(r-r')u+(r'u-m)\in S\), contradicting \(ru\in X\)).
* **(b)** The decomposable nonzero Apéry elements are precisely
  \(2u,3u,\dots,Ru\); consequently \(D=R-1\).
  Indeed, by Lemma 2.1 and induction, every decomposable Apéry element is a
  sum of \(r\ge2\) copies of \(u\) (all primitive summands lie in
  \(P\cap L=\{m,u\}\), and \(m\) cannot occur because then
  \(x-m\in S\), contradicting \(x\in X\)); conversely \(ru\in X\)
  with \(r\ge2\) is decomposable.
* **(c)** Let \(j_r:=\lfloor (ru+\rho)/m\rfloor\) be the level of \(ru\)
  (so \(ru\in I_{j_r}\)).  Then
  \[
  1\le j_1<j_2<\dots<j_R\le q,\qquad R\le q. \tag{4.1}
  \]
  Indeed \(j_1\ge1\) since \(u\ge m+1\), and
  \(j_{r+1}-j_r\ge\lfloor u/m\rfloor\ge1\); and \(j_R\le q\) because
  \(Ru\in X\subset[0,c+m)\) gives \((Ru+\rho)/m<q+1\).
* **(d)** Writing \(x+\) for the level of an Apéry element,
  \[
   \tau=\sum_{r=1}^{R}(q-j_r),\qquad e=2+p_q,\qquad
   W=(2+p_q)\tau-q(R-1)+\rho. \tag{4.2}
  \]
  For the first identity, \(E=q(R-1)-\sum_{r=2}^{R}j_r\) and
  \(L_p=j_1-1\) (the two elements of \(P\cap L\) are \(m\in I_1\) and
  \(u\in I_{j_1}\) with \(j_1\le q-1\) because \(u<c\)).  Hence by (2.1)
  \[
  |L|=1+2(q-1)-(j_1-1)+q(R-1)-\sum_{r=2}^R j_r
      =q+Rq-\sum_{r=1}^R j_r,
  \]
  which gives \(\tau=Rq-\sum_{r=1}^R j_r=\sum_{r=1}^R(q-j_r)\).
  Finally \(e=n+p_q=2+p_q\) and (1.1) with \(D=R-1\) give (4.2).

### 4.2 The floor-sum bound

Put \(\beta:=(u-m)/m>0\) and \(t:=\rho/m\in[0,1)\).  Since \(u=m(1+\beta)\),
\[
 j_r=\Bigl\lfloor\frac{ru+\rho}{m}\Bigr\rfloor
     =r+\lfloor r\beta+t\rfloor\qquad(1\le r\le R).
\]
From \(j_R\le q\) we obtain \(R\beta+t<q-R+1\).  Therefore, for
\(1\le r\le R\),
\[
 r\beta+t=\frac rR(R\beta+t)+\Bigl(1-\frac rR\Bigr)t
 <\frac rR(q-R+1)+1-\frac rR
 =\frac{rq}{R}+1-r .
\]
Taking floors (strict inequality) yields
\[
 \lfloor r\beta+t\rfloor\le \Bigl\lceil\frac{rq}{R}\Bigr\rceil-r,
 \qquad\text{so}\qquad
 j_r\le \Bigl\lceil\frac{rq}{R}\Bigr\rceil . \tag{4.3}
\]
Using the standard identity
\(\sum_{r=1}^{R}\lceil rq/R\rceil=\frac{q(R+1)+R-\gcd(q,R)}2\)
(proved by the Hermite floor-sum formula), (4.2) and (4.3) give
\[
 \tau\ \ge\ \tau_{\min}(q,R):=Rq-\sum_{r=1}^R\Bigl\lceil\frac{rq}{R}\Bigr\rceil
 =\frac{q(R-1)-R+g}{2},\qquad g:=\gcd(q,R). \tag{4.4}
\]
The right-hand side is an integer because the left-hand side of the
ceiling sum is an integer.

### 4.3 Proof of (1.3) and parts 1--2 of Theorem 1

From (4.2) and (4.4),
\[
\begin{aligned}
 W=(2+p_q)\tau-q(R-1)+\rho
 &\ge (2+p_q)\tau_{\min}-q(R-1)+\rho\\
 &=p_q\,\tau_{\min}+\rho-R+g, \tag{4.5}
\end{aligned}
\]
which is (1.3).

If \(e=2\), then \(P=\{m,u\}\) is two-generated, so \(S\) is symmetric and
\(W=0\).  If \(e\ge3\), then \(p_q=e-2\ge1\) and we bound (4.5) below.

* \(R\ge4\): since \(q\ge R\) and \(g\ge1\),
  \(\tau_{\min}\ge\frac{R(R-1)-R+g}{2}\ge\frac{(R-1)^2}{2}\), hence
  \[
   W\ge \tau_{\min}+\rho-R+g
   \ge \frac{(R-1)^2}{2}-R+1=\frac{(R-1)(R-3)}2\ge\frac32>0,
  \]
  so \(W\ge2\).
* \(R=3\): \(q\ge3\) and
  \(\tau_{\min}=\frac{2q-3+\gcd(q,3)}2\ge3\) (minimum at \(q=3,4\)),
  so \(W\ge3+\rho-3+1=1+\rho\ge1\).
* \(R=2\): \(\tau_{\min}=\frac{q-2+\gcd(q,2)}2\).
  For \(q=2\): \(\tau_{\min}=1,g=2\), so \(W\ge1+\rho\ge1\).
  For \(q=3\): \(\tau_{\min}=1,g=1\), so \(W\ge\rho\); if \(\rho\ge1\)
  this is \(\ge1\).  If \(\rho=0\), then \(\tau=1\) would force
  \(j_1+j_2=6-1=5\) with \(j_1<j_2\le3\) and
  \(j_1\le\lceil3/2\rceil=2\), hence \((j_1,j_2)=(2,3)\); but
  \(j_1=\lfloor u/m\rfloor=2\) gives \(u\ge2m\), while
  \(j_2=\lfloor2u/m\rfloor=3\) gives \(u<2m\), a contradiction.  Thus
  \(\tau\ge2\) and \(W=e\tau-3\ge3\cdot2-3=3\).
  For \(q\ge4\): \(\tau_{\min}\ge2,g\ge1\), so
  \(W\ge2+\rho-2+1=1+\rho\ge1\).

This proves parts 1 and 2 of Theorem 1.

### 4.4 Proof of part 3 of Theorem 1 (the two sporadics)

Assume \(W=1\) and \(e\ge3\) (\(p_q\ge1\)).  From (4.5),
\[
 1\ge p_q\tau_{\min}+\rho-R+g\ge
 \tau_{\min}+\rho-R+g
 =:\Delta(R,q)+\rho, \tag{4.6}
\]
where \(\Delta(R,q):=\tau_{\min}(q,R)-R+g\).  Using \(q\ge R\ge2\),
\(\Delta(R,q)\) can be \(\le1\) only in the following cases (direct
evaluation):
\[
 (R,q)\in\{(2,2),(2,3),(2,5),(3,4)\}. \tag{4.7}
\]
Indeed: for \(R\ge4\), \(\Delta\ge(R-1)(R-3)/2\ge3/2\), hence
\(\Delta\ge2\) (it is an integer); for \(R=3\),
\(\Delta=(2q-3+\gcd(q,3))/2-3+\gcd(q,3)=(2q-9+3\gcd(q,3))/2\), which is
\(\le1\) only at \(q=4\) (value \(1\); \(q=3\) gives \(3\), \(q\ge5\)
gives \(\ge2\)); for \(R=2\),
\(\Delta=(q-2+\gcd(q,2))/2-2+\gcd(q,2)=(q-6+3\gcd(q,2))/2\), which is
\(\le1\) only at \(q=2\) (value \(1\)), \(q=3\) (value \(0\)) and \(q=5\)
(value \(1\)); for \(q\ge6\) it is \(\ge2\) (even: value \(\ge2\) for
\(q=4\), \(3\) for \(q=6,7\), etc.).

We examine the four cases.  Recall that \(m=e+D=(2+p_q)+(R-1)=R+p_q+1\)
and \(e=2+p_q\ge3\).

1. **\((R,q)=(2,2)\).**  Here \(\Delta=1\), so (4.6) forces \(p_q=1\),
   \(\rho=0\); then \(e=3\), \(m=4\), \(q=2\), \(c=qm-\rho=8\),
   \(\tau_{\min}=1\).  Since \(W=1=e\tau-2+\rho=3\tau-2\), we get
   \(\tau=\tau_{\min}=1\), so equality holds in (4.3) for both \(r\):
   \((j_1,j_2)=(\lceil2/2\rceil,\lceil4/2\rceil)=(1,2)\).  Then
   \(j_1=\lfloor u/4\rfloor=1\) and \(j_2=\lfloor2u/4\rfloor=2\) force
   \(u=5\).  The Apéry set has residues \(0,1,2,3\): \(0,u=5,2u=10\) occupy
   \(0,1,2\), and the residue-3 Apéry element must be the least element of
   \(S\) congruent to \(3\bmod4\); as \(c=8\) and \(7\notin S\) (indeed
   \(|L|=q+\tau=3\) and \(0,4,5\in L\)), it is \(11\).  Thus
   \(X=\{0,5,10,11\}\), \(P=\{4,5,11\}\) and \(S=\langle4,5,11\rangle\).
2. **\((R,q)=(2,3)\).**  Here \(\Delta=0\), so (4.6) gives
   \(p_q+\rho\le2\).  If \(\rho=0\), then as in the proof above
   \(\tau=1\) would force \((j_1,j_2)=(2,3)\), impossible, so
   \(\tau\ge2\) and \(W=e\tau-3\ge(2+p_q)2-3\ge3\).  Hence
   \((p_q,\rho)=(1,1)\).  Then \(e=3,m=4,c=3\cdot4-1=11\),
   \(\tau_{\min}=1\), and \(W=3\tau-3+1=1\) gives \(\tau=1\), hence
   \((j_1,j_2)=(2,3)\).  The equations
   \(j_1=\lfloor(u+1)/4\rfloor=2\), \(j_2=\lfloor(2u+1)/4\rfloor=3\)
   give \(u=7\).  The missing residue \(1\bmod4\) Apéry element is \(13\)
   (as \(c=11\) and \(|L|=4\)), so \(X=\{0,7,13,14\}\),
   \(P=\{4,7,13\}\), and \(S=\langle4,7,13\rangle\).
3. **\((R,q)=(2,5)\).**  Here \(\Delta=1\), so (4.6) forces \(p_q=1\),
   \(\rho=0\); then \(e=3,m=4,\tau_{\min}=2\), and \(W=1\) gives
   \(\tau=2\).  Equality in (4.3) gives
   \(j_1+j_2=2q-\tau=10-2=8\) with \(j_1<j_2\le5\) and
   \(j_1\le\lceil5/2\rceil=3\), hence \((j_1,j_2)=(3,5)\).  But
   \(j_1=\lfloor u/4\rfloor=3\) gives \(u\ge12\), while
   \(j_2=\lfloor2u/4\rfloor=5\) gives \(u<12\), a contradiction.  So this
   case does not occur.
4. **\((R,q)=(3,4)\).**  Here \(\Delta=1\), so (4.6) forces \(p_q=1\),
   \(\rho=0\); then \(e=3,m=5,\tau_{\min}=3\), and \(W=1\) gives
   \(\tau=3\).  Equality in (4.3) gives
   \((j_1,j_2,j_3)=(\lceil4/3\rceil,\lceil8/3\rceil,\lceil12/3\rceil)
   =(2,3,4)\).  Then \(j_1=\lfloor u/5\rfloor=2\) gives \(u\ge10\),
   while \(j_2=\lfloor2u/5\rfloor=3\) gives \(u<10\), a contradiction.

Thus only the two semigroups of (1.4) occur; their invariants are direct
(and are verified in `verify.py`).  This proves Theorem 1 and the \(n=2\)
part of (1.7). \(\square\)

---

## 5. Proof of Theorem 2(3) (\(q=2\), \(W=1\))

We use the boundary parametrization of `results/structured-d.md` Theorem 3.9
(m1): every depth-2 numerical semigroup is uniquely
\[
 S=\{0\}\cup(m+C)\cup[m+u,\infty),\qquad m\ge2,\quad 2\le u\le m,\quad
 C\subseteq\{0,\dots,u-2\},\quad 0\in C,
 \tag{5.1}
\]
with \(c=m+u\), \(q=2\), \(\rho=2m-c=m-u\), \(n=|C|\),
\(\delta:=|(C+C)\cap[0,u)|\), \(D=\delta-n\), \(F:=n(n-1)-2D\ge0\), and
\[
 W=\rho+F+(m-\delta)(n-1). \tag{5.2}
\]
(The identity \(F\ge0\) follows from the same formulas: \(\delta\le|C+C|\le
\binom{n+1}{2}\), so \(2D=2\delta-2n\le n(n+1)-2n=n(n-1)\).)

All three summands in (5.2) are nonnegative.  Thus \(W=1\) means exactly one
of them equals \(1\) and the other two vanish.

* **Case (i): \((m-\delta)(n-1)=1\).**  Then \(n=2\), \(m-\delta=1\),
  \(\rho=0\), \(F=0\).  So \(u=m\), \(D=1\), \(\delta=n+D=3\).  Write
  \(C=\{0,a\}\) with \(1\le a\le u-2=m-2\).  Then
  \(C+C=\{0,a,2a\}\), and \(\delta=3\) means \(2a<m\).  From
  \(m=\delta+1=4\) we get \(a=1\), so \(C=\{0,1\}\) and
  \(S=\{0,4,5\}\cup[8,\infty)=\langle4,5,11\rangle\).
* **Case (ii): \(\rho=1\), \(F=0\), \((m-\delta)(n-1)=0\).**  Here
  \(u=m-1\) and \(\delta=n+\frac{n(n-1)}2=\frac{n(n+1)}2\).  Since
  \(\delta\le|C+C|\le\frac{n(n+1)}2\), equality holds throughout: \(C\) is
  a Sidon set (all unordered pair sums \(x+y\), \(x\le y\), are distinct)
  and all its pair sums are \(<u=m-1\).
  * If \(n=1\), then \(C=\{0\}\), and \(S=\{0,m\}\cup[2m-1,\infty)=T'_{m,2}\);
    here \(u=m-1\ge2\) forces \(m\ge3\).
  * Suppose \(n\ge2\).  Since \((m-\delta)(n-1)=0\) and \(n>1\), we get
    \(m=\delta=\frac{n(n+1)}2\).  Write \(0=c_0<c_1<\dots<c_{n-1}=a\).
    Because all pair sums are distinct, the positive differences
    \(c_j-c_i\) (\(0\le i<j\le n-1\)) are pairwise distinct: if
    \(c_j-c_i=c_l-c_k>0\) with \((i,j)\ne(k,l)\), then
    \(c_j+c_k=c_l+c_i\), and the unordered pairs \(\{j,k\}\) and
    \(\{l,i\}\) are distinct (the only way they coincide is
    \(j=l,k=i\), the original pair), contradicting the Sidon property.
    Hence \(\binom n2\le a\).  On the other hand all pair sums are
    \(<u=m-1\), so \(2a\le u-1=m-2=\frac{n(n+1)}2-2\).  Combining,
    \[
    n(n-1)\le 2\binom n2\le 2a\le\frac{n(n+1)}2-2,
    \]
    i.e. \(n^2-3n+4\le0\), impossible for every integer \(n\).
* **Case (iii): \(\rho=0\), \(F=1\), \((m-\delta)(n-1)=0\).**  Impossible
  because \(F=n(n-1)-2D\) is even.

Therefore the only depth-2 semigroups with \(W=1\) are \(T'_{m,2}\)
(\(m\ge3\)) and \(\langle4,5,11\rangle\).  This proves Theorem 2(3). \(\square\)

Combining Theorems 2(1), 2(3) and Theorem 1 gives Theorem 2(2): for
\(n\le2\), the \(D=0\) cases are (1.5), while \(D\ge1\) forces \(n=2\) and
Theorem 1 applies; note that two-generated semigroups have \(n\le2\) and
\(W=0\). \(\square\)

---

## 6. Exact verification and certificate

`verify.py` is a self-contained exact-integer verifier (it implements its own
Kunz enumeration and Apéry invariants, and separately rebuilds the two
sporadic semigroups from explicit generators by closure).  It checks:

1. **Exhaustive Kunz boxes.**  All numerical semigroups of multiplicity
   \(m\le8\), \(q\le7\) (155,246 semigroups of depth \(\ge2\)) and
   \(m\le9\), \(q\le6\) (274,197 semigroups of depth \(\ge2\)):
   * no unexpected \(W=0\) or \(W=1\) semigroup with \(n\le2\): every such
     \(W=0\) is \(e=2\) or \(T_{m,q}\), and every such \(W=1\) is \(T'_{m,q}\)
     or one of \(\langle4,5,11\rangle,\langle4,7,13\rangle\);
   * the same for the \(D=0\) classification and the \(q=2\), \(W=1\)
     classification;
   * the sharp \(n=2\) lower bound (1.3) holds in all 655 (resp. 785)
     cases \(n=2,D\ge1\), with minimum slack \(0\) and respectively 330
     (resp. 444) exact equalities;
   * in these cases \(e\ge3\Rightarrow W\ge1\) and \(e=2\Rightarrow W=0\).
2. **Families.**  \(T_{m,q}\) for \(2\le m\le12\), \(1\le q\le12\) (132
   instances) and \(T'_{m,q}\) for \(3\le m\le12\), \(2\le q\le12\) (110
   instances) are built from explicit generators and their conductors,
   Apéry sets, \(e,n,p_q,D,\tau,W\) are verified exactly.
3. **Sporadics.**  \(\langle4,5,11\rangle\) and \(\langle4,7,13\rangle\)
   are verified from explicit generators: invariants as in §1.
4. **Ceiling identity.**  \(\sum_{r=1}^R\lceil rq/R\rceil=
   \frac{q(R+1)+R-\gcd(q,R)}2\) and the integrality/nonnegativity of
   \(\tau_{\min}(q,R)\) are checked for all \(1\le R\le59\),
   \(R\le q\le119\) (5,310 cases).
5. **Candidate list for \(W=1\).**  Exhaustive enumeration of all
   \((R,q,p_q,\rho)\) satisfying the bound (4.6) \(\le1\) (in the range
   \(2\le R\le29\), \(R\le q\le79\), \(1\le p_q\le9\), \(0\le\rho<R+p_q+1\))
   returns exactly the six tuples
   \[
   (2,2,1,0),(2,3,1,0),(2,3,1,1),(2,3,2,0),(2,5,1,0),(3,4,1,0),
   \]
   and the forced-level equations have the unique solutions \(u=5\) for
   \((2,2,1,0)\) and \(u=7\) for \((2,3,1,1)\), and no solution for the
   other four.
6. **Sidon lemma finite sanity check.**  Exhaustive check that every Sidon
   set \(C\supset\{0\}\) of size \(n\le5\) has
   \(\max C\ge n(n-1)/2\) (7,650 cases).

Saved outputs: `certificate.json` (machine-readable, all checks
`"pass": true`, 256 individual checks, failures `[]`) and
`verification.log`.  Runtime is about 12 s on the shared VM.

---

## 7. Status: proved, checked, open

* **Proved (complete proofs in §§2--5):**
  * Theorem 1: the sharp \(n=2\) lower bound (1.3), the equivalence
    \(W=0\iff e=2\) for \(n=2,D\ge1\), and the complete \(W=1\)
    classification \(\{ \langle4,5,11\rangle,\langle4,7,13\rangle\}\).
  * Theorem 2: complete \(W=0\) and \(W=1\) classifications in the strata
    \(D=0\), \(n\le2\), and \(q=2\) (part 3), including the explicit
    families \(T_{m,q},T'_{m,q}\).  In particular the Moscariello--Sammartano
    equality question \(W=0\) is answered affirmatively in these strata for
    all multiplicities and depths.
* **Checked exactly:** all assertions listed in §6 on the stated boxes and
  families; no discrepancy was found.  This independently extends (by exact
  re-enumeration) the \(n\le2\) equality checks beyond the \(q=4\) range of
  `results/FINAL-REPORT.md` §8 and the genus-35 census recalled in
  `results/graph-type-4.md`.
* **Not claimed / still open:**
  * The general equality case \(W=0\) for \(n\ge3,D\ge1\) (Moscariello--
    Sammartano question) is not settled here; in the checked boxes every
    \(W=0\) semigroup is still two-generated or \(T_{m,q}\), but \(n\ge3\)
    is outside the proof.
  * \(W\ge2\) classifications beyond Theorem 1(3) are not claimed (the
    box data show \(W=2\) already has several non-family \(n=2\) cases).
  * No claim is made about the general Wilf inequality \(W\ge0\) outside the
    recalled record; this report concerns equality/small defect only.

---

## 8. Files

* `report.md` — this report with complete proofs.
* `verify.py` — exact self-contained verifier (Python `int` only).
* `certificate.json` — exact certificate produced by `verify.py`.
* `verification.log` — stdout of the last run.
* `run.sh` — single-command reproduction (`bash run.sh`).
