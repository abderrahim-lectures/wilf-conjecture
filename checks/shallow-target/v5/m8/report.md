# Member m8 report — the shifted-family residual range is proved

**Swarm.** `smxyih9bx`, member `m8`, direction `d3` (Goal 2).
**Files.** `report.md`, `verify.py`, `certificate.json`, `verify.out`.
**Single reproduction command** (from this directory):
```bash
python3 verify.py
```
It uses exact Python integers and `Fraction` only; no floating point occurs in
any certificate assertion. It writes `certificate.json`, prints the
certificate, and ends with `ALL SHIFTED-FAMILY RESIDUAL CHECKS PASSED`.

---

## 0. Result

Use the shifted-family construction of `research/wilf-shifted-family/proof.md`
(Theorem A) and the notation of `results/easy-axiom-1.md` §3.3:

\[
 S=\big\langle\{m\}\cup(a+B)\big\rangle\cup[c,\infty),\quad
 a=m+K,\ c=(q-1)m+2K,\ \rho=m-2K,
\]
with \(q\ge4\), \(B\subset\mathbb Z_{\ge0}\) finite, \(0\in B\), \(|B|=n-1\ge2\),
\(D=\max B\ge1\),
\[
 K>\max((q-2)D,D+1),\qquad m>(q-1)(K+D).
\]
Put \(b_r=|rB|\) for \(r\ge1\). Then
\[
 d_q=1+\sum_{r=1}^{q-1} b_r,\qquad
 \ell=1+(q-1)n+\sum_{r=2}^{q-2}(q-r-1)b_r,
\]
and
\[
 W_0(S)+p_q(S)=2(m-K)-R(B),\qquad
 R(B):=(q+1)d_q-n\ell . \tag{0.1}
\]

**Theorem (main).** For every shifted-family semigroup with \(q\ge4\) and
\(n\ge4\) one has
\[
 \boxed{\ W_0(S)+p_q(S)>0\ }. \tag{0.2}
\]
Equivalently, the shifted-family strict target holds in the whole previously
open residual range \(q\ge5,\ 4\le n\le q\), and \(q=4,\ n\ge5\), and also for
\(q=4,n=4\). The complementary prior case \(q\ge5,\ n\ge q+1\) is
`easy-axiom-1` m2 Theorem 4. Together with the prior cases \(n\le2\) (where
\(W_0\ge0\)) and \(n=3\), \(q\ge4\) (strict, `easy-axiom-1` m2), this
proves the target \(W_0(S)+p_q(S)\ge0\) for **all** shifted-family
semigroups. In fact (0.2) is strict whenever \(n\ge3\).

No counterexample was found. The proof below is complete for every admissible
\(B,q,K,m\); the exact verifier checks all polynomial identities and finite
boundary branches.

---

## 1. Reduction to an upper bound for \(R(B)\)

For \(n\ge4\) we have \(|B|=n-1\ge3\), hence \(D\ge n-2\ge2\) and
\((q-2)D\ge2D\ge D+1\) (as \(D\ge1\)). Thus integrality gives
\[
 K\ge(q-2)D+1,\qquad m\ge(q-1)(K+D)+1,
\]
and therefore
\[
\begin{aligned}
 2(m-K)&\ge 2\bigl[(q-1)(K+D)+1-K\bigr]\\
 &=2\bigl[(q-2)K+(q-1)D+1\bigr]\\
 &\ge 2\bigl[(q-2)((q-2)D+1)+(q-1)D+1\bigr]\\
 &=T(q,D):=2\bigl[(q^2-3q+3)D+q-1\bigr]. \tag{1.1}
\end{aligned}
\]
Consequently, to prove \((0.2)\) it suffices to prove
\[
 R(B)<T(q,D). \tag{1.2}
\]

### 1.1 Linear expansion of \(R(B)\)

Let \(b_1=n-1\). Eliminating \(d_q\) and \(\ell\) in \(R=(q+1)d_q-n\ell\):
\[
 d_q=n+\sum_{r=2}^{q-1}b_r,\qquad
 \ell=1+(q-1)n+\sum_{r=2}^{q-2}(q-r-1)b_r,
\]
so with
\[
 C_0:=nq-(q-1)n^2,\qquad c_r:=q+1-n(q-r-1)\quad(2\le r\le q-1) \tag{1.3}
\]
(notice \(c_{q-1}=q+1\)), one has the exact identity
\[
 \boxed{\ R(B)=C_0+\sum_{r=2}^{q-1}c_r b_r\ }. \tag{1.4}
\]
(This is verified directly on every finite box in `verify.py`.)

### 1.2 Condensed Macaulay ratio monotonicity (cited)

Put
\[
 B_r:=\binom{n+r-2}{r}\qquad(r\ge1).
\]
For every finite \(B\subset\mathbb Z_{\ge0}\) with \(|B|=n-1\) and every \(r\ge2\),
condensed Macaulay applied to the graded algebra
\(\mathbb K[t^bu:b\in B]\) (`research/wilf-shifted-family/proof.md`, equation
(9)) gives
\[
 r\,b_r\le(n+r-2)b_{r-1}. \tag{1.5}
\]
Since \(B_r=(n+r-2)B_{r-1}/r\), (1.5) is equivalent to
\[
 \frac{b_r}{B_r}\le \frac{b_{r-1}}{B_{r-1}},
 \tag{1.6}
\]
i.e. \(b_r/B_r\) is nonincreasing in \(r\). In particular
\[
 b_r\le B_r\quad(r\ge1),\qquad
 b_r\le rD+1\quad(r\ge1) \tag{1.7}
\]
(the second because \(rB\subset[0,rD]\)). Also \(b_r\ge r(n-2)+1\) by
Cauchy–Davenport in \(\mathbb Z\) (we only need this for \(r=2\) in §4).

---

## 2. The three-element sumset formula (needed for \(n=4\))

### Lemma 2.1
Let \(B=\{0,a,D\}\) with \(0<a<D\) and \(g=\gcd(a,D)\), \(D_0=D/g\).
Then for all \(r\ge1\):
\[
 b_r(B)=
 \begin{cases}
 \displaystyle\binom{r+2}{2},&1\le r\le D_0-1,\\[1mm]
 \displaystyle rD_0+1-\binom{D_0-1}{2},&r\ge D_0-1.
 \end{cases} \tag{2.1}
\]
(At \(r=D_0-1\) the two expressions agree and equal \(\binom{D_0+1}{2}\).)

**Proof.** Replacing \(B\) by \(B/g\) multiplies every \(r\)-sum by \(g\), so
\(b_r(B)=b_r(\{0,a/g,D_0\})\) and we may assume \(\gcd(a,D)=1\) with
\(D=D_0\). Consider sums \(ia+jD\) with \(i,j\ge0\), \(i+j\le r\). Writing
\(i=qD+i_0\) with \(0\le i_0<D\), \(q\ge0\), gives
\[
 ia+jD=i_0a+(j+qa)D,\qquad i_0\ge0,\quad j+qa\ge0,
\]
and
\[
 i_0+(j+qa)=i+j+q(a-D)\le i+j\le r.
\]
Conversely every pair \((i_0,j_0)\) with \(0\le i_0\le D-1\), \(j_0\ge0\),
\(i_0+j_0\le r\) gives an \(r\)-sum. Distinct such pairs give distinct sums:
\(i_0a+j_0D=i_0'a+j_0'D\) implies \(D\mid(i_0-i_0')\) because \(\gcd(a,D)=1\),
hence \(i_0=i_0'\) and then \(j_0=j_0'\). Thus \(b_r\) equals the number of
pairs:
\[
 b_r=\sum_{i_0=0}^{\min(r,D-1)}(r-i_0+1).
\]
For \(r\le D-1\) this is \(\sum_{i=0}^r(r-i+1)=\binom{r+2}{2}\); for \(r\ge D-1\)
it is \(D(r+1)-D(D-1)/2=rD+1-\binom{D-1}{2}\). \(\square\)

### 2.1 Consequence for \(n=4\)

Now \(|B|=3\) means \(B=\{0,a,D\}\) with \(D\ge2\). Let \(D_0=D/\gcd(a,D)\).
By Lemma 2.1, \(b_r\) depends on \(D_0\), while \(T(q,D)\ge T(q,D_0)\) because
\(T(q,\cdot)\) is increasing (\(\partial_DT=2(q^2-3q+3)>0\) for \(q\ge4\)).
Hence it suffices to prove \(R(B)<T(q,D)\) assuming \(\gcd(a,D)=1\) and
\(D\ge2\).

For \(n=4\), (1.3) gives
\[
 C_0=16-12q,\qquad c_r=4r-3q+5\quad(2\le r\le q-1). \tag{2.2}
\]
Let \(R_{4}(q,D)\) denote (1.4) with (2.1).

* If \(D\ge q\), then \(r\le q-1\le D-1\) for all \(r\) in the sum, so
  \(b_r=\binom{r+2}{2}\) and a direct binomial summation gives
  \[
   R_4(q,D)=\frac{q^3+3q^2+2q-48}{3},
  \]
  independent of \(D\). Since \(T(q,D)\ge T(q,q)\),
  \[
   T(q,D)-R_4(q,D)\ge
   \frac{5q^3-21q^2+22q+42}{3}>0\quad(q\ge4). \tag{2.3}
  \]
  (The numerator is positive at \(q=4\) and has derivative
  \(15q^2-42q+22>0\) for \(q\ge4\).)

* If \(D<q\), put \(s:=q-D\ge1\). Splitting the sum in (1.4) at \(r=D-1\)
  (using \(\binom{r+2}{2}\) for \(r\le D-1\) and
  \(rD+1-\binom{D-1}{2}\) for \(r\ge D-1\)) gives the exact polynomial
  identity
  \[
   R_4(q,D)=\frac{D^4-3D^3q-D^3+3D^2q^2-4D^2-Dq^3+3Dq^2+10Dq+4D-96}{6}. \tag{2.4}
  \]
  Hence \(M:=6\,(T(q,D)-R_4(q,D))\) equals, after \(q=D+s\),
  \[
   M=10D^3+(18s-42)D^2+(s^3+9s^2-46s+44)D+12s+84. \tag{2.5}
  \]
  We show \(M>0\) for \(D\ge2,s\ge1\):
  * for \(D\ge5\),
    \[
     M=(10D^3-42D^2)+(18sD^2-46sD)+Ds^3+9Ds^2+44D+12s+84,
    \]
    where \(10D^3-42D^2=2D^2(5D-21)>0\) and
    \(18sD^2-46sD=2Ds(9D-23)>0\);
  * for \(D=2,3,4\), direct substitution in (2.5) yields
    \[
    \begin{aligned}
    D=2:&\quad M=2s^3+18s^2-8s+84>0,\\
    D=3:&\quad M=3s^3+27s^2+36s+108>0,\\
    D=4:&\quad M=4s^3+36s^2+116s+228>0,
    \end{aligned}
    \]
    whose positivity for \(s\ge1\) is immediate (in the first case the
    derivative \(6s^2+36s-8>0\) for \(s\ge1\) and the value at \(s=1\) is \(96\)).
  Thus \(R_4(q,D)<T(q,D)\) in all cases. This proves (1.2) for \(n=4\) and all
  \(q\ge4\).

---

## 3. The case \(q=4,\ n\ge5\)

Here (1.3) gives \(C_0=4n-3n^2=n(4-3n)\) and
\[
 R(B)=C_0+(5-n)b_2+5b_3. \tag{3.1}
\]
Since \(n\ge5\), the coefficient \(5-n\) is nonpositive. By (1.5) with \(r=3\),
\[
 3b_3\le(n+1)b_2,\qquad\text{so}\qquad
 b_2\ge\frac{3b_3}{n+1}.
\]
Also \(b_2\ge 2(n-1)-1=2n-3\) by Cauchy–Davenport, and by (1.7),
\[
 b_3\le U:=\min\left(3D+1,\ \binom{n+1}{3}\right). \tag{3.2}
\]
For fixed \(b_3\) we use
\[
 b_2\ge\max\left(2n-3,\frac{3b_3}{n+1}\right),
\]
so
\[
 R(B)\le \Phi(b_3):=C_0+(5-n)\max\left(2n-3,\frac{3b_3}{n+1}\right)+5b_3.
\]
The function \(\Phi\) is increasing in \(b_3\ge0\): its slope is \(5\) below
the kink \(b_3=(n+1)(2n-3)/3\), and \(5+3(5-n)/(n+1)=2+18/(n+1)>0\)
above it. Hence \(R(B)\le\Phi(U)\). Recall
\[
 T(4,D)=14D+6.
\]

Write \(C:=\binom{n+1}{3}\).

**Case I: \(U=3D+1\)** (so \(3D+1\le C\)). Put \(U_0:=3D+1\).

* If \(3U_0/(n+1)\le2n-3\), then
  \[
   R(B)\le C_0+5U_0-(n-5)(2n-3),
  \]
  so
  \[
   T-R(B)\ge 14D+6-C_0-5(3D+1)+(n-5)(2n-3)
   =5n^2-17n+16-D.
  \]
  The condition \(3(3D+1)\le(2n-3)(n+1)\) gives
  \(D\le(2n^2-n-6)/9\), hence
  \[
   5n^2-17n+16-D\ge
   \frac{43n^2-152n+150}{9}>0,
  \]
  because the discriminant \(152^2-4\cdot43\cdot150=-2696<0\).

* If \(3U_0/(n+1)\ge2n-3\), then
  \[
   R(B)\le C_0+5U_0-(n-5)\frac{3U_0}{n+1},
  \]
  and substitution gives
  \[
   T-R(B)\ge M_2(D):=\frac{(8n-46)D+3n^3-n^2-14}{n+1}. \tag{3.3}
  \]
  For \(n\ge6\), the slope \(8n-46>0\), and the defining condition
  \(9D+3\ge(2n-3)(n+1)\) gives \(D\ge D_0:=((2n-3)(n+1)-3)/9\). At \(D=D_0\),
  direct simplification yields
  \[
   M_2(D_0)=\frac{43n^2-152n+150}{9}>0,
  \]
  so \(M_2(D)>0\) for all \(D\ge D_0\). For \(n=5\) the slope is negative
  (\(8\cdot5-46=-6\)), but Case I has \(3D+1\le20\) and the condition
  \(9D+3\ge42\), so only \(D=5,6\) occur; (3.3) gives \(M_2(5)=51>0\),
  \(M_2(6)=50>0\).

**Case II: \(U=C=\binom{n+1}{3}\)** (so \(C\le3D+1\)). Then
\(3C/(n+1)=\binom n2\ge2n-3\) for \(n\ge5\), so
\[
 R(B)\le R_2:=C_0+5C-(n-5)\binom n2.
\]
Thus \(14D+6\ge\frac{14(C-1)}3+6=\frac{14C+4}3\), and
\[
 3R_2-14C-4=-\frac{4n^3-13n+12}{3}<0\qquad(n\ge5).
\]
Hence \(R(B)\le R_2<\frac{14C+4}{3}\le T(4,D)\).

This proves (1.2) for \(q=4,n\ge5\).

---

## 4. The main case \(q\ge5,\ n\ge5,\ n\le q\)

Put
\[
 s:=\left\lfloor\frac qn\right\rfloor\ge1,\qquad
 k:=q-1-s.
\]
Since \(n\le q\), \(k\ge q-1-q/5\ge3\) (at \(q=n=5\), \(k=3\)). The definition
of \(s\) gives:
\[
 c_r\le0\quad(2\le r<k),\qquad c_r>0\quad(k\le r\le q-1). \tag{4.1}
\]
Indeed \(c_r=q+1-n(q-r-1)\) is strictly increasing in \(r\), and
\(c_k=q+1-ns\ge1\), while for \(r\le k-1\) we have \(q-r-1\ge s+1\),
so \(c_r\le q+1-n(s+1)\le0\) (because \(n(s+1)>q\)).

Let \(y:=b_k\) and define
\[
 U(y):=C_0+y\sum_{r=2}^{k-1}c_r\frac{B_r}{B_k}
 +\sum_{r=k}^{q-1}c_r\min\left(y\frac{B_r}{B_k},\ rD+1\right). \tag{4.2}
\]
By (1.6) and (1.7), for \(2\le r<k\) we have
\(b_r\ge (B_r/B_k)y\), and for \(k\le r\le q-1\) we have
\(b_r\le\min((B_r/B_k)y,rD+1)\). Using (4.1) in (1.4),
\[
 \boxed{\ R(B)\le U(y)\ } \tag{4.3}
\]
for the actual value \(y=b_k\in[0,\min(B_k,kD+1)]\).

Define
\[
 S:=\sum_{r=2}^{q-1}c_rB_r. \tag{4.4}
\]
A direct hockey-stick summation gives the closed form
\[
 S=2\binom{n+q-2}{q-1}+n\bigl(n(q-2)-q\bigr). \tag{4.5}
\]
For \(n,q\ge5\), \(n(q-2)-q=(n-1)q-2n\ge4\cdot5-10=10>0\), so
\[
 S>0. \tag{4.6}
\]

### Lemma 4.1
For all \(q\ge5\) and \(5\le n\le q\),
\[
 S\le(q+1)B_{q-1}. \tag{4.7}
\]

**Proof.** Put \(B:=B_{q-1}=\binom{n+q-3}{q-1}\). Using
\(\binom{n+q-2}{q-1}=\frac{n+q-2}{n-1}B\), we compute
\[
 S-(q+1)B
 =-\frac{B(n-3)(q-1)}{n-1}+n\bigl(n(q-2)-q\bigr),
\]
so (4.7) is equivalent to
\[
 n(n-1)\bigl(n(q-2)-q\bigr)\le B(n-3)(q-1). \tag{4.8}
\]
If \(n=5\), then \(B=\binom{q+2}{3}=\frac{(q+2)(q+1)q}{6}\); (4.8) becomes
\((q+2)(q+1)q(q-1)/3\ge80q-200\), i.e.
\(q^4+2q^3-q^2-242q+600\ge0\), which holds at \(q=5\) and has positive
derivative \(4q^3+6q^2-2q-242>0\) for \(q\ge5\).

If \(n\ge6\), then \(B=\binom{n+q-3}{n-2}\) with
\(3\le n-2\le n+q-6\), so \(B\ge\binom{n+q-3}{3}\ge\binom{2n-3}{3}\).
Also \(n(q-2)-q=q(n-1)-2n\le q(n-1)\) and \(q/(q-1)\le5/4\). Hence the
left-hand side of (4.8) is at most
\(\frac54(q-1)n(n-1)^2\), while
\[
 B(n-3)(q-1)\ge\frac{(q-1)(n-3)(2n-3)(2n-4)(2n-5)}6
 \ge\frac{(q-1)(n-3)(n+1)(n+2)(n+3)}6.
\]
It remains to note
\[
 2(n-3)(n+1)(n+2)(n+3)-15n(n-1)^2
 =2n^4-9n^3+16n^2-69n-36>0\quad(n\ge6).
\]
(For \(n\ge6\), \(2n^4-9n^3+16n^2-69n-36=n^3(2n-9)+16n^2-69n-36\);
\(2n-9\ge3\) and \(16n^2-69n-36\ge126>0\).) This proves (4.7). \(\square\)

### Lemma 4.2 (shape of the upper bound)
Let \(y_r:=(rD+1)B_k/B_r\) for \(r\ge k\). Then \(y_r\) is strictly decreasing
in \(r\), and \(U\) attains its maximum on \([0,\min(B_k,kD+1)]\) as follows:
put \(u:=((q-1)D+1)/B_{q-1}\). Then
\[
 \max U=
 \begin{cases}
 C_0+uS,&u\le1,\\
 C_0+S,&u\ge1.
 \end{cases} \tag{4.9}
\]

**Proof.** First, for \(r\ge2\),
\[
 \frac{rD+1}{B_r}-\frac{(r+1)D+1}{B_{r+1}}
\]
has the sign of
\[
 (rD+1)(n+r-1)-(r+1)((r+1)D+1)
 =D\bigl(r(n-3)-1\bigr)+(n-2)>0 \tag{4.10}
\]
for \(n\ge4,r\ge2,D\ge1\). Hence \(y_r\) is strictly decreasing, with smallest
breakpoint \(y_{q-1}\).

For \(0<y<y_{q-1}\), every term \(r\ge k\) in (4.2) is linear, so
\(U'(y)=S/B_k>0\) by (4.6). For \(y>y_{q-1}\), the \(r=q-1\) term is capped;
the initial derivative is
\[
 \frac{S-(q+1)B_{q-1}}{B_k}\le0
\]
by Lemma 4.1. As \(y\) increases, further positive-coefficient terms become
capped, so the derivative can only decrease. Thus \(U\) is nonincreasing for
\(y\ge y_{q-1}\). Consequently the maximum on \([0,\min(B_k,kD+1)]\) is at
\(\min(y_{q-1},B_k)\) (using \(y_{q-1}\le y_k=kD+1\) from (4.10)).
Now \(y_{q-1}=((q-1)D+1)B_k/B_{q-1}=uB_k\), so \(\min(y_{q-1},B_k)\) is
\(y_{q-1}\) if \(u\le1\) and \(B_k\) if \(u\ge1\). At these points \(U\) equals
the right-hand side of (4.9) (in the second case every term is linear at
\(y=B_k\)). \(\square\)

### 4.1 Finishing the proof of (1.2) for \(n\ge5,q\ge5\)

**Case \(u\le1\).** Here \(U=c_0+uS\) and
\[
 \frac{d}{dD}U=\frac{(q-1)S}{B_{q-1}}\le(q-1)(q+1)=q^2-1
 <2(q^2-3q+3)=\frac{d}{dD}T(q,D), \tag{4.11}
\]
where we used (4.7) and \(q^2-6q+7=(q-3)^2-2>0\) for \(q\ge5\). Hence
\(T(q,D)-U\) is strictly increasing in \(D\). Since \(D\ge n-2\), it suffices
to evaluate at \(D=n-2\). There (4.7) also gives
\[
 U\le C_0+(q+1)\bigl((q-1)(n-2)+1\bigr).
\]
Therefore
\[
\begin{aligned}
 T(q,D)-U&\ge T(q,n-2)-\bigl[C_0+(q+1)((q-1)(n-2)+1)\bigr]\\
 &=(n-2)(q^2-6q+7)+(q-3)+(q-1)n^2-nq>0, \tag{4.12}
\end{aligned}
\]
because \(q^2-6q+7>0\), \(q-3>0\), and
\((q-1)n^2-nq=n[(q-1)n-q]\ge n[n(n-1)-n]=n^2(n-2)>0\) (as \(q\ge n\ge5\)).

**Case \(u\ge1\).** Here \(U=C_0+S<S\) since \(C_0=n(q-(q-1)n)<0\). Also
\(u\ge1\) means \((q-1)D+1\ge B_{q-1}\), hence
\(D\ge(B_{q-1}-1)/(q-1)\). By (4.7),
\[
 U<S\le(q+1)B_{q-1}.
\]
On the other hand
\[
 T(q,D)\ge 2(q^2-3q+3)\frac{B_{q-1}-1}{q-1}.
\]
We claim
\[
 (q+1)B_{q-1}<2(q^2-3q+3)\frac{B_{q-1}-1}{q-1}. \tag{4.13}
\]
After multiplying by \(q-1\), this is
\[
 (q^2-6q+7)B_{q-1}-(2q^2-6q+6)>0. \tag{4.14}
\]
Now \(q^2-6q+7\ge2\) for \(q\ge5\), and
\(B_{q-1}=\binom{n+q-3}{q-1}=\binom{n+q-3}{n-2}\ge\binom{q+2}{3}\ge q^3/6\)
(since \(n\ge5\)). Hence the left-hand side of (4.14) is at least
\[
 \frac{q^3}{3}-(2q^2-6q+6)=\frac{q^3-6q^2+18q-18}{3}>0
\]
for \(q\ge5\) (at \(q=5\) the numerator is \(47\), and its derivative
\(3q^2-12q+18=3((q-2)^2+2)>0\)). Thus (4.13) holds, and \(T(q,D)>U\ge R(B)\).

This completes the proof of (1.2) in all cases, hence of the theorem.
\(\square\)

---

## 5. Exact verification and reproduction

`verify.py` performs only exact integer/`Fraction` computations and checks:

1. The identity (1.4) and the Macaulay inequalities (1.5) on **600** rows
   (all subsets \(B\subseteq\{0,\dots,D\}\), \(D\le7\), \(|B|\ge3\), \(4\le q\le8\)).
2. The three-element sumset formula (2.1) on **7,226** exact bit-set sumset
   checks (\(2\le D\le25\), coprime \(a\), \(1\le r\le2D+2\)).
3. The \(n=4\) bound (2.3)–(2.5) on **4,503** \((q,D)\) pairs
   (\(4\le q\le60\), \(2\le D\le80\)); minimum checks margin \(26\).
4. The \(q=4,n\ge5\) bounds of §3 on **15,680** \((n,D)\) pairs
   (\(5\le n\le200\), \(1\le D\le80\)); all branch inequalities are asserted
   exactly; minimum checks margin \(50\).
5. The main ratio bound (4.2)/(4.9) and identities (4.5),(4.7) on **23,808**
   triples (\(5\le q\le35\), \(5\le n\le q\), \(n-2\le D\le60\)); minimum
   checked margin \(633/7>0\); \(u_r=(rD+1)/B_r\) strictly decreasing on
   **134,550** checks.
6. An exact brute force prefix scan of all \(B\subseteq\{0,\dots,D\}\),
   \(D\le8\), in the residual range: **933** cases, minimum exact target
   slack \(F=26\), attained at \((q,n,D,B)=(4,4,2,\{0,1,2\})\).
7. Four full shifted-family semigroup reconstructions from generators
   (including \(B=\{0,1,2\}\), \(q=4\), \(K=5\), \(m=22\) with
   \(a=27\), \(c=76\), \(P_{\text{before tail}}=\{22,27,28,29\}\),
   \(\ell=18\), \(n=4\), \(p_q=6\), \(d_q=16\), \(R(B)=8\),
   \(W_0=20\), \(W_0+p_q=26=2(m-K)-R(B)=T(4,2)-R(B)\), and
   \((B,q)=(\{0,1,3,4\},4)\in\) the residual \(q=4,n\ge5\) range, plus
   two \(q=5\) cases); all satisfy the identity and have positive target
   margin.

The certificate is written to `certificate.json`; running
`python3 verify.py` from this directory reproduces it and exits \(0\).

---

## 6. Scope and what is not proved

* **Proved:** the strict shifted-family target \(W_0(S)+p_q(S)>0\) for every
  shifted-family semigroup with \(q\ge4\), \(n=|B|+1\ge4\) (hence in the
  residual range \(q\ge5,4\le n\le q\) and \(q=4,n\ge5\), as well as
  \(q=4,n=4\)). Combined with prior \(n\le2\) and \(n=3\) cases, every
  shifted-family semigroup satisfies \(W_0+p_q\ge0\).
* **Not proved:** no claim is made about the general target
  \(W_0\ge-p_q\) outside the shifted family, nor about Wilf's conjecture in
  general. No counterexample was found.
* The proof uses the established shifted-family structure theorem and the
  condensed Macaulay inequality (1.5) from
  `research/wilf-shifted-family/proof.md`; all new steps are proved above
  and the finite polynomial/branch identities are checked exactly by
  `verify.py`.
