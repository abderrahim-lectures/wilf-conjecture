# The fixed-\(n\) threshold of the Boolean truncation defect

**Theorem (direction G).** Let \(n\ge 5\) and \(T=(n-1)(n-2)\). For every
integer \(q\ge T\):

1. the Boolean truncation inequality (BT) holds at \((q,n)\) **if and only if**
   \(q=T\);
2. at \(q=T\) it holds with equality,
   \[
   \max_{2\le k\le T}F_T^{(k)}(n)=\mathrm{Slack}_T(n)
   =(n-2)\binom{T}{n-2}-\binom{T+n-3}{n-2};
   \]
3. for every \(q\ge T+1\), (BT) fails strictly. More precisely, with
   \(m=n-1\), \(s_0=\lceil q/(m+1)\rceil=\lceil q/n\rceil\),
   \(r=\lceil q/m\rceil\),
   \[
   A_s(q):=s\binom{q-s+m-1}{m-1},
   \]
   one has:
   * if \(q\equiv1\pmod{n}\), then
     \(\max_k F_q^{(k)}(n)-\mathrm{Slack}_q(n)\ge n^2\);
   * otherwise
     \(\max_k F_q^{(k)}(n)-\mathrm{Slack}_q(n)=A_r(q)-A_{s_0}(q)>0\).
   In particular, for \(q=T+r\), \(r\in\{1,2,3\}\),
   \[
   \max_k F_q^{(k)}(n)-\mathrm{Slack}_q(n)
   =(n-1)\binom{q-1}{n-2}-(n-2)\binom{q}{n-2}>0.
   \]

All quantities are those of the project statement. The proof below is
self-contained; `verify.py` checks all identities and finite statements
with Python integers only (no floating point), and independently checks the
theorem directly from the definitions for \(5\le n\le 40\) and
\(T\le q\le T+6\).

---

## 0. Normalisation

Put \(m=n-1\ge4\) and, for integers \(k\ge0\),
\[
c_k=\binom{k+m}{m},\qquad d_k=\binom{k+m-1}{m-1}\quad(k\ge1),
\qquad N=n^2=(m+1)^2 .
\]
Then \(c_k-c_{k-1}=d_k\) for \(k\ge1\), and
\[
B_q^{(k)}(n)=(q-k)(N-c_k),\qquad
\Phi_q(n)=N-c_{q-1}.
\]
Define
\[
\mathcal W(q)=\max_{1\le k\le q}(q-k)(c_k-N),\qquad
\mathcal M(q)=\max_{2\le k\le q}(q-k)d_k .
\]
Since \(B_q^{(k)}=-(q-k)(c_k-N)\) and the term \(k=q\) equals \(0\), we have
\(B_q(n)=-\mathcal W(q)\). Hence
\[
\Delta_q(n)=\mathcal W(q)-c_{q-1}+N,\qquad
\mathrm{Slack}_q(n)=\mathcal W(q)-\mathcal W(q-1)-d_{q-1}. \tag{0.1}
\]
For \(2\le k\le q\),
\[
q\binom{n+k-2}{k}-(n-1)\binom{n+k-2}{k-1}
=(q-k)\binom{n+k-2}{k}=(q-k)d_k,
\]
because \((n-1)\binom{n+k-2}{k-1}=k\binom{n+k-2}{k}\). Therefore
\[
F_q^{(k)}(n)=(q-k)d_k-d_{q-1},\qquad
\max_{2\le k\le q}F_q^{(k)}(n)=\mathcal M(q)-d_{q-1}. \tag{0.2}
\]
Also \(F_q^{(q)}(n)=-C(n+q-3,q-1)\) and
\[
M_q^{\rm noB}(n)=-n(n-1)-\binom{n+q-3}{q-1}<F_q^{(q)}(n)
\le\max_{2\le k\le q}F_q^{(k)}(n).
\]
Consequently, for all \(q\ge2,n\ge2\), (BT) is equivalent to
\(\max_k F_q^{(k)}(n)\le\mathrm{Slack}_q(n)\), i.e. by (0.1)–(0.2) to
\[
\mathcal M(q)\le \mathcal W(q)-\mathcal W(q-1). \tag{0.3}
\]

## 1. Maximiser of \(\mathcal M\)

Write \(s=q-k\), so \(k\in[2,q]\) corresponds to \(0\le s\le q-2\), and set
\[
A_s(q):=s\,d_{q-s}=s\binom{q-s+m-1}{m-1}.
\]
For \(0\le s\le q-3\), using
\(d_{q-s-1}/d_{q-s}=(q-s)/(q-s+m-1)\), we get
\[
A_{s+1}(q)-A_s(q)
=d_{q-s}\frac{q-sm}{q-s+m-1}. \tag{1.1}
\]
Hence \(A_{s+1}(q)>A_s(q)\) iff \(s<q/m\), equality iff \(s=q/m\), and
\(A_{s+1}(q)<A_s(q)\) iff \(s>q/m\). Put \(r=\lceil q/m\rceil\). Then
\[
\mathcal M(q)=A_r(q), \tag{1.2}
\]
and the set of maximisers is \(\{r\}\), except when \(m\mid q\), when it is
\(\{r,r+1\}\). (For \(q\ge T\ge12\) and \(m\ge4\), \(r+1\le q-2\), so both
indices are in the allowed range.)

## 2. A binomial lower bound

**Lemma 1.** For every \(m\ge4\) and every real/integer \(t\ge(m-1)^2\),
\[
\binom{t+m-1}{m}>(m+1)^2t.
\]

**Proof.** Since \(\binom{t+m-1}{m}=\prod_{i=1}^m\frac{t+i-1}{i}\ge\frac{t^m}{m!}\),
it suffices to show \(t^{m-1}>(m+1)^2m!\).
* For \(m=4\), \(t\ge9\), so \(t^3\ge729>600=25\cdot24\).
* For \(m\ge5\), we have \(t\ge(m-1)^2\ge m^2/2\) (because
  \((m-1)^2-m^2/2=(m^2-4m+2)/2>0\) for \(m\ge4\)). Put
  \[
  g(m)=\frac{(m^2/2)^{m-1}}{(m+1)^2m!}.
  \]
  Then \(g(5)=\frac{(25/2)^4}{36\cdot120}=\frac{390625}{69120}>1\), and for
  \(m\ge5\)
  \[
  \frac{g(m+1)}{g(m)}
  =\frac{(m+1)^3}{2(m+2)^2}\Bigl(\frac{m+1}{m}\Bigr)^{2m-2}>1,
  \]
  since \((m+1)^3-2(m+2)^2=m^3+m^2-5m-7>0\) for \(m\ge5\) and
  \(((m+1)/m)^{2m-2}>1\). Thus \(g(m)>1\) for all \(m\ge5\), and
  \(t^{m-1}\ge(m^2/2)^{m-1}> (m+1)^2m!\). \(\square\)

## 3. Maximiser of \(\mathcal W\)

Write \(s=q-k\), \(0\le s\le q-1\), and
\[
B_s(q):=s(c_{q-s}-N).
\]
For \(0\le s\le q-2\),
\[
B_{s+1}(q)-B_s(q)
=\phi_q(s)-N,\qquad
\phi_q(s):=\frac{(q-(m+1)s)\binom{q-s+m-1}{m}}{q-s}. \tag{3.1}
\]
Indeed, with \(k=q-s\), \(c_k=\frac{k+m}{k}\binom{k+m-1}{m}\) gives
\[
(s+1)(c_{k-1}-N)-s(c_k-N)
=\frac{k-sm}{k}\binom{k+m-1}{m}-N
=\frac{q-(m+1)s}{q-s}\binom{q-s+m-1}{m}-N .
\]

**Lemma 2.** Let \(m\ge4\) and \(q\ge T-1=m(m-1)-1\). Put
\(s_0=\lceil q/(m+1)\rceil\). Then \(\mathcal W(q)=B_{s_0}(q)\), i.e. \(s_0\)
is the unique maximiser of \(B_s(q)\) over \(0\le s\le q-1\):
\(B_{s+1}(q)>B_s(q)\) for \(0\le s<s_0\) and \(B_{s+1}(q)<B_s(q)\) for
\(s_0\le s\le q-2\).

**Proof.** If \(s\ge s_0\), then \((m+1)s\ge(m+1)s_0\ge q\), so
\(q-(m+1)s\le0\) and (3.1) gives \(B_{s+1}(q)-B_s(q)\le -N<0\).

Now let \(0\le s<s_0\); then \(q-(m+1)s>0\). For \(1\le s\le s_0-1\),
\[
\frac{\phi_q(s-1)}{\phi_q(s)}
=\frac{q-(m+1)(s-1)}{q-(m+1)s}\,
 \frac{\binom{q-s+m}{m}}{\binom{q-s+m-1}{m}}\,
 \frac{q-s}{q-s+1}.
\]
Here \(\binom{q-s+m}{m}/\binom{q-s+m-1}{m}=(q-s+m)/(q-s)\), so the last
two factors multiply to \((q-s+m)/(q-s+1)>1\), and the first factor is
also \(>1\). Hence \(\phi_q(s-1)>\phi_q(s)\), and it suffices to bound
\(\phi_q(s_0-1)\).

Put \(t=q-s_0+1\) and \(\delta=q-(m+1)(s_0-1)\). By definition of \(s_0\),
\(1\le\delta\le m+1\). Moreover, \(q\mapsto q-\lceil q/(m+1)\rceil+1\) is
nondecreasing, so from \(q\ge T-1\)
\[
t\ge (T-1)-(m-1)+1=(m-1)^2.
\]
Therefore, by Lemma 1,
\[
\phi_q(s_0-1)=\delta\,\frac{\binom{t+m-1}{m}}{t}
\ge\frac{\binom{t+m-1}{m}}{t}>N.
\]
Thus \(B_{s+1}(q)-B_s(q)=\phi_q(s)-N>0\) for all \(s<s_0\), proving the
claim. \(\square\)

## 4. Proof of the theorem

Let \(n\ge5\), \(m=n-1\ge4\), \(q\ge T=m(m-1)\). By Lemma 2 (applicable
since \(q,q-1\ge T-1\)),
\[
\mathcal W(q)=s_0(q)\bigl(c_{q-s_0(q)}-N\bigr),\qquad
s_0(q)=\left\lceil\frac q{m+1}\right\rceil.
\]
Write
\[
q=(m+1)a+b,\qquad 0\le b\le m.
\]
Then \(s_0(q)=a\) if \(b=0\), and \(s_0(q)=a+1\) if \(b\ge1\); while
\(s_0(q-1)=a\) if \(b\in\{0,1\}\), and \(s_0(q-1)=a+1\) if \(b\ge2\).

### Case 1: \(b\ne1\).

Then \(s:=s_0(q)=s_0(q-1)\). Hence
\[
\mathcal W(q)-\mathcal W(q-1)
=s\bigl(c_{q-s}-c_{q-1-s}\bigr)
=s\,d_{q-s}=A_s(q). \tag{4.1}
\]
By (1.2), \(\mathcal M(q)=A_r(q)\ge A_s(q)\), with equality iff \(s\) is a
maximiser of \(A\), i.e. iff \(s=r\), or \(m\mid q\) and \(s=r+1\).
By (0.3), (BT) at \(q\) holds iff this equality holds.

* **At \(q=T\):** \(T=m(m-1)=(m+1)(m-2)+2\), so \(a=m-2\), \(b=2\) and
  \(s=m-1\). Also \(r=\lceil T/m\rceil=m-1\). Thus \(s=r\) and (BT) holds
  with equality \(\mathcal M(T)=\mathcal W(T)-\mathcal W(T-1)\).
* **If \(q>T\) and \(b=0\):** \(q=(m+1)a\) gives
  \(a> T/(m+1)=m-2+2/(m+1)\), so \(a\ge m-1\), and
  \[
  r=\left\lceil\frac q m\right\rceil
   =\left\lceil a+\frac a m\right\rceil\ge a+1>a=s.
  \]
  Both possible maximisers \(r,r+1\) are \(>s\), so \(A_s<\mathcal M(q)\)
  and (BT) fails.
* **If \(q>T\) and \(b\ge2\):** then \(s=a+1\). If \(a+b\le m\), then
  \(a\le m-b\le m-2\) and
  \[
  q=(m+1)a+b=ma+(a+b)\le m(m-b)+m\le m(m-1)=T,
  \]
  contradiction. Hence \(a+b\ge m+1\), and
  \[
  r=\left\lceil\frac q m\right\rceil
   =a+\left\lceil\frac{a+b}{m}\right\rceil\ge a+2>a+1=s.
  \]
  Again \(A_s<\mathcal M(q)\) and (BT) fails.

Thus in Case 1, (BT) holds exactly at \(q=T\).

### Case 2: \(b=1\).

Now \(q=(m+1)a+1\) and \(q\ge T+1\) (since \(T\equiv2\pmod{m+1}\)).
We have \(s_0(q)=a+1\), \(s_0(q-1)=a\), and
\[
q-s_0(q)=q-a-1=ma=(q-1)-a=(q-1)-s_0(q-1).
\]
Therefore, by Lemma 2,
\[
\mathcal W(q)-\mathcal W(q-1)
=(a+1)(c_{ma}-N)-a(c_{ma}-N)=c_{ma}-N. \tag{4.2}
\]
Also \(q=(m+1)a+1\ge T+1\) implies
\(a\ge (T)/(m+1)=m-2+2/(m+1)\), hence \(a\ge m-1\) and
\(s=a+1\le q-2\). Since
\[
c_{ma}=\frac{ma+m}{m}d_{ma}=(a+1)d_{ma}=A_{a+1}(q),
\]
(4.2) says
\[
\mathcal W(q)-\mathcal W(q-1)=A_{a+1}(q)-N.
\]
As \(\mathcal M(q)\ge A_{a+1}(q)\), we get
\[
\mathcal M(q)-\bigl(\mathcal W(q)-\mathcal W(q-1)\bigr)\ge N=n^2>0.
\]
Thus (BT) fails in Case 2, with gap at least \(n^2\) (and exactly \(n^2\)
whenever \(s_0=a+1\) is a maximiser of \(A\)).

This proves the first two parts of the theorem. The explicit gap formulas
follow: in Case 1 the gap is \(A_r(q)-A_{s_0}(q)\); in Case 2 it is
\(\mathcal M(q)-A_{a+1}(q)+n^2\ge n^2\). For \(q=T+r\), \(r\in\{1,2,3\}\),
one checks \(b\ne1\), \(s_0=m-1\) and \(r=\lceil q/m\rceil=m\); hence the
gap equals
\[
A_m(q)-A_{m-1}(q)
=m\binom{q-1}{m-1}-(m-1)\binom{q}{m-1}
=(n-1)\binom{q-1}{n-2}-(n-2)\binom{q}{n-2}>0,
\]
with positivity following from \(A_m>A_{m-1}\) (or (1.1) since
\(m-1<q/m\)). \(\square\)

## 5. Value at the threshold, and scope

At \(q=T=(n-1)(n-2)\), \(m=n-1\):
\[
\mathcal M(T)=A_{m-1}(T)=(m-1)\binom{T}{m-1}.
\]
Hence by (0.1)–(0.2),
\[
\max_k F_T^{(k)}(n)=\mathcal M(T)-d_{T-1}
=(n-2)\binom{T}{n-2}-\binom{T+n-3}{n-2},
\]
and this equals \(\mathrm{Slack}_T(n)\).

**What this settles.** This proves the observed sharp threshold for every
\(n\ge5\): \(q=T=(n-1)(n-2)\) is the last index at which (BT) holds, and it
holds there with equality; moreover (BT) fails for **every** \(q>T\), not
only for \(T+1,T+2,T+3\).

**What is not claimed here.**
* The sporadic holds at \(q<T\) (for example \(n=5,q=8\);
  \(n=6,q=14,15\); \(n=7,q=24\)) are outside the statement. The same method
  characterises them whenever the \(\mathcal W\)-maximiser lemma holds for
  both \(q\) and \(q-1\); a uniform statement for all \(q<T\) is not proved
  here.
* The cases \(n\le4\) are not part of the theorem (the existing exact table
  records repeated failure for \(n=3,4\)).
