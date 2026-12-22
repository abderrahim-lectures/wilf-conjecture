# Shallow target III — member m2 (direction d1): C3 in the slice `η=1, δ=2`

**Swarm.** `smxyih9bx`, member `m2`, direction `d1` (Goal 3, C3 for `2≤r≤e−1`).
**Files.** `research/shallow-target-3/m2/report.md`, `verify.py`, `certificate.json`.
**Reproduction command (from the repository root):**
```sh
python3 research/shallow-target-3/m2/verify.py
```
All arithmetic in the proof and in `verify.py`/`certificate.json` is exact
integer arithmetic; no floating point occurs in any assertion.

---

## 0. Notation and exact identities used

Let \(S\ne\mathbb N\) be a proper numerical semigroup with multiplicity \(m=m(S)\),
conductor \(c=c(S)\), multiplicity \(m\), embedding dimension \(e=e(S)\),
minimal generating set \(P=P(S)\), \(L=S\cap[0,c)\), \(\ell=|L|\),
\(g=c-\ell\) (genus), \(W=e\ell-c\).
Let \(E\subsetneq S\) be a proper nonempty \(S\)-ideal, let \(B\) be its set of
minimal \(S\)-ideal generators, \(r=|B|\), \(D=S\setminus E\), \(\delta=|D|\),
\[
 \alpha:=\max(0,\max D-(c-1)),\qquad
 c_T:=c+\alpha,\qquad
 \eta:=\ell+\alpha-\delta,\qquad
 T:=\{0\}\cup E .
\]
For the target inequality of node 3,
\[
 \mathrm{slack}:=2r\ell+2(e+r-1)\alpha+2W-(e+r)\delta,
\]
we use the exact identities (proved below for completeness and verified on every
box pair):
\[
 \boxed{\ \mathrm{slack}=(e+r)(\ell+\alpha+\eta)-2c_T\ } \tag{1}
\]
and
\[
 \boxed{\ \mathrm{slack}
 =F(e,r)+2\bigl((e+r-1)\eta-g-1\bigr)+(e+r-2)s\ },
 \qquad
 F(e,r):=e^2-e-r^2+3r,\quad s:=\delta-(e-r+1). \tag{2}
\]

**Lemma 1 (elementary ideal identities).**
1. \(\eta=|E\cap[0,c_T)|\), and \(T=\{0\}\cup E\) is a numerical semigroup with
   conductor \(c_T=c+\alpha\).
2. \(\delta\le \ell+\alpha\) (equivalently \(\eta\ge0\)), and
   \(\delta\ge e-r+1\) (equivalently \(s\ge0\)). Equality \(\delta=e-r+1\)
   implies \(|P\cap D|=\delta-1\) and \(B=P\cap E\).
3. If \(r<e\), then \(\eta\ge1\).
4. Identities (1) and (2) hold.

*Proof.*
(1) Since \(E+E\subseteq E+S=E\), \(T\) is closed under addition; \(T\ne\mathbb N\)
because \(E\) is proper, and \(T\) is cofinite. The complement of \(T\) in
\(\mathbb N\) is \((\mathbb N\setminus S)\cup D\) with the element \(0\)
removed from \(D\), so \(\max(\mathbb N\setminus T)=\max(c-1,\max D)\); hence
\(c(T)=\max(c,\max D+1)=c+\alpha=c_T\). Also
\(|S\cap[0,c_T)|=\ell+\alpha\) (all integers \(\ge c\) belong to \(S\), and
\(c_T\ge c\)), and \(D\subseteq[0,c_T)\) because \(\max D<c_T\); therefore
\[
 |E\cap[0,c_T)|=|S\cap[0,c_T)|-\delta=(\ell+\alpha)-\delta=\eta .
\]
(2) That \(\delta\le\ell+\alpha\) is the same identity with \(\eta\ge0\).
For every \(p\in P\), if \(p\in E\) and \(p=x+s\) with \(x\in E\), \(s\in S^*=\)
\(S\setminus\{0\}\), then \(p\in S^*+S^*\), contradicting primitivity of \(p\).
Thus \(P\cap E\subseteq B\), so \(|P\cap E|\le r\). Also
\(P\cap D\subseteq D\setminus\{0\}\), of size \(\delta-1\). Hence
\[
 e=|P|=|P\cap D|+|P\cap E|\le(\delta-1)+r,
\]
which is \(\delta\ge e-r+1\). Equality forces \(|P\cap D|=\delta-1\) and
\(|P\cap E|=r\); since \(P\cap E\subseteq B\) and \(|B|=r\), it gives
\(B=P\cap E\).
(3) If \(\eta=0\), then \(E\cap[0,c_T)=\emptyset\). Since \(T\) contains every
integer \(\ge c_T\) and \(0\notin E\), all integers \(\ge c_T\) lie in \(E\);
thus \(E=\{x\in\mathbb Z:x\ge c_T\}\) (as \(E\subseteq S\) and all integers
\(\ge c_T\) are in \(S\)). Its minimal \(S\)-ideal generators are the \(m\)
consecutive integers \(c_T,c_T+1,\ldots,c_T+m-1\): each lies in \(E\) and
subtracting any positive element of \(S\) (which is \(\ge m\)) gives an element
\(<c_T\), hence outside \(E\); conversely every element \(\ge c_T+m\) is in
\(c_T+S\). Therefore \(r=m\ge e\), contradicting \(r<e\).
(4) Using \(\delta=\ell+\alpha-\eta\), \(W=e\ell-c\), \(c_T=c+\alpha\), and
\(c=\ell+g\), expand:
\[
\begin{aligned}
2r\ell+2(e+r-1)\alpha+2(e\ell-c)-(e+r)\delta
 &=(2(e+r)\ell+2(e+r-1)\alpha-2c-(e+r)(\ell+\alpha-\eta))\\
 &=(e+r)(\ell+\alpha+\eta)-2(c+\alpha)
 =(e+r)(\ell+\alpha+\eta)-2c_T .
\end{aligned}
\]
This is (1). For (2), note first that (1) also gives
\[
 \mathrm{slack}
 =G+(e+r-2)\alpha,\qquad
 G:=2c-(e+r)(\ell+\eta)\ \text{(the \(G\)-margin of the task)}. \tag{3}
\]
Indeed \(c_T=c+\alpha\). Solve \(\delta=\ell+\alpha-\eta\) in (1) and use
\(F(e,r)=2+(e+r-2)(e-r+1)\):
\[
\begin{aligned}
\mathrm{slack}
 &=2r\ell+2(e+r-1)\alpha+2(e\ell-c)-(e+r)(\ell+\alpha-\eta)\\
 &=(e+r-2)(\ell+\alpha)+(e+r)\eta-2g\\
 &=F(e,r)+2\bigl((e+r-1)\eta-g-1\bigr)+(e+r-2)\bigl(\delta-(e-r+1)\bigr),
\end{aligned}
\]
where the last equality substitutes \(\ell+\alpha=\delta+\eta\) and
\(\delta=s+(e-r+1)\). This is (2). \(\square\)

---

## 1. New theorem: complete classification in the slice `η=1, δ=2`

**Theorem 2 (classification of the `η=1, δ=2` slice).**
Let \(S\ne\mathbb N\) be a numerical semigroup and \(E\subsetneq S\) a proper
nonempty \(S\)-ideal. Assume
\[
 r<e,\qquad \delta=2,\qquad \eta=1.
\]
Then \(e=m=e(S)=m(S)\), \(r=e-1\), and there exist integers \(c_T\) and \(p\)
such that
\[
 m\ge2,\qquad m+2\le c_T\le 2m,\qquad
 \left\lceil\frac{c_T+m}{2}\right\rceil\le p<c_T,
\]
and
\[
 \boxed{\ S=\{0,m,p\}\cup[c_T,\infty),\qquad
 E=\{m\}\cup[c_T,\infty).\ } \tag{4}
\]
Conversely, every choice of integers \(m,c_T,p\) satisfying
\[
 m\ge2,\qquad m+2\le c_T\le2m,\qquad
 \left\lceil\frac{c_T+m}{2}\right\rceil\le p<c_T \tag{5}
\]
defines by (4) a numerical semigroup \(S\) of multiplicity and embedding
dimension \(m\), a proper \(S\)-ideal \(E\), and a pair with
\[
 e=m,\quad r=m-1,\quad \delta=2,\quad \eta=1,\quad
 \ell+\alpha=3,\quad c(T)=c_T,\quad g(S)=c_T-3. \tag{6}
\]
Moreover, with \(\alpha:=c_T-c(S)\) one has
\[
 \alpha\in\{0,1,2\},\qquad
 \mathrm{slack}=8m-4-2c_T
 =4(e-1)+2(2e-c_T). \tag{7}
\]
Consequently, in the slice \(r<e,\delta=2,\eta=1\),
\[
 \boxed{\ \mathrm{slack}\ \ge\ 4(e-1)=F(e,e-1)\ } \tag{8}
\]
(so both C3 and the corrected sharp form \(\mathrm{slack}\ge4(e-1)\) hold),
with equality if and only if \(c_T=2m=2e\), equivalently if and only if
\[
 \boxed{\ S=\{0,m,p\}\cup[2m,\infty),\quad
 \left\lceil\frac{3m}{2}\right\rceil\le p<2m,\quad
 E=\{m\}\cup[2m,\infty)\ } \tag{9}
\]
for some \(m\ge2\). In all pairs of this slice the \(G\)-margin satisfies
\(G>0\) strictly.

### Proof of necessity in Theorem 2

Assume \(r<e\), \(\delta=2\), \(\eta=1\).

**Step 1 (`r=e-1`, \(D=\{0,p\}\) with \(p\in P\)).**
Lemma 1(2) gives \(2=\delta\ge e-r+1\), while \(r<e\) gives \(e-r\ge1\).
Hence \(e-r=1\) and \(r=e-1\), and equality holds in Lemma 1(2). Thus
\[
 |P\cap D|=\delta-1=1,\qquad B=P\cap E,\qquad |P\cap E|=e-1=r.
\]
Since \(0\in D\) and \(\delta=2\), write \(D=\{0,p\}\) with \(p>0\). Then
\(P\cap D=\{p\}\), so \(p\in P\), and \(B=P\cap E=P\setminus\{p\}\).

**Step 2 (`E={b}∪[c_T,∞)`, `S∩[0,c_T)={0,b,p}`, `b∈P`).**
By Lemma 1(1), \(\eta=|E\cap[0,c_T)|=1\), so \(E\cap[0,c_T)=\{b\}\) for one
integer \(b\in E\). By definition of \(c_T\), every integer \(\ge c_T\) lies in
\(E\), so \(E=\{b\}\cup[c_T,\infty)\). In particular \(b\) is the least positive
element of \(E\), hence \(b\in B=P\setminus\{p\}\). Also \(D=\{0,p\}\) is
contained in \([0,c_T)\) (by the definition \(c_T=\max(c,\max D+1)\)), and
therefore
\[
 S\cap[0,c_T)=\{0,p,b\}. \tag{10}
\]
The multiplicity \(m\) is the least positive element of \(S\); it lies below
\(c_T\) (otherwise \(S\cap[0,c_T)=\{0\}\), contradicting (10)), so
\(m\in\{b,p\}\).

**Step 3 (`p=m` is impossible).**
Suppose \(p=m\). Then \(b>m\). We first show \(c_T\le2m\): since \(2m\in S\),
if \(2m<c_T\), then (10) gives \(2m\in\{0,m,b\}\); hence \(2m=b\). But
\(b\in P\) is primitive while \(2m=m+m\) is a sum of two positive elements of
\(S\), contradiction. Thus \(c_T\le2m\), so \(2m\ge c_T\) and \(2m\in E\).
Because \(E=B+S\) and \(B=P\setminus\{m\}\), write \(2m=b'+s\) with
\(b'\in B\) primitive and \(s\in S\).

* If \(b'=b\), then \(s=2m-b\). Since \(b>m\) and \(b\le2m\), we have
  \(0\le s<m\). For \(s=0\), \(b=2m\) is not primitive; for \(0<s<m\),
  \(s\notin S\). Both are contradictions.
* If \(b'\ne b\), then \(b'\) is a primitive generator outside
  \(P\cap[0,c_T)=\{m,b\}\), so \(b'\ge c_T\) (and \(b'<c_T+m\), since
  \(x\ge c_T+m\) would imply \(x=m+(x-m)\) with \(x-m\in S\)). Then
  \(0\le s=2m-b'\le2m-c_T<m\) because \(c_T>m\); again \(s=0\) would make
  \(b'=2m\) nonprimitive, and \(0<s<m\) is impossible in \(S\).
Thus \(p=m\) cannot occur.

**Step 4 (so `b=m` and `c_T≤2m`).**
Consequently \(b=m\), and
\[
 S\cap[0,c_T)=\{0,m,p\},\qquad m<p<c_T. \tag{11}
\]
As in Step 3, \(2m\in S\) and (11) give \(c_T\le2m\) (if \(2m<c_T\), then
\(2m\in\{0,m,p\}\); \(2m=m\) is false and \(2m=p\) contradicts primitivity of
\(p\in P\)). Therefore
\[
 m+2\le c_T\le2m. \tag{12}
\]
Indeed \(c_T=m+1\) is impossible because it would force
\(m<p<c_T=m+1\) with no integer \(p\). Also all non-\(S\) elements of
\([0,c_T)\) are gaps of \(S\) (all integers \(\ge c(S)\) are in \(S\) and
\(c(S)\le c_T\)), so
\[
 g=c_T-|S\cap[0,c_T)|=c_T-3. \tag{13}
\]

**Step 5 (the generating set and `e=m`).**
Let \(J:=[c_T,c_T+m)\). Since \(c_T\ge c(S)\), every integer in \(J\) lies in
\(S\). The primitive generators below \(c_T\) are exactly \(m\) and \(p\):
indeed \(m\in P\), \(p\in P\), and (11) gives no other positive element of
\(S\) below \(c_T\). Any \(x\in P\setminus\{m,p\}\) satisfies \(c_T\le x\) and
\(x<c_T+m\), because \(x\ge c_T+m\) would give the decomposition
\(x=m+(x-m)\) with \(x-m\ge c_T\in S\). Thus
\[
 P=\{m,p\}\cup (P\cap J),\qquad e=2+|P\cap J|. \tag{14}
\]
An element \(x\in J\) is not primitive iff \(x=s_1+s_2\) with
\(s_1,s_2\in S_{>0}\). Since \(x<c_T+m\) and \(s_i\ge m\), we have
\(s_i<c_T\); by (11), \(s_i\in\{m,p\}\). Hence
\[
 J\setminus P=\{2m,m+p,2p\}\cap J. \tag{15}
\]

Now \(2p\ge c_T\): if \(2p<c_T\), then (11) would put \(2p\) in
\(\{0,m,p\}\), impossible because \(p>m>0\). Hence \(2p\in E=B+S\), where
\(B=P\setminus\{p\}=\{m\}\cup(P\cap J)\). Write \(2p=b'+s\) with \(b'\in B\),
\(s\in S\).

* If \(b'=m\), then \(s=2p-m\). If \(s<c_T\), then
  \(s\in S\cap[0,c_T)=\{0,m,p\}\); the cases \(s=0\), \(s=m\), \(s=p\)
  give respectively \(2p=m\), \(p=m\), \(p=m\), all impossible. Hence
  \(s\ge c_T\), so \(2p-m\ge c_T\), i.e. \(2p\ge c_T+m\).
* If \(b'\ne m\), then \(b'\in P\cap J\subseteq J\), so \(b'\ge c_T\).
  Then \(s=2p-b'\le2p-c_T<2c_T-c_T=c_T\) (as \(p<c_T\)), and \(s\ge0\).
  Thus \(s\in\{0,m,p\}\). \(s=0\) gives \(b'=2p\), contradicting primitivity
  of \(b'\); \(s=p\) gives \(b'=p\notin B\); \(s=m\) gives
  \(b'=2p-m\). Since \(b'\ge c_T\), again \(2p-m\ge c_T\), so
  \(2p\ge c_T+m\).
Thus in all cases
\[
 2p\ge c_T+m. \tag{16}
\]
In particular \(2p\notin J=[c_T,c_T+m)\). On the other hand
\(2m\in J\) (because \(c_T\le2m<c_T+m\)) and \(m+p\in J\) (because
\(m+p>2m\ge c_T\) and \(p<c_T\Rightarrow m+p<c_T+m\)). By (15),
\[
 |J\setminus P|=2,\qquad |P\cap J|=m-2,
\]
and (14) yields \(e=2+(m-2)=m\). Together with \(r=e-1\), this also gives
\(r=m-1\). Finally, \(E=\{m\}\cup[c_T,\infty)\) contains all integers
\(\ge c_T\) and \(E\subseteq S\), so \(S\) contains all integers \(\ge c_T\).
Combined with (11), this proves
\[
 S=\{0,m,p\}\cup[c_T,\infty),\qquad E=\{m\}\cup[c_T,\infty).
\]
The inequalities (5) follow from (12), (16), and \(p<c_T\). Necessity is
proved.

### Proof of sufficiency and formulas (6)–(9)

Conversely, let \(m\ge2\), \(c_T,p\) satisfy (5), and define \(S,E\) by (4).
Then:

* \(S\) is a numerical semigroup of multiplicity \(m\): \(p\ge\lceil(c_T+m)/2\rceil>m\)
  (because \(c_T\ge m+2\)), all integers \(\ge c_T\) are in \(S\), and
  \(m+m=2m\ge c_T\), \(m+p\ge c_T\) (since \(3m\ge c_T\)),
  \(p+p\ge c_T+m>c_T\). Thus \(S+S\subseteq S\).
* \(E\) is a proper \(S\)-ideal: \(E=\{m\}\cup[c_T,\infty)\); for every
  \(s\in S_{>0}\), \(m+s\ge m+m\ge c_T\) (or \(m+s\ge m+c_T\) if
  \(s\ge c_T\)), so \(E+S\subseteq E\) and \(0\notin E\).
* \(S\cap[0,c_T)=\{0,m,p\}\), \(D=S\setminus E=\{0,p\}\), hence \(\delta=2\);
  \(E\cap[0,c_T)=\{m\}\), hence \(\eta=1\) (by Lemma 1(1)); \(T=\{0,m\}\cup[c_T,\infty)\)
  has conductor \(c_T\) (as \(c_T-1>m\) is a gap), so \(c(T)=c_T\).
* The primitive generators of \(S\) are \(m,p\) and all integers in
  \([c_T,c_T+m)\) except \(2m\) and \(m+p\); (16) gives \(2p\ge c_T+m\),
  so \(2p\notin[c_T,c_T+m)\). Hence \(|P|=2+(m-2)=m=e(S)\). The same
  argument as in (15) shows
  \(P=\{m,p\}\cup([c_T,c_T+m)\setminus\{2m,m+p\})\), and
  \(B=P\setminus\{p\}\) generates \(E\):
  \(m+S\) covers \(m,2m,m+p\) and all integers \(\ge3m\) (more precisely
  \(c_T+m+S\subseteq E\)); the remaining elements of \([c_T,c_T+m)\)
  are primitive generators in \(B\). Every \(b\in B\) is primitive, hence
  cannot lie in \(E+S^*\), so \(B\) is exactly the set of minimal ideal
  generators and \(r=|B|=m-1=e-1\).
* Since \(|S\cap[0,c_T)|=3\) and \(c(S)\le c_T\), all non-\(S\) integers in
  \([0,c_T)\) are gaps, so \(g=c_T-3\) and \(\ell+\alpha=|S\cap[0,c_T)|=3\).
  Hence (6) holds.

Now (1) gives
\[
 \mathrm{slack}=(e+r)(\ell+\alpha+\eta)-2c_T
 =(2m-1)(3+1)-2c_T=8m-4-2c_T.
\]
Since \(c_T\le2m\), this is
\[
 \mathrm{slack}\ge8m-4-4m=4m-4=4(e-1)=F(e,e-1),
\]
with equality iff \(c_T=2m=2e\); this is (7)–(9). (For
\(F(e,e-1)=e^2-e-(e-1)^2+3(e-1)=4(e-1)\).) Finally
\[
 G=\mathrm{slack}-(e+r-2)\alpha
 =8m-4-2c_T-(2m-3)\alpha.
\]
As noted below (in particular \(\alpha=2\) forces \(c_T=m+2\), \(\alpha=1\)
forces \(c_T\ge m+3\), and \(\alpha=0\) is immediate), this is respectively
at least \(2m-2\), \(2m-1\), and \(4m-4\), hence strictly positive for
\(m\ge2\). \(\square\)

### Remark: the value of \(\alpha\)

In the family (4), the conductor \(c(S)\) is one plus the largest integer
\(<c_T\) outside \(\{0,m,p\}\):
\[
 \alpha=c_T-c(S)=
 \begin{cases}
 2,& c_T=m+2\ \text{and}\ p=m+1,\\
 1,& p=c_T-1\ \text{and}\ c_T\ge m+3,\\
 0,& \text{otherwise}.
 \end{cases}
\]
Thus \(\alpha\in\{0,1,2\}\), as used above. In the equality family (9)
(where \(c_T=2m\)), one gets \(\alpha=0\) for \(m\ge3\) when \(p\le2m-2\),
and \(\alpha=1\) when \(p=2m-1\); for \(m=2,p=3\) one has \(c(S)=2\),
\(c_T=4\), \(\alpha=2\).

---

## 2. Two corollaries

**Corollary 3 (all `δ=2` when `W(S)≥0`).**
Let \(S\ne\mathbb N\) and \(E\subsetneq S\) a proper nonempty \(S\)-ideal with
\(r<e\), \(\delta=2\), and \(W(S)\ge0\). Then C3 holds strictly:
\(\mathrm{slack}>0\). More precisely:
* if \(\eta=1\), Theorem 2 gives \(\mathrm{slack}\ge4(e-1)>0\) and the exact
  equality classification (9) for \(\mathrm{slack}=4(e-1)\);
* if \(\eta\ge2\), then \(r=e-1\) (Lemma 1(2)), and from the second identity
  in Lemma 1(1),
  \[
   \mathrm{slack}=2W+2(e-1)\eta+2(e-1)\alpha-(e-r)\delta
   =2W+2(e-1)(\eta+\alpha)-2\ge4(e-1)-2>0.
  \]

**Corollary 4 (`G` in the slice).** In the slice \(r<e,\delta=2,\eta=1\),
the strengthening \(G:2c\le(e+r)(\ell+\eta)\) holds with strict margin
\(G\ge2\). (This is proved in the last line of the proof of Theorem 2; the
minimum \(G=2\) is attained at \(m=2,c_T=4,p=3\).)

---

## 3. Exact verification and certificate

`python3 research/shallow-target-3/m2/verify.py` performs exact-integer checks
and writes `certificate.json` next to itself. Output on this VM:

```text
BOX semigroups 752 ideals 95803 r<e 34657 slice 22 slice_bad 0
BOX failures eta/delta/id/slack/G/4e/H: 0 0 0 0 0 0 0
FAMILY rows 2920 failures 0 equality_rows 365 alpha_hist {0: 2135, 1: 616, 2: 169} min_G 2
EQ_FAMILY rows 900 failures 0
ALGEBRA random semigroups 87 ideals 23 failures 0
ALL M2 SHALLOW-TARGET-3 CHECKS PASSED
```

What is checked (all integer arithmetic):

1. **Exhaustive Kunz/ideal box** \(2\le m\le6\), \(1\le k_r\le4\) for all
   valid Kunz vectors \(w_r=r+mk_r\), and all proper ideals with boundary
   \(e_i=w_i+\lambda_i m\) satisfying \(\max_i e_i\le\max_i w_i+4\):
   \(752\) semigroups, \(95{,}803\) proper ideal pairs, of which \(34{,}657\)
   have \(r<e\). On every pair:
   * \(\mathrm{slack}\) identity (1),
   * \(\eta=|E\cap[0,c_T)|\) (brute-force check),
   * \(\delta\ge e-r+1\),
   * \(\eta\ge1\) for \(r<e\),
   * zero violations of C3, \(G\), **restricted \(H\)** (\(e<m\), \(r<e\)),
     and \(\mathrm{slack}\ge4(e-1)\) for \(r<e\);
   * every pair with \(r<e,\delta=2,\eta=1\) (22 pairs) satisfies
     Theorem 2's classification (4)–(5) and the formula (7).
2. **Classified family** (4) for all integer triples
   \(m\le30\), \(m+2\le c_T\le2m\),
   \(\lceil(c_T+m)/2\rceil\le p<c_T\), plus a deterministic sample for
   \(31\le m\le100\): \(2{,}920\) pairs, all formulas (6)–(8) verified,
   including \(\alpha\in\{0,1,2\}\), \(G>0\) with minimum \(2\), and the exact
   equality criterion \(c_T=2m\) (\(365\) equality rows in the checked sample).
3. **Equality family** (9) directly from its defining set
   \(\{0,m,p\}\cup[2m,\infty)\) for \(2\le m\le60\) and
   \(\lceil3m/2\rceil\le p<2m\): \(900\) rows, all invariants and
   \(\mathrm{slack}=4(m-1)\) verified.
4. **Algebra identities** (1), (2), (3) on deterministic pseudo-random valid
   Kunz vectors and ideals.

No paper/ or ledger/ files were modified. The earlier reports are cited as
background only; the theorem and its proof above do not rely on unproved
computational assertions.

---

## 4. What is proved and what remains open

**Proved here.**
* Complete classification of all proper-ideal pairs with \(r<e,\delta=2,\eta=1\)
  (Theorem 2), including the equivalence with parameters (5) and formulas
  (6)–(7).
* In particular, C3 and the corrected sharp form
  \(\mathrm{slack}\ge4(e-1)\) hold on that slice; equality is exactly the
  infinite family (9).
* Corollary 3 gives C3 strictly for every pair with \(r<e,\delta=2\) when
  \(W(S)\ge0\), with the equality classification of the \(\eta=1\) sharp form.
* \(G>0\) on the \(\eta=1,\delta=2\) slice (Corollary 4).

**Still open (not claimed here).**
* C3 for general \(2\le r\le e-1\) outside the slice above (and for
  \(r\ge e\) without \(W\ge0\), handled by the separate direction \(d5\)).
* General \(G\), restricted \(H\), and \(\mathrm{slack}\ge4(e-1)\) outside the
  cases already recorded or proved above.
* No counterexample to C3, \(G\), restricted \(H\), or
  \(\mathrm{slack}\ge4(e-1)\) was found in the exact box or in our searches;
  the box search reported above is finite evidence, not a general proof.
