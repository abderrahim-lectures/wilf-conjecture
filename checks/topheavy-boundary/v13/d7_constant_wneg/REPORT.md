# D7 — The constant 3 under actual \(W<0\): exact conditional inequalities, a high-support exclusion, and true-\(W\) scans

**Direction.** D7 (swarm `smxyij5i2`, member m6): sharpen the optimal constant
\[
R(S):=\frac{(N_2-\alpha_2)A}{N_3-\alpha_3+N_2},
\qquad A=|\Delta|=\alpha_1,\quad N_2=\binom{A+1}{2},\quad N_3=\binom{A+2}{3},
\]
for **level-1-concentrated** numerical semigroups satisfying the *actual*
condition \(W(S)=e|L|-c<0\) (not \(W_{\rm fake}<0\)).

All arithmetic in the verifier, scanner assertions, and certificates is exact
Python/C++ integer arithmetic (`int`, `long long`, `__int128`); no floating
point occurs in any assertion. No prior package, report, `paper/`, or `ledger/`
was modified.

---

## 0. Summary

1. **No actual \(W<0\) level-1-concentrated semigroup was found.** The new
   exact scans (true \(W=e|L|-c\) with \(e=n+p_q\)) found `wneg=0` in every
   range, including 2,378,554 exact \(A=1\) semigroups up to \(m=120\), 52,196
   exhaustive semigroups with \(\tau\le11,\rho\le100,q\le8\), and 20,627 valid
   random semigroups (50,000 deterministic trials). Existence of an actual
   \(W<0\) semigroup and the exact optimal constant under actual \(W<0\)
   therefore remain **open**; the proved upper bound \(R\le3\) from the prior
   report remains the only general bound.

2. **Proved: exact \(\alpha_q\) identity and a quadratic lower bound forced by
   \(W<0\).** For every level-1-concentrated \(S\) of depth \(q\ge4\), with
   \(n=|P\cap L|\), \(B=\sum_{j=2}^{q-1}\alpha_j\),
   \(C=\sum_{j=2}^{q-1}(q-j)\alpha_j\ge B\),
   \[
   q\,\alpha_q-(q-1)n(n-1)=nC-qB+\rho-W_0.
   \tag{D7.1}
   \]
   Hence, if \(W(S)<0\) and \(n\ge q\), then \(W_0<0\), \(nC-qB\ge0\), and
   \[
   \alpha_q>\frac{q-1}{q}\,n(n-1),\qquad
   m=n+B+\alpha_q+p_q>n+\frac{q-1}{q}\,n(n-1).
   \tag{D7.2}
   \]
   For \(q=4\), \(\alpha_4>\tfrac34 n(n-1)\) and \(m>n+\tfrac34n(n-1)\).

3. **Proved: a universal lower bound on \(p_q\) and a finite upper bound on
   \(m\) under \(W<0\).** With \(\tau=m-\rho\),
   \[
   p_q\ge m-q(\tau-1)-1=\rho-(q-1)\tau+q-1,
   \tag{D7.3}
   \]
   and consequently \(W<0\) implies (using \(L>q\))
   \[
   m\,(L-q)<L\,(q\tau-q+1-n).
   \tag{D7.4}
   \]
   In particular every actual \(W<0\) semigroup has \(q\tau>n+q-1\) and an
   explicit linear bound on \(m\) in terms of \(\tau,n,\alpha_2,\dots,\alpha_{q-1}\).

4. **Proved: a high-support structural exclusion at \(q=4\).** Let \(q=4\),
   \(\Delta\subset[1,\tau-1]\) with \(2d\ge\tau\) for every \(d\in\Delta\)
   (equivalently \(\min\Delta\ge\tau/2\)). If \(n=|P\cap L|\ge8\), then
   \[
   W(S)\ge0.
   \tag{D7.5}
   \]
   Therefore any \(q=4\) level-1-concentrated \(S\) with \(W(S)<0\) satisfies
   \[
   n\le7\quad\text{or}\quad \exists\,d\in\Delta:\ 2d<\tau.
   \tag{D7.6}
   \]
   This rules out the "all-large" extremal structure under actual \(W<0\).

5. **Corollaries for \(q=4\)** (the first from the accepted Theorem C of
   `paper/wilf-depth4-concentrated.tex`/`research/gap-k13/proof.md`, the rest
   exact identities):
   \[
   W<0\implies \rho<\binom n3,\qquad
   4\alpha_4>3n(n-1)+(2n-4)\alpha_2+(n-4)\alpha_3+\rho .
   \tag{D7.7}
   \]
   Also the \(A=1\) exhaustive range of the prior report is widened from
   \(m\le50\) to \(m\le120\), and the \(\tau\le8\) exhaustive range is widened
   to \(\tau\le11\); all remain `wneg=0`.

6. **Everything is exactly checked.** `verify_wneg.py` independently
   reimplements the invariants from the definitions, checks all identities
   (D7.1)–(D7.7) on exact positive controls, checks the high-support bound
   (D7.5) on 9,036 exact semigroups, checks a finite grid of the
   optimization inequality used in (D7.5), and checks the canonical scanner
   outputs. The fast C++ scanner is cross-checked against a direct
   primitivity loop on 4,840 semigroups and reproduces the three exact prior
   m6 scan totals (6,665 / 16,086 / 152,005) with `wneg=0`.

---

## 1. Setup and exact identities

Let \(S\) be level-1-concentrated of depth \(q\ge4\):
\[
P\cap L=\{m\}\cup(m+\Delta),\quad \Delta\subset[1,\tau-1],\quad
\tau=m-\rho,\quad A=|\Delta|\ge1,\quad n=A+1=p_1,
\]
so \(p_1=n\), \(p_2=\dots=p_{q-1}=0\). Write
\[
B:=\sum_{j=2}^{q-1}\alpha_j,\qquad
C:=\sum_{j=2}^{q-1}(q-j)\alpha_j .
\]
Then \(0\le B\le C\) (as \(q-j\ge1\) for \(j\le q-1\)), and the standard
identities give
\[
L=|L|=\sum_{i=0}^{q-1}(q-i)\alpha_i=(q-1)n+1+C,\tag{1.1}
\]
\[
m=\sum_{i=0}^{q}\alpha_i+p_q=n+B+\alpha_q+p_q,\tag{1.2}
\]
\[
W_0=nL-q(m-p_q)+\rho,\qquad W=W_0+p_q(L-q)=(n+p_q)L-c.\tag{1.3}
\]
For \(q=4\), \(L=3n+1+2\alpha_2+\alpha_3\) and
\[
W_0-\rho=3n(n-1)+(2n-4)\alpha_2+(n-4)\alpha_3-4\alpha_4. \tag{1.4}
\]

Note \(L\ge(q-1)\cdot2+1=2q-1>q\) for \(q\ge4\), so \(p_q\ge0\) implies
\[
W<0\implies W_0<0. \tag{1.5}
\]

### 1.1 Proof of (D7.1)–(D7.2)

Using (1.1) and (1.2),
\[
\begin{aligned}
W_0&=nL-q(n+B+\alpha_q)+\rho\\
 &=n\bigl((q-1)n+1+C\bigr)-qn-qB-q\alpha_q+\rho\\
 &=(q-1)n(n-1)+nC-qB-q\alpha_q+\rho,
\end{aligned}
\]
which is (D7.1). If \(n\ge q\) and \(C\ge B\ge0\), then
\[
nC-qB=n(C-B)+(n-q)B\ge0.
\]
Together with \(W<0\Rightarrow W_0<0\) (1.5) and \(\rho\ge0\), (D7.1) gives
\(q\alpha_q>(q-1)n(n-1)\), proving (D7.2) including the integer strengthening
\(\alpha_q\ge\lfloor (q-1)n(n-1)/q\rfloor+1\).

### 1.2 Proof of (D7.3)–(D7.4)

Let \(X=\operatorname{Ap}(S,m)\), and let \(r\in[0,m)\) be a residue class.
Write \(t_r=(r+\rho)\bmod m\) and \(\mathrm{tail}_r=c+t_r\in[c,c+m)\). The
Apéry element \(w_r\) is either \(\mathrm{dist}_H(r)\) (the least element of
\(H=\langle m,m+\Delta\rangle\) in residue \(r\)) or \(\mathrm{tail}_r\).
It is a **top primitive** (\(p_q\)) exactly when
\(\mathrm{dist}_H(r)>\mathrm{tail}_r\) (equality means
\(\mathrm{tail}_r\in H\), and an \(H\)-element in \(I_q\) is decomposable,
since every generator is \(\ge m\) and \(c>2m\)). Thus the \(m-p_q\) other
residues have an \(H\)-element \(<\mathrm{tail}_r+1\le c+m\).

Let \(x\in H\) be such an element, \(x<c+m=(q+1)m-\rho\le(q+1)m\), with
\(x=rm+s\), where \(r\) is the number of generators \(m,m+d\) used and
\(s\) is the sum of at most \(r\) elements of \(\Delta\). Since
\(x\ge r m\) and every generator is at least \(m\), we have \(r\le q\)
(indeed \(r\ge q+1\) gives \(x\ge(q+1)m\)). Moreover
\(0\le s\le q(\tau-1)\). The residue of \(x\) modulo \(m\) equals \(s\bmod m\).
Therefore the number of residues not counted by \(p_q\) is at most the
number of distinct residues of \(\bigcup_{r=0}^{q}S_{\le r}(\Delta)
\subseteq[0,q(\tau-1)]\), at most \(q(\tau-1)+1\). Hence
\[
p_q\ge m-\bigl(q(\tau-1)+1\bigr)=m-q(\tau-1)-1.
\]
This is (D7.3). Under \(W<0\), (1.3) and \(c=qm-\rho\le qm\) give
\[
(n+p_q)L<qm.
\]
Using \(p_q\ge m-q(\tau-1)-1=m-q\tau+q-1\) and \(L-q>0\),
\[
nL+(m-q\tau+q-1)L<qm
\]
so
\[
m(L-q)<L(q\tau-q+1-n).
\]
This is (D7.4). For valid semigroups, \(\Delta\subseteq[1,\tau-2]\) (if
\(\tau-1\in\Delta\), then \(c-1=(q-1)m+\tau-1\in H\), contradicting the
conductor; see §1.3 below), so \(n-1=|\Delta|\le\tau-2\) and \(n\le\tau-1\);
then \(q\tau-q+1-n\ge (q-1)\tau-q+2>0\) for \(q\ge4,\tau\ge2\).

### 1.3 Proof of the high-support exclusion (D7.5)

Assume \(q=4\), \(2d\ge\tau\) for all \(d\in\Delta\), and \(n=|P\cap L|\ge8\).
Put
\[
D:=|\Delta+\Delta|,
\]
where \(\Delta+\Delta=\{d_1+d_2:d_1,d_2\in\Delta\}\) (repetitions allowed),
so \(D\le\binom{A+1}{2}=n(n-1)/2\). Also \(D\le\binom{n}{2}\)? More precisely
with \(A=n-1\), \(D\le\binom{A+1}{2}=\frac{A(A+1)}2=\frac{n(n-1)}2\).

(a) Every pair sum is \(\ge\tau\). Hence \(\alpha_2=0\) (no new pair sum in
\([1,\tau)\)), and
\[
S_{\le2}(\Delta)\cap[0,\tau)=\{0\}\cup\Delta,
\]
which has size \(n\). Similarly every sum of \(k\ge2\) elements of \(\Delta\)
is \(\ge\tau\), so \(S_{\le4}(\Delta)\cap[0,\tau)=\{0\}\cup\Delta\).

(b) For \(s\in\Delta+\Delta\subset[\tau,2\tau-2]\), consider
\(x=2m+s\). Since \(\tau\le s<2\tau+\rho=m+\tau\), we have
\(x\in I_3=[2m-\rho,3m-\rho)\). Also
\(x\in X_3\) iff \(x-m=m+s\notin S\). As \(m+s<3m\) (indeed
\(s\le2\tau-2\le2m-2<2m+\rho\)), an \(H\)-representation of \(m+s\) uses at
most two generators. It cannot use one generator since \(s\ge\tau>d\) for
all \(d\in\Delta\); a two-generator representation is
\(m+s=2m+t\) with \(t=s-m\in S_{\le2}(\Delta)\cap[0,\tau)\) (if \(t\ge0\)),
because \(s-m\le2\tau-2-\tau-\rho=\tau-\rho-2<\tau\). This happens only for
\(t\in\{0\}\cup\Delta\), i.e. for at most \(n\) values of \(s\). For all
other \(s\in\Delta+\Delta\), \(x=2m+s\in X_3\). Distinct \(s\) give distinct
\(x\), hence
\[
\alpha_3\ge\max(0,D-n),\qquad
L=3n+1+\alpha_3\ge 2n+1+D. \tag{1.6}
\]
(The inequality \(3n+1\ge2n+1+D\) holds when \(D\le n\).)

(c) By (D7.3) at \(q=4\), \(p_4=m-n-\alpha_2-\alpha_3-\alpha_4\) is the
number of residues with \(\mathrm{dist}_H(r)>\mathrm{tail}_r\); equivalently
\(m-p_4\) is the number of residues represented by an \(H\)-element
\(<c+m=4m+\tau\). Enumerate such \(H\)-elements as sums of \(r\le4\)
generators \(m,m+d\):
- \(r=1\): residues \(0\) and \(\Delta\), at most \(n\);
- \(r=2\): residue classes of \(S_{\le2}(\Delta)\); these are \(0,\Delta\)
  and the \(D\) pair sums, so at most \(n+D\) residues;
- \(r=3\): \(3m+s<c+m\) requires \(s<m+\tau=2\tau+\rho\). The values of
  \(S_{\le3}(\Delta)\cap[0,m+\tau)\) consist of \(S_{\le2}\) plus sums of
  exactly three elements of \(\Delta\), which lie in
  \((3\tau/2,2\tau+\rho)\). The number of integers strictly between
  \(3\tau/2\) and \(2\tau+\rho\) is at most \(T+\rho\), where
  \(T=\lceil\tau/2\rceil\) (indeed \(2\tau+\rho-1-\lfloor3\tau/2\rfloor
  \le T+\rho\), checked separately for \(\tau\) even and odd);
- \(r=4\): \(4m+s<c+m\) requires \(s<\tau\), and
  \(S_{\le4}(\Delta)\cap[0,\tau)=\{0\}\cup\Delta\), already counted in
  \(r=1\).

Therefore the number of non-primitive residues is at most
\(n+D+T+\rho\), and
\[
p_4\ge m-(n+D+T+\rho)=(\tau+\rho)-n-D-T-\rho=T-n-D. \tag{1.7}
\]
Consequently
\[
e=n+p_4\ge \max(n,\,T-D). \tag{1.8}
\]

(d) Let \(D_0:=n(n-1)/2\) be the upper bound for \(D\) and put
\[
P(D):=\max(n,T-D)(2n+1+D).
\]
By (1.6) and (1.8), \(eL\ge P(D)\). We claim \(P(D)\ge4\tau\) for all
integers \(0\le D\le D_0\) when \(n\ge8\). Since
\(4\tau\le8T\) (as \(\tau\le2T\)), it suffices to prove \(P(D)\ge8T\).
As a function of real \(D\), \(P\) is concave on \(0\le D\le T-n\)
(where \(P=(T-D)(2n+1+D)\)) and equals the increasing linear function
\(n(2n+1+D)\) on \(D\ge T-n\). Hence its minimum over the integer interval
\([0,D_0]\) is attained at one of \(D=0\), \(D=D_0\), or
\(D=T-n\) (if \(0\le T-n\le D_0\)):
- \(P(0)=\max(n,T)(2n+1)\). If \(T\le n\), then
  \(P(0)=n(2n+1)\ge8n\ge8T\) since \(n\ge8\) and \(2n+1\ge8\). If \(T>n\),
  then \(P(0)=T(2n+1)\ge8T\).
- If \(0\le T-n\le D_0\), then
  \(P(T-n)=n\,(2n+1+T-n)=n(T+n+1)\ge nT\ge8T\).
- \(P(D_0)=\max(n,T-D_0)(2n+1+D_0)\). If \(T-D_0\ge n\), write
  \(a=T-D_0\ge n\ge8\) and \(T=D_0+a\); then
  \[
  P(D_0)=a(D_0+2n+1),\qquad
  P(D_0)-8T=(a-8)D_0+a(2n-7)\ge0.
  \]
  If \(T-D_0\le n\), then \(D_0\ge T-n\) and
  \(P(D_0)=n(2n+1+D_0)\ge n(T+n+1)\ge8T\).

Thus \(eL\ge P(D)\ge4\tau\). Finally
\[
c=4m-\rho=4(\tau+\rho)-\rho=4\tau+3\rho\ge4\tau,
\]
so \(W=eL-c\ge0\). This proves (D7.5) and (D7.6). \(\square\)

### 1.4 The \(q=4\) corollaries (D7.7)

The accepted Theorem C (`paper/wilf-depth4-concentrated.tex`, Theorem C;
`research/gap-k13/proof.md`) states for a \(q=4\) concentrated profile
\((n,0,0)\) that
\[
W_0-\rho\ge-\binom n3
\]
(with the paper's \(k=n\); this is verified as a positive control on every
enumerated \(q=4\) semigroup in `verify_wneg.py`). If \(W<0\), then
\(W_0<0\) by (1.5), hence
\[
\rho<W_0+\binom n3\le\binom n3,
\]
and from (1.4) and \(W_0<0\),
\[
4\alpha_4>3n(n-1)+(2n-4)\alpha_2+(n-4)\alpha_3+\rho.
\]
This proves (D7.7). \(\square\)

---

## 2. Exact computations, counts, and positive controls

Single reproduction command (from the repository root):
```sh
bash research/topheavy-beyond-6/d7_constant_wneg/run.sh
```
It compiles `scan_exact.cpp`, recomputes every canonical output below and
compares it byte-for-byte with the saved output, runs `verify_wneg.py`, and
checks `SHA256SUMS`. All scanner outputs are deterministic.

### 2.1 Scanner and independent verifier

- `scan_exact.cpp` — independent C++ exact scanner. The fast invariant
  routine uses the exact criterion at level \(q\) (primitive iff
  \(\mathrm{dist}_H(r)>\mathrm{tail}_r\)); mode `control` cross-checks it
  against a completely direct primitivity loop (`compute_slow`, copied in
  logic from the direct definition) on **4,840** exhaustive semigroups (0
  mismatches), and reproduces the three prior m6 exact totals:
  `PRIOR1 cases=6665 wneg=0 weq=5 minW=0`,
  `PRIOR2 cases=16086 wneg=0 weq=7 minW=0`,
  `PRIOR3 cases=152005 wneg=0 weq=18 minW=0`.
- `verify_wneg.py` — independent Python exact verifier from the definitions
  (Dijkstra Apéry set + direct primitivity loop). It checks (D7.1)–(D7.7),
  the \(\alpha_2\) sumset formula, the high-support bounds (1.6)–(1.8) and
  \(W\ge0\) on exact controls, the finite grid of the optimization step in
  (D7.5), and parses/asserts all canonical scanner outputs.

### 2.2 Canonical exact outputs

| scan | range | valid cases | wneg | weq | minW | extra |
|---|---|---:|---:|---:|---:|---|
| `control` | fast vs slow; 3 prior boxes | 4,840 + 6,665 + 16,086 + 152,005 | 0 | 5/7/18 | 0 | all prior totals exact |
| `box 11 100 4 8` | all nonempty \(\Delta\subseteq[1,\tau-1]\), \(\tau\le11\), \(\rho\le100\), \(q=4..8\) | 52,196 | 0 | 8 | 0 | min positive \(W=4\) |
| `a1 120 12` | \(|\Delta|=1\), \(m\le120\), \(q=4..12\) | 2,378,554 | 0 | 18 | 0 | widens prior \(m\le50\) |
| `high 22 40` | \(q=4\), \(\Delta\subseteq[\lceil\tau/2\rceil,\tau-2]\), \(\tau\le22,\rho\le40\) | 125,009 | 0 | — | 4 | 11,808 cases with \(n\ge8\); 0 violations of (1.6)–(1.8) or \(W\ge0\) |
| `random 50000 20261222` | deterministic true-\(W\) random scan, \(q=4..8\) | 20,627 | 0 | 10 | 0 | \(W_{\rm fake}<0\): 8,480 cases, min true \(W=4\); max exact ratio \(807183/279840\), max among \(W_{\rm fake}<0\): \(115351/41481\) |

All `wneg=0`. In particular the random scan's max ratio \(807183/279840\)
(and \(115351/41481\) among the \(W_{\rm fake}<0\) subset) occurs at true
\(W\ge 4>0\); no sampled semigroup has actual \(W<0\). The integer
`minW_wfneg=4` shows that even when the weak condition \(W_{\rm fake}<0\)
holds, the true Wilf number stayed at least \(4\) in this sample.

### 2.3 Verifier output

Running `python3 research/topheavy-beyond-6/d7_constant_wneg/verify_wneg.py`
prints:
```
PART A exact control semigroups: 244 wneg= 0 wfneg= 204 weq= 3 minW= 0
PART B random exact controls: 24
PART C high-support controls: 9036 n>=8: 180 minW= 4 Pgrid checks: 373800
PART D canonical scanner outputs: OK (prior totals reproduced, all wneg=0, high violations=0)
ALL D7 EXACT CHECKS PASSED
```
Part C checks the high-support lemma bounds on 9,036 exact semigroups (180
with \(n\ge8\); minimum \(W=4\)); the finite grid checks `373,800` integer
instances of \(P(D)\ge4\tau\); Part A/B check all identities and (D7.7) on
244 exhaustive and 24 random valid semigroups computed directly from the
definitions. The prose proof in §1.3 covers the infinite family; the grid
is a supplementary positive control.

---

## 3. Proved / checked exactly / refuted / open

**Proved (new in this report).**
1. Exact identity (D7.1) and the actual-\(W<0\) quadratic forced bounds
   (D7.2): \(\alpha_q>\frac{q-1}{q}n(n-1)\) and
   \(m>n+\frac{q-1}{q}n(n-1)\) for \(n\ge q\).
2. Universal top-primitive lower bound (D7.3)
   \(p_q\ge m-q(\tau-1)-1\), and the \(W<0\) finite bound (D7.4)
   \(m(L-q)<L(q\tau-q+1-n)\).
3. High-support exclusion (D7.5) for \(q=4\): if every \(d\in\Delta\) has
   \(2d\ge\tau\) and \(n\ge8\), then \(W(S)\ge0\); equivalently every
   \(q=4\) level-1-concentrated \(W<0\) semigroup has \(n\le7\) or some
   \(d\in\Delta\) with \(2d<\tau\).
4. Conditional \(q=4\) corollaries (D7.7) using accepted Theorem C:
   \(W<0\Rightarrow \rho<\binom n3\) and the strict lower bound on
   \(4\alpha_4\).

**Checked exactly.**
- Fast scanner equals the direct primitivity loop on 4,840 exhaustive
  semigroups; exact reproduction of the three prior m6 scan totals
  (6,665 / 16,086 / 152,005; `wneg=0`, matches `weq` and `minW`).
- All evaluated semigroups in the five scan ranges in §2.2 have `wneg=0`
  (total 52,196 + 2,378,554 + 125,009 + 20,627 valid cases in the new
  ranges; no actual \(W<0\)).
- High-support inequalities (1.6)–(1.8) and \(W\ge0\) hold on all 125,009
  high-support scanner cases (11,808 with \(n\ge8\)) and 9,036 direct
  Python controls (180 with \(n\ge8\)).
- Exact identity/inequality controls: 244 exhaustive + 24 random direct
  semigroups, plus 373,800 grid instances of the \(P(D)\ge4\tau\) step.

**Refuted / corrected.** Nothing from prior reports is refuted here. The
prior \(W_{\rm fake}\) audit and Theorem D remain unchanged; Theorem D's
sharpness family has \(W>0\), so it does **not** witness equality under
actual \(W<0\). No actual \(W<0\) semigroup was found, so the prior
upper bound \(R\le3\) is not improved.

**Still open.**
1. Existence of any level-1-concentrated (indeed any) numerical semigroup
   with actual \(W<0\); if none exists the supremum over actual \(W<0\) is
   over an empty class.
2. The exact optimal constant \(\sup R(S)\) over actual \(W<0\)
   semigroups (known only \(\le3\)); whether it equals \(3\), or is bounded
   away from \(3\), and whether actual \(W<0\) forbids the near-extremal
   collision patterns of Theorem D.
3. Sharpening (D7.2)/(D7.4) or Theorem C to force a positive lower bound on
   \(\alpha_2/n^2\) under \(W<0\) (which would be the natural route to a
   strict constant \(<3\)).

---

## 4. Files

- `REPORT.md` — this report.
- `scan_exact.cpp` — exact C++ scanner (modes `control`, `box`, `a1`,
  `high`, `random`).
- `verify_wneg.py` — independent exact Python verifier.
- `run.sh` — single reproduction command.
- `scan_control.out`, `scan_box.out`, `scan_a1.out`, `scan_high.out`,
  `scan_random.out` — canonical exact outputs.
- `SHA256SUMS` — checksum manifest for the above files.
