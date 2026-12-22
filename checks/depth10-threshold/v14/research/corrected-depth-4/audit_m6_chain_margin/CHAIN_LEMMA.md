# The diagonal-chain reduction of the cap LP, and the exact cap table to depth 200

Member m6, swarm `smxyigmus`.  Directory `.ultramath/smxyigmus/m6/`.
Everything below is exact: integer and `fractions.Fraction` arithmetic only.

## 0. Objects (notation of `results/corrected-q1112-2.md` §7.1, `results/corrected-q1112.md` §4)

Fix integers $q\ge 4$, $n\ge 3$ and $2\le J\le q-1$.  Put
$$B_r=\binom{n+r-2}{r}\quad(2\le r\le q),\qquad W_r:=q+1-r,$$
$$\eta_{r,w}:=\frac{\binom{P_w+r-2}{r}}{B_r},\qquad
 P_w=\begin{cases}n-1,&w<J,\\ n,&w\ge J,\end{cases}
 \qquad (2\le r\le q,\ 1\le w\le W_r).$$
Thus $\eta_{r,w}=1$ for $w\ge J$ and $\eta_{r,w}=\frac{n-2}{n+r-2}$ for $w<J$.

The **cap polytope** $\mathcal C(q,n,J)\subset\mathbb R^{N}$, $N=\binom{q-1}{2}$, is the set of
arrays $\lambda=(\lambda_{r,w})_{2\le r\le q,\ 1\le w\le W_r}$ with
$$0\le\lambda_{r,w}\le 1,\qquad
 \lambda_{r,w}\le\lambda_{r,w+1}\ (w<W_r),\qquad
 \lambda_{r,w}\le\lambda_{r-1,w}\ (3\le r\le q),\qquad
 \lambda_{r,w}\le\eta_{r,w}. \tag{C}$$
(These are (7.1)-(7.2) of `results/corrected-q1112-2.md`.)

The linear functional (7.4) of that note is, with $\lambda_{r,0}:=0$,
$$F_q(n;\lambda)=-(n-1)n-\binom{n+q-3}{q-1}
 +q\sum_{r=2}^{q}B_r\bigl(\lambda_{r,W_r}-\lambda_{r,W_r-1}\bigr)
 -(n-1)\sum_{r=2}^{q-1}B_r\,\lambda_{r,W_r-1}. \tag{F}$$

By (7.3) of that note, a cap certificate for $(q,n,J)$ is a proof that
$$\max_{\lambda\in\mathcal C(q,n,J)}F_q(n;\lambda)\ \le\ \mathrm{Slack}_q(n), \tag{7.5}$$
where $\Delta_q(n)=\Phi_q(n)-B_q(n)$, $\mathrm{Slack}_q(n)=\Delta_q(n)-\Delta_{q-1}(n)$.

## 1. Lemma 1 (diagonal chain)

Let $\lambda\in\mathcal C(q,n,J)$ and put
$$b_r:=\lambda_{r,W_r}\ (2\le r\le q),\qquad a_r:=\lambda_{r,W_r-1}\ (2\le r\le q-1).$$
Then
$$b_2\ \ge\ a_2\ \ge\ b_3\ \ge\ a_3\ \ge\ \dots\ \ge\ b_{q-1}\ \ge\ a_{q-1}\ \ge\ b_q\ \ge\ 0, \tag{1.1}$$
$$b_r\le \beta_r:=\begin{cases}1,&r\le q+1-J,\\ \frac{n-2}{n+r-2},&r>q+1-J,\end{cases}
 \qquad
 a_r\le \alpha_r:=\begin{cases}1,&r\le q-J,\\ \frac{n-2}{n+r-2},&r>q-J,\end{cases} \tag{1.2}$$
and $F_q(n;\lambda)$ depends on $\lambda$ only through the numbers $b_r,a_r$; explicitly
$$F_q(n;\lambda)=\Bigl(-(n-1)n-\binom{n+q-3}{q-1}\Bigr)
 +\sum_{r=2}^{q}qB_r\,b_r-\sum_{r=2}^{q-1}(q+n-1)B_r\,a_r. \tag{1.3}$$

*Proof.* $b_r\ge a_r$ is $\lambda_{r,W_r}\ge\lambda_{r,W_r-1}$ (row monotonicity); for $r\ge3$,
$b_r=\lambda_{r,W_r}\le\lambda_{r-1,W_r}=\lambda_{r-1,W_{r-1}-1}=a_{r-1}$ (column monotonicity), which is (1.1);
$a_{q-1}\ge b_q$ is the same relation at $r=q$, and $b_q=\lambda_{q,1}\ge0$.
The bounds (1.2) are the definition of $\eta$: $W_r\ge J\iff r\le q+1-J$ and $W_r-1\ge J\iff r\le q-J$.
Finally (1.3) is just collecting the two terms of (F) (note $\lambda_{r,W_r-1}=0$ when $r=q$). $\square$

## 2. Lemma 2 (layer-cake maximum on a chain polytope)

Let $L\ge1$, $\gamma\in\mathbb R^{L}$, $c\in\mathbb Q_{\ge0}^{L}$, and
$$\mathcal P=\{y\in\mathbb R^L:\ y_1\ge y_2\ge\cdots\ge y_L\ge0,\ y_i\le c_i\ \forall i\}.$$
Put $S_k=\gamma_1+\dots+\gamma_k$ ($S_0=0$), $m_k=\min_{i\le k}c_i$, and for $\theta\ge0$
$K(\theta)=\max\{k\in\{1,\dots,L\}:\ m_k\ge\theta\}$ (and $K(\theta)=0$ if the set is empty).  Then
$$\max_{y\in\mathcal P}\sum_{i=1}^{L}\gamma_i y_i\ =\ \int_0^{\infty}\ \max_{0\le k\le K(\theta)}S_k\ d\theta. \tag{2.1}$$

*Proof.* For $y\in\mathcal P$ write $y_i=\int_0^\infty \mathbf 1_{\{\theta\le y_i\}}d\theta$.  Since $y$ is
nonincreasing, $\{i:y_i\ge\theta\}=\{1,\dots,k(\theta)\}$ is a prefix, and $y_i\le c_i$ for $i\le k(\theta)$
forces $m_{k(\theta)}\ge\theta$, i.e. $k(\theta)\le K(\theta)$.  Hence
$\sum_i\gamma_i y_i=\int_0^\infty S_{k(\theta)}d\theta\le\int_0^\infty\max_{0\le k\le K(\theta)}S_k\,d\theta$.
Conversely, choosing for each $\theta$ an index $k^*(\theta)\in\arg\max_{0\le k\le K(\theta)}S_k$
and putting $y_i:=\mathrm{meas}\{\theta:\ k^*(\theta)\ge i\}$ gives a nonincreasing $y\ge0$ with
$y_i\le \mathrm{meas}\{\theta: K(\theta)\ge i\}=\mathrm{meas}\{\theta:\theta\le m_i\}=m_i\le c_i$,
so $y\in\mathcal P$, and $\sum_i\gamma_i y_i=\int_0^\infty S_{k^*(\theta)}d\theta$. $\square$

## 3. Theorem 3 (the chain bound $\mathrm{CH}$)

With $q,n,J$ as above put $r_0:=q+1-J$,
$$H_r:=q\binom{n+r-2}{r}-(n-1)\binom{n+r-2}{r-1}+n(n-1)\qquad(2\le r\le q),$$
$$M_r:=\max\{0,H_2,\dots,H_r\},\qquad
 \theta_r:=\begin{cases}1,&r\le r_0,\\ \frac{n-2}{n+r-2},&r_0<r\le q,\end{cases}
 \qquad \theta_{q+1}:=0,$$
$$\mathrm{CH}(q,n,J)\ :=\ -\left(n-1\right)n-\binom{n+q-3}{q-1}
 +M_{r_0}\bigl(1-\theta_{r_0+1}\bigr)+\sum_{r=r_0+1}^{q}M_r\bigl(\theta_r-\theta_{r+1}\bigr). \tag{3.1}$$
Then every $\lambda\in\mathcal C(q,n,J)$ satisfies
$$F_q(n;\lambda)\ \le\ \mathrm{CH}(q,n,J). \tag{3.2}$$

*Proof.*  Apply Lemma 2 to the diagonal chain (1.1)-(1.2) of Lemma 1 in the order
$$y=(\underbrace{b_2}_{1},\underbrace{a_2}_{2},\underbrace{b_3}_{3},\dots,\underbrace{a_{q-1}}_{L-1},\underbrace{b_q}_{L}),\qquad L=2q-3 .$$
Then $\gamma$ assigns $+qB_r$ to $b_r$ and $-(q+n-1)B_r$ to $a_r$, so by (1.3)
$F_q(n;\lambda)=\mathrm{const}+\sum_i\gamma_i y_i$ with $\mathrm{const}=-(n-1)n-\binom{n+q-3}{q-1}$, and by
Lemma 2 the sum is at most $\int_0^\infty\max_{0\le k\le K(\theta)}S_k\,d\theta$.

The partial sums at the $b$-positions and at the $a$-positions are
$$S_{2r-3}=q\binom{n+r-2}{r}-(n-1)\binom{n+r-2}{r-1}+n(n-1)=H_r$$
(using $\sum_{i=2}^{r-1}B_i=\binom{n+r-2}{r-1}-n$), and
$$S_{2r-2}=S_{2r-3}-(q+n-1)B_r=-(n-1)\Bigl(\binom{n+r-1}{r}-n\Bigr)\ <\ 0\qquad(2\le r\le q-1).$$
Hence only the prefixes ending at a $b$-position, or the empty prefix, can maximize:
$$\max_{0\le k\le K(\theta)}S_k=\max\bigl(0,\ \{H_r:\ 2r-3\le K(\theta)\}\bigr).$$

Next we determine $K(\theta)$.  The caps $c_i$ in chain order are
$\beta_2,\alpha_2,\beta_3,\alpha_3,\dots,\beta_{q-1},\alpha_{q-1},\beta_q$ with $\beta_r,\alpha_r$ from
(1.2).  For $r\le r_0$ all of $\beta_{i},\alpha_i$ with $i\le r$ equal $1$, so
$m_{2r-3}=1=\theta_r$.  For $r>r_0$ the minimum in the prefix is attained at $\beta_r$
because $\frac{n-2}{n+r-2}<\frac{n-2}{n+r'-2}$ for $r'<r$ and $\alpha_i\ge\frac{n-2}{n+r-2}$ for $i\ge r_0$;
so $m_{2r-3}=\frac{n-2}{n+r-2}=\theta_r$.  Therefore
$2r-3\le K(\theta)\iff m_{2r-3}\ge\theta\iff \theta\le\theta_r$, and
$\{\theta:2r-3\le K(\theta)\}=[0,\theta_r]$.  Since $\theta_2\ge\theta_3\ge\dots\ge\theta_q\ge\theta_{q+1}=0$,
$$\int_0^\infty\max\bigl(0,\{H_r:\theta\le\theta_r\}\bigr)d\theta
 =\sum_{r=r_0}^{q}M_r\cdot\bigl|[\theta_{r+1},\theta_r]\bigr| \qquad (\theta_{r_0+1}\ \text{replaced by } \theta_{r_0}=1),$$
which is exactly (3.1). $\square$

**Corollary 4 (exact cap certificates).**  If $\mathrm{CH}(q,n,J)\le\mathrm{Slack}_q(n)$ then (7.5) holds.
Consequently (by (7.3), i.e. (4.4) of `results/corrected-q1112.md`): every depth-$q$ semigroup $S$ with
$p_{q-1}=0$, $|P\cap L|=n$, $p_j=0$ for $j\ge J$ and $W_0(T)\ge B_{q-1}(n)$ — where
$T=(S\cap[0,c-m))\cup[c-m,\infty)$ is the conductor truncation of depth $q-1$ with the same $n$ — satisfies
$W_0(S)\ge B_q(n)$.

*Remark.*  For $J=2$ the only non-trivial cap is $\lambda_{q,1}\le\frac{n-2}{n+q-2}$, and
$\mathrm{CH}(q,n,2)$ agrees, on the whole computed range $17\le q\le 200$, with the Boolean
truncation-defect maximum $\max\{M^{\rm noB}_q(n),\max_k F^{(k)}_q(n)\}$ of Proposition 4.3 of
`results/general-profiles.md` as far as the test $\le\mathrm{Slack}_q(n)$ is concerned
(0 discrepancies in $\sum_{q=17}^{120}(q-4)=6\,708$ cells).  Thus $J_{\min}=2$ is exactly the
Boolean regime.

## 4. Theorem 5 (exact cap table for depths $17\le q\le 200$)

For every $17\le q\le 200$ and every $3\le n\le q-2$ there is an integer $J_{\min}(q,n)\in[2,q-1]$ with
$$\mathrm{CH}(q,n,J_{\min})\ \le\ \mathrm{Slack}_q(n),\qquad
  \mathrm{CH}(q,n,J_{\min}-1)\ >\ \mathrm{Slack}_q(n)\ \ (\text{when } J_{\min}\ge3).$$
The certificate file `out/cap_table_ext_17_200.jsonl` (19\,228 records, one per $(q,n)$) stores
$J_{\min}$, the exact reduced fraction $\mathrm{CH}(q,n,J_{\min})$, $\mathrm{Slack}_q(n)$, the exact
number of residual profiles, and $\mathrm{CH}(q,n,J_{\min}-1)$.
It is re-derived and checked by `scripts/verify_table.py` (independent implementation
`CH_layer`, the layer-cake integral over the diagonal chain built from (C)) in exact arithmetic.

By Corollary 4, for every such $(q,n)$ the cap inequality (7.5) holds, so depth $q$ at $n$ reduces — given
the depth $q-1$ bound at the same $n$ — to the residual profile list (compositions of $n$ into
$J_{\min}-1$ parts with $p_1\ge1$, excluding the concentrated one):
$$\#\text{residual profiles}(q,n)=\binom{n+J_{\min}-3}{J_{\min}-2}-1 .$$
The totals $\sum_{n=3}^{q-2}$ at $q=23,24,25,26$ are $2204,2642,3608,2916$, exactly matching
`tasks/CORRECTED-DEPTH-4.md`; the boundary support-$\{1,2\}$ families at $n\in\{q-1,q\}$ have
$2q-3$ profiles each ($43,45,47,49$).

**Consistency checks performed here.**
(a) `CH_closed` equals the direct layer-cake computation `CH_layer` on 200 random $(q,n,J)$ and on all
19\,228 records;
(b) it reproduces the audited 175-entry table $J_{\min}$ of
`.ultramath/smxxp7k8a/m6/out/cap_table.json` ($q=17,\dots,26$) exactly, and it reproduces the 175
stored *exact rational LP dual bounds* of `.ultramath/smxxp7k8a/m6/certs/cap_certs.jsonl` as exact
fractions (175/175 identical, no gap);
(c) on all 3\,495 triples $(q,n,J)$ with $17\le q\le 26$, $3\le n\le q-2$, $2\le J\le q-1$ it agrees
with the float LP oracle to within $3\cdot10^{-7}$ relative error, always with
$\mathrm{CH}\ge$ LP value (the chain bound is a relaxation); the equality cases include every
$(q,n,J_{\min})$ of the table;
(d) residual totals at $q=23,\dots,26$ match the task file.
