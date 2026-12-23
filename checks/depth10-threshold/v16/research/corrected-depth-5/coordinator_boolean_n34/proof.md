# All-q Boolean truncation-defect failures at n=3 and n=4

Let $B_q,\Phi_q,\Delta_q,\mathrm{Slack}_q,F_q^{(k)},M^{\mathrm{noB}}_q$ be as in
`results/corrected-depth-4.md` §6, and let (BT) denote
$\max(\max_{2\le k\le q}F_q^{(k)}(n),M^{\mathrm{noB}}_q(n))\le\mathrm{Slack}_q(n)$.
We prove:

**Theorem.** For $n=3$ and for $n=4$, condition (BT) fails for every integer
$q\ge4$.

This complements the fixed-$n$ threshold theorem for $n\ge5$ (member m6 of
`smxz9sn7u`: for $T=(n-1)(n-2)$, (BT) holds for $q\ge T$ iff $q=T$).
Every assertion below is exact integer arithmetic; `verify.py` checks the
finite ranges $q\le35$ ($n=3$) and $q\le180$ ($n=4$) directly from the
definitions and checks the polynomial inequalities used in the tails.

## 1. Normalisation (same as the m6 proof)

Put $m=n-1$, $c_k=\binom{k+m}{m}$, $d_k=\binom{k+m-1}{m-1}$,
$\mathcal W(q)=\max_{1\le k\le q}(q-k)(c_k-n^2)$ and
$\mathcal M(q)=\max_{2\le k\le q}(q-k)d_k$. Exactly
$$B_q(n)=-\mathcal W(q),\quad
\mathrm{Slack}_q(n)=\mathcal W(q)-\mathcal W(q-1)-d_{q-1},$$
$$F_q^{(k)}(n)=(q-k)d_k-d_{q-1},\quad
\max_{2\le k\le q}F_q^{(k)}(n)=\mathcal M(q)-d_{q-1},\quad
M^{\mathrm{noB}}_q(n)<F_q^{(q)}(n).$$
Thus (BT) is equivalent to
$$\mathcal M(q)\le \mathcal W(q)-\mathcal W(q-1). \tag{1.1}$$

## 2. The case $n=3$ ($m=2$)

Here $c_k=\binom{k+2}{2}$, $d_k=k+1$, $\mathcal M(q)=\max_{2\le k\le q}(q-k)(k+1)$.
The quadratic is maximized at $k=\lfloor q/2\rfloor$ or $\lceil q/2\rceil$, and
$$\mathcal M(q)=\left\lfloor\frac{(q+1)^2}{4}\right\rfloor
=\begin{cases}s(s+1),&q=2s,\\(s+1)^2,&q=2s+1.\end{cases}$$
In particular $\mathcal M(q)\ge q^2/4+q/2$ for all $q\ge4$.

Put $h(k)=c_k-9=(k^2+3k-16)/2$. Since $h(1)=-6$, $h(2)=-3$ and $h(k)>0$
for $k\ge3$, for every $q\ge4$
$$\mathcal W(q)=\max_{3\le k\le q-1}(q-k)h(k).$$
Let $k^*$ be a maximizer. Since $\mathcal W(q-1)\ge(q-1-k^*)h(k^*)$,
$$\mathcal W(q)-\mathcal W(q-1)\le h(k^*). \tag{2.1}$$

For $F_3(k)=(q-k)(k^2+3k-16)$ one computes exactly
$$F_3(k+1)-F_3(k)=-3k^2+(2q-9)k+4q+12.$$
The right side is a concave quadratic in $k$; at $k=2q/3$ it equals
$-2q+12<0$ for $q\ge7$. Hence it is negative for every $k\ge\lceil2q/3\rceil$,
so $k^*\le\lceil2q/3\rceil$. Therefore, for $q\ge36$,
$$h(k^*)\le h(\lceil2q/3\rceil)
\le \frac12\left(\left(\frac{2q+2}{3}\right)^2+3\frac{2q+2}{3}\right)
=\frac29q^2+\frac{13}{9}q+\frac{11}{9}.$$
Comparing with $\mathcal M(q)\ge q^2/4+q/2$,
$$\mathcal M(q)-h(k^*)\ge \frac{q^2-34q-44}{36}>0\qquad(q\ge36),$$
because the quadratic $q^2-34q-44$ is positive at $q=36$ ($=28$) and has
positive forward difference $2q-33>0$ for $q\ge36$. Thus (1.1) fails for
every $q\ge36$. The remaining $q=4,\dots,35$ are checked directly from the
definitions by `verify.py` (condition (BT) fails at each).

## 3. The case $n=4$ ($m=3$)

Here $c_k=\binom{k+3}{3}$, $d_k=\binom{k+2}{2}$,
$\mathcal M(q)=\max_{2\le k\le q}(q-k)\binom{k+2}{2}$. For every $q\ge4$,
evaluating at $k_0=\lfloor2q/3\rfloor$ gives
$$\mathcal M(q)\ge (q-k_0)\binom{k_0+2}{2}
\ge \frac q3\cdot\frac{\frac{2q}{3}(\frac{2q}{3}+1)}{2}
=\frac{2q^3}{27}+\frac{q^2}{9}. \tag{3.1}$$
(Use $q-k_0\ge q/3$ and $k_0\ge2q/3-1$.)

Put $h_4(k)=c_k-16=(k^3+6k^2+11k-90)/6$. Again $h_4(1),h_4(2)<0$ and
$h_4(k)>0$ for $k\ge3$, so for $q\ge4$,
$\mathcal W(q)=\max_{3\le k\le q-1}(q-k)h_4(k)$; if $k^*$ maximizes it, then
$$\mathcal W(q)-\mathcal W(q-1)\le h_4(k^*). \tag{3.2}$$
For $F_4(k)=(q-k)(k^3+6k^2+11k-90)$ one computes exactly
$$F_4(k+1)-F_4(k)=-4k^3+(3q-24)k^2+(15q-44)k+18q+72=:D(k).$$
At $k=3q/4$,
$$D(3q/4)=-\frac94q^2-15q+72<0\qquad(q\ge4),$$
and for $k\ge3q/4$,
$$D'(k)=-12k^2+2(3q-24)k+(15q-44)\le-\frac94q^2-21q-44<0.$$
Thus $D(k)<0$ for all real $k\ge3q/4$, hence also for all integers
$k\ge\lceil3q/4\rceil$; consequently $k^*\le\lceil3q/4\rceil$. Since
$h_4(u)$ is increasing for $u\ge3$ and
$K:=\lceil3q/4\rceil\le(3q+3)/4=:U$,
$$h_4(k^*)\le h_4(K)\le \frac{U^3+6U^2+11U}{6}. \tag{3.3}$$
For $q\ge181$, substituting $U=(3q+3)/4$ and subtracting (3.1),(3.3) gives
$$\left(\frac{2q^3}{27}+\frac{q^2}{9}\right)
-\frac{U^3+6U^2+11U}{6}
=\frac{13q^3-2289q^2-9369q-6939}{3456}>0.$$
Indeed, for $q\ge181$, $13q-2289\ge64$, so the numerator is at least
$64q^2-9369q-6939$, which is positive at $q=181$ and increasing there (its
derivative $128q-9369$ is positive for $q\ge74$). Hence
$\mathcal M(q)>h_4(k^*)$ for every $q\ge181$, so (1.1) fails there.
The remaining $q=4,\dots,180$ are checked directly by `verify.py`.

This proves the theorem. $\square$
