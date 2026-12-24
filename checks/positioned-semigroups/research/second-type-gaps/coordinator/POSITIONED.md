# Coordinator theorem: positioned extension of the Proposition 37 map

**Source context.** Branco–Faria–Rosales (`sources/almost-positioned-2026.txt`,
lines 29–36) define: a numerical semigroup $S$ is **$k$-positioned** if
$k-x\in S$ for every $x\in\mathbb N\setminus S$; it is **positioned** if it is
$F(S)+m(S)$-positioned; it is **almost-positioned (AP)** if it is
$F(S)+m(S)+1$-positioned (Definition 1). The two classes are incomparable:
through genus 14 there are 199 AP semigroups that are not positioned (first:
gaps $[1,2,3,4,7,9]$, $m=5,F=9$) and 1,546 positioned semigroups that are not
AP (first: gaps $[1,3]$, $m=2,F=3$).

## Theorem (positioned Wilf theorem)

Let $S\neq\mathbb N$ be a positioned numerical semigroup
($F(S)+m(S)$-positioned). Then:

1. For every $x\in\mathbb N$,
   $$x\in L(S)=\{g\notin S:F(S)-g\notin S\}
   \iff \{x+m(S),\ F(S)-x+m(S)\}\subseteq\operatorname{Ap}(S,m(S)).$$
   (The analogue of source Proposition 37 with $m$ in place of $m+1$.)
2. If $F(S)\ge 2m(S)$ (non-elementary), then
   $$f_m(x)=\min\{x+m(S),\ F(S)-x+m(S)\}$$
   maps $L(S)$ into $S\cap[0,F(S))$ with fibres of size at most 2. Hence
   $$d(S):=|L(S)|=c(S)-2|L|=2A_{\mathrm{gp}}+\varepsilon\le 2|L|.$$
3. Every positioned numerical semigroup satisfies Wilf's conjecture:
   $$W(S)=e(S)|L|-c(S)=(e(S)-2)|L|-d(S)\ge 0.$$

**Proof.**
(1) Let $m=m(S)$, $F=F(S)$. If $x\in L(S)$, then $x$ and $F-x$ are gaps.
Applying the positioned hypothesis to the gap $x$ gives $F+m-x\in S$;
applying it to the gap $F-x$ gives $F+m-(F-x)=x+m\in S$. Since
$(F+m-x)-m=F-x\notin S$ and $(x+m)-m=x\notin S$, both elements lie in
$\operatorname{Ap}(S,m)$. Conversely, if $x+m\in\operatorname{Ap}(S,m)$ and
$F-x+m\in\operatorname{Ap}(S,m)$, then $x+m\in S$ with
$(x+m)-m=x\notin S$, and $F-x+m\in S$ with
$(F-x+m)-m=F-x\notin S$; hence $x$ and $F-x$ are gaps, i.e. $x\in L(S)$.

(2) Let $x\in L(S)$. By (1), $y_1=x+m$ and $y_2=F+m-x$ lie in $S$, and
$y_1+y_2=F+2m$. If both $y_1,y_2\ge F$, then $F+2m=y_1+y_2\ge 2F$, which
contradicts $F>2m$; if $F=2m$, equality would force $y_1=y_2=F$, hence
$x=m\in S$, impossible. Thus $f_m(x)=\min(y_1,y_2)<F$; also $f_m(x)\ge m>0$
because $x\le F$. Hence $f_m(x)\in S\cap[0,F)=L$. If $f_m(x)=s$, then
$x=s-m$ or $x=F+m-s$, so each fibre has at most two elements. Therefore
$|L(S)|\le2|L|$.

(3) If $F<2m$ then $q=\lceil(F+1)/m\rceil\le2$ and source Lemma 38(1)
(Kaplan elementary case) gives $W\ge0$. If $F\ge2m$ and $e\le3$,
source Lemma 38(2) gives $W\ge0$. If $F\ge2m$ and $e\ge4$, then by (2)
$$W=e|L|-c=(e-2)|L|-d\ge(e-2)|L|-2|L|=(e-4)|L|\ge0.$$
(For $S=\mathbb N$, $W=0$.) ∎

**Sharpness/boundary.** The inequality $d\le2|L|$ is false for elementary
positioned semigroups: the ordinary semigroup $\{0\}\cup[m,\infty)$
($m\ge5$) is AP, positioned, concentrated, almost-symmetric, with
$|L|=1$, $d=m-2$, so $d>2|L|$ for $m\ge5$. Thus the non-elementary hypothesis
in (2) is essential; $F<2m$ is handled only through Lemma 38(1).

**General shift lemma.** The same proof works for any $s\in S\setminus\{0\}$:
if $S$ is $(F+s)$-positioned and $F>2s$, then
$x\in L(S)\iff\{x+s,F-x+s\}\subseteq\operatorname{Ap}(S,s)$, and
$f_s(x)=\min(x+s,F-x+s)$ maps $L(S)$ into $L$ with fibres $\le2$, so
$d\le2|L|$. The case $s=m$ is the positioned theorem above; $s=m+1$ is the
source AP theorem (using Lemma 2 for $m+1\in S$); $s=0$ (symmetric) is
trivial $d=0$. Additional shift classes exist: through genus 14, 135
semigroups are $(F+s)$-positioned for some $s\in S$, $1\le s\le F/2$,
$F>2s$, without being AP or positioned (first: genus 8, gaps
$[1,2,4,5,7,8,10,13]$, $s=6$; first with $e\ge5$: genus 11, gaps
$[1,2,3,4,5,6,8,10,12,13,19]$, $s=9$, $e=5$, $\ell=9$, $d=2$, $W=25$).

## Exact verification

`python3 research/second-type-gaps/coordinator/positioned_verify.py` (exact
integers only; exit 0, `POSITIONED_VERIFY_OK`, ~0.2 s) enumerates all **4,107**
numerical semigroups of genus $\le14$ (counts $1,1,2,4,7,12,23,39,67,118,204,
343,592,1001,1693$) and checks: 2,093 positioned semigroups (by genus
$1,2,4,6,10,19,27,46,77,122,191,314,490,784$ for genus $1..14$); the shifted
iff (1) for every $x\in[0,F]$; the map $f_m$ codomain and fibre $\le2$ for all
positioned with $F\ge2m$; no positioned $W<0$; and the shift lemma over all
$s\in S\cap[1,F/2]$. Outputs: `positioned_certificate.json`
(SHA-256 `9a6c14808b2e4e4400d927e419913941b20dc94a7d32c22d1f394920ad994293`,
canonical `c37dcbfd599b3726571bba3d62944ddf5caffbab0750b0a19b744f63330ce811`),
verifier SHA-256 `b5639f8eac7fd023bda99411ccdadf9b97ea5e93614d14dedaf1b1b855f4d818`.

**Status.** The positioned theorem is proved algebraically above (it uses
only source Definition 1/line 29–36, Lemma 2 for the AP case, Lemma 38 and
the same fibre-$\le2$ argument as source Theorem 39). It is **new relative to
the source text**, which proves Theorem 39 only for AP; no prior-art claim is
made beyond noting that the source's [13] is a paper on positioned
semigroups (not present in `sources/`).
