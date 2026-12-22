# Margin propagation along the conductor-truncation chain

Member m6, swarm `smxyigmus`.  Exact integer / `Fraction` arithmetic only.
Companion of `CHAIN_LEMMA.md` (the chain bound $\mathrm{CH}$).

## 1. The exact surplus recursion

**Lemma M1.** Let $i\ge4$, let $S$ be a depth-$i$ semigroup with $p_{i-1}(S)=0$ and
$n=|P\cap L|$, let $T=(S\cap[0,c-m))\cup[c-m,\infty)$ be its conductor truncation
(Lemma 1.3 of `results/general-profiles.md`, which applies because $p_{i-1}(S)=0$), and let
$\lambda=\lambda(S)$ be its band array.  Then, exactly,
$$W_0(S)-B_i(n)\ =\ \bigl[W_0(T)-B_{i-1}(n)\bigr]\ +\ \mathrm{Slack}_i(n)\ -\ F_i(n;\lambda). \tag{M1}$$

*Proof.*  Lemma 1.3 gives $G_i(S)=G_{i-1}(T)+R_i$ with $G_j=W_0-\Phi_j(n)$ and
$R_i=(n-1)C-i\alpha_i(S)+\binom{n+i-3}{i-1}$, and by (4.2) of `results/corrected-q1112.md`
$R_i=-F_i(n;\lambda)$ (equivalently (7.4)).  Since $W_0(S)-B_i(n)=G_i(S)+\Delta_i(n)$,
$W_0(T)-B_{i-1}(n)=G_{i-1}(T)+\Delta_{i-1}(n)$ and $\Delta_i-\Delta_{i-1}=\mathrm{Slack}_i$,
the identity follows. $\square$

## 2. Theorem M2 (propagation)

Fix $q\ge4$, $n\ge3$ and a profile $p=(p_1,\dots,p_{q-2})$ with $n=\sum_j p_j$;
write $J':=\max\{j:p_j>0\}\le q-2$.  Assume the depth-$(J'+1)$ bound
$$W_0(S')\ \ge\ B_{J'+1}(n)\qquad\text{for every depth-$(J'+1)$ semigroup } S'\text{ with }|P\cap L|=n. \tag{M2a}$$
(This holds when $J'+1\le22$ — depths $\le22$ are proved for all profiles — and when
$J'\ge9$, because at depth $J'+1$ the profile $(p_1,\dots,p_{J'})$ has $p_{J'}>0$, so the
all-$q$ top-layer theorem of `results/corrected-q1112.md` §10 applies.)

Then every depth-$q$ semigroup $S$ with $p_{q-1}(S)=0$ and profile $p$ satisfies
$$W_0(S)-B_q(n)\ \ge\ \sum_{i=J'+2}^{q}\Bigl[\mathrm{Slack}_i(n)-F_i(n;\lambda(S_i))\Bigr]
\ \ge\ \sum_{i=J'+2}^{q}\Bigl[\mathrm{Slack}_i(n)-\mathrm{CH}(i,n,J')\Bigr]\ =:\ M(q,n,J'). \tag{M2b}$$
In particular $M(q,n,J')\ge0$ implies $W_0(S)\ge B_q(n)$.

*Proof.*  Iterate the truncation: $S=S_q\to S_{q-1}\to\dots\to S_{J'+1}$, where $S_{i-1}$ is
the conductor truncation of $S_i$.  At every step $i\in\{J'+2,\dots,q\}$ the hypothesis
$p_{i-1}(S_i)=0$ of Lemma M1 holds: by Lemma 1.3 the profile of $S_i$ is
$(p_1,\dots,p_{i-1})$, and $i-1\ge J'+1>J'$ gives $p_{i-1}=0$; also
$|P(S_i)\cap L(S_i)|=n$ and $\rho,m$ are preserved.  Summing (M1) over
$i=J'+2,\dots,q$ and using (M2a) for the base term
$W_0(S_{J'+1})-B_{J'+1}(n)\ge0$ gives the first inequality of (M2b).  The second is
Theorem 3 of `CHAIN_LEMMA.md`: $F_i(n;\lambda(S_i))\le \mathrm{CH}(i,n,J')$ because
$J_{\max}(S_i)=J'\ge J'$. $\square$

**Corollary M3 (sharpened profile caps).**  The same argument with the caps of the *actual*
profile gives
$F_i(n;\lambda(S_i))\le \mathrm{CH}_p(i)$, where $\mathrm{CH}_p(i)$ is the diagonal-chain
bound (Lemma 2 + (3.1) of `CHAIN_LEMMA.md`, which holds for arbitrary caps) computed with the
caps $\eta_{r,w}=\binom{P_w+r-2}{r}/\binom{n+r-2}{r}$, $P_w=\sum_{j\le w}p_j$ of the depth-$i$
profile $(p_1,\dots,p_{i-1})$.  Hence
$W_0(S)-B_q(n)\ \ge\ \sum_{i=J'+2}^{q}\bigl[\mathrm{Slack}_i(n)-\mathrm{CH}_p(i)\bigr]$.

*Remark.*  At $J'=q-2$ the sum (M2b) has the single term $i=q$, and M2 reduces to the
one-step cap certificate $F_q\le\mathrm{CH}(q,n,q-2)$.  At $J'=2$ (boundary
$n\in\{q-1,q\}$) the propagated margin is very negative, so nothing is gained there.

## 3. Computed effect on the residual lists

For $q\le34$ and every $3\le n\le q-2$, $2\le J'\le q-2$, the exact values
$M(q,n,J')$ are in `out/margin_table.json` (7\,640 cells, verified exactly by
`scripts/verify_margin.py`).  A profile with $J_{\max}=J'$ is *covered* if
$M(q,n,J')\ge0$ or if it was already covered by the cap table ($J'\ge J_{\min}(q,n)$).

| $q$ | cap-table residual | after margin propagation (M2) | after profile caps (M3) |
|---:|---:|---:|---:|
| 23 | 2204 | 1224 | 1099 |
| 24 | 2642 | 1451 | 1450 |
| 25 | 3608 | 1969 | 1942 |
| 26 | 2916 | 1658 | 1647 |
| 27 | 4048 | 2092 | — |
| 28 | 4984 | 2702 | — |
| 29 | 5393 | 2932 | — |
| 30 | 5281 | 2986 | — |
| 31 | 8305 | 3867 | — |
| 32 | 7198 | 3636 | — |
| 33 | 9839 | 5240 | — |
| 34 | 10122 | 4834 | — |

So the depth-23..26 residual lists shrink from $11\,370$ to $6\,138$ profiles
($1099+1450+1942+1647$), i.e. by $46\%$; the explicit reduced lists are
`out/residual_after_margin_q23_26.jsonl` (SHA-256
`7f8ccac66a7197c2e75d19da6d84268aaf2263ee8833e270df38fd9b94682d14`).  The boundary
support-$\{1,2\}$ families at $n\in\{q-1,q\}$ are unaffected.

## 4. Checks

* Lemma M1 is verified exactly on 699 semigroups (all $4\le m\le8$, 1..3 extra
  generators, depth $\ge5$, $n\ge3$, $p_{q-1}=0$): the telescoping identity (M2b)
  holds with equality in all 699 cases and $W_0(S_q)-B_q(n)\ge$ the propagated margin
  in all 699 (`scripts/verify_margin.py`, section `verify_identity`).
* Independently, (4.1) itself was spot-checked on 208 random semigroups with
  $p_{q-1}=0$ (0 failures) and observed to *fail* for $p_{q-1}\ne0$, confirming that
  the hypothesis is needed.
* `F_i(n;\lambda(S_i)) \le \mathrm{CH}_p(i) \le \mathrm{CH}(i,n,J')` is checked
  exactly on real semigroups and the chain bound on 131 further random semigroups
  (`work/test_chain_real.py`: all feasible in $\mathcal C(q,n,J_{\max})$, all
  $F\le\mathrm{CH}$, $\min(\mathrm{CH}-F)=5$).

## 5. The effective cutoff $J_{\mathrm{eff}}$ (`out/margin_J_eff.json`)

For all $23\le q\le34$ the set $\{J'<J_{\min}(q,n):M(q,n,J')<0\}$ is a down-set
$\{2,\dots,J_{\rm eff}-1\}$ (exactly verified; 294 $(q,n)$ rows), so the residual
list after the cap table + margin propagation is again a support-restricted list:
all depth-$q$ profiles with $J_{\max}<J_{\rm eff}(q,n)$, of size
$\binom{n+J_{\rm eff}-3}{J_{\rm eff}-2}-1$.  The non-Boolean rows at $q=23..26$
(with $J_{\min}\to J_{\rm eff}$; all other $3\le n\le q-2$ have $J_{\min}=2$):

```
q=23: n3:18>16 n4:12>10 n5:9>8 n6:8>7 n8:6>5 n11:5>5 n12:5>4
q=24: n3:19>17 n4:13>10 n5:10>8 n6:8>7 n8:7>6 n12:5>5
q=25: n3:20>17 n4:13>11 n5:10>8 n6:8>7 n7:7>6 n8:6>6 n9:6>5 n12:5>5 n13:5>4
q=26: n3:20>18 n4:13>11 n5:10>8 n6:8>7 n7:7>6 n9:6>5 n13:5>5
```

SHA-256 of `out/margin_J_eff.json`:
`a0eadbc0351bd5c0dac64d7be1cb039deca31e2473cd233ebce569a30dd7b107`.
