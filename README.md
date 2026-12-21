# Wilf's conjecture: corrected Apéry bounds, near-miss structure and sparse ranges

Authors: Abderrahim Adrabi, Driss Bennis, Brahim Fahid.
Year: 2026.

Website: <https://abderrahim-lectures.github.io/wilf-conjecture/> · Interactive axiom path: <https://abderrahim-lectures.github.io/wilf-conjecture/axiom-path.html>

Supported by the Open Math Model (OMM) platform, team 1337_M4th.

## The series

The work is split into fifteen self-contained papers, each on one problem:

| Paper | Source | PDF |
|---|---|---|
| The depth-four bound for concentrated profiles: Apéry algebras and condensed Macaulay | [`paper/wilf-depth4-concentrated.tex`](paper/wilf-depth4-concentrated.tex) | [`pdf/wilf-depth4-concentrated-v1.pdf`](pdf/wilf-depth4-concentrated-v1.pdf) |
| Depth-four counterexamples and a refutation of Eliahou–Fromentin Conjecture 4.3 | [`paper/wilf-depth4-examples.tex`](paper/wilf-depth4-examples.tex) | [`pdf/wilf-depth4-examples-v1.pdf`](pdf/wilf-depth4-examples-v1.pdf) |
| A sharp bound at depth five for concentrated profiles | [`paper/wilf-depth5.tex`](paper/wilf-depth5.tex) | [`pdf/wilf-depth5-v1.pdf`](pdf/wilf-depth5-v1.pdf) |
| No near-misses with two left primitives: $W_0(S)\ge0$ for $\lvert P\cap L\rvert=2$ at every depth | [`paper/wilf-n2.tex`](paper/wilf-n2.tex) | [`pdf/wilf-n2-v1.pdf`](pdf/wilf-n2-v1.pdf) |
| General-profile bounds at depths five, six and seven | [`paper/wilf-general-profiles.tex`](paper/wilf-general-profiles.tex) | [`pdf/wilf-general-profiles-v2.pdf`](pdf/wilf-general-profiles-v2.pdf) |
| The $\Phi_q$ bound at depth eight and a corrected concentrated bound at every depth | [`paper/wilf-corrected-concentrated-bound.tex`](paper/wilf-corrected-concentrated-bound.tex) | [`pdf/wilf-corrected-concentrated-bound-v2.pdf`](pdf/wilf-corrected-concentrated-bound-v2.pdf) |
| Near-miss structure in Wilf's conjecture: conductor truncation, top-heavy counterexamples and the Gap-J principle | [`paper/wilf-near-miss-truncation.tex`](paper/wilf-near-miss-truncation.tex) | [`pdf/wilf-near-miss-truncation-v1.pdf`](pdf/wilf-near-miss-truncation-v1.pdf) |
| Corrected general-profile bounds for Wilf's conjecture: the band bound, its sharpness and the strong-failure threshold | [`paper/wilf-corrected-general-profiles.tex`](paper/wilf-corrected-general-profiles.tex) | [`pdf/wilf-corrected-general-profiles-v1.pdf`](pdf/wilf-corrected-general-profiles-v1.pdf) |
| Top-heavy near-misses and sparse ranges in Wilf's conjecture | [`paper/wilf-topheavy-sparse.tex`](paper/wilf-topheavy-sparse.tex) | [`pdf/wilf-topheavy-sparse-v1.pdf`](pdf/wilf-topheavy-sparse-v1.pdf) |
| Depth-four classification and Region-B near-misses in Wilf's conjecture | [`paper/wilf-depth4-regionb.tex`](paper/wilf-depth4-regionb.tex) | [`pdf/wilf-depth4-regionb-v1.pdf`](pdf/wilf-depth4-regionb-v1.pdf) |
| Strict profile-corrected bounds and extended sparse ranges in Wilf's conjecture | [`paper/wilf-strict-band-sparse.tex`](paper/wilf-strict-band-sparse.tex) | [`pdf/wilf-strict-band-sparse-v1.pdf`](pdf/wilf-strict-band-sparse-v1.pdf) |
| The corrected general-profile bound at depth ten and the strong-failure threshold | [`paper/wilf-depth10-threshold.tex`](paper/wilf-depth10-threshold.tex) | [`pdf/wilf-depth10-threshold-v4.pdf`](pdf/wilf-depth10-threshold-v4.pdf) |
| Sparse ranges in Wilf's conjecture up to depth forty and the limit of the matching relaxation | [`paper/wilf-sparse-q40.tex`](paper/wilf-sparse-q40.tex) | [`pdf/wilf-sparse-q40-v2.pdf`](pdf/wilf-sparse-q40-v2.pdf) |
| The depth-four bound for every profile: a proof of Eliahou–Fromentin Conjecture 4.2 | [`paper/wilf-general-q4.tex`](paper/wilf-general-q4.tex) | [`pdf/wilf-general-q4-v1.pdf`](pdf/wilf-general-q4-v1.pdf) |
| Top-heavy exclusion at depths five and six in Wilf's conjecture | [`paper/wilf-topheavy-boundary.tex`](paper/wilf-topheavy-boundary.tex) | [`pdf/wilf-topheavy-boundary-v1.pdf`](pdf/wilf-topheavy-boundary-v1.pdf) |

The earlier combined account is kept in [`archive/wilf-conjecture.tex`](archive/wilf-conjecture.tex) with [`archive/wilf-conjecture-v2.pdf`](archive/wilf-conjecture-v2.pdf).

## The problem and notation

A **numerical semigroup** is a set $S\subseteq\mathbb N$ that contains $0$, is closed under addition, and has finite complement in $\mathbb N$. Its **multiplicity** is $m=\min(S\setminus\{0\})$. Its **gaps** are the elements of $\mathbb N\setminus S$; their number is the **genus** $g$, the largest gap is the **Frobenius number** $F$, and the **conductor** is $c=F+1$ (the least integer with $c+\mathbb N\subseteq S$). The **left elements** are $L=S\cap[0,c)$, with $\lvert L\rvert=c-g$. The **primitive elements** (minimal generators) are the elements of $P=\{s\in S\setminus\{0\}:s\notin S+S\}$; their number $e=\lvert P\rvert$ is the **embedding dimension**. Put $n=\lvert P\cap L\rvert$.

**Wilf's conjecture (1978)** asks whether $W(S):=e\lvert L\rvert-c\ge0$ for every numerical semigroup $S$.

Following Eliahou, put $q=\lceil c/m\rceil$ (**depth**) and $\rho=qm-c\in[0,m-1]$. The **levels** are $I_j=[jm-\rho,(j+1)m-\rho)$ for $0\le j\le q$. The **profile** is $p_j=\lvert P\cap I_j\rvert$ for $1\le j\le q-1$, with $\sum_{j=1}^{q-1}p_j=n$, and $p_q=\lvert P\cap I_q\rvert$ is the top-layer count; then $e=n+p_q$. The **Apéry set** is $X=\operatorname{Ap}(S,m)=\{w_0=0<w_1<\dots<w_{m-1}\}$ with $w_i\equiv i\pmod m$; put $\alpha_j=\lvert X\cap I_j\rvert$ for $j\le q-1$, $\alpha_q=\lvert(X\cap I_q)\setminus P\rvert$ and $d_q=\sum_{i=0}^q\alpha_i=m-p_q$. The **Eliahou number** is $W_0(S)=n\lvert L\rvert-q\,d_q+\rho$. The exact identities are
$$W(S)=W_0(S)+p_q(\lvert L\rvert-q)=p_q\lvert L\rvert-(c-n\lvert L\rvert),\qquad qW(S)=\lvert L\rvert W_0(S)-(\lvert L\rvert-q)(n\lvert L\rvert-c).$$

Put $\Phi_q(n)=n^2-\binom{n+q-2}{q-1}$, $B_q(n)=\min_{1\le k\le q}(q-k)\bigl(n^2-\binom{n+k-1}{k}\bigr)$ and $C_q(n)=n^2-\binom{n+q-1}{q-1}$. A profile is **concentrated** when $p_j=0$ for $2\le j\le q-1$ (that is, $P\cap L\subseteq I_1$); otherwise it is general.

## Results in simple terms

**Proved.**

- **Depths four to nine, every profile:** every numerical semigroup of depth $q\le9$ satisfies $W_0\ge\Phi_q(n)$ (depth 4: Paper 14 for all profiles, concentrated profiles in Paper 1; depths 5 to 8: Papers 5 and 6; depth 9: the project record with 150,656 exact dual certificates).
- **Depth ten, every profile:** every depth-ten semigroup satisfies $W_0\ge B_{10}(n)$ for every $n$ (Paper 12 and the project record, 720,216 exact dual certificates: 359,856 for $n\le8$ and 360,360 for $n=9$). At depths eleven and twelve the same method gives $W_0\ge B_q(n)$ for $n\le6$, for $p_{q-1}>0$ and for $n\ge q+1$.
- **Corrected bounds at every depth:** the concentrated bound $W_0-\rho\ge B_q(n)$ holds for every $q\ge4$ (Paper 6), and the general-profile band bound $W_0-\rho+nL_p\ge B_q(n)$ holds for every profile and every $q\ge4$ (Paper 8).
- **Sharpness:** for every $q\ge7$ and $2\le n\le q-1$, the profile-corrected bound is never attained: $W_0-\rho+nL_p\ge B_q(n)+1$ (Paper 11 for $q\le150$; all $q\ge7$ in the project record).
- **Strong-failure threshold:** the smallest $\rho$ for which $W_0\ge\Phi_q(n)>W_0-\rho$ is $\rho_{\min}=1$, reached at $(q,n)=(25,8)$; the literal minimum over all strong failures is $0$ (Bacher semigroups).
- **Sparse ranges:** $W\ge0$ for $\lvert L\rvert\le17$, for $4\le q\le40$ with $\lvert L\rvert\le3q-1$ (Paper 13), and for $q\ge12$ with $\lvert L\rvert\le2q+11$ (Paper 11).
- **Two left primitives:** if $\lvert P\cap L\rvert=2$, then $W_0\ge0$ at every depth, so $W\ge0$ (Paper 4).
- **Near-miss structure:** every minimal-depth counterexample is top-heavy ($\alpha_q\ge1$); conductor truncation gives exact identities for the change in $W_0$ and $W$; top-heavy exclusion holds at $q=5$ for $\lvert L\rvert\ge21$ and at $q=6$ for $\lvert L\rvert\ge27$; the depth-four classification with three left primitives is complete.
- **Eliahou–Fromentin Conjecture 4.2** is proved for concentrated profiles (Paper 1) and for all profiles (Paper 14).

**Refuted or corrected.**

- Eliahou–Fromentin Conjecture 4.3 is false (Paper 2): for every $m\ge10$, $\langle m,m+2,m+3\rangle\cup[3m+2,\infty)$ has $W_0-\rho=-3$.
- The strong concentrated form $W_0-\rho\ge\Phi_q(n)$ fails at $(12,5)$, $(14,4)$ and $(20,3)$; the ordinary bound $W_0\ge\Phi_q(n)$ fails at the Bacher semigroups $(18,10)$ and $(78,5)$.
- The naive $B_3$ pattern at depth four is false at $K=4$ and $K=5$, and for every $K\ge7$ through the Region-B near-miss family (Papers 9 and 10).
- The value-level matching relaxation cannot pass depth 25: it fails at $(q,48,20)$ and $(q,51,21)$ for every $q\ge26$ (Paper 13).
- The earlier $p_q=1$ argument using Eliahou's $e\ge m/3$ is withdrawn as stated; a counterexample satisfies $e<m/3$.

**Still open.**

- Wilf's conjecture itself. The single missing node of the axiom path is the completion inequality $\lvert L\rvert W_0\ge(\lvert L\rvert-q)(n\lvert L\rvert-c)$ when $n\lvert L\rvert<c$ and $n\ge5$.
- The corrected general-profile bound for $q\ge11$: open at $q=11,12$ for $7\le n\le q$ with $p_{q-1}=0$, and for $q\ge13$.
- The sharp profile-dependent constant for general profiles at $q\ge10$, the residual type-I signatures at $q=4$, $n\ge7$, and 3 unrealised $q=9$ residual cells.
- General top-heavy exclusion: the $q=5$ ($\lvert L\rvert=21$) and $q=6$ ($\lvert L\rvert=27$) frontiers, and clean allocations with $K\ge4$, $r\ge3$.
- The sparse boundary $\lvert L\rvert=2q+12$, the dominance-failing case for $q\ge41$, and the Lean formalization of the LP semantics and the Macaulay/band layer.

## Conjectures of other authors and their state

| Conjecture or problem | Author | State | What this series adds |
|---|---|---|---|
| Wilf's conjecture: $W(S)=e\lvert L\rvert-c\ge0$ for every numerical semigroup | H. S. Wilf, 1978 | open | Bounds through depth 10, sparse ranges to depth 40, $\lvert L\rvert\le17$, refutations of stronger bounds; axiom path with one missing node |
| Eliahou–Fromentin Conjecture 4.2: at depth $q=4$, $W_0(S)\ge-\binom n3$ for every profile | Eliahou–Fromentin, 2019 | proved | Concentrated profiles in Paper 1; all profiles in Paper 14 |
| Eliahou–Fromentin Conjecture 4.3: description of the semigroups where the minimum of $W_0-\rho$ is attained | Eliahou–Fromentin, 2019 | refuted | Paper 2: $\langle m,m+2,m+3\rangle\cup[3m+2,\infty)$ has $W_0-\rho=-3$ for every $m\ge10$ |
| Eliahou's problem: characterise semigroups with negative Eliahou number $W_0$ | S. Eliahou, 2018 | partial | Depth-four classification and near-miss families (Papers 1, 2, 9, 10); corrected bounds at every depth; open in general |
| Moscariello–Sammartano equality question: if $W(S)=0$, is $e=2$, or $e=m$ with the other generators the block $km+1,\dots,km+m-1$? | Moscariello–Sammartano, 2015 | open | Equality case of the depth-five concentrated bound (Paper 3); general question open |
| Zhai's question: possible limits of $L/c$ for fixed embedding dimension | A. Zhai | partial (literature) | Outside this series: Svoray 2026 for $e=3$; Tanaka 2026 reports a strict asymptotic gap and a refutation of Zhai's equality question |
| Fixed-multiplicity problem: multiplicities $m$ for which every semigroup of multiplicity $m$ is Wilf | Bruns–García-Sánchez–O'Neill–Wilburne, 2020 | proved for $m\le18$ | Complementary direction: the series works by depth $q$ |

## Progress

**Depth map.** Rows are the depth $q$; $W_0\ge\Phi_q(n)$ is the all-profile bound; $W_0\ge B_q(n)$ is the corrected general-profile bound.

| Depth $q$ | All-profile $W_0\ge\Phi_q(n)$ | Corrected $W_0\ge B_q(n)$ | Notes |
|---|---|---|---|
| 4 | yes (EF 4.2) | yes | Concentrated in Paper 1; all profiles in the record |
| 5 | yes (Paper 5) | yes | Sharp concentrated bound in Paper 3 |
| 6–7 | yes (Paper 5) | yes | Exact dual certificates |
| 8 | yes (Paper 6) | yes | 123,264 profile-cell cases, three packages |
| 9 | yes (record) | yes | $\Phi_9$ by 150,656 duals; $B_9$ in Paper 8 |
| 10 | for $n\ge10$ | yes (Paper 12) | 720,216 dual certificates; analytic top layer |
| 11–12 | open | for $n\le6$, $p_{q-1}>0$, $n\ge q+1$ | 378,224 certificates; top layer $p_{q-1}>0$ analytic |
| $\ge13$ | open in general | concentrated yes; general open | Concentrated bound all $q$ (Paper 6); band bound all $q$ (Paper 8) |

At every depth $q\ge4$: $W_0-\rho\ge B_q(n)$ (Paper 6) and $W_0-\rho+nL_p\ge B_q(n)$ (Paper 8); the strict form $W_0-\rho+nL_p\ge B_q(n)+1$ holds for every $q\ge7$ and $2\le n\le q-1$.

**Verified ranges.**

| Condition | Result | Source |
|---|---|---|
| $\lvert L\rvert\le17$ | $W\ge0$ | this series |
| $4\le q\le40$ and $\lvert L\rvert\le3q-1$ | $W\ge0$ | Paper 13 |
| $q\ge12$ and $\lvert L\rvert\le2q+11$ | $W\ge0$ | Paper 11 |
| $n=\lvert P\cap L\rvert\le4$ | $W\ge0$ | Svoray 2026 |
| $e\ge m/3$ | $W\ge0$ | Eliahou 2020 |
| genus $g\le100$ | $W\ge0$ | Delgado–Eliahou–Fromentin 2025 |
| multiplicity $m\le18$ | $W\ge0$ | Bruns–García-Sánchez–O'Neill–Wilburne 2020 |
| $\lvert L\rvert\le12$ | $W\ge0$ | Eliahou–Marín-Aragón 2021 |

**Latest gains.**

- December 19–20, 2026: depth four (Conjecture 4.2 for concentrated profiles; Conjecture 4.3 refuted).
- December 20, 2026: depth-five sharp bound; the $n=2$ theorem; depths five to seven for all profiles; depth eight for all profiles (123,264 exact certificates); corrected concentrated bound $B_q(n)$ for all depths; band bound and sharpness; top-heavy near-misses and sparse range $4\le q\le25$, $\lvert L\rvert\le3q-1$; depth-four classification and Region-B family; strict band bound and sparse range $q\ge12$, $\lvert L\rvert\le2q+11$.
- December 21, 2026: depth ten $W_0\ge B_{10}(n)$ for every $n$ (720,216 dual certificates); $q=11,12$ for $n\le6$ (378,224 certificates); strict non-attainment for all $q\ge7$; strong-failure threshold $\rho_{\min}=1$ at $(25,8)$; top-heavy exclusion at $q=5$ ($\lvert L\rvert\ge21$) and $q=6$ ($\lvert L\rvert\ge27$); sparse range $4\le q\le40$, $\lvert L\rvert\le3q-1$; the axiom path passes 550 nodes.

## Related literature

- S. Eliahou, *A graph-theoretic approach to Wilf's conjecture*, Electron. J. Combin. 27 (2020), #P2.15. A graph on the Apéry set proves Wilf's inequality when $\lvert P\rvert\ge m/3$.
- S. Eliahou, *Wilf's conjecture and Macaulay's theorem*, J. Eur. Math. Soc. 20 (2018) 2105–2129. Source of the condensed Macaulay tool.
- W. Bruns, P. García-Sánchez, C. O'Neill, D. Wilburne, *Wilf's conjecture in fixed multiplicity*, Internat. J. Algebra Comput. 30 (2020), arXiv:1903.04342. Polyhedral cones and the Wilf game; proves Wilf for $m\le18$.
- Y. Svoray, *A proof of Wilf's conjecture and its equality case for (almost) every numerical semigroup* (2026). Finite reduction; proves $e=4$ and $n\le4$.
- S. Schub, *Wilf's inequality at small ordinarization number* (2026), DOI 10.5281/zenodo.24663411. With the ordinarization number $r$, a counterexample has $g<(r+4)^2$; verified for all genera with $r\le12$.
- M. F. Marashdeh, *An upper bound for the type of a numerical semigroup, and a reduction of Wilf's conjecture* (2026), arXiv:2608.12531. Bounds the type $t$; $g\le e-1+t(n-1)$.
- M. Delgado, S. Eliahou, J. Fromentin, *A verification of Wilf's conjecture up to genus 100* (2025), arXiv:2310.07742.
- M. Delgado, N. Kumar, C. Marion, *On counting numerical semigroups by maximum primitive and Wilf's conjecture* (2025/2026), arXiv:2501.04417.
- C. Cisto, *On some numerical semigroup transforms* (2022), arXiv:2209.05803. The transform $A(S)=(S\cup\{h\})\setminus\{m(S)\}$ keeps $F$, $g$ and $\lvert L\rvert$.
- S. Singh, H. Srinivasan, *Wilf inequality is preserved under gluing of semigroups* (2023/2025), arXiv:2306.09876.
- M. Delgado, *Conjecture of Wilf: a survey* (2020), arXiv:1902.03461.

## The papers

**Paper 1** proves Conjecture 4.2 for every concentrated profile $(k,0,0)$ with $k\ge4$: $W_0(S)-\rho(S)\ge-\binom k3$. The key algebra is cumulative. It adds the zero generator and quotients by the sums that are not Apéry and by the sums above the interval. Its Hilbert function is $(1,k-1,\alpha_2,v-\mathrm{ov}_3,z-\mathrm{ov}_4,0,\dots)$. Condensed Macaulay yields $4(z-\mathrm{ov}_4)\le k(\alpha_2+v-\mathrm{ov}_3)$ and the overlap inequality $(k-4)\,\mathrm{ov}_3\le S_1+S_2+4\,\mathrm{ov}_4$. A finite enumeration of the Macaulay-feasible tuples independently confirms the bound for $k\le12$ and identifies the first tuple not excluded at $k=13$, which the cumulative algebra rules out.

**Paper 2** gives depth-four counterexamples. The naive target $W_0\ge0$ fails at $\langle14,22,23\rangle\cup[56,\infty)$ with $W_0=-1$. Eliahou–Fromentin Conjecture 4.3 is false: for every $m\ge10$, the semigroup $\langle m,m+2,m+3\rangle\cup[3m+2,\infty)$ has $W_0-\rho=-3$. A near-miss of genus $221$, $\langle60,91,94,98\rangle\cup[240,\infty)$, has $W_0=-4$.

**Paper 3** treats depth five. The naive analogue $W_0\ge-\binom n4$ is false: for every odd $m\ge19$, the semigroup $\langle m,(3m-5)/2,(3m-3)/2\rangle\cup[5m-5,\infty)$ has $q=5$, $n=3$ and $W_0=-1$. The corrected bound $\Phi_5(n)=-\binom n4-\frac{n(n-1)^2}{2}$ is proved as $W_0(S)-\rho(S)\ge\Phi_5(n)$ for every concentrated profile, is sharp for every $n$, and has a clean equality case. The case $p_4>0$ reduces to $p_4=0$, and two further profiles are settled.

**Paper 4** proves that no near-miss has $n=|P\cap L|=2$: if $q(S)\ge2$ and $|P\cap L|=2$, then $W_0(S)\ge0$. The proof writes $S=\langle m,y\rangle\cup[c,\infty)$ and uses the Apéry chain $y,2y,\dots,uy$ and a residue-pairing lemma; consequently $W(S)\ge0$ and the completion inequality hold for $n=2$.

**Paper 5** proves the general-profile bound $W_0(S)\ge\Phi_q(n)$ at depths five, six and seven, with no restriction on the profile. Conductor truncation and top-layer transfer reduce a profile to the case with no primitive in the last interval. At depth five the two remaining cases ($p_1=1$ and $p_1\ge2$) are settled by exact identities; the paper also gives a family showing that the stronger form $W_0-\rho\ge\Phi_5(n)$ fails for non-concentrated profiles. At depths six and seven a Boolean truncation defect settles large $n$, and exact rational dual certificates settle the small values (2500 cases at depth six, 8064 and 2880 cases at depth seven). The Boolean defect is proved for every $q\ge4$, giving $W_0(S)\ge\Phi_q(n)$ for every $q\ge6$ at $p_{q-1}=0$ and $n\ge q+1$. The stronger form fails at $(8,3)$ (non-concentrated), $(12,5)$ and $(20,3)$ (concentrated).

**Paper 6** asks what remains of the bound $\Phi_q$ at depth eight and beyond. Every numerical semigroup of depth eight satisfies $W_0(S)\ge\Phi_8(n)$, with no restriction on the profile; the proof uses top-layer reduction, the $n=2$ theorem, the large-$n$ Boolean defect and three exact rational certificate packages for $3\le n\le8$ ($61\,524$ profile-cell cases each). For concentrated profiles the bound fails from depth eight on: the strong form fails at $(12,5)$ with $\rho=3074$, at $(14,4)$ with $\rho=913$ and at $(20,3)$ with $\rho=278$, and the unshifted form fails at $(18,10)$ and $(78,5)$ by concentrated Bacher semigroups. **Paper 7** studies near-miss structure through the conductor truncation $T=(S\cap[0,c-m))\cup[c-m,\infty)$ of depth $q-1$. It proves exact identities relating the invariants of $S$ and $T$, including the change of $W_0$ and $W$ and the concentrated form $F(S)-F(T)=(n-1)H-q\alpha_q$. Every counterexample $W<0$ of minimal depth $q$ has $q\ge4$ and $\alpha_q\ge1$. It corrects the profile lower bound for the truncation to $|L(T)|\ge1+\sum_{j=1}^{q-2}(q-1-j)p_j$, sharp at $\langle14,22,23\rangle\cup[56,\infty)$. It proves the Gap-J principle $P_q-qm=W_0^{\mathrm{box}}\setminus C$, so every interval disjoint from $C$ has length at most $p_q$.

The paper proves the corrected universal concentrated bound $W_0(S)-\rho(S)\ge\mathcal B_q(n):=\min_{1\le k\le q}(q-k)(n^2-\binom{n+k-1}{k})\ge n^2-\binom{n+q-1}{q-1}$ for every concentrated semigroup of depth $q\ge4$, and records the additive constraints used in the certificates.

**Paper 8** studies the general-profile form of the corrected bound. It proves the band bound $W_0(S)-\rho(S)+nL_p(S)\ge\mathcal B_q(n)$ for every numerical semigroup of depth $q\ge4$, where $L_p=\sum_{j=1}^{q-1}(j-1)p_j$ is the profile weight, and deduces the profile-free bound $W_0(S)\ge n^2-\binom{n+q-1}{q-1}$ for $q\ge5$. It shows that $\mathcal B_q(n)$ equals $\Phi_q(n)$ exactly when $q\le6$, $n=1$ or $n\ge q$, and that equality in the concentrated bound forces this condition; for $q\ge7$ and $2\le n\le q-1$ the bound improves by one. It proves the depth-nine corrected bound $W_0(S)\ge\mathcal B_9(n)$ for $1\le n\le8$ by exact rational certificates. It shows that the minimal strong-failure value of $\rho$ is zero and that the smallest known strong-only failure has $\rho=278$ at $(20,3)$.

**Paper 9** treats the top-heavy branch and a sparse range. It proves an exact interval criterion for the top-layer primitive count $p_q$ of a minimal-depth counterexample, with the profile-defect inequality, a profile-free bound and two parameter-free inequalities. It proves a level-pair sumset theorem for decomposable Apéry elements, with support and carry criteria, a primitive-level window, capacity bounds and a finite multiplicity bound. It classifies the depth-four concentrated semigroups with three left primitives: $W_0\ge-1$, with $W_0<0$ only at $\rho=0$ and $(\alpha_2,\alpha_3,\alpha_4)=(0,3,4)$, where $W=9m-91$. It constructs infinite non-concentrated near-miss families from $B_3$ sets, with a compact witness at $m=480$, and proves $W\ge0$ for $4\le q\le25$ and $|L|\le3q-1$.

**Paper 10** completes the depth-four classification with three left primitives: the profiles (2,1,0) and (1,2,0) satisfy $W_0\ge0$ and $W\ge0$ for every multiplicity, with sharpness at $\langle7,15,17\rangle\cup[28,\infty)$. For depth-four concentrated semigroups it classifies the clean-region near-misses for $K=3,4,5$, proves Wilf's inequality for $K=3$, $K=4$ and clean $K=5$, and refutes the confinement to the naive $B_3$ pattern. It constructs an infinite Region-B near-miss family with $W_0<0<W$ for every $K\ge7$, shows that no interval-gap bound $p_4\ge c\,m$ holds in Region B, and proves Wilf's inequality for clean allocations with $K=1$ and $K=2$. It also shows that the truncation identities fail at depth two.

**Paper 11** sharpens the band bound and extends the sparse range. It proves the strict profile-corrected bound $W_0(S)-\rho(S)+nL_p(S)\ge\mathcal B_q(n)+1$ for all $q\le150$ and $2\le n\le q-1$, and for arbitrary $q\ge7$ when $n=2$ or the minimizer is unique; the constant $+1$ is sharp at $(7,2)$. It deduces that the profile-corrected inequality is never attained in this range, and that an equality $W_0(S)=\mathcal B_q(n)$ forces $L_p(S)\ge1$. It proves a profile bound that keeps all rows of the band table and compares it with the row-two bound. It proves that every numerical semigroup with $q\ge12$ and $|L|\le2q+11$ satisfies $W\ge0$, so every counterexample has $q\le25$ and $|L|\ge3q$, or $q\ge26$ and $|L|\ge2q+12$. For a minimal-depth counterexample with $q>e$ it proves $q\alpha_q>e(n-1)$ and corrects an earlier argument for the case $p_q=1$.

**Paper 12** proves the corrected general-profile bound at depth ten: $W_0(S)\ge\mathcal B_{10}(n)$ for every numerical semigroup of depth $10$ and every $n\ge1$, using exact dual certificates for the base profiles with $p_9=0$, a recalled large-$n$ bound and an analytic top-layer theorem for $q\in\{10,11,12\}$. It proves the top-layer theorem through a deletion identity and bounds on the change of $W_0$. It also determines the global strong-failure threshold: the minimum of $\rho$ over semigroups with $W_0(S)\ge\Phi_q(n)>W_0(S)-\rho(S)$ is $1$, reached by an explicit concentrated depth-25 semigroup with $n=8$ and $W_0(S)=\Phi_{25}(8)$. A second exact certificate package audits $3\le n\le9$ in $720\,216$ profile-cell cases with minimum exact margins $25/2$ for $n\le8$ and $324$ for $n=9$. It proves at depths $11$ and $12$ that $W_0(S)\ge\mathcal B_q(n)$ for every profile with $n\le6$, every profile with $n\ge q+1$ and every profile with $p_{q-1}>0$, using exact dual certificates for every non-concentrated profile with $p_{q-1}=0$ and $3\le n\le6$ ($378\,224$ profile-cell cases).

**Paper 13** extends the sparse range to depth forty: every numerical semigroup with $4\le q\le40$ and $|L|\le3q-1$ satisfies $W(S)\ge0$. For $26\le q\le40$ the proof enumerates the 29,959 partitions where the value-level matching bound fails and applies a residue-aware cycle bound on the two-cycles of the involution $j\mapsto i+j\bmod m$. At depth 26 the matching bound fails only at $(\Delta,m)=(48,20)$ and $(51,21)$. It shows that the value-level relaxation fails for every $q\ge26$ through two explicit infinite families, and proves two analytic exclusions for all $q\ge26$: one when a unique deficit is at least $(q-1)/2$, and one when at least two deficits are at least $(q-1)/2$ and the dominance inequality $a_2<q-2A-2$ holds.

**Paper 14** proves Eliahou–Fromentin Conjecture 4.2 for every profile: every numerical semigroup of depth four satisfies $W_0(S)\ge-\binom n3$. The proof treats the concentrated case (recalled from the corrected concentrated bound), the profiles with $p_2=0$, the profiles with $p_1=1$, the elimination of $P_3$, and the central case $p_1\ge2$, $p_2\ge1$, $p_3=0$. Three standard graded quotient algebras and condensed Macaulay give the bounds in the central case, and two cutoff semigroups reduce the cases with a primitive in the third level to the case without one.

**Paper 15** proves top-heavy exclusion at depths five and six: every minimal-depth counterexample with $q=5$ has $|L|\ge21$, and every one with $q=6$ has $|L|\ge27$. More precisely, no numerical semigroup of depth $5$ with $|L|=15,\dots,20$, or of depth $6$ with $|L|=18,\dots,26$, satisfies the necessary top-heavy signature conditions (N1)–(N5). The proof enumerates all signatures and runs an exact, complete search over the primitive residues; multiplicity coverage uses Kliem–Stump and the value-level matching bound.

## The key lemma toward Wilf's conjecture

Put $\Phi_q(n)=-\binom n3-\sum_{r=4}^{q-1}\binom{n+r-2}{r}$. The Key Lemma is: for every $q\ge4$ and every numerical semigroup $S$ with $q(S)=q$ and concentrated profile $(n,0,\dots,0)$,
$$W_0(S)-\rho(S)\ge\Phi_q(n).$$
The unshifted bound $W_0\ge\Phi_q(n)$ (all profiles) is proved for $q=4$, $q=5$, $q=6$, $q=7$, $q=8$ and $q=9$, and for every $q\ge6$ with $n\ge q+1$ (top-layer and truncation reductions and the Boolean truncation defect). The strong concentrated form $W_0-\rho\ge\Phi_q(n)$ is proved for $q=4,5,6,7,8,9$, for $n=2$ at every $q\ge4$, and for $n\ge q$ at every $q\ge4$; it is **false** for $q\ge8$, $3\le n<q$: the semigroup $\langle4677,5681,5682,5737,5747\rangle\cup[52794,\infty)$ has $q=12$, $\rho=3330$, $n=5$, $W_0-\rho=-1347<-1340=\Phi_{12}(5)$ and $W=7\,798\,779>0$. The ordinary bound $W_0\ge\Phi_q(n)$ is also **false** for general $q\ge8$: the concentrated Bacher semigroups at $(q,n)=(18,10)$ and $(78,5)$ with $\rho=0$ have defects $-17\,700$ and $-3\,730$. A valid replacement is the corrected universal concentrated bound $W_0-\rho\ge\mathcal B_q(n):=\min_k(q-k)\bigl(n^2-\binom{n+k-1}{k}\bigr)\ge n^2-\binom{n+q-1}{q-1}$, proved for every concentrated semigroup at every depth $q\ge4$. Its general-profile analogue $W_0\ge\mathcal B_q(n)$ is proved for every $q\le10$, and at $q=11,12$ for $n\le6$; the top-layer case $p_{q-1}>0$ is proved analytically for $q=10,11,12$. The cases $q\ge11$ with $n\ge7$ are open. The native Lean search `lean/keylemma_search.lean` is exhaustive over all subsets $B\subseteq[1,m-1]$ for $m\le20$ (1,048,574 subsets, 41,380 concentrated configurations with $q\ge4$): 0 violations, 759 equality cases (631 with $n=2$; 127 at $q=4,n=3,|L|=13$; 1 at $q=5,n=3$). The minimum positive slack is 1, attained by $\langle m,m+1\rangle\cup[4m+6,\infty)$ with $q=5$, $\rho=m-6$, $n=2$, $|L|=15$.

## Scope

The series proves the depth-four bound for every profile (Paper 14), the refutation of Conjecture 4.3, the sharp concentrated depth-five bound, $W_0\ge0$ for $|P\cap L|=2$ at every depth, $W_0(S)\ge\Phi_q(n)$ for every profile at depths five, six, seven, eight and nine (and for every $q\ge6$ at $p_{q-1}=0$, $n\ge q+1$), the corrected universal concentrated bound $W_0-\rho\ge\mathcal B_q(n)$ at every depth, the general-profile band bound $W_0-\rho+nL_p\ge\mathcal B_q(n)$ at every depth, the corrected general-profile bound at depth nine ($1\le n\le8$) and at depth ten (every $n$), and at depths eleven and twelve for $n\le6$, for $p_{q-1}>0$ and for $n\ge q+1$; the strict profile-corrected bound for all $q\ge7$ and $2\le n\le q-1$; the strong-failure threshold $\rho_{\min}=1$; the top-heavy criterion; the depth-four concentrated $n=3$ classification; the sparse ranges $|L|\le17$, $4\le q\le40$ with $|L|\le3q-1$, and $q\ge12$ with $|L|\le2q+11$; the depth-four classification with three left primitives; the Region-B near-miss family; and top-heavy exclusion at $q=5$ ($|L|\ge21$) and $q=6$ ($|L|\ge27$) (Paper 15). The strong and ordinary $\Phi_q$ bounds at $q\ge8$, $3\le n<q$ are refuted by explicit Bacher semigroups. The remaining completion inequality $|L|W_0\ge(|L|-q)(n|L|-c)$ and Wilf's conjecture in general remain open.

## Repository layout

| Path | Content |
|---|---|
| `paper/` | the fifteen paper sources `wilf-*.tex`, plus `latexmkrc` (class files in `cls/`) |
| `pdf/` | PDFs of the fifteen papers (latest version of each) |
| `archive/` | the earlier combined paper source and PDF |
| `lean/` | native Lean 4 checks (no Mathlib): `hilbert.lean`, `general.lean`, `q5.lean`, `witness.lean`, `completion.lean`, `keylemma_search.lean` with their outputs |
| `lean-omm/` | 64 Lean 4 + Mathlib files from the Open Math Model workspace |
| `axiom-path.json`, `axiom-path.html` | the path from axioms to results to conjectures (the live counts are printed on the site; 556 nodes, 1,352 dependency links and 407 citation links at this writing; the HTML is a self-contained interactive app: search with suggestions and facet filters, result cards with five sort orders, a layered map plus four graph layouts with minimap, semantic zoom and neighbour focus, linked results and references, KaTeX statements, Lean links, and a debugger with grouped steps, breakpoints, run-to-breakpoint and a neighbourhood mini-graph) |
| `tools/` | `make_site.py` (builds `docs/index.html` with pre-rendered KaTeX), `update_site.sh` (syncs the axiom path, rebuilds the site and pushes), `vendor/katex.min.js` |
| `docs/` | GitHub Pages site: landing page, the interactive axiom path and the PDFs |
| `writing-style.md` | the writing habits of the papers in scope, followed in the abstracts and introductions |

Build the papers with

```bash
cd paper
latexmk -pdf -jobname=wilf-depth4-concentrated-v1 -outdir=build wilf-depth4-concentrated.tex
latexmk -pdf -jobname=wilf-depth4-examples-v1 -outdir=build wilf-depth4-examples.tex
latexmk -pdf -jobname=wilf-depth5-v1 -outdir=build wilf-depth5.tex
latexmk -pdf -jobname=wilf-n2-v1 -outdir=build wilf-n2.tex
latexmk -pdf -jobname=wilf-general-profiles-v2 -outdir=build wilf-general-profiles.tex
latexmk -pdf -jobname=wilf-corrected-concentrated-bound-v2 -outdir=build wilf-corrected-concentrated-bound.tex
latexmk -pdf -jobname=wilf-near-miss-truncation-v1 -outdir=build wilf-near-miss-truncation.tex
latexmk -pdf -jobname=wilf-corrected-general-profiles-v1 -outdir=build wilf-corrected-general-profiles.tex
latexmk -pdf -jobname=wilf-topheavy-sparse-v1 -outdir=build wilf-topheavy-sparse.tex
latexmk -pdf -jobname=wilf-depth4-regionb-v1 -outdir=build wilf-depth4-regionb.tex
latexmk -pdf -jobname=wilf-strict-band-sparse-v1 -outdir=build wilf-strict-band-sparse.tex
latexmk -pdf -jobname=wilf-depth10-threshold-v3 -outdir=build wilf-depth10-threshold.tex
latexmk -pdf -jobname=wilf-sparse-q40-v2 -outdir=build wilf-sparse-q40.tex
```

Run a Lean check with `cd lean && lean --run keylemma_search.lean` (same for `completion.lean`, `witness.lean`, `hilbert.lean`, `general.lean`, `q5.lean`). Rebuild the website with `python3 -I tools/make_site.py` or run `bash tools/update_site.sh` to sync the axiom path, rebuild and push.

## Contributors

See [CONTRIBUTORS.md](CONTRIBUTORS.md): Abderrahim Adrabi ([abderrahim-lectures](https://github.com/abderrahim-lectures)), Open Math Model (OMM) team 1337_M4th, and the DeepSeek and Kimi models used in the proof-search swarms.

## Citing this work

```bibtex
@misc{AdrabiBennisFahidWilf,
  author    = {Adrabi, Abderrahim and Bennis, Driss and Fahid, Brahim},
  title     = {Wilf's conjecture: corrected Ap\'ery bounds, near-miss structure and sparse ranges},
  publisher = {GitHub},
  year      = {2026},
  url       = {https://github.com/abderrahim-lectures/wilf-conjecture}
}
```
