# Wilf's conjecture at depths four and five: Apéry algebras, Eliahou–Fromentin Conjecture 4.2, and a sharp depth-five bound

Authors: Abderrahim Adrabi, Driss Bennis, Brahim Fahid.
Year: 2026.

Website: <https://abderrahim-lectures.github.io/wilf-conjecture/> · Interactive axiom path: <https://abderrahim-lectures.github.io/wilf-conjecture/axiom-path.html>

Supported by the Open Math Model (OMM) platform, team 1337_M4th.

## The series

The work is split into thirteen self-contained papers, each on one problem:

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
| The corrected general-profile bound at depth ten and the strong-failure threshold | [`paper/wilf-depth10-threshold.tex`](paper/wilf-depth10-threshold.tex) | [`pdf/wilf-depth10-threshold-v3.pdf`](pdf/wilf-depth10-threshold-v3.pdf) |
| Sparse ranges in Wilf's conjecture up to depth forty and the limit of the matching relaxation | [`paper/wilf-sparse-q40.tex`](paper/wilf-sparse-q40.tex) | [`pdf/wilf-sparse-q40-v2.pdf`](pdf/wilf-sparse-q40-v2.pdf) |

The earlier combined account is kept in [`archive/wilf-conjecture.tex`](archive/wilf-conjecture.tex) with [`archive/wilf-conjecture-v2.pdf`](archive/wilf-conjecture-v2.pdf).

## The idea

A numerical semigroup $S$ is an additive submonoid of $\mathbb N$ with finite complement. Let $m$ be its multiplicity, $c$ its conductor, $P$ its primitive elements, $e=|P|$, $L=S\cap[0,c)$ and $n=|L|$. Wilf's conjecture asks whether $W(S)=e\,n-c\ge0$.

Following Eliahou, write $q=\lceil c/m\rceil$ for the depth, $\rho=qm-c$, $D=S^*+S^*$ and $W_0(S)=n|L|-q|D\cap[c,c+m)|+\rho$. Then $W(S)=W_0(S)+|P_q|(|L|-q)$. Eliahou and Fromentin conjecture $W_0\ge-\binom n3$ at depth $q=4$ (Conjecture 4.2).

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

**Paper 12** proves the corrected general-profile bound at depth ten: $W_0(S)\ge\mathcal B_{10}(n)$ for every numerical semigroup of depth $10$ and every $n\ge1$, using exact dual certificates for the base profiles with $p_9=0$, a recalled large-$n$ bound and an analytic top-layer theorem for $q\in\{10,11,12\}$. It proves the top-layer theorem through a deletion identity and bounds on the change of $W_0$. It also determines the global strong-failure threshold: the minimum of $\rho$ over semigroups with $W_0(S)\ge\Phi_q(n)>W_0(S)-\rho(S)$ is $1$, reached by an explicit concentrated depth-25 semigroup with $n=8$ and $W_0(S)=\Phi_{25}(8)$. A second exact certificate package audits $3\le n\le8$ in $359\,856$ profile-cell cases with minimum exact margin $25/2$. It proves at depths $11$ and $12$ that $W_0(S)\ge\mathcal B_q(n)$ for every profile with $n\le6$, every profile with $n\ge q+1$ and every profile with $p_{q-1}>0$, using exact dual certificates for every non-concentrated profile with $p_{q-1}=0$ and $3\le n\le6$ ($378\,224$ profile-cell cases).

**Paper 13** extends the sparse range to depth forty: every numerical semigroup with $4\le q\le40$ and $|L|\le3q-1$ satisfies $W(S)\ge0$. For $26\le q\le40$ the proof enumerates the 29,959 partitions where the value-level matching bound fails and applies a residue-aware cycle bound on the two-cycles of the involution $j\mapsto i+j\bmod m$. At depth 26 the matching bound fails only at $(\Delta,m)=(48,20)$ and $(51,21)$. It shows that the value-level relaxation fails for every $q\ge26$ through two explicit infinite families, and proves two analytic exclusions for all $q\ge26$: one when a unique deficit is at least $(q-1)/2$, and one when at least two deficits are at least $(q-1)/2$ and the dominance inequality $a_2<q-2A-2$ holds.
## The key lemma toward Wilf's conjecture

Put $\Phi_q(n)=-\binom n3-\sum_{r=4}^{q-1}\binom{n+r-2}{r}$. The Key Lemma is: for every $q\ge4$ and every numerical semigroup $S$ with $q(S)=q$ and concentrated profile $(n,0,\dots,0)$,
$$W_0(S)-\rho(S)\ge\Phi_q(n).$$
The unshifted bound $W_0\ge\Phi_q(n)$ (all profiles) is proved for $q=4$, $q=5$, $q=6$, $q=7$ and $q=8$, and for every $q\ge6$ with $n\ge q+1$ (top-layer and truncation reductions and the Boolean truncation defect). The strong concentrated form $W_0-\rho\ge\Phi_q(n)$ is proved for $q=4,5,6,7,8,9$, for $n=2$ at every $q\ge4$, and for $n\ge q$ at every $q\ge4$; it is **false** for $q\ge8$, $3\le n<q$: the semigroup $\langle4677,5681,5682,5737,5747\rangle\cup[52794,\infty)$ has $q=12$, $\rho=3330$, $n=5$, $W_0-\rho=-1347<-1340=\Phi_{12}(5)$ and $W=7\,798\,779>0$. The ordinary bound $W_0\ge\Phi_q(n)$ is also **false** for general $q\ge8$: the concentrated Bacher semigroups at $(q,n)=(18,10)$ and $(78,5)$ with $\rho=0$ have defects $-17\,700$ and $-3\,730$. A valid replacement is the corrected universal concentrated bound $W_0-\rho\ge\mathcal B_q(n):=\min_k(q-k)\bigl(n^2-\binom{n+k-1}{k}\bigr)\ge n^2-\binom{n+q-1}{q-1}$, proved for every concentrated semigroup at every depth $q\ge4$; its general-profile analogue for $q\ge9$ with $3\le n\le q$ is open. The native Lean search `lean/keylemma_search.lean` is exhaustive over all subsets $B\subseteq[1,m-1]$ for $m\le20$ (1,048,574 subsets, 41,380 concentrated configurations with $q\ge4$): 0 violations, 759 equality cases (631 with $n=2$; 127 at $q=4,n=3,|L|=13$; 1 at $q=5,n=3$). The minimum positive slack is 1, attained by $\langle m,m+1\rangle\cup[4m+6,\infty)$ with $q=5$, $\rho=m-6$, $n=2$, $|L|=15$.

## Scope

The series proves the concentrated depth-four bound, the refutation of Conjecture 4.3, the sharp concentrated depth-five bound, $W_0\ge0$ for $|P\cap L|=2$ at every depth, $W_0(S)\ge\Phi_q(n)$ for every profile at depths five, six, seven and eight (and for every $q\ge6$ at $p_{q-1}=0$, $n\ge q+1$), the corrected universal concentrated bound $W_0-\rho\ge\mathcal B_q(n)$ at every depth, and the general-profile band bound $W_0-\rho+nL_p\ge\mathcal B_q(n)$ at every depth with the depth-nine corrected bound for $1\le n\le8$, and the top-heavy criterion, the depth-four concentrated $n=3$ classification, the sparse range $4\le q\le25$, $|L|\le3q-1$, the depth-four classification with three left primitives, the Region-B near-miss family, the strict profile-corrected band bound, the extended sparse range $q\ge12$, $|L|\le2q+11$, the depth-ten corrected bound, the strong-failure threshold $\rho_{\min}=1$, and the sparse range $4\le q\le40$, $|L|\le3q-1$. The strong and ordinary $\Phi_q$ bounds at $q\ge8$, $3\le n<q$ are refuted by explicit Bacher semigroups. The general-profile bounds at depth four, the corrected general-profile bound for $q\ge9$, the improved sparse ranges and the remaining completion inequality $|L|W_0\ge(|L|-q)(n|L|-c)$ are recorded in the project ledger. Wilf's conjecture in general remains open.

## Repository layout

| Path | Content |
|---|---|
| `paper/wilf-depth4-concentrated.tex` | Paper 1 source |
| `paper/wilf-depth4-examples.tex` | Paper 2 source |
| `paper/wilf-depth5.tex` | Paper 3 source |
| `paper/wilf-n2.tex` | Paper 4 source |
| `paper/wilf-general-profiles.tex` | Paper 5 source |
| `paper/wilf-corrected-concentrated-bound.tex` | Paper 6 source |
| `paper/wilf-near-miss-truncation.tex` | Paper 7 source |
| `paper/latexmkrc` | latexmk setup (class files in `cls/`) |
| `pdf/` | PDFs of the seven papers |
| `archive/` | the earlier combined paper source and PDF |
| `lean/` | native Lean 4 checks (no Mathlib): `hilbert.lean`, `general.lean`, `q5.lean`, `witness.lean`, `completion.lean`, `keylemma_search.lean` with their outputs |
| `lean-omm/` | 64 Lean 4 + Mathlib files from the Open Math Model workspace (Q4Bands, Q5Bands, Section5, GeneralQ4, Depth5General, NSBridge, Prop45, LocalLYM, HilbertBand, LevelAdditivity, N2Semigroup, KeyLemmaRangeWitness, ...) |
| `axiom-path.json`, `axiom-path.html` | the path from axioms to results to conjectures (469 nodes, 1,114 dependency links and 327 citation links; the HTML is a self-contained interactive app: search with suggestions and facet filters, result cards with five sort orders, a layered map plus four graph layouts with minimap, semantic zoom and neighbour focus, linked results and references, KaTeX statements, Lean links, and a debugger with grouped steps, breakpoints, run-to-breakpoint and a neighbourhood mini-graph) |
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
```

Run a Lean check with `cd lean && lean --run keylemma_search.lean` (same for `completion.lean`, `witness.lean`, `hilbert.lean`, `general.lean`, `q5.lean`).

## Contributors

See [CONTRIBUTORS.md](CONTRIBUTORS.md): Abderrahim Adrabi ([abderrahim-lectures](https://github.com/abderrahim-lectures)), Open Math Model (OMM) team 1337_M4th, and the DeepSeek and Kimi models used in the proof-search swarms.

## Citing this work

```bibtex
@misc{AdrabiBennisFahidWilfDepthFour,
  author    = {Adrabi, Abderrahim and Bennis, Driss and Fahid, Brahim},
  title     = {Wilf's conjecture at depths four and five: Apéry algebras, Eliahou--Fromentin Conjecture 4.2, and a sharp depth-five bound},
  publisher = {GitHub},
  year      = {2026},
  url       = {https://github.com/abderrahim-lectures/wilf-conjecture}
}
```
