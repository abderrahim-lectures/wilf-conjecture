#!/usr/bin/env python3
"""Build docs/index.html for the wilf-conjecture GitHub Pages site (pre-rendered KaTeX).

Run from anywhere: python3 -I tools/make_site.py
The repo root is the parent of tools/. KaTeX JS is vendored in tools/vendor/katex.min.js.
"""
import html
import json
import re
import subprocess
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
KATEX_JS = REPO / "tools" / "vendor" / "katex.min.js"

TITLE = "Wilf's conjecture: corrected Apéry bounds, near-miss structure and sparse ranges"

PAPERS = [
    ("wilf-depth4-concentrated", "Paper 1", "Depth-four bound · concentrated profiles",
     "At depth four, if all primitives below the conductor lie in the first level, the Eliahou number satisfies $W_0-\\rho\\ge-\\binom{k}{3}$ for profile $(k,0,0)$; this proves Eliahou–Fromentin Conjecture 4.2 in that case."),
    ("wilf-depth4-examples", "Paper 2", "Depth-four counterexamples · Conjecture 4.3 refuted",
     "Depth-four semigroups can have negative Eliahou number, and Eliahou–Fromentin Conjecture 4.3 is false: for every $m\\ge10$, $\\langle m,m+2,m+3\\rangle\\cup[3m+2,\\infty)$ has $W_0-\\rho=-3$."),
    ("wilf-depth5", "Paper 3", "Depth five · sharp concentrated bound",
     "At depth five the sharp bound $W_0-\\rho\\ge\\Phi_5(n)$ holds for concentrated profiles and has a clean equality case; the naive depth-five analogue fails."),
    ("wilf-n2", "Paper 4", "Wilf's conjecture for two left primitives",
     "If $|P\\cap L|=2$, then $W_0\\ge0$ at every depth, so $W\\ge0$: there are no near-misses with two left primitives."),
    ("wilf-general-profiles", "Paper 5", "General-profile bounds · depths five, six and seven",
     "For every profile, $W_0\\ge\\Phi_q(n)$ at depths $5$, $6$ and $7$; the proof uses truncation, Macaulay bands and exact dual certificates."),
    ("wilf-corrected-concentrated-bound", "Paper 6", "Depth eight · corrected concentrated bound at every depth",
     "Every depth-eight semigroup satisfies $W_0\\ge\\Phi_8(n)$; the concentrated $\\Phi_q$ bound fails from depth eight on, and the corrected universal concentrated bound $W_0-\\rho\\ge B_q(n)$ holds at every depth."),
    ("wilf-near-miss-truncation", "Paper 7", "Near-miss structure · truncation, top-heavy, Gap-J",
     "Exact formulas for how $W_0$ and $W$ change under conductor truncation; every minimal-depth counterexample is top-heavy; the Gap-J principle."),
    ("wilf-corrected-general-profiles", "Paper 8", "Corrected general-profile bounds · band bound and sharpness",
     "The band bound $W_0-\\rho+nL_p\\ge B_q(n)$ for all profiles and all $q\\ge4$, its sharpness criterion, and the depth-nine corrected bound."),
    ("wilf-topheavy-sparse", "Paper 9", "Top-heavy near-misses and sparse ranges",
     "An exact interval criterion for the top-layer count $p_q$; the depth-four $n=3$ classification; Region-B and mixed-$B_3$ near-miss families; $W\\ge0$ for $4\\le q\\le25$ and $|L|\\le3q-1$."),
    ("wilf-depth4-regionb", "Paper 10", "Depth-four classification and Region-B near-misses",
     "Completes the depth-four classification with three left primitives; clean regions for $K=3,4,5$; an infinite Region-B near-miss family for every $K\\ge7$."),
    ("wilf-strict-band-sparse", "Paper 11", "Strict band bound and extended sparse ranges",
     "The strict profile-corrected bound $W_0-\\rho+nL_p\\ge B_q(n)+1$ for $q\\le150$ (later extended to all $q\\ge7$); $W\\ge0$ for $q\\ge12$ and $|L|\\le2q+11$."),
    ("wilf-depth10-threshold", "Paper 12", "Corrected bound at depth ten and the strong-failure threshold",
     "The corrected general-profile bound $W_0\\ge B_{10}(n)$ at depth ten for every $n$; at depths 11 and 12 it is proved for $n\\le6$, for $p_{q-1}>0$ and for $n\\ge q+1$; the strong-failure threshold is $\\rho_{\\min}=1$, reached at $(q,n)=(25,8)$."),
    ("wilf-sparse-q40", "Paper 13", "Sparse ranges up to depth forty and the relaxation limit",
     "Every numerical semigroup with $4\\le q\\le40$ and $|L|\\le3q-1$ satisfies $W\\ge0$; the value-level matching relaxation fails for every $q\\ge26$."),
]

DEFS = [
    (r"$S$", r"numerical semigroup: $0\in S\subseteq\mathbb N$, closed under addition, with $\mathbb N\setminus S$ finite"),
    (r"$m$", r"multiplicity: $m=\min(S\setminus\{0\})$"),
    (r"$F$, $c$, $g$", r"Frobenius number $F=\max(\mathbb N\setminus S)$; conductor $c=F+1$ (least $c$ with $c+\mathbb N\subseteq S$); genus $g=|\mathbb N\setminus S|=c-|L|$"),
    (r"$L$, $|L|$", r"left elements $L=S\cap[0,c)$; $|L|=c-g$ is their number"),
    (r"$P$, $e$", r"primitive (minimal generating) elements $P=\{s\in S\setminus\{0\}:s\notin S+S\}$; embedding dimension $e=|P|$"),
    (r"$n$", r"number of primitives below the conductor: $n=|P\cap L|$"),
    (r"$q$, $\rho$", r"depth $q=\lceil c/m\rceil$; remainder $\rho=qm-c\in[0,m-1]$, so $c=qm-\rho$"),
    (r"$I_j$", r"levels $I_j=[jm-\rho,(j+1)m-\rho)$ for $0\le j\le q$"),
    (r"$p_j$, $p_q$", r"profile entries $p_j=|P\cap I_j|$ for $1\le j\le q-1$, with $\sum_{j=1}^{q-1}p_j=n$; top-layer count $p_q=|P\cap I_q|$; $e=n+p_q$"),
    (r"$X$, $\alpha_j$", r"Apéry set $X=\operatorname{Ap}(S,m)=\{w_0=0<w_1<\dots<w_{m-1}\}$ with $w_i\equiv i\pmod m$; $\alpha_j=|X\cap I_j|$ for $j\le q-1$ and $\alpha_q=|(X\cap I_q)\setminus P|$"),
    (r"$d_q$", r"$d_q=\sum_{i=0}^q\alpha_i=m-p_q$"),
    (r"$L_p$", r"profile weight $L_p=\sum_{j=1}^{q-1}(j-1)p_j$"),
    (r"$W$", r"Wilf number $W(S)=e|L|-c$; Wilf's conjecture is $W(S)\ge0$ for every $S$"),
    (r"$W_0$", r"Eliahou number $W_0(S)=n|L|-q\,d_q+\rho$"),
    (r"identities", r"$W=W_0+p_q(|L|-q)=p_q|L|-(c-n|L|)$ and $qW=|L|W_0-(|L|-q)(n|L|-c)$"),
    (r"concentrated", r"profile $(n,0,\dots,0)$: $P\cap L\subseteq I_1$; otherwise the profile is general"),
    (r"$\Phi_q(n)$", r"$\Phi_q(n)=n^2-\binom{n+q-2}{q-1}$"),
    (r"$B_q(n)$", r"$B_q(n)=\min_{1\le k\le q}(q-k)\bigl(n^2-\binom{n+k-1}{k}\bigr)$"),
    (r"$C_q(n)$", r"$C_q(n)=n^2-\binom{n+q-1}{q-1}$"),
]

IDEA = r"""A **numerical semigroup** is a set $S\subseteq\mathbb N$ that contains $0$, is closed under addition, and has finite complement in $\mathbb N$. Its **multiplicity** is $m=\min(S\setminus\{0\})$. Its **gaps** are the elements of $\mathbb N\setminus S$; their number is the **genus** $g$, the largest gap is the **Frobenius number** $F$, and the **conductor** is $c=F+1$. The **left elements** are $L=S\cap[0,c)$, with $|L|=c-g$. The **primitive elements** (minimal generators) are the elements of $P=\{s\in S\setminus\{0\}:s\notin S+S\}$; their number $e=|P|$ is the **embedding dimension**. Put $n=|P\cap L|$.

**Wilf's conjecture (1978)** asks whether $W(S):=e\,|L|-c\ge0$ for every numerical semigroup $S$.

Following Eliahou, put $q=\lceil c/m\rceil$ (**depth**) and $\rho=qm-c\in[0,m-1]$. The **levels** are $I_j=[jm-\rho,(j+1)m-\rho)$ for $0\le j\le q$. The **profile** is $p_j=|P\cap I_j|$ for $1\le j\le q-1$, with $\sum_{j=1}^{q-1}p_j=n$, and $p_q=|P\cap I_q|$ is the top-layer count; then $e=n+p_q$. The **Apéry set** is $X=\operatorname{Ap}(S,m)=\{w_0=0<w_1<\dots<w_{m-1}\}$ with $w_i\equiv i\pmod m$; put $\alpha_j=|X\cap I_j|$ for $j\le q-1$, $\alpha_q=|(X\cap I_q)\setminus P|$ and $d_q=\sum_{i=0}^q\alpha_i=m-p_q$. The **Eliahou number** is $W_0(S)=n|L|-q\,d_q+\rho$. The exact identities are
$$W(S)=W_0(S)+p_q(|L|-q)=p_q|L|-(c-n|L|),\qquad qW(S)=|L|W_0(S)-(|L|-q)(n|L|-c).$$"""

KEYLEMMA = r"""Put $\Phi_q(n)=n^2-\binom{n+q-2}{q-1}$, $B_q(n)=\min_{1\le k\le q}(q-k)\bigl(n^2-\binom{n+k-1}{k}\bigr)$ and $C_q(n)=n^2-\binom{n+q-1}{q-1}$. The **Key Lemma** of the programme is $W_0(S)-\rho(S)\ge\Phi_q(n)$ for concentrated profiles, and its unshifted companion is $W_0(S)\ge\Phi_q(n)$ for all profiles."""

SIMPLE_PROVED = [
    r"**Depths four to nine, every profile:** every numerical semigroup of depth $q\le9$ satisfies $W_0\ge\Phi_q(n)$ (depth 4: concentrated profiles in Paper 1, all profiles in the project record; depths 5 to 8: Papers 5 and 6; depth 9: the project record with 150,656 exact dual certificates).",
    r"**Depth ten, every profile:** every depth-ten semigroup satisfies the corrected bound $W_0\ge B_{10}(n)$ for every $n$ (Paper 12 and the project record, 720,216 exact dual certificates: 359,856 for $n\le8$ and 360,360 for $n=9$). At depths eleven and twelve the same method gives $W_0\ge B_q(n)$ for $n\le6$, for $p_{q-1}>0$ and for $n\ge q+1$.",
    r"**Corrected bounds at every depth:** the concentrated bound $W_0-\rho\ge B_q(n)$ holds for every $q\ge4$ (Paper 6), and the general-profile band bound $W_0-\rho+nL_p\ge B_q(n)$ holds for every profile and every $q\ge4$ (Paper 8).",
    r"**Sharpness:** for every $q\ge7$ and $2\le n\le q-1$, the profile-corrected bound is never attained: $W_0-\rho+nL_p\ge B_q(n)+1$ (Paper 11 for $q\le150$; all $q\ge7$ in the project record).",
    r"**Strong-failure threshold:** the smallest $\rho$ for which $W_0\ge\Phi_q(n)>W_0-\rho$ is $\rho_{\min}=1$, reached at $(q,n)=(25,8)$; the literal minimum over all strong failures is $0$ (Bacher semigroups).",
    r"**Wilf's conjecture in sparse ranges:** $W\ge0$ for $|L|\le17$, for $4\le q\le40$ with $|L|\le3q-1$, and for $q\ge12$ with $|L|\le2q+11$.",
    r"**Two left primitives:** if $|P\cap L|=2$, then $W_0\ge0$ at every depth, so $W\ge0$ (Paper 4).",
    r"**Near-miss structure:** every minimal-depth counterexample is top-heavy ($\alpha_q\ge1$); conductor truncation gives exact identities for the change in $W_0$ and $W$; top-heavy exclusion holds at $q=5$ for $|L|\ge21$ and at $q=6$ for $|L|\ge27$.",
    r"**Depth-four classification:** all profiles with $n=3$ are classified for every multiplicity; Eliahou–Fromentin Conjecture 4.2 is proved for concentrated profiles (Paper 1) and for all profiles (project record).",
]

SIMPLE_REFUTED = [
    r"**Eliahou–Fromentin Conjecture 4.3 is false:** for every $m\ge10$, the semigroup $\langle m,m+2,m+3\rangle\cup[3m+2,\infty)$ has $W_0-\rho=-3$ (Paper 2).",
    r"**The strong concentrated form $W_0-\rho\ge\Phi_q(n)$ is false:** it fails at $(12,5)$ with $\rho=3330$, at $(14,4)$ with $\rho=913$, and at $(20,3)$ with $\rho=278$. All these semigroups still satisfy Wilf's inequality.",
    r"**The ordinary bound $W_0\ge\Phi_q(n)$ is false:** concentrated Bacher semigroups with $\rho=0$ fail it at $(18,10)$ and $(78,5)$.",
    r"**The naive $B_3$ pattern at depth four is false** at $K=4$ and $K=5$, and for every $K\ge7$ through the Region-B near-miss family (Papers 9 and 10).",
    r"**The value-level matching relaxation cannot pass depth 25:** it fails at $(q,48,20)$ and $(q,51,21)$ for every $q\ge26$ (Paper 13).",
    r"**The earlier $p_q=1$ argument using Eliahou's $e\ge m/3$ is withdrawn as stated;** a counterexample satisfies $e<m/3$.",
]

SIMPLE_OPEN = [
    r"**Wilf's conjecture itself:** no proof and no counterexample. The single missing node of the axiom path is the completion inequality $|L|W_0\ge(|L|-q)(n|L|-c)$ when $n|L|<c$ and $n\ge5$.",
    r"**Corrected general-profile bound for $q\ge11$:** open at $q=11,12$ for $7\le n\le q$ with $p_{q-1}=0$, and for $q\ge13$.",
    r"**Sharp profile-dependent constant and realisability:** the sharp constant for general profiles at $q\ge10$, the residual type-I signatures at $q=4$, $n\ge7$, and 3 unrealised $q=9$ residual cells.",
    r"**General top-heavy exclusion:** the $q=5$, $|L|=21$ and $q=6$, $|L|=27$ frontiers, and clean allocations with $K\ge4$, $r\ge3$.",
    r"**Sparse boundary:** the case $|L|=2q+12$, and the dominance-failing case for $q\ge41$.",
]

PROVED = [
    r"**Depth four:** the concentrated bound $W_0-\rho\ge-\binom k3$ for every profile $(k,0,0)$ (Paper 1); the refutation of Eliahou–Fromentin Conjecture 4.3 (Paper 2); the complete depth-four classification with three left primitives (Paper 10).",
    r"**Depth five:** the sharp bound $W_0-\rho\ge\Phi_5(n)$ for concentrated profiles, with its equality case (Paper 3), and $W_0\ge\Phi_5(n)$ for every profile (Paper 5).",
    r"**Two left primitives:** $W_0\ge0$ for $n=2$ at every depth, hence $W\ge0$ (Paper 4).",
    r"**All profiles at depths 6, 7, 8 and 9:** $W_0(S)\ge\Phi_q(n)$ for every semigroup of depth $q\in\{6,7,8\}$ (Papers 5 and 6; depth 8 by 123,264 exact rational LP and carry certificates checked by three independent packages); depth $9$ by 150,656 exact dual certificates (project record).",
    r"**Corrected universal concentrated bound:** $W_0-\rho\ge B_q(n)$ for every concentrated semigroup of depth $q\ge4$ (Paper 6), and the general-profile band bound $W_0-\rho+nL_p\ge B_q(n)$ for all profiles and all $q\ge4$ (Paper 8).",
    r"**Corrected general-profile bound:** $W_0\ge B_{10}(n)$ at depth ten for every $n$ (Paper 12 and project record: 720,216 exact dual certificates); at $q=11,12$ for $n\le6$ (378,224 certificates), for $p_{q-1}>0$ and for $n\ge q+1$ (Paper 12, v3); sharpness: $B_q(n)=\Phi_q(n)$ exactly when $q\le6$, $n=1$ or $n\ge q$, and $W_0-\rho+nL_p\ge B_q(n)+1$ for every $q\ge7$, $2\le n\le q-1$ (Paper 11; all $q\ge7$ in the project record).",
    r"**Strong-failure threshold:** $\rho_{\min}=1$, reached at $(q,n)=(25,8)$ (Paper 12 and project record); the literal minimum is $0$ (Bacher).",
    r"**Sparse ranges and global structure:** Wilf's conjecture for $|L|\le17$; $W\ge0$ for $4\le q\le40$ with $|L|\le3q-1$ (Paper 13) and for $q\ge12$ with $|L|\le2q+11$ (Paper 11); exact transformation laws for conductor truncation, gluing, dilation, semigroup-tree extension and the shifted family; top-heavy exclusion at $q=5$ ($|L|\ge21$) and $q=6$ ($|L|\ge27$).",
]

OPEN = [
    r"**Wilf's conjecture in general.** No counterexample is known. The single missing node of the axiom path is the completion inequality $|L|W_0\ge(|L|-q)(n|L|-c)$ for $n|L|<c$ and $n\ge5$.",
    r"**Corrected general-profile bound for $q\ge11$:** open at $q=11,12$ for $7\le n\le q$ with $p_{q-1}=0$, and for $q\ge13$.",
    r"**Sharpness and realisability:** the sharp profile-dependent constant for general profiles at $q\ge10$; residual type-I signatures at $q=4$, $n\ge7$; 3 unrealised $q=9$ residual cells; the support-$\{1,2\}$ conjecture.",
    r"**Top-heavy exclusion in general:** the $q=5$ ($|L|=21$) and $q=6$ ($|L|=27$) frontiers; clean allocations with $K\ge4$, $r\ge3$; the formal type-II signature at $q=5$.",
    r"**Sparse boundary:** $|L|=2q+12$ and the dominance-failing case for $q\ge41$; **Lean formalization** of the LP semantics and the analytic band/Macaulay layer.",
]

REFS = r"""The strong concentrated form $W_0-\rho\ge\Phi_q(n)$ fails at $(q,n)=(12,5)$, $(14,4)$ and $(20,3)$; the ordinary form fails at the Bacher semigroups $(18,10)$ and $(78,5)$ with $\rho=0$."""

QNOTE = r"At every depth $q\ge4$: the corrected concentrated bound $W_0-\rho\ge B_q(n)$ (Paper 6) and the general-profile band bound $W_0-\rho+nL_p\ge B_q(n)$ (Paper 8) hold. The strict form $W_0-\rho+nL_p\ge B_q(n)+1$ holds for every $q\ge7$ and $2\le n\le q-1$."

PROGRESS_ROWS = [
    ("4", "yes — EF 4.2", "yes", "Concentrated profiles in Paper 1; all profiles in the project record."),
    ("5", "yes — Paper 5", "yes", "Sharp concentrated bound in Paper 3."),
    ("6–7", "yes — Paper 5", "yes", "Exact dual certificates for the small profiles."),
    ("8", "yes — Paper 6", "yes", "123,264 profile-cell cases, three independent packages."),
    ("9", "yes — record", "yes", "$\\Phi_9$ for all profiles by 150,656 duals; $B_9$ in Paper 8."),
    ("10", "for $n\\ge10$", "yes — Paper 12", "720,216 dual certificates; analytic top layer."),
    ("11–12", "open", "for $n\\le6$, $p_{q-1}>0$, $n\\ge q+1$", "378,224 certificates; top layer $p_{q-1}>0$ analytic."),
    ("$\\ge13$", "open in general", "concentrated yes; general open", "Concentrated bound all $q$ (Paper 6); band bound all $q$ (Paper 8)."),
]

RANGES = [
    (r"$|L|\le17$", r"$W\ge0$", r"this series"),
    (r"$4\le q\le40$ and $|L|\le3q-1$", r"$W\ge0$", r"Paper 13"),
    (r"$q\ge12$ and $|L|\le2q+11$", r"$W\ge0$", r"Paper 11"),
    (r"$n=|P\cap L|\le4$", r"$W\ge0$", r"Svoray 2026"),
    (r"$e\ge m/3$", r"$W\ge0$", r"Eliahou 2020"),
    (r"genus $g\le100$", r"$W\ge0$", r"Delgado–Eliahou–Fromentin 2025"),
    (r"multiplicity $m\le18$", r"$W\ge0$", r"Bruns–García-Sánchez–O'Neill–Wilburne 2020"),
    (r"$|L|\le12$", r"$W\ge0$", r"Eliahou–Marín-Aragón 2021"),
]

MILESTONES = [
    r"**December 19–20, 2026.** Depth four: Eliahou–Fromentin Conjecture 4.2 for concentrated profiles, and Conjecture 4.3 refuted (Papers 1 and 2).",
    r"**December 20, 2026.** Depth five sharp bound; the $n=2$ theorem; depths five to seven for all profiles; depth eight for all profiles (123,264 exact certificates); the corrected concentrated bound $B_q(n)$ for all depths; the band bound and its sharpness; top-heavy near-misses and the sparse range $4\le q\le25$, $|L|\le3q-1$; the depth-four classification and the Region-B family; the strict band bound and the sparse range $q\ge12$, $|L|\le2q+11$.",
    r"**December 21, 2026.** Depth ten: $W_0\ge B_{10}(n)$ for every $n$ (720,216 dual certificates: 359,856 for $n\le8$ and 360,360 for $n=9$); $q=11,12$ for $n\le6$ (378,224 certificates); strict non-attainment $W_0-\rho+nL_p\ge B_q(n)+1$ for all $q\ge7$; strong-failure threshold $\rho_{\min}=1$ at $(25,8)$; top-heavy exclusion at $q=5$ ($|L|\ge21$) and $q=6$ ($|L|\ge27$); the sparse range $4\le q\le40$, $|L|\le3q-1$; the axiom path passes 550 nodes.",
]

CONJECTURES = [
    (r"**Wilf's conjecture:** $W(S)=e|L|-c\ge0$ for every numerical semigroup $S$.", r"H. S. Wilf, 1978", "open",
     r"Thirteen papers: bounds through depth $10$, sparse ranges $4\le q\le40$ with $|L|\le3q-1$ and $|L|\le17$, refutations of stronger bounds, and an axiom path with one missing node (the completion inequality)."),
    (r"**Eliahou–Fromentin Conjecture 4.2:** at depth $q=4$, $W_0(S)\ge-\binom n3$ for every profile.", r"S. Eliahou and J. Fromentin, 2019", "proved",
     r"Concentrated profiles in Paper 1; all profiles in the project record (`general-q4-complete.md`); the depth-four classification is in Paper 10."),
    (r"**Eliahou–Fromentin Conjecture 4.3:** the description of the semigroups where the minimum of $W_0-\rho$ is attained.", r"S. Eliahou and J. Fromentin, 2019", "refuted",
     r"Paper 2: for every $m\ge10$, $\langle m,m+2,m+3\rangle\cup[3m+2,\infty)$ has $W_0-\rho=-3$."),
    (r"**Eliahou's problem:** characterise the numerical semigroups with negative Eliahou number $W_0$.", r"S. Eliahou, 2018", "partial",
     r"Depth-four classification and near-miss families (Papers 1, 2, 9, 10); corrected universal bounds at every depth; the general characterisation is open."),
    (r"**Moscariello–Sammartano equality question:** if $W(S)=0$, is $e=2$, or $e=m$ with the other generators the block $km+1,\dots,km+m-1$?", r"A. Moscariello and A. Sammartano, 2015", "open",
     r"The equality case of the depth-five concentrated bound is classified (Paper 3); the general question is open."),
    (r"**Zhai's question:** the possible limits of $L/c$ for a fixed embedding dimension.", r"A. Zhai", "partial (literature)",
     r"Outside this series: Svoray 2026 gives the limits for $e=3$; Tanaka 2026 reports a strict asymptotic gap and a refutation of Zhai's equality question."),
    (r"**Fixed-multiplicity problem:** determine the multiplicities $m$ for which every numerical semigroup of multiplicity $m$ satisfies Wilf's conjecture.", r"Bruns–García-Sánchez–O'Neill–Wilburne, 2020", r"proved for $m\le18$",
     r"Complementary direction: the series works by depth $q$ rather than multiplicity $m$."),
]

LITERATURE = [
    (r"S. Eliahou, *A graph-theoretic approach to Wilf's conjecture*, Electron. J. Combin. 27 (2020), #P2.15.", r"A graph on the Apéry set proves Wilf's inequality when $|P|\ge m/3$.", ""),
    (r"S. Eliahou, *Wilf's conjecture and Macaulay's theorem*, J. Eur. Math. Soc. 20 (2018) 2105–2129.", r"Uses Macaulay's theorem on Hilbert functions of graded algebras; source of the condensed Macaulay tool.", "https://arxiv.org/abs/1703.01761"),
    (r"W. Bruns, P. García-Sánchez, C. O'Neill, D. Wilburne, *Wilf's conjecture in fixed multiplicity*, Internat. J. Algebra Comput. 30 (2020).", r"Polyhedral cones and a combinatorial Wilf game on the Apéry poset; proves Wilf for multiplicity $m\le18$.", "https://arxiv.org/abs/1903.04342"),
    (r"Y. Svoray, *A proof of Wilf's conjecture and its equality case for (almost) every numerical semigroup* (2026).", r"Reduces Wilf's conjecture to a finite computation; proves $e=4$ and $n\le4$.", ""),
    (r"S. Schub, *Wilf's inequality at small ordinarization number* (2026), DOI 10.5281/zenodo.24663411.", r"With the ordinarization number $r$, a counterexample has $g<(r+4)^2$; verified for all genera with $r\le12$; a family has $g/r^2\to1/2$.", ""),
    (r"M. F. Marashdeh, *An upper bound for the type of a numerical semigroup, and a reduction of Wilf's conjecture* (2026).", r"Bounds the type $t$; gives $g\le e-1+t(n-1)$ and a reduction without $c$ and $n$.", "https://arxiv.org/abs/2608.12531"),
    (r"M. Delgado, S. Eliahou, J. Fromentin, *A verification of Wilf's conjecture up to genus 100* (2025).", r"Computer verification up to genus 100 (and 120 when $m$ divides $c$), using $e\ge m/3$ and tree trimming.", "https://arxiv.org/abs/2310.07742"),
    (r"M. Delgado, N. Kumar, C. Marion, *On counting numerical semigroups by maximum primitive and Wilf's conjecture* (2025/2026).", r"A lower bound $|S\cap(m,2m)|\ge\sqrt{2m}$ implies Wilf's conjecture.", "https://arxiv.org/abs/2501.04417"),
    (r"C. Cisto, *On some numerical semigroup transforms* (2022).", r"A transform $A(S)=(S\cup\{h\})\setminus\{m(S)\}$ keeps $F$, $g$ and $|L|$ and changes only the embedding dimension.", "https://arxiv.org/abs/2209.05803"),
    (r"S. Singh, H. Srinivasan, *Wilf inequality is preserved under gluing of semigroups* (2023/2025).", r"A gluing of two Wilf semigroups is Wilf.", "https://arxiv.org/abs/2306.09876"),
    (r"M. Delgado, *Conjecture of Wilf: a survey* (2020).", r"Survey of the known cases and of the Eliahou number.", "https://arxiv.org/abs/1902.03461"),
]

BIBTEX = """@misc{AdrabiBennisFahidWilf,
  author    = {Adrabi, Abderrahim and Bennis, Driss and Fahid, Brahim},
  title     = {Wilf's conjecture: corrected Ap\\'ery bounds, near-miss structure and sparse ranges},
  publisher = {GitHub},
  year      = {2026},
  url       = {https://github.com/abderrahim-lectures/wilf-conjecture}
}"""

TEX_FIX = [
    (r"\\'e", "é"), (r"\\'E", "É"), (r"\\'a", "á"), (r"\\'i", "í"), (r"\\'o", "ó"), (r"\\'u", "ú"),
    (r"\\`e", "è"), (r'\\"u', "ü"), (r"\\~n", "ñ"), (r"\\c\{c\}", "ç"),
    (r"\\'\{e\}", "é"), (r"\\'\{a\}", "á"),
    (r"\\emph\{([^{}]*)\}", r"<em>\1</em>"),
    (r"\\textit\{([^{}]*)\}", r"<em>\1</em>"),
    (r"\\textbf\{([^{}]*)\}", r"<strong>\1</strong>"),
    (r"\\,", " "), (r"\\;", " "), (r"\\!", ""), (r"~", " "),
    ("---", "—"), ("--", "–"),
    ("``", "“"), ("''", "”"),
    (r"\&", "&"), (r"\%", "%"),
]


def tex_text(s: str) -> str:
    for a, b in TEX_FIX:
        s = re.sub(a, b, s)
    s = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s)
    s = re.sub(r"\*([^*\n]+)\*", r"<em>\1</em>", s)
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
    s = re.sub(r"[ \t\n]+", " ", s)
    return s


MATH_RE = re.compile(r"\$\$(.+?)\$\$|\$([^$]+?)\$", re.S)


def collect_math(texts):
    out = []
    for t in texts:
        for m in MATH_RE.finditer(t):
            out.append([m.group(1) if m.group(1) is not None else m.group(2), m.group(1) is not None])
    return out


def render_all(formulas):
    if not formulas:
        return []
    node_src = r"""
const katex = require(process.argv[1]);
let data = '';
process.stdin.on('data', c => data += c);
process.stdin.on('end', () => {
  const items = JSON.parse(data);
  const out = items.map(([tex, display]) => {
    try { return katex.renderToString(tex, {displayMode: display, throwOnError: false, strict: 'ignore', trust: false}); }
    catch (e) { return '<code>' + String(tex).replace(/[&<>]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;'}[c])) + '</code>'; }
  });
  process.stdout.write(JSON.stringify(out));
});
"""
    p = subprocess.run(["node", "-e", node_src, str(KATEX_JS)], input=json.dumps(formulas), capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit("node katex failed: " + p.stderr[:500])
    return json.loads(p.stdout)


def render_mixed(text: str, cache) -> str:
    out, last = [], 0
    for m in MATH_RE.finditer(text):
        out.append(tex_text(text[last:m.start()]))
        key = (m.group(1) if m.group(1) is not None else m.group(2), m.group(1) is not None)
        if key[1]:
            out.append('</p><div class="math-display">' + cache[key] + "</div><p>")
        else:
            out.append(cache[key])
        last = m.end()
    out.append(tex_text(text[last:]))
    return "".join(out).strip()


def extract(tex_name):
    s = (REPO / "paper" / f"{tex_name}.tex").read_text(encoding="utf-8")
    a = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", s, re.S).group(1).strip()
    macros = re.findall(r"\\newcommand\{?\\([A-Za-z]+)\}?\s*\{([^{}]*)\}", s)
    for name, body in macros:
        a = re.sub(r"\\" + name + r"(?![A-Za-z])", lambda _m, b=body: b, a)
    return a


def latest_pdf(slug):
    cands = []
    for p in (REPO / "pdf").glob(f"{slug}-v*.pdf"):
        m = re.search(r"-v(\d+)\.pdf$", p.name)
        if m:
            cands.append((int(m.group(1)), p.name))
    if not cands:
        return f"{slug}-v1.pdf"
    return max(cands)[1]


def table(headers, rows, cls="tbl"):
    th = "".join(f"<th>{h}</th>" for h in headers)
    trs = []
    for r in rows:
        trs.append("<tr>" + "".join(f"<td>{c}</td>" for c in r) + "</tr>")
    return f'<table class="{cls}"><thead><tr>{th}</tr></thead><tbody>{"".join(trs)}</tbody></table>'


def main():
    data = json.loads((REPO / "axiom-path.json").read_text(encoding="utf-8"))
    nodes = data["nodes"]
    ids = {n["id"] for n in nodes}
    refkeys = {n.get("key") for n in nodes if n.get("kind") == "reference"}
    n_nodes = len(nodes)
    n_deps = sum(len([x for x in (n.get("depends_on") or []) if x in ids]) for n in nodes)
    n_cites = sum(1 for n in nodes for r in (n.get("refs") or []) if r in refkeys)
    n_lean = sum(1 for n in nodes if n.get("lean"))
    by_status = {}
    for n in nodes:
        s = n.get("status") or "?"
        by_status[s] = by_status.get(s, 0) + 1
    n_open = by_status.get("open", 0)
    n_missing = by_status.get("missing", 0)
    n_refuted = by_status.get("refuted", 0)
    n_lean_files = len(list((REPO / "lean-omm").rglob("*.lean")))

    papers = [{"slug": s, "tag": t, "kicker": k, "simple": sm, "abstract": extract(s), "pdf": latest_pdf(s)}
              for s, t, k, sm in PAPERS]

    texts = [p["abstract"] for p in papers] + [p["simple"] for p in papers] + [IDEA, KEYLEMMA, REFS, QNOTE]
    texts += SIMPLE_PROVED + SIMPLE_REFUTED + SIMPLE_OPEN + PROVED + OPEN + MILESTONES
    texts += [c[0] + " " + c[3] for c in CONJECTURES]
    texts += [l[1] for l in LITERATURE]
    texts += [d[0] + " " + d[1] for d in DEFS]
    texts += ["Depth $q$", "All-profile $\\Phi_q(n)$", "Corrected $W_0\\ge B_q(n)$"]
    for row in PROGRESS_ROWS:
        texts.append(row[0] + " " + row[1] + " " + row[2] + " " + row[3])
    for row in RANGES:
        texts.append(row[0] + " " + row[1] + " " + row[2])

    formulas = collect_math(texts)
    rendered = render_all(formulas)
    cache = {}
    for (tex, disp), h in zip(formulas, rendered):
        cache[(tex, disp)] = h

    cards = []
    for p in papers:
        cards.append(
            '<article class="paper-card">'
            f'<div class="paper-top"><span class="tag">{p["tag"]}</span><span class="kicker">{html.escape(p["kicker"])}</span></div>'
            f'<p class="simple"><strong>In simple terms.</strong> {render_mixed(p["simple"], cache)}</p>'
            f'<p class="abstract">{render_mixed(p["abstract"], cache)}</p>'
            '<div class="paper-actions">'
            f'<a class="btn primary" href="pdf/{p["pdf"]}">Read PDF</a>'
            f'<a class="btn" href="https://github.com/abderrahim-lectures/wilf-conjecture/blob/main/paper/{p["slug"]}.tex" target="_blank" rel="noopener">LaTeX source</a>'
            '</div></article>')

    def lis(items):
        return "".join(f"<li>{render_mixed(t, cache)}</li>" for t in items)

    defs_html = table(["Symbol", "Meaning"],
                      [(render_mixed(a, cache), render_mixed(b, cache)) for a, b in DEFS],
                      cls="tbl defs")

    prog_rows = []
    for depth, phi, bq, note in PROGRESS_ROWS:
        def badge(txt):
            t = txt.lower()
            cls = "yes" if t.startswith("yes") else ("no" if t.startswith("open") else "part")
            return f'<span class="cellstate {cls}">{render_mixed(txt, cache)}</span>'
        prog_rows.append((render_mixed(depth, cache), badge(phi), badge(bq), render_mixed(note, cache)))
    progress_table = table([render_mixed("Depth $q$", cache), render_mixed("All-profile $\\Phi_q(n)$", cache),
                            render_mixed("Corrected $W_0\\ge B_q(n)$", cache), "Notes"], prog_rows)

    ranges_rows = [(render_mixed(a, cache), render_mixed(b, cache), render_mixed(c, cache)) for a, b, c in RANGES]
    ranges_table = table(["Condition", "Result", "Source"], ranges_rows)

    conc_rows = []
    for stmt, who, state, ours in CONJECTURES:
        cls = "open"
        sl = state.lower()
        if sl.startswith("proved"):
            cls = "proved"
        elif sl.startswith("refuted"):
            cls = "refuted"
        elif sl.startswith("partial"):
            cls = "partial"
        conc_rows.append((render_mixed(stmt, cache), render_mixed(who, cache),
                          f'<span class="badge {cls}">{render_mixed(state, cache)}</span>',
                          render_mixed(ours, cache)))
    conc_table = table(["Conjecture or problem", "Author", "State", "What this series adds"], conc_rows)

    lit_rows = []
    for work, simple, url in LITERATURE:
        w = render_mixed(work, cache)
        if url:
            w = f'<a href="{html.escape(url)}" target="_blank" rel="noopener">{w}</a>'
        lit_rows.append((w, render_mixed(simple, cache)))
    lit_table = table(["Work", "In simple terms"], lit_rows)

    order = [("proved", "#15803d"), ("checked", "#0d9488"), ("cited", "#6d28d9"),
             ("refuted", "#b91c1c"), ("open", "#1d4ed8"), ("missing", "#b45309")]
    bar_parts, legend_parts = [], []
    for s, col in order:
        c = by_status.get(s, 0)
        if not c:
            continue
        pct = 100.0 * c / n_nodes
        bar_parts.append(f'<span style="width:{pct:.2f}%;background:{col}" title="{s}: {c}"></span>')
        legend_parts.append(f'<span><i style="background:{col}"></i>{s} {c}</span>')
    status_bar = '<div class="statusbar">' + "".join(bar_parts) + '</div><div class="legend">' + "".join(legend_parts) + "</div>"

    idea_html = render_mixed(IDEA, cache)
    key_html = render_mixed(KEYLEMMA, cache)
    refs_html = render_mixed(REFS, cache)
    qnote_html = render_mixed(QNOTE, cache)

    page = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>__TITLE__</title>
<meta name="description" content="Thirteen self-contained papers on Wilf's conjecture: explicit Apéry bounds through depth ten, refutations, near-miss structure, and sparse ranges up to depth forty, with an interactive axiom path, Lean checks and exact certificates.">
<meta property="og:title" content="__TITLE__">
<meta property="og:description" content="Thirteen papers, an interactive axiom path, progress tables and Lean checks for Wilf's conjecture.">
<meta property="og:type" content="website">
<link rel="stylesheet" href="assets/katex/katex.min.css">
<style>
:root{--bg:#f6f7f9;--surface:#ffffff;--surface2:#f1f4f8;--ink:#0f172a;--muted:#5b6b82;--line:#dfe5ee;--accent:#4f46e5;--accent2:#6366f1;--ok:#15803d;--ok-bg:#dcfce7;--open:#1d4ed8;--open-bg:#dbeafe;--warn:#b45309;--warn-bg:#fef3c7;--bad:#b91c1c;--bad-bg:#fee2e2;--ref:#6d28d9;--ref-bg:#ede9fe;--radius:16px;--shadow:0 1px 2px rgba(15,23,42,.05),0 8px 24px rgba(15,23,42,.07);--mono:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;--sans:system-ui,-apple-system,"Segoe UI",Roboto,"Helvetica Neue",Arial,sans-serif}
*{box-sizing:border-box}
html{scroll-behavior:smooth}
body{margin:0;font:15.5px/1.65 var(--sans);background:var(--bg);color:var(--ink);-webkit-font-smoothing:antialiased}
a{color:var(--accent);text-decoration:none}a:hover{text-decoration:underline}
.wrap{max-width:1080px;margin:0 auto;padding:0 24px}
nav{position:sticky;top:0;z-index:20;background:rgba(255,255,255,.88);backdrop-filter:blur(10px);border-bottom:1px solid var(--line)}
nav .wrap{display:flex;align-items:center;gap:18px;height:58px}
.brand{display:flex;align-items:center;gap:9px;font-weight:700;letter-spacing:-.01em;color:var(--ink)}
.brand svg{flex:none}
.navlinks{margin-left:auto;display:flex;gap:14px;align-items:center;font-size:13.5px}
.navlinks a{color:var(--muted);font-weight:550}.navlinks a:hover{color:var(--ink);text-decoration:none}
.navlinks a.gh{display:inline-flex;align-items:center;gap:6px;padding:6px 12px;border:1px solid var(--line);border-radius:999px;background:var(--surface);color:var(--ink)}
.hero{padding:64px 0 36px;background:radial-gradient(1200px 420px at 15% -10%, #e0e7ff 0%, transparent 60%),radial-gradient(900px 380px at 95% 0%, #ede9fe 0%, transparent 55%)}
.eyebrow{display:inline-flex;align-items:center;gap:8px;font-size:12px;font-weight:650;letter-spacing:.08em;text-transform:uppercase;color:var(--accent);background:#eef2ff;border:1px solid #c7d2fe;padding:4px 12px;border-radius:999px}
h1{font-size:clamp(30px,4.4vw,46px);line-height:1.12;letter-spacing:-.025em;margin:18px 0 14px;max-width:940px}
.hero p.sub{font-size:18.5px;line-height:1.5;color:var(--muted);max-width:800px;margin:0 0 20px}
.authors{font-size:15px;color:var(--ink);font-weight:600}.authors span{color:var(--muted);font-weight:400}
.hero-actions{display:flex;gap:10px;flex-wrap:wrap;margin-top:24px}
.btn{display:inline-flex;align-items:center;gap:8px;padding:10px 18px;border-radius:999px;border:1px solid var(--line);background:var(--surface);color:var(--ink);font-weight:600;font-size:14px;box-shadow:var(--shadow);transition:border-color .15s,transform .15s}
.btn:hover{border-color:var(--accent);text-decoration:none;transform:translateY(-1px)}
.btn.primary{background:var(--accent);border-color:var(--accent);color:#fff}
.btn.primary:hover{background:#4338ca}
.status{margin:8px 0 0;display:grid;grid-template-columns:1.4fr repeat(5,1fr);gap:12px}
.status .cell{background:var(--surface);border:1px solid var(--line);border-radius:14px;padding:14px 16px;box-shadow:var(--shadow)}
.status .open{border-color:#93c5fd;background:linear-gradient(180deg,#eff6ff,#ffffff)}
.status .big{font-size:16.5px;font-weight:700;display:flex;align-items:center;gap:8px}
.status .dot{width:9px;height:9px;border-radius:50%;background:var(--open);flex:none}
.status .num{font-size:24px;font-weight:750;letter-spacing:-.02em}
.status .lbl{font-size:12.5px;color:var(--muted);line-height:1.35}
section{padding:46px 0}
section + section{border-top:1px solid var(--line)}
h2{font-size:28px;letter-spacing:-.02em;margin:0 0 6px}
.sec-sub{color:var(--muted);margin:0 0 24px;max-width:860px}
.prose{max-width:920px;font-size:16px}.prose p{margin:0 0 14px}
.math-display{margin:16px 0;padding:14px 18px;background:var(--surface);border:1px solid var(--line);border-radius:12px;overflow-x:auto;text-align:center}
.paper-card{background:var(--surface);border:1px solid var(--line);border-radius:var(--radius);padding:24px 26px;box-shadow:var(--shadow);margin-bottom:18px}
.paper-top{display:flex;align-items:center;gap:10px;margin-bottom:10px;flex-wrap:wrap}
.tag{font-size:11.5px;font-weight:700;letter-spacing:.06em;text-transform:uppercase;color:var(--accent);background:#eef2ff;border:1px solid #c7d2fe;padding:2px 10px;border-radius:999px}
.kicker{font-size:13px;color:var(--muted);font-weight:550}
.simple{margin:0 0 12px;padding:10px 14px;border-left:3px solid var(--accent);background:var(--surface2);border-radius:0 10px 10px 0;font-size:14.5px}
.simple strong{color:var(--ink)}
.abstract{margin:0 0 16px;font-size:15px}
.paper-actions{display:flex;gap:8px;flex-wrap:wrap}
.paper-actions .btn{box-shadow:none;padding:7px 14px;font-size:13.5px}
.preview{background:var(--surface);border:1px solid var(--line);border-radius:var(--radius);box-shadow:var(--shadow);overflow:hidden;margin:22px 0}
.preview img{display:block;width:100%;height:auto}
.features{display:grid;grid-template-columns:repeat(auto-fit,minmax(240px,1fr));gap:14px;margin:22px 0}
.feature{background:var(--surface);border:1px solid var(--line);border-radius:13px;padding:16px 18px}
.feature h3{margin:0 0 4px;font-size:15px}
.feature p{margin:0;font-size:13.5px;color:var(--muted)}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:16px}
.box{background:var(--surface);border:1px solid var(--line);border-radius:14px;padding:18px 20px;box-shadow:var(--shadow)}
.box h3{margin:0 0 8px;font-size:16px}
.box.proved{border-top:3px solid var(--ok)}.box.open{border-top:3px solid var(--warn)}.box.refuted{border-top:3px solid var(--bad)}.box.neutral{border-top:3px solid var(--accent)}
.box ul{margin:0;padding-left:18px}.box li{margin-bottom:8px}
table.tbl{width:100%;border-collapse:collapse;font-size:14px;background:var(--surface);border:1px solid var(--line);border-radius:12px;overflow:hidden;margin:10px 0 16px}
table.tbl th,table.tbl td{padding:9px 12px;border-bottom:1px solid var(--line);text-align:left;vertical-align:top}
table.tbl th{background:var(--surface2);font-size:12px;text-transform:uppercase;letter-spacing:.04em;color:var(--muted)}
table.tbl tr:last-child td{border-bottom:none}
table.defs td:first-child{white-space:nowrap;font-weight:600}
.badge{display:inline-block;font-size:11.5px;font-weight:700;border-radius:999px;padding:1px 8px;border:1px solid;white-space:nowrap}
.badge.open{color:var(--open);background:var(--open-bg);border-color:#93c5fd}
.badge.proved{color:var(--ok);background:var(--ok-bg);border-color:#86efac}
.badge.refuted{color:var(--bad);background:var(--bad-bg);border-color:#fca5a5}
.badge.partial{color:var(--warn);background:var(--warn-bg);border-color:#fcd34d}
.cellstate{font-weight:600;font-size:13px}
.cellstate.yes{color:var(--ok)}.cellstate.no{color:var(--warn)}.cellstate.part{color:var(--muted)}
.statusbar{display:flex;height:18px;border-radius:999px;overflow:hidden;border:1px solid var(--line);background:var(--surface);margin:14px 0 10px}
.statusbar span{display:block;height:100%}
.legend{display:flex;gap:14px;flex-wrap:wrap;font-size:13px;color:var(--muted);margin-bottom:18px}
.legend i{display:inline-block;width:10px;height:10px;border-radius:3px;margin-right:5px}
pre.bib{background:#0f172a;color:#e2e8f0;border-radius:12px;padding:16px 18px;overflow-x:auto;font:13px/1.6 var(--mono);position:relative}
pre.bib code{color:#e2e8f0;background:none}
.copy{position:absolute;right:10px;top:10px;padding:4px 10px;border-radius:7px;border:1px solid #334155;background:#1e293b;color:#cbd5e1;cursor:pointer;font:12px var(--sans)}
.copy:hover{border-color:#818cf8;color:#fff}
footer{border-top:1px solid var(--line);background:var(--surface);padding:26px 0 34px;font-size:13.5px;color:var(--muted)}
footer .wrap{display:flex;gap:16px;flex-wrap:wrap;align-items:center;justify-content:space-between}
footer .omm b{color:var(--ink)}
@media (max-width:1000px){.status{grid-template-columns:1fr 1fr 1fr}.grid2{grid-template-columns:1fr}.navlinks a:not(.gh){display:none}.hero{padding-top:40px}}
@media (max-width:560px){.status{grid-template-columns:1fr 1fr}}
</style>
</head>
<body>
<nav>
  <div class="wrap">
    <a class="brand" href="#top">
      <svg width="26" height="26" viewBox="0 0 32 32" aria-hidden="true"><defs><linearGradient id="lg" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#6366f1"/><stop offset="1" stop-color="#8b5cf6"/></linearGradient></defs><circle cx="7" cy="24" r="3.4" fill="url(#lg)"/><circle cx="16" cy="9" r="3.4" fill="url(#lg)"/><circle cx="25" cy="19" r="3.4" fill="url(#lg)"/><path d="M8.6 21.4 14.2 11.7M18 10.6l5 6.6M10 24.2l11.7-.4" stroke="#94a3b8" stroke-width="1.7" fill="none" stroke-linecap="round"/></svg>
      Wilf's conjecture series
    </a>
    <div class="navlinks">
      <a href="#problem">Problem</a>
      <a href="#results">Results</a>
      <a href="#conjectures">Conjectures</a>
      <a href="#progress">Progress</a>
      <a href="#papers">Papers</a>
      <a href="#axiom-path">Axiom path</a>
      <a href="#literature">Literature</a>
      <a href="#cite">Cite</a>
      <a class="gh" href="https://github.com/abderrahim-lectures/wilf-conjecture" target="_blank" rel="noopener">
        <svg width="15" height="15" viewBox="0 0 16 16" fill="currentColor" aria-hidden="true"><path d="M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53.63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.01 8.01 0 0 0 16 8c0-4.42-3.58-8-8-8Z"/></svg>
        GitHub
      </a>
    </div>
  </div>
</nav>

<header class="hero" id="top">
  <div class="wrap">
    <span class="eyebrow">Research series · 2026</span>
    <h1>__TITLE__</h1>
    <p class="sub">Thirteen self-contained papers on Wilf's conjecture: explicit Apéry bounds through depth ten, exact refutations, near-miss structure, and sparse ranges up to depth forty — with an interactive axiom path, Lean checks and exact certificates.</p>
    <div class="authors">Abderrahim Adrabi, Driss Bennis, Brahim Fahid <span>· Mohammed V University in Rabat</span></div>
    <div class="hero-actions">
      <a class="btn primary" href="#results">Results in simple terms</a>
      <a class="btn" href="#papers">Read the papers</a>
      <a class="btn" href="axiom-path.html">Open the interactive axiom path</a>
      <a class="btn" href="https://github.com/abderrahim-lectures/wilf-conjecture" target="_blank" rel="noopener">Source on GitHub</a>
    </div>
    <div class="status" style="margin-top:34px">
      <div class="cell open">
        <div class="big"><span class="dot"></span>Wilf's conjecture is open</div>
        <div class="lbl">The series proves the results below. The general conjecture is not proved.</div>
      </div>
      <div class="cell"><div class="num">__NPAPERS__</div><div class="lbl">self-contained papers</div></div>
      <div class="cell"><div class="num">__NODES__</div><div class="lbl">nodes in the axiom path</div></div>
      <div class="cell"><div class="num">__LEAN__</div><div class="lbl">nodes with a Lean reference</div></div>
      <div class="cell"><div class="num">__REFUTED__</div><div class="lbl">refuted statements</div></div>
      <div class="cell"><div class="num">__MISSING__</div><div class="lbl">missing task on the path</div></div>
    </div>
  </div>
</header>

<section id="problem">
  <div class="wrap">
    <h2>The problem and notation</h2>
    <p class="sec-sub">Definitions used throughout the series: multiplicity, conductor, embedding dimension, depth, profile, Apéry set, the Eliahou number and the Wilf number.</p>
    <div class="prose">__IDEA__</div>
    __DEFS__
  </div>
</section>

<section id="results">
  <div class="wrap">
    <h2>Results in simple terms</h2>
    <p class="sec-sub">The short version of what the series proves, refutes and leaves open. Each item names the paper or the project record behind it.</p>
    <div class="grid2">
      <div class="box proved"><h3>What is proved</h3><ul>__SIMPLE_PROVED__</ul></div>
      <div class="box refuted"><h3>What is refuted or corrected</h3><ul>__SIMPLE_REFUTED__</ul></div>
    </div>
    <div class="box open" style="margin-top:16px"><h3>What is still open</h3><ul>__SIMPLE_OPEN__</ul></div>
  </div>
</section>

<section id="conjectures">
  <div class="wrap">
    <h2>Conjectures of other authors and their state</h2>
    <p class="sec-sub">Problems stated in the literature, their present state, and what this series contributes to each one.</p>
    __CONJECTURES__
  </div>
</section>

<section id="progress">
  <div class="wrap">
    <h2>Progress</h2>
    <p class="sec-sub">Where the bounds stand, how far the verification reaches, and the latest gains. The bar shows the status of every node of the axiom path.</p>
    __STATUSBAR__
    <div class="grid2">
      <div><h3 style="margin:6px 0 4px;font-size:16px">Depth map</h3>__PROGRESS_TABLE__</div>
      <div><h3 style="margin:6px 0 4px;font-size:16px">Verified ranges</h3>__RANGES_TABLE__</div>
    </div>
    <p class="sec-sub" style="margin-top:6px">__QNOTE__</p>
    <div class="box neutral"><h3>Latest gains</h3><ul>__MILESTONES__</ul></div>
  </div>
</section>

<section id="papers">
  <div class="wrap">
    <h2>The papers</h2>
    <p class="sec-sub">Each paper is self-contained, with its own abstract, notation, proofs and bibliography. Every card starts with a plain-language summary.</p>
    __CARDS__
  </div>
</section>

<section id="axiom-path">
  <div class="wrap">
    <h2>Interactive axiom path</h2>
    <p class="sec-sub">From the axioms, through the definitions and lemmas, to the conjectures: __NODES__ nodes, __DEPS__ dependency links and __CITES__ citation links, typeset with KaTeX.</p>
    <div class="preview"><a href="axiom-path.html"><img src="assets/axiom-path-graph.png" alt="Axiom path graph view with the node Wilf's conjecture selected and its dependencies highlighted"></a></div>
    <div class="features">
      <div class="feature"><h3>Search and facet filters</h3><p>Full-text search with suggestions, and filters by kind, status, Lean reference and literature reference, with result cards and five sort orders.</p></div>
      <div class="feature"><h3>Graph navigation</h3><p>A layered map of the whole path plus force, dagre, breadth-first and concentric layouts, minimap, semantic zoom, neighbour focus, and toggles for labels, citations and references.</p></div>
      <div class="feature"><h3>Linked references</h3><p>Each result is linked to its literature references; each reference lists the results that cite it, with citation edges on the graph.</p></div>
      <div class="feature"><h3>Debugger and Lean</h3><p>Step through the path with grouped steps, breakpoints, run-to-breakpoint and a neighbourhood mini-graph; every statement is typeset with KaTeX and every Lean reference links to the repository.</p></div>
    </div>
    <div style="display:flex;gap:10px;flex-wrap:wrap">
      <a class="btn primary" href="axiom-path.html">Open the axiom path</a>
      <a class="btn" href="axiom-path.html#status=open">See the __OPENC__ open nodes</a>
      <a class="btn" href="axiom-path.html#status=missing">See the missing task</a>
    </div>
  </div>
</section>

<section id="status">
  <div class="wrap">
    <h2>Status of the programme</h2>
    <p class="sec-sub">The Key Lemma, the corrected bound, and what remains open.</p>
    <div class="prose" style="margin-bottom:18px"><p>__KEYLEMMA__</p></div>
    <div class="prose" style="margin-bottom:22px"><p>__REFS__</p></div>
    <div class="grid2">
      <div class="box proved"><h3>Proved</h3><ul>__PROVED__</ul></div>
      <div class="box open"><h3>Open</h3><ul>__OPENLIST__</ul></div>
    </div>
  </div>
</section>

<section id="literature">
  <div class="wrap">
    <h2>Related literature</h2>
    <p class="sec-sub">Results from the literature that the series uses, compares with, or extends.</p>
    __LITERATURE__
  </div>
</section>

<section id="lean">
  <div class="wrap">
    <h2>Lean checks and computations</h2>
    <p class="sec-sub">The repository holds native Lean 4 checks with no Mathlib, the Lean 4 + Mathlib files of the programme, and the axiom path.</p>
    <div class="features">
      <div class="feature"><h3>Native Lean searches</h3><p><code>lean/keylemma_search.lean</code> is exhaustive over all subsets B ⊆ [1, m−1] for m ≤ 20: 1,048,574 subsets and 41,380 concentrated configurations with q ≥ 4, with 0 violations and 759 equality cases. <code>lean/completion.lean</code> checks 13,767 Kunz semigroups.</p></div>
      <div class="feature"><h3>OMM Lean files</h3><p>__LEANFILES__ files under <code>lean-omm/</code> formalize the band, quotient, Macaulay and level-additivity steps over Mathlib and TauCeti; __LEAN__ nodes of the axiom path carry a Lean reference and many link to a file in the repository.</p></div>
      <div class="feature"><h3>Exact arithmetic</h3><p>Every rational LP certificate and every finite search is checked in exact integer or rational arithmetic; the depth-8 theorem rests on three independent certificate packages, the depth-10 bound on 720,216 exact dual certificates, and the sparse range up to depth 40 on the residue-aware cycle DP.</p></div>
    </div>
    <a class="btn" href="https://github.com/abderrahim-lectures/wilf-conjecture/tree/main/lean" target="_blank" rel="noopener">Browse the Lean checks</a>
  </div>
</section>

<section id="cite">
  <div class="wrap">
    <h2>Cite this work</h2>
    <p class="sec-sub">Please cite the series entry; each paper also has its own bib entry in its LaTeX source.</p>
    <pre class="bib"><button class="copy" type="button" onclick="navigator.clipboard.writeText(this.nextSibling.textContent).then(()=>{this.textContent='Copied';setTimeout(()=>this.textContent='Copy',1200)})">Copy</button><code>__BIB__</code></pre>
  </div>
</section>

<footer>
  <div class="wrap">
    <div class="omm">Supported by <b>Open Math Model (OMM)</b> · team <b>1337_M4th</b></div>
    <div><a href="https://github.com/abderrahim-lectures/wilf-conjecture" target="_blank" rel="noopener">github.com/abderrahim-lectures/wilf-conjecture</a> · <a href="axiom-path.html">Axiom path</a></div>
  </div>
</footer>
</body>
</html>
"""
    page = (page.replace("__TITLE__", html.escape(TITLE))
                .replace("__IDEA__", idea_html).replace("__DEFS__", defs_html)
                .replace("__SIMPLE_PROVED__", lis(SIMPLE_PROVED)).replace("__SIMPLE_REFUTED__", lis(SIMPLE_REFUTED))
                .replace("__SIMPLE_OPEN__", lis(SIMPLE_OPEN))
                .replace("__CONJECTURES__", conc_table).replace("__STATUSBAR__", status_bar)
                .replace("__PROGRESS_TABLE__", progress_table).replace("__RANGES_TABLE__", ranges_table)
                .replace("__QNOTE__", qnote_html)
                .replace("__MILESTONES__", lis(MILESTONES))
                .replace("__CARDS__", "".join(cards))
                .replace("__KEYLEMMA__", key_html).replace("__REFS__", refs_html)
                .replace("__PROVED__", lis(PROVED)).replace("__OPENLIST__", lis(OPEN))
                .replace("__LITERATURE__", lit_table)
                .replace("__BIB__", html.escape(BIBTEX))
                .replace("__NPAPERS__", str(len(papers)))
                .replace("__NODES__", str(n_nodes)).replace("__DEPS__", str(n_deps))
                .replace("__CITES__", str(n_cites)).replace("__LEAN__", str(n_lean))
                .replace("__LEANFILES__", str(n_lean_files))
                .replace("__REFUTED__", str(n_refuted))
                .replace("__OPENC__", str(n_open)).replace("__MISSING__", str(n_missing)))
    out = REPO / "docs" / "index.html"
    out.write_text(page, encoding="utf-8")
    print("wrote", out, f"{out.stat().st_size/1024:.0f} KB", "formulas", len(formulas),
          "papers", len(papers), "nodes", n_nodes, "deps", n_deps, "cites", n_cites,
          "lean", n_lean, "leanfiles", n_lean_files, "open", n_open, "missing", n_missing,
          "refuted", n_refuted)


if __name__ == "__main__":
    main()
