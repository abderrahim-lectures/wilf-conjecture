#!/usr/bin/env python3
"""Build docs/index.html for the wilf-conjecture GitHub Pages site (pre-rendered KaTeX).

Run from anywhere: python3 -I tools/make_site.py
The repo root is the parent of tools/. KaTeX JS is vendored in tools/vendor/katex.min.js.
"""
import html
import json
import re
import subprocess
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
KATEX_JS = REPO / "tools" / "vendor" / "katex.min.js"

TITLE = "Wilf's conjecture: corrected Apéry bounds, near-miss structure and sparse ranges"
FORMALIZATION_STATUS = {
    "wilf-depth4-concentrated": ("proved", "proved", "proved in Lean"),
    "wilf-depth4-examples": ("proved", "proved", "proved in Lean"),
    "wilf-depth5": ("proved", "proved", "proved in Lean"),
    "wilf-n2": ("proved", "proved", "proved in Lean"),
    "wilf-general-profiles": ("partial", "proved (31/32)", "31 of 32 own statements proved; 1 partial"),
    "wilf-cross-domain-obstructions": ("partial", "partial (26/40)", "26 fully proved, 11 partial, 3 not yet proved"),
    "wilf-positioned-semigroups": ("partial", "partial (5/8)", "5 fully proved, 3 partial with recalled-input hypotheses"),
    "wilf-monomial-apery": ("partial", "partial (5/10)", "5 fully proved, 5 partial with recalled-input hypotheses and certificates"),
    "wilf-universal-genus": ("partial", "partial (12/20)", "12 fully proved, 8 partial with recalled-input hypotheses and exact certificate bridges"),
    "wilf-etame-matching": ("done", "done (47/47)", "all 47 labels delivered in 39 modules: 35 own and 12 supporting lemmas; 28 own and 11 lemmas unconditional, 7 own and 1 lemma conditional only on explicit bridge hypotheses or the recalled RecEliahouDivset record; 3,734 declarations"),
    "wilf-etame-rit-n3": ("done", "done (61/61)", "all 61 labels delivered in 52 modules: 49 own and 12 lemmas; 23 own and all 12 lemmas unconditional (lem:degreematching corrected), 25 own conditional only on explicit bridge hypotheses and 1 own on the recalled TwoVarRITOnP3; 4,884 declarations"),
    "wilf-corrected-concentrated-bound": ("done", "done (12/12)", "all 12 labels delivered in 32 modules: 10 unconditional and 2 conditional only on the explicit finite bridge Q8LPCertificate checked by verify_q8lp.py, including the structural (14,4) strong-failure witness in Paper6StrongFail14; 1,959 declarations"),
    "wilf-near-miss-truncation": ("done", "done (15/15)", "all 15 labels delivered in 4 modules: 11 own labels and 3 recalled results unconditional, and thm:topheavy conditional only on the explicit recalled RecQ3W0Nonneg depth-three bound; 215 declarations"),
    "wilf-corrected-general-profiles": ("done", "done (27/27)", "all 27 labels have declarations in 20 modules; 21 unconditional, with the recorded ranges for prop:45, lem:bands, lem:bandmac and lem:lambda; six retain explicit certificate or recalled inputs; 1,094 declarations"),
    "wilf-topheavy-sparse": ("done", "done (33/33)", "all 33 labels delivered in 26 modules: 23 own results (21 unconditional, 2 with explicit finite or recalled inputs) and 10 recalled wrappers, plus the compact witness ex:witness; thm:mixed/cor:mixedinv and thm:twoblock/cor:twoblockinv take the explicit raw finite-set hypotheses MixedInput and TwoBlockInput; 2,208 declarations"),
    "wilf-depth4-regionb": ("done", "done (27/27)", "all 27 own labels (7 theorems, 9 propositions, 9 corollaries, 2 lemmas) and 16 recalled wrappers delivered in 50 modules: 20 own labels unconditional and 5 with explicit finite-box or recalled inputs; the finite predicates K3BoxCheck, K4AllBoxCheck and K5CleanBoxCheck are checked by verify_boxes10.py; 3,003 declarations"),
    "wilf-strict-band-sparse": ("done", "done (24/24)", "all 24 own labels (7 theorems, 3 propositions, 5 corollaries, 9 lemmas) and 29 recalled wrappers delivered in 17 modules: 18 own labels unconditional and 6 with explicit finite or recalled inputs; the finite predicates are checked by seven exact checkers under research/formalization-paper11; 1,863 declarations"),
}

SEO_TITLE = "Wilf's conjecture: bounds, counterexamples and Lean checks"
SITE_URL = "https://abderrahim-lectures.github.io/wilf-conjecture/"

PAPERS = [
    ("wilf-depth4-concentrated", "Paper 1", "Depth-four bound · concentrated profiles",
     "At depth four, when the primitives below the conductor lie in the first level, $W_0-\\rho\\ge-\\binom{k}{3}$ for profile $(k,0,0)$. This proves Eliahou–Fromentin Conjecture 4.2 in that case."),
    ("wilf-depth4-examples", "Paper 2", "Depth-four counterexamples · Conjecture 4.3 refuted",
     "Depth-four semigroups can have negative Eliahou number, and Eliahou–Fromentin Conjecture 4.3 is false: $\\langle m,m+2,m+3\\rangle\\cup[3m+2,\\infty)$ has $W_0-\\rho=-3$ for every $m\\ge10$."),
    ("wilf-depth5", "Paper 3", "Depth five · sharp concentrated bound",
     "At depth five the sharp bound $W_0-\\rho\\ge\\Phi_5(n)$ holds for concentrated profiles and has a clean equality case; the naive depth-five analogue fails."),
    ("wilf-n2", "Paper 4", "Wilf's conjecture for two left primitives",
     "If $|P\\cap L|=2$, then $W_0\\ge0$ at every depth, so $W\\ge0$: there are no near-misses with two left primitives."),
    ("wilf-general-profiles", "Paper 5", "General-profile bounds · depths five, six and seven",
     "For every profile, $W_0\\ge\\Phi_q(n)$ at depths $5$, $6$ and $7$; the proof uses truncation, Macaulay bands and exact dual certificates."),
    ("wilf-corrected-concentrated-bound", "Paper 6", "Depth eight · corrected concentrated bound at every depth",
     "Every depth-eight semigroup satisfies $W_0\\ge\\Phi_8(n)$. The concentrated $\\Phi_q$ bound fails from depth eight on; the corrected universal concentrated bound $W_0-\\rho\\ge B_q(n)$ holds at every depth."),
    ("wilf-near-miss-truncation", "Paper 7", "Near-miss structure · truncation, top-heavy, Gap-J",
     "Exact formulas for the change of $W_0$ and $W$ under conductor truncation; every minimal-depth counterexample is top-heavy; the Gap-J principle."),
    ("wilf-corrected-general-profiles", "Paper 8", "Corrected general-profile bounds · band bound and sharpness",
     "The band bound $W_0-\\rho+nL_p\\ge B_q(n)$ for all profiles and all $q\\ge4$, its sharpness criterion, and the depth-nine corrected bound."),
    ("wilf-topheavy-sparse", "Paper 9", "Top-heavy near-misses and sparse ranges",
     "An exact interval criterion for the top-layer count $p_q$; the depth-four $n=3$ classification; Region-B and mixed-$B_3$ near-miss families; $W\\ge0$ for $4\\le q\\le25$ and $|L|\le3q-1$."),
    ("wilf-depth4-regionb", "Paper 10", "Depth-four classification and Region-B near-misses",
     "Completes the depth-four classification with three left primitives; clean regions for $K=3,4,5$; an infinite Region-B near-miss family for every $K\\ge7$; and the sharpness of the clean-allocation bound $p_4\\ge3K-3$ for every $K\\ge2$."),
    ("wilf-strict-band-sparse", "Paper 11", "Strict band bound, exact band minimum and strict non-attainment",
     "The strict profile-corrected bound $W_0-\\rho+nL_p\\ge B_q(n)+1$ for all $q\\ge7$; the exact band-polytope minimum $L_q(n)$ for concentrated profiles, with $L_q(n)\\ge B_q(n)+1$ and equality only at $(7,2)$; strict non-attainment at depths 11 and 12 for $7\\le n\\le11$ and for the profile $(4,6,0^{q-3})$ up to depth 24; $W\\ge0$ for $q\\ge12$ and $|L|\le2q+12$. Version 6 classifies the ties of the band numbers $\\mathcal B_q^{(k)}(n)$: over all $q$ and $3\\le n\\le q-1$ the only ties are the adjacent pairs $(6,3,4)$, $(11,3,7)$ and $(25,3,16)$; the Lean semigroup-to-band-table passage is recorded."),
    ("wilf-depth10-threshold", "Paper 12", "Corrected bound at depth ten and the strong-failure threshold: the bound to depth twenty-eight",
     "The corrected general-profile bound $W_0\ge B_{10}(n)$ at depth ten for every $n$, at depths 11-16 for every profile and every $n$, and at depth 17 for every $n$ (a cap polytope, 175 exact cap certificates and 5,442 dual records); the boundary theorem for $q\ge11$; the strong-failure threshold is $\rho_{\min}=1$, reached at $(q,n)=(25,8)$; profile-dependent constants at depths at least ten and the top-layer bound for every $q\ge10$. Version 13 settles the Boolean truncation-defect condition: the interval theorem for every $q\ge17$, the large-$n$ theorem for every $q\ge5$, the boundary failures at $n=q$, $n=q-1$ and $n=2$, the fixed-$n$ asymptotic ratio, and the exact table through $q=200$. Version 14 extends the corrected bound to depths 23, 24 and 25 (exact dual certificates for 2,247, 2,687 and 3,655 profiles), proves the diagonal-chain cap bound and the exact cap table for $17\le q\le200$ (19,228 records), proves the margin bound reducing the residuals at depths 23-26 from 11,370 to 6,138, determines the support-$\{1,2\}$ $n=3$ minima at $q=8$ and two partial $q=9$ minima, resolves 35 of the 148 Farey exception profiles, and corrects the $q=4$ Boolean failure to every $n\ge2$. Version 15 completes depth 26 (2,916 residual profiles and 49 boundary profiles with four coarse cells each; 5,107 records on 2,965 profiles; minimum exact lower bound 26) and proves the fixed-$n$ Boolean truncation threshold for every $n\ge5$: for $T=(n-1)(n-2)$ the condition holds at $(q,n)$ with $q\ge T$ exactly when $q=T$, with equality there, and it fails strictly for every $q>T$. Version 16 corrects the support minima at $q=4,5,7$ to finite ranges after the CAD query erratum, settles two $q=9$ profiles, proves the Boolean $n=3,4$ all-$q$ failure, the coarse four-cell boundary theorem at $q\in\{8,\dots,16,26,27\}$, the boundary-family refutation and exact Kunz scans at depths 26 to 29. Version 17 completes depth 27 (4,048 residual profiles: 2,092 certified in 4,630 records with minimum exact lower bound 14 and 1,956 margin-covered, plus 51 boundary profiles in 204 records), proves the depth-28 boundary (53 profiles, 212 records), settles the $q=9$ profile $(1,2,0^6)$ at $-1$ and the $q=4$, $n=4$ profile $(3,1,0)$ at $4$, records the exact depth-3 minima for $n=4,5,6$ and cell-wise $n=4$ bounds, resolves 41 further Farey profiles (76 proved, 72 open), and classifies the Boolean truncation-defect condition for every $q\ge4$ and every $n\ge2$. Version 18 adds the depth-28 residual package outside an explicit 395-profile open list (2,256 certified in 4,092 records and 2,333 margin-covered of 4,984), six further Farey exception profiles (82 proved, 66 open) and the Lean certificate layer. Version 19 completes depth 28: the 4,984 residual profiles split into 2,651 certified in 4,946 exact dual records (minimum exact lower bound $52110783413/10000000000$) and 2,333 margin-covered, with no profile open; the earlier 395-profile open list is closed (35 restored legacy records, 264 closed-form type and degree duals, 27 rounded-marginal free records, 68 scaled linear-programming repairs, one 460-cell bundle for $p=(1,9,0^{24})$), and the earlier list overcounted by 35 legacy records; the exact reduction audit, the symmetry census and the Lean certificate layer are added. Version 20 closes 12 further Farey exception profiles (94 proved, 54 open) by 632 exact orbit-averaged active-multiset cell records, proves the six exact support-$\{1,2\}$ $n=3$ global minima at $q=8$ and $q=10$ ($-6,1,-3$ and $-10,-1,-6$), records exact LP lower bounds for the four $q=10$, $n=4$ profiles, and adds two independent depth-28 certificate packages (m3: 1,313 records; m4: 854 records)."),
    ("wilf-sparse-q40", "Paper 13", "Sparse ranges up to depth forty and the relaxation limit",
     "Every numerical semigroup with $4\\le q\\le40$ and $|L|\le3q-1$ satisfies $W\\ge0$; the value-level matching relaxation fails for every $q\\ge26$."),
    ("wilf-general-q4", "Paper 14", "Depth-four bound · every profile",
     "Every numerical semigroup of depth four satisfies $W_0\\ge-\\binom n3$, with no restriction on the profile. This proves Eliahou–Fromentin Conjecture 4.2 in full, using three graded quotient algebras and condensed Macaulay."),
    ("wilf-topheavy-boundary", "Paper 15", "Top-heavy exclusion at depths five and six",
     r"Every minimal-depth counterexample has $|L|\ge41$ at $q=4$, $|L|\ge40$ at $q=5$, $|L|\ge43$ at $q=6$, $|L|\ge43$ at $q=7$ and $|L|\ge46,49,53$ at $q=8,9,10$. No semigroup with smaller $|L|$ satisfies the top-heavy signature conditions: the frontier cells are excluded by the Hilbert--Macaulay linear-programming obstruction (exact rational Farkas vectors), a sharpened level window, an offset-width bound and the level-freezing search. No type-I minimal-depth counterexample at $q=4$ has $n\le15$; concentrated depth-four signatures with seven left primitives satisfy Wilf's inequality; both formal signatures are excluded by the linear program, by the optimal additive inequality with constant $3$ and by a perfect-basis obstruction; and an explicit family shows the full relaxation cannot bound $|L|$. Versions 7-11 add the direct Kunz box $m\le33$ at $q=7,\dots,10$, the forced-both $K=8$ exclusions, the $K=9$ reduction and the level-three capacity bound. Version 12 excludes fifteen further cells at depths seven to ten. Version 13 excludes $(4,30)$, $(5,36)$, $(6,38)$, $(6,39)$ and $(7,40)$, extends the direct Kunz box to $m\le35$ at $q=7,\dots,10$ and $m=36$ at $q=7,8,9$, excludes all forced-both $K=9$ signatures, reduces $K=10$, and proves exact inequalities under actual $W<0$, including a high-support exclusion at $q=4$. Version 14 excludes $(4,31)$, $(5,37)$, $(6,40)$ and $(7,41)$, extends the direct Kunz box to $m\le36$ at $q=7,\dots,10$ and $m=37$ at $q=7,8,9$, excludes all $775$ forced-both $K=10$ signatures and every $K=9$ signature with $p_4\ge1$, leaves $483$ $K=9$ signatures and $13\,434$ reduced $p_4=0$ cases open, and proves the Golomb-span and slot-matching pruning bounds. Version 15 excludes $(4,32)$ by 1,363,435 rows, 23,973 exact certificates and a 50,099,681-node search, giving $|L|\ge33$ at $q=4$, formalizes the three $K=9$ non-forced reduction lemmas in Lean 4. Version 16 excludes $(4,33)$, $(6,41)$, $(7,42)$, giving $|L|\ge34,42,43$ at $q=4,6,7$; completes the concentrated depth-four $K=10$ classification; extends the direct Kunz box to $m\le38$ at $q=7,8,9$; records the partial walls at $(5,38)$ and $(10,37)$ and for $K=9$ and $K=11$. Version 17 excludes $(5,38)$ in 929 shards over 4,296,202,453 nodes with leaves $=0$, valid $=0$ and found $=0$, giving $|L|\ge39$ at $q=5$, audits the saved $K=11$ and $K=12$ data and the search engines, and leaves the partial wall at $(10,37)$. Version 18 excludes the direct Kunz cell $(10,37)$ by 139,661,324 rows in 280 exact shards over 22,293,588,212 nodes with leaves $=0$, valid $=0$ and found $=0$, so every numerical semigroup with $7\le q\le9$ and $m\le38$, or with $q=10$ and $m\le37$, satisfies the inequality of Wilf. Version 19 excludes all $1\,172$ forced-both concentrated depth-four $K=11$ signatures by an exact search over $46\,687$ $p_4=0$ cases in 16 deterministic shards and $48\,058\,881$ nodes with leaves $=0$ and found $=0$. Version 20 completes the concentrated depth-four classifications at $K=9$ and $K=11$: all $941$ $K=9$ signatures ($13\,434$ reduced $p_4=0$ cases over $12\,625\,360\,209$ nodes in 16 shards) and all $4\,015$ $K=11$ signatures ($129\,065$ non-forced cases over $104\,804\,216$ nodes in 32 shards) admit no $W<0$ realization; the $K=12$ saved data reduce to $116\,858$ forced-both cases and $348\,219$ non-forced cases and remain open. Version 21 excludes the depth-four cells $(4,34),\dots,(4,39)$, so every depth-four minimal-depth counterexample has $|L|\ge40$. It completes the concentrated depth-four $K=6$ and $K=8$ classifications, records the exact wall at $p_4\ge26$ for four $K=7$ signatures, reproduces the $K=12$ raw stream and records the exact partial $K=12$ walls. Version 22 excludes the cell $(6,42)$, giving $|L|\ge43$ at $q=6$; extends the direct Kunz box through $m=39$ at $q=7,8$; completes the $K=7$ near-miss search through $p_4=25$; records the updated $K=12$ and $K=13$ partial walls, the exact partial walls at $(4,40)$, $(5,39)$, $(7,43)$, $(10,38)$ and $(9,39)$, the $n=16$ type-I screen with $82$ residual rows, and the general top-heavy audit. Version 23 excludes the cells $(4,40)$ and $(5,39)$, giving $|L|\ge41$ at $q=4$ and $|L|\ge40$ at $q=5$; excludes all $82$ residual type-I rows at $n=16$; extends the $K=7$ near-miss search through $p_4=36$; updates the $K=12$ non-forced and direct Kunz walls; and proves uniform Macaulay inequalities."),
    ("wilf-apery-incidence-algebra", "Paper 16", "Incidence algebras of the Apéry poset and Eliahou's graph",
     "The Apéry set is order-convex and every interval of $Q(S)$ is isomorphic to an initial interval of $S$. The Möbius function of $Q(S)$ is $\\mu_Q(x,y)=\\mu_S(y-x)$; the height is at most $q$; $V(G(S))=Q(S)\\setminus\\operatorname{Max}Q(S)$ and $|V(G)|=m-1-t(S)$. Version 2 adds the sharp cycle-rank bound, the complete depth-two dictionary, the Möbius moments, unitary extensions and the depth-three profile theorem, and refutes the Möbius-defect conjecture and the strong equality statement."),
    ("wilf-homology-resolutions", "Paper 17", "Hilbert series, Betti numbers and tangent cones",
     "An exact Hilbert series identity and genus formula for the graded Betti numbers; the type bound $t(S)\\ge|X_q|$; compressed Apéry quotients at every depth; $(H1)$&$(H2)$ iff $Q_1,Q_2$ are compressed; non-compressed depth-13 extremal profiles; the Delgado family and the witness $S_7$; top Betti and regularity formulas; a Cohen–Macaulay criterion for the tangent cone with its type formula; numerical duplications; exact $W_0$ formulas for symmetric, pseudo-symmetric, irreducible and almost symmetric semigroups; exact refutations of converse type implications and incidence-algebra conjectures; and the refutation of the Cohen–Macaulay tangent-cone conjecture by the family $S_d=\\langle14,14d+8,14d+9\\rangle\\cup[14(3d+1),\\infty)$ with $W_0=-1$ and $W=28d+7$."),
    ("wilf-apery-realisability", "Paper 18", "Realisability and additive combinatorics of Apéry level sets",
     "A carry-form Kunz criterion for realisability; the stabilizer form of the Kneser divisor criterion; the refutation of the support-$\\{1,2\\}$ conjecture $W_0\\ge0$ by two infinite families; an explicit two-cluster family showing that $B_q(n)$ is asymptotically sharp on support-$\\{1,2\\}$ profiles and that the earlier families are not optimal; the exact extremal sumset formula; the top-fill theorem realises 51/51 depth-nine cells; and the exact support LP formula at depths 11 and 12. Version 6 determines the exact support-$\{1,2\}$, $n=3$ minima at depths four to seven, proves the non-concentrated Farey minima $H(q,n)$ at depths four to six and the partial certification at depths seven to twelve, extends the Farey table to $1\,551$ cells up to depth $150$, corrects the cell count to $231$, and gives the free-chamber collision example."),
    ("wilf-graph-type", "Paper 19", "Graph and type invariants in Wilf's conjecture",
     r"The graph--type identity $|V(G)|=m-1-t$, the type form of Eliahou's matching bound, tree-edge dynamics, the sharpened D'Anna--Moscariello type bound, the sharpened bound $t\le(e-2)(|L|-q)+1$ for $e<m$, the strict bound $t\le(e-2)\tau$ for $\tau\ge2$, the $\tau=1$ locus and the equality classifications, the offset inequality, a refutation of Eliahou--Fromentin Proposition 3.3, Wilf throughout the Eliahou--Fromentin interval, Wilf for $|L|\le19$, Conjecture 4.9 of Marashdeh for $q\le2$, exact sumset identities for $L$, the cases $K=5$ for all $m$, $K=6$ for $m\ge26$ and $K=7$ for $m\ge38$, and refined deficit bounds for the $|L|=20$ cell. Version 5 adds the equality cases of the strict type bound at depths two and three, the direct Eliahou-negative family with unbounded $n$, the minimum-genus results for the questions of Delgado, and the gluing and dilation transformation laws with their consequences for the conjectures of Marashdeh. Version 6 proves $K_g=7$ implies $W\ge0$ and $K_g=8$ with $m\ge44$ implies $W\ge0$, classifies equality through genus 33, computes the Eliahou-graph census through genus 29, proves the top-window lemma and the fixed-genus bound $(e-1)|L|\ge2(m-1)$ for $m\le g\le2m-2$ with the single exception $(9,13)$."),
    ("wilf-completion-frontier", "Paper 20", "Completion, sparse ranges and the frontier for Wilf's conjecture",
     "$W\\ge0$ when $|L|\le3q-1$ for all $q\\ge2$, when $q\\ge12$ and $|L|\le2q+18$, when $q\\ge10$ and $|L|\le2q+13$, when $q\\ge26$ and $|L|\le2q+50$, when $q\\ge26$ and $|L|\le3q+6$, when $q=41$ and $|L|\le141$, when $42\\le q\\le50$ and $|L|\le3q+17$, and for dominance-failing deficits at $q\\ge41$ with $|L|\le\\lfloor(7q-7)/2\\rfloor$; $|L|\le19$ at every depth; the small depths $q=6,\\dots,9$; the frontier at depths $10,\\dots,18$; the closure--subgroup bound; the sharper positive-target bound and the $p_q=1$ frontier exclusion. Version 5 proves $W\\ge0$ for $19\\le q\\le25$ and $|L|\le2q+44$ (so every counterexample at these depths has $|L|\\ge2q+45$) and proves that the concentrated formal-signature family is never realized for $q\\ge4$ and $A\\ge2$. Version 7 closes the small-depth layers through $|L|=21,27,31,35,39$ at $q=5,\\dots,9$ and extends the frontier at depths $10$ to $18$ to $|L|\le44,47,51,52,55,58,61,64,67$; version 6 proved $W\\ge0$ for $19\\le q\\le25$ and $|L|\le2q+47$, added 14 small-depth layers, and recorded the Kneser divisor criterion and the Svoray filter. Versions 8-10 prove the middle-depth bound $|L|\le2q+52$ for $19\le q\le25$ and close the small-depth frontier through depth $18$. Version 11 proves the $73$ remaining completion layers through depth $18$ ($33$ new; $19\,569$ residual pairs and $406\,296$ tasks, $401\,811$ UNSAT and $4\,485$ empty), giving $|L|\le(20,23,27,31,35,39,45,48,52,56,62,65,68,70,73)$ for $q=4,\dots,18$; the layer $(4,21)$ remains open. Version 7 restricts the support minima at $q=4,5,7$ to $m\le18,49,90$ after the CAD query erratum and keeps $q=6$ exact over all multiplicities."),
    ("wilf-counterexample-obstructions", "Paper 21", "Obstructions to counterexamples in Wilf's conjecture",
     r"The carry-charging criterion, the sparse partner bound with $|L|\le3q+7$ at $q\ge41$, the concentrated $n=3$ boundary classification, six parametric families, exact transform laws, the Cisto family with unbounded negative embedding-dimension drop, the sharpened Ap\'ery multiplicity bound with equality classification, Frobenius duality, the defect criterion and the sharp defect inequality $D\le(e-1)\Delta-(e-2)$, the non-realisability of the sharp $p_q=1$ signatures, the corrected $p_q=1$ frontier with $|L|\ge40$ at $q=9$, and the small-PF and almost-symmetric theorems. Version 5 proves $|L|\le3q+17$ at $q\ge41$, $|\mathrm{PF}(S)\cap[1,m-1]|\le e-3$, the equality cases of the almost-symmetric and defect bounds, the Cisto $h<m$ classification, the $q=9$ $p_q=1$ frontier $|L|\ge48$, and $\mathcal K\le|L|$ at $n=5$ for $q=2,3$; the local marginal inequality and ballot bounds at $n=5$. Version 6 proves $|L|\le3q+26$ at $q\ge41$, the $q=9$ $p_q=1$ frontier $|L|\ge50$, the local marginal inequality and ballot bounds at $n=5$, the refutation of the aggregate strengthening at $k=4$, the Boolean-cube counterexample to the abstract Hall route, and the rank-3 H-rank theorem. Version 8 records the audit repairs to the sparse boundary branch. Version 9 proves $|L|\le3q+35$ at $q\ge41$ (first open sparse layer $t=36$), the uniform order-three cycle bound $D\le2m/3-1$, the uniform large-$q$ theorem $Q(t)$, and the $q=9$ $p_q=1$ frontier $|L|\ge54$ (layers $\Delta\le44$ closed; first open layer $\Delta=45$), with the Kneser divisor closure, the region allocation bound, the single-selector CNF refinement, the infinite barrier families, an LRAT certificate layer and Lean audits. Version 10 closes sparse layer $t=35$ (so every counterexample with $q\ge41$ has $|L|\ge3q+36$, first open layer $t=36$), reduces the $q=9$ layer $\Delta=43$ to $46\,898$ calls and $\Delta=44$ to $74\,027$ calls by a capacity and reflection filter. Version 11 closes sparse layer $t=36$ (first open $t=37$, $Q(37)=150$) and the $q=9$ layers $\Delta=43$ and $\Delta=44$ under corrected reflection clauses ($|L|\ge54$, first open $\Delta=45$), with the reflection fixed-point erratum, a $600$-call base-only LRAT layer and the Lean $T36$ audit. Version 13 adds the Spirito large-second-generator branch split, the profile-forcing lemma, the boundary example $\langle4,6,11\rangle$, the direct Kunz window at $(10,37)$, threshold sharpness at $e=10,11,12$ and the equality classification for $m=e(e+1)/2$. Version 14 treats the class $a_e=2g+1$: exact class identities, boundary, transfer formulas, $W_0\ge0$ and equality classifications."),
    ("wilf-bacher-farey", "Paper 22", "Farey-interval Bacher families",
     r"Exact formulas for $d_q$, $p_q$, $e$, $q$, $|L|$, $W_0$ and $W$ on collision-free $h$-regular semigroups with the corrected floor formula $q=\lfloor ha'/b'\rfloor$; the Bacher-class identity $F=\mathcal B_q^{(h)}(n)+nC$ and its level-lock criterion; the classification of $F=\mathcal B_q(n)+1$ with the four triples $(4,3,4),(5,2,3),(5,2,5),(7,2,6)$ and two infinite families at $(7,2,6)$; the corrected Theorem 17 formula; a concentrated family with $W_0-\rho=\Phi_q(n)$ and a non-concentrated family with profile $(1,n-1,0,\dots,0)$; the type formula $t=m-s+s_h$ and $\alpha_q=s_h$; a depth-six family with $W_0<0$ and unbounded $|L|$; the smallest Eliahou-negative examples; and corrections to Bacher's preprint."),
    ("wilf-band-calculus", "Paper 23", "The band-polytope bound · exact calculus and non-attainment",
     r"Five integer bounds on the Eliahou number, the closed reduced formula for the band-polytope bound $L_q(n)$, the minimizers of $R_q(n)$ and $\mathcal B_q(n)$ from an explicit difference identity $E_k$, the chain $C_q(n)<R_q(n)\le\mathcal B_q(n)\le L_q(n)\le\Phi_q(n)$ for $q\ge5$ with all equality cases, non-attainment of $L_q(3)$ at $q\ge8$, and a general-profile strengthening with the monotone relaxation obstruction $E_6$ at $(8,3)$."),
    ("wilf-mechanical-tables", "Paper 24", "Mechanical Apéry tables and the Boolean classification",
     r"Mechanical necessity and realisability for every rational mechanical table, the exact level formula for saturated sumsets, and the classification of negative-gap Boolean activation tables for $8\le q\le16$: exactly the offset-survivors, with $5$, $9$, $17$ and $34$ tables at $q=12,14,15,16$, $65$ in all, each realised by an explicit concentrated semigroup."),
    ("wilf-conjecture-l", "Paper 25", "Conjecture L · proofs at depths seven and ten and equality outside the band regime",
     r"Conjecture L states that $F=W_0-\rho+nL_p\ge L_q(n)$ for every numerical semigroup of depth $q\ge4$. The paper proves $L_q(n)\ge\mathcal B_q(n)$ with equality exactly when $q\le6$, $n=1$ or $n\ge q$; proves $F\ge-19$ at $(7,3)$ and $F\ge-63$ at $(10,3)$ for every profile with $n=3$ by exact rational dual and box-tree certificates; gives $\delta(7,3)=-19$ and $-63\le\delta(10,3)\le-46$; proves equality in Conjecture L at the seven pairs $(7,2..6),(8,2),(8,7)$ outside the band regime; records the conflict grid (1699 of 1701 pairs); proves the integrality obstruction $d=\gcd(n,q)\mid F,\mathcal B_q,\Phi_q,L_q$ and the $(16,4)$ obstruction; and solves the AMED class $e=m-1$ with $F\ge q-2\ge2$ and sharp families. Version 2 proves the sharp $n=2$ bound $F\ge\Phi_q(2)=4-q$, refutes the prediction $\mathcal B_q(2)+\gcd(q,2)$ for every $q\ge9$, and proves $F\ge-1540$ at $(16,4)$."),
    ("wilf-codimension-stratified", "Paper 26", "Codimension-stratified bounds and interpolation in the codimension",
     "We study lower bounds on $F=W_0-\\rho+nL_p$ and on the Wilf number $W=e|L|-c$ in terms of the codimension $D=m-e$. We prove $F=n(n-1)(q-1)+q(n-1)D-nJ\\ge n(n-1)(q-1)-qD$, a piecewise-linear interpolation between the band numbers, and the exact minimum at codimensions $0,1,2,3$. For $n=2$ we prove $F\\ge2\\lceil q/(D+1)\\rceil-D-3+\\gcd(q,D+1)$, sharp for every $1\\le D\\le q-1$, the sharp line $f(q,D)\\ge4-q$, complete near-attainment tables for every depth, and exact $W_0$ minima. We prove the sharp bound on $W$ at $n=2$ and classify $W=0$ and $W=1$ in the strata $n\\le2$, $D=0$ and $q=2$; complete the pseudo-symmetric classification at $n=2$; prove symmetric $D=1$ realizability; and prove the sharp gluing bound $W\\ge m+2$ with non-attainment of the four extremal values."),
    ("wilf-shallow-target", "Paper 27", r"The shallow target $W_0\ge -p_q$: reductions, equality and the gap to Wilf",
     r"The paper studies the shallow target $W_0(S)\ge -p_q(S)$. It proves the boundary cases $|L|=q$ and $|L|\le q+1$, exact tree-edge and truncation formulas for the target slack, gluing descent, and the shifted-family cases $|B|=2$ and $n\ge q+1$. It compares the target with three open inequalities through exact slacks, gives two exact witnesses against scalar dominance, sharpened forms and a combined criterion, and proves that the target implies Wilf's conjecture. Version 2 proves the target for $\Delta=|L|-q\le q$ at $q\ge4$ and $\Delta\le q+1$ at $q\ge6$, classifies equality on $|L|=q+1$, proves the target and the equality case for symmetric, pseudo-symmetric and almost symmetric semigroups, proves deficit-sum bounds and partial results for (C1), (C2) and (C3), and tightens the localization of every target counterexample. Version 4 extends the target and equality exclusion through $\Delta\le q+2$, proves the C1 band and the quadratic range, refutes criterion (C) at $S_{65}$, and proves the downset inequality for symmetric and pseudo-symmetric semigroups. Version 5 proves the shallow target for every shifted-family semigroup, reduces Wilf equality with $e<m$ to $e=n=4$ and $p_q=0$, proves the ideal--Ap\'ery injection, and proves the $H$-, $G$- and $S4$ bounds at $E_0=1$. Version 6 proves the target for $s\le1$ and for $s\ge2$ with $n\ge s$, excludes equality on the layers $\Delta\le q+4$, $\Delta\le q+5$ ($q\ge6$) and $\Delta\le q+6$ ($q\ge7$), proves the sharper C1 pair bounds and the $q=2$ classification, and proves the $r=m$, almost symmetric, $q=2$ with $u>s$ and $\delta=2$ cases of the downset inequality. Version 7 proves the conductor inequality $C(S)=(m+e)|L|-2c\ge0$ for every numerical semigroup with equality exactly for $T_{m,q}$, settles the downset inequality for all ideals with $r=m$, proves the $G$-margin bound $G_{\mathrm{margin}}\ge4$ when $E_0=1$ and $r\ge e$ together with general $G$-margin ranges, proves the strict target on the diagonal $\Delta-q+1\ge5$, $q\ge2(\Delta-q+1)+2$, on the boundary $D=q-3$ and on the slice $T=0$, $\rho=0$, proves the target for $q=4$, $n=3$ and for $p_q=0$, $n\le4$, on Delgado's four-parameter family and on the Eliahou--Fromentin $B_3$ family, records the all-profile target ranges, and proves the type bound $t\ge4$ when $4\le e<m$ and $W=0$. Version 8 proves the refined witness-pair bound $s\le\max\{2D^2/q^2+D/q,\,(2D+1)^2/(16q-24)\}$ for $q\ge4$ with its clean ranges and equality restriction, excludes equality on every layer $\Delta\le q+7$, proves the target on the slice $h\le3$, and proves the strict bound $\operatorname{slack}\ge4(e-1)+1$ for $E_0=1$, $r<e$, $q\ge3$, together with the $q=2$ and $r=1$ $S4$ formulas. Version 9 proves the target strictly on the slice $h=4$, proves the target on the whole $T=0$ slice with equality classification, proves LB2 and its sufficient criterion, closes the boundary $D=q-2$, excludes equality for $q=4$, $n=3$ and eighteen further layers, proves the refined lower bound and diagonal complement results, exhibits an infinite $h=5$ slack-3 family, and reduces the $E_0$ corner shape $(1,2,2)$ to two local shapes. Version 10 proves the principal $S4$ bound for every principal ideal with its equality classification, the deficit-counting criterion for general $r$, a depth-two semigroup attaining the $H$-margin $2$ with $E_0=2$, the reduction of the $E_0$ shape $(1,1,2)$ to the finite box $q\le142$, $m\le2966$, and the elimination of the $E_0$ shape $(1,2,2)$."),
    ("wilf-cross-domain-obstructions", "Paper 28", "Cross-domain obstructions \u00b7 matching, Hilbert functions, sumsets and tree leaves",
     "We test seven relaxations of Wilf's conjecture from neighbouring fields and record an exact obstruction for each route: fractional weighted matching and the $q=25$ matching wall; semimodule and good-semigroup bounds; Hilbert functions of the Ap\'ery and conductor algebras; rational faces of the relaxed Kunz polyhedron; carry-layer residue sumsets; and Cisto tree transforms. Every finite claim has a public exact checker."),
    ("wilf-positioned-semigroups", "Paper 29", "Positioned semigroups \u00b7 second-type gap bound",
     "Every positioned numerical semigroup satisfies the conjecture of Wilf. For $F\\ge2m$ the proof gives $d\\le2|L|$, where $d$ counts the second-type gaps. The almost-positioned map of Proposition 37 is sufficient for every $m+1\\in S$ and necessary for all second-type gaps only for almost-positioned semigroups; $O_5$ is the unique smallest counterexample to $d\\le2|L|$. No fixed affine bound $d\\le c_0|L|+c_1$ exists; for $c_0=2$ the exact windows $c_1=4,5$ reduce to genus 13 and 17 and are excluded by exact checks."),
    ("wilf-monomial-apery", "Paper 30", "Monomial ideals and the cumulative Ap\'ery quotient \u00b7 exact lengths and walls",
     "The cumulative Ap\'ery quotient $Q_w$ has exact length $\ell(Q_w)=d_q$ for $w\ge q-1$ and $q\ge2$. The literal colon-ideal transfer of the monomial-ideal inequality fails in the semigroup ring. A collision-free polynomial cover transfers the source statements to a monomial ideal in $n-1$ variables. The one-variable census covers $2\\,413$ semigroups of genus at most $13$. The five candidate lower bounds on the original embedding dimension all fail."),
    ("wilf-universal-genus", "Paper 31", "The universal genus bound \u00b7 redundancy and frontier measurements",
     "Hellus, H\u00fcbl and Rechenauer\'s bound $e+g\\ge2m-1$ and $g\\ge2m-e-1$ holds for every numerical semigroup, with equality exactly when $F\\le2m-1$ and every minimal generator is at most $2m-1$. Its series form is $|L|\\le(q-2)m+e+1-\\rho$. For a counterexample to Wilf\'s conjecture it gives $3(|L|-1)<(3q-5)m$, weaker than $m\\ge20$ at the open cells. The bound is redundant on the negative locus of $W_0$ (slack at least $6$, and at least $13$ under the known bounds) and is implied by the level and profile identities when $q\\ge4$, $n\\ge5$ and $W<0$. It is verified on all $2\\,413$ semigroups of genus at most $13$ ($468$ equality cases, $1\\,750$ minimal generators at least $2m$, minimum slack $1$ for $q\\ge3$). The four frontier cells $(4,40)$, $(5,39)$, $(6,42)$ and $(7,43)$ have $13\\,221\\,060$, $17\\,931\\,541$, $20\\,073\\,441$ and $14\\,104\\,928$ formal rows. The cut removes no row and no key on the saved survivor rows, the $K=12$ data or the $40\\,930$ completion frontier lines."),
    ("wilf-etame-matching", "Paper 32", "The $e$-tame matching hypothesis \u00b7 proved families and residue obstructions",
     "The $e$-tame matching hypothesis $e(S)\\vm(G(S))\\ge2|X\\cap D|$ implies Wilf's inequality for special semigroups. It is proved for matching number at most two, embedding dimension at most three, depth two, small multiplicity, two-generated, symmetric and pseudo-symmetric special semigroups, scalar lifts and two infinite equality families. The exact audit covers $12\,335\,636$ semigroups plus $2\,909\,592$ boundary semigroups and classifies all $2\,000\,853$ equality cases. A capping filtration reduces the hypothesis to terminal special Kunz vectors. Residue injection and value-level walls are recorded, and residue/Kunz structure kills the two parameter walls F1 and F2."),
    ("wilf-etame-rit-n3", "Paper 33", "Residue-injection tameness for three-variable downsets \u00b7 families, audits, walls, 2D matching and the corner wall through forty",
     "Residue-injection tameness for a three-variable downset asks whether $(|X_1|+1)\\vm(G(X))\\ge2|D(X)|$ when $X$ admits an injective linear residue map modulo $|X|$. The case $|X_1|\\le2$ reduces to the two-variable theorem. The triangular books $B_r$ and rectangular books $R_{r_1,r_2,c}$ give infinite equality and positive-margin families, and the book $B_r$ is the full divset model of $S_r=\\langle r^2,r^2+1,r^2+r,r^2+r+1\\rangle$. The simplex and the infinite family $Y_d=B_{d+1}\\cup\\{(1,1,0)\\}$ admit no residue injection, and a cycle-boundary inequality bounds $\\gcd(\\varphi(\\alpha),m)$. Every three-corner downset satisfies the inequality without injection. Exact audits cover all $198\,832$ downsets of size at most $20$ ($320$ wild, none injective), all $161\,421$ downsets of degree at most $4$ ($12\,521$ wild, none injective), and the boxes $4\\times4\\times4$, $5\\times3\\times3$, $5\\times4\\times3$ and $4\\times4\\times3$. Version 2 proves the two-page corner bound and sharp families, certifies all 422,119 c=4,5 shapes of size at most 23 as tame, proves the 2D sum-graph matching and odd-cylinder theorem, constructs the equality family P_d, records 14 minimal wild orbits and extends the RIT/RIT_m wall through size 26. Version 3 proves the 2D sum-graph matching theorem $\\vm(G(X))\\ge\\lfloor|X|/2\\rfloor-1$ for every finite 2D downset and the strong middle-layer bound $\\gamma(Y)\\ge\\lfloor n/2\\rfloor+1$; it settles even cylinders with margin at least $4(2h+1)$ or $2(2h+1)$, makes RIT$_m$ unconditional for two-variable downsets with $|X_1|=2$, refutes the LB2-geo bound with a five-corner shape of size $107$ and an infinite even-dilation family, and extends the exact RIT/RIT_m wall through $37\\,801\\,061$ downsets of size at most $32$ ($111\\,314$ wild shapes, all containing one of the 14 minimal wild patterns). Version 4 proves the complete three-corner equality classification for all sizes, proves that a coprime pair $p_i=d_i+1$ gives an injection for $P_{\mathbf d}$ and refutes the earlier injection test at $\mathbf p=(3,3,6)$, proves a row-reflection Lemma L2 and a sequential box-matching lemma, refutes the standalone bound $|U_+|\le4\nu_U$, extends the exact corner-bound wall through size $40$ (all $885\,638\,397$ shapes with $|X_1|=3$; all $3\,833\,050$ high-corner shapes fail injection), proves the saturation lemma and exact simplex-boundary theorem for $2\le d\le13$, and proves the prime moment obstruction with the reduction to $3t^2+5=2^A5^B$. The general three-variable statement is open; exact checkers for the fourth campaign are in `checks/wilf-etame-rit-n3/v4/` and the third-campaign checkers in `checks/wilf-etame-rit-n3/v3/`."),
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

REFERENCES = [
    {"key": "wilf1978", "label": "Wilf 1978",
     "cite": "H. S. Wilf, <em>A circle-of-lights algorithm for the “money-changing problem”</em>, Amer. Math. Monthly 85 (1978) 562–565.",
     "url": "https://doi.org/10.2307/2320864",
     "simple": "Poses the inequality $e|L|\\ge c$ now called Wilf's conjecture."},
    {"key": "fgh1987", "label": "Fröberg–Gottlieb–Häggkvist 1987",
     "cite": "R. Fröberg, C. Gottlieb, R. Häggkvist, <em>On numerical semigroups</em>, Semigroup Forum 35 (1987) 63–83.",
     "url": "https://doi.org/10.1007/BF02573091",
     "simple": "Proves $g\\le t\\,n$ for the type $t$; hence $t\\le e-1$ implies Wilf's inequality."},
    {"key": "moscariello2015", "label": "Moscariello–Sammartano 2015",
     "cite": "A. Moscariello, A. Sammartano, <em>On a conjecture by Wilf about the Frobenius number</em>, Math. Z. 280 (2015) 47–53.",
     "url": "https://doi.org/10.1007/s00209-015-1412-0",
     "simple": "Studies the equality case $W(S)=0$ and poses the equality question in the conjectures table."},
    {"key": "dhayni2016", "label": "Dhayni 2016",
     "cite": "M. Dhayni, <em>Wilf's conjecture for numerical semigroups</em> (2016), arXiv:1610.08726.",
     "url": "https://arxiv.org/abs/1610.08726",
     "simple": "An exact floor-sum criterion on the Apéry set, equivalent to Wilf's conjecture."},
    {"key": "delgado2018", "label": "Delgado 2018",
     "cite": "M. Delgado, <em>On a question of Eliahou and a conjecture of Wilf</em>, Math. Z. 288 (2018) 595–627.",
     "url": "https://arxiv.org/abs/1608.01353",
     "simple": "Constructs families with every Eliahou number and counterexamples with negative Eliahou number."},
    {"key": "eliahou2018", "label": "Eliahou 2018",
     "cite": "S. Eliahou, <em>Wilf's conjecture and Macaulay's theorem</em>, J. Eur. Math. Soc. 20 (2018) 2105–2129.",
     "url": "https://doi.org/10.4171/JEMS/807",
     "simple": "Introduces the Eliahou number and uses Macaulay's theorem on Hilbert functions of graded algebras."},
    {"key": "ef2019", "label": "Eliahou–Fromentin 2019",
     "cite": "S. Eliahou, J. Fromentin, <em>Near-misses in Wilf's conjecture</em>, Semigroup Forum 98 (2019) 285–298.",
     "url": "https://arxiv.org/abs/1710.03623",
     "simple": "Conjectures 4.2 and 4.3 on depth-four near-misses; 4.2 is proved here (Paper 1, Paper 14) and 4.3 is refuted (Paper 2)."},
    {"key": "eliahou2020", "label": "Eliahou 2020",
     "cite": "S. Eliahou, <em>A graph-theoretic approach to Wilf's conjecture</em>, Electron. J. Combin. 27 (2020), #P2.15.",
     "url": "https://doi.org/10.37236/9106",
     "simple": "Defines the Apéry graph $G(S)$ and proves $|P|\\ge m/3$ implies Wilf's inequality."},
    {"key": "eliahou2024", "label": "Eliahou 2024",
     "cite": "S. Eliahou, <em>Divsets, numerical semigroups and Wilf's conjecture</em>, preprint hal-04234167v5 (2024).",
     "url": "https://hal.science/hal-04234167v5",
     "simple": "Defines divset models of Apéry sets and proves Wilf's conjecture for $|P|\\ge m/4$ when $m\\mid c$."},
    {"key": "delgado2020", "label": "Delgado 2020",
     "cite": "M. Delgado, <em>Conjecture of Wilf: a survey</em>, in Numerical Semigroups, Springer INdAM Series 40 (2020).",
     "url": "https://arxiv.org/abs/1902.03461",
     "simple": "Survey of known cases, the Eliahou number, the type and the open questions."},
    {"key": "ema2021", "label": "Eliahou–Marín-Aragón 2021",
     "cite": "S. Eliahou, D. Marín-Aragón, <em>On numerical semigroups with at most 12 left elements</em> (2021), arXiv:2006.01480.",
     "url": "https://arxiv.org/abs/2006.01480",
     "simple": "Proves Wilf's conjecture for $|L|\le12$."},
    {"key": "kliem2022", "label": "Kliem–Stump 2022",
     "cite": "J. Kliem, C. Stump, <em>A new face iterator for polyhedra and for more general finite locally branched lattices</em>, Discrete Comput. Geom. (2022).",
     "url": "https://arxiv.org/abs/1905.01945",
     "simple": "Face enumeration used in the exact checks that reach multiplicity $m\\le19$."},
    {"key": "almi2023", "label": "Almirón–Moyano-Fernández 2023",
     "cite": "P. Almirón, J. J. Moyano-Fernández, <em>Eliahou number, Wilf function and concentration of a numerical semigroup</em>, Quaest. Math. 46 (2023) 761–774.",
     "url": "https://arxiv.org/abs/2104.03793",
     "simple": "Estimates the minimal positive Wilf function through the concentration; studies negative Eliahou numbers."},
    {"key": "zhai2013", "label": "Zhai 2013",
     "cite": "A. Zhai, <em>Fibonacci-like growth of numerical semigroups of a given genus</em>, Semigroup Forum 86 (2013) 634–662.",
     "url": "https://doi.org/10.1007/s00233-012-9456-5",
     "simple": "The asymptotic question on $L/c$ at fixed embedding dimension studied by Svoray 2026."},
    {"key": "bruns2020", "label": "Bruns–García-Sánchez–O'Neill–Wilburne 2020",
     "cite": "W. Bruns, P. García-Sánchez, C. O'Neill, D. Wilburne, <em>Wilf's conjecture in fixed multiplicity</em>, Internat. J. Algebra Comput. 30 (2020).",
     "url": "https://arxiv.org/abs/1903.04342",
     "simple": "Polyhedral cones and the Wilf game on the Apéry poset; proves Wilf's conjecture for multiplicity $m\\le18$."},
    {"key": "cisto2022", "label": "Cisto 2022",
     "cite": "C. Cisto, <em>On some numerical semigroup transforms</em>, Algebra Colloq. 29 (2022) 509–526.",
     "url": "https://arxiv.org/abs/2209.05803",
     "simple": "The transform $A(S)=(S\\cup\\{h\\})\\setminus\\{m(S)\\}$ keeps $F$, $g$ and $|L|$ and changes only the embedding dimension."},
    {"key": "singh2025", "label": "Singh–Srinivasan 2025",
     "cite": "S. Singh, H. Srinivasan, <em>Wilf inequality is preserved under gluing of semigroups</em> (2025).",
     "url": "https://arxiv.org/abs/2306.09876",
     "simple": "A gluing of two Wilf semigroups is Wilf."},
    {"key": "branco2026", "label": "Branco–Faria–Rosales 2026",
     "cite": "M. B. Branco, M. C. Faria, J. C. Rosales, <em>Almost-positioned numerical semigroups</em> (2026), arXiv:2612.22934.",
     "url": "https://arxiv.org/abs/2612.22934",
     "simple": "Defines almost-positioned semigroups and proves Wilf's conjecture for them by a map with fibres of size at most two."},
    {"key": "spirito2017", "label": "Spirito 2017",
     "cite": "D. Spirito, <em>Wilf's conjecture for numerical semigroups with large second generator</em> (2017), arXiv:1710.09245.",
     "url": "https://arxiv.org/abs/1710.09245",
     "simple": "Proves Wilf's conjecture for large embedding dimension when $a_2>(c+m)/3$ and $m$ is below a quadratic threshold."},
    {"key": "svoray2026", "label": "Svoray 2026",
     "cite": "Y. Svoray, <em>A proof of Wilf's conjecture and its equality case for (almost) every numerical semigroup</em> (2026), arXiv:2612.15621.",
     "url": "https://arxiv.org/abs/2612.15621",
     "simple": "Reduces Wilf's conjecture to a finite computation; proves $e=4$ and $n\\le4$."},
    {"key": "schub2026", "label": "Schub 2026",
     "cite": "S. Schub, <em>Wilf's inequality at small ordinarization number</em> (2026), DOI 10.5281/zenodo.24663411.",
     "url": "https://doi.org/10.5281/zenodo.24663411",
     "simple": "With the ordinarization number $r$, a counterexample has $g<(r+4)^2$; verified for all genera with $r\\le12$; a family has $g/r^2\\to1/2$."},
    {"key": "marashdeh2026", "label": "Marashdeh 2026",
     "cite": "M. F. Marashdeh, <em>An upper bound for the type of a numerical semigroup, and a reduction of Wilf's conjecture</em> (2026), arXiv:2608.12531.",
     "url": "https://arxiv.org/abs/2608.12531",
     "simple": "Bounds the type $t\\le e-1+\\Xi(S)$ and proves $g\\le e-1+t(n-1)$, reducing Wilf's conjecture to a $c$-free, $n$-free inequality."},
    {"key": "delf2025", "label": "Delgado–Eliahou–Fromentin 2025",
     "cite": "M. Delgado, S. Eliahou, J. Fromentin, <em>A verification of Wilf's conjecture up to genus 100</em>, J. Algebra (2025).",
     "url": "https://arxiv.org/abs/2310.07742",
     "simple": "Computer verification up to genus 100 (and 120 when $m$ divides $c$), using $e\\ge m/3$ and semigroup-tree trimming."},
    {"key": "dkm2026", "label": "Delgado–Kumar–Marion 2026",
     "cite": "M. Delgado, N. Kumar, C. Marion, <em>On counting numerical semigroups by maximum primitive and Wilf's conjecture</em>, J. Pure Appl. Algebra (2026).",
     "url": "https://arxiv.org/abs/2501.04417",
     "simple": "Counting by maximum primitive; a lower bound $|S\\cap(m,2m)|\\ge\\sqrt{2m}$ implies Wilf's conjecture."},
    {"key": "dk2026", "label": "Delgado–Kumar 2026",
     "cite": "M. Delgado, N. Kumar, <em>Algorithms for numerical semigroups with fixed maximum primitive</em> (2026), arXiv:2512.23891.",
     "url": "https://arxiv.org/abs/2512.23891",
     "simple": "Algorithms for fixed maximum primitive and a list of known sufficient conditions for Wilf's conjecture."},
    {"key": "bacher2026", "label": "Bacher 2026",
     "cite": "A. Bacher, <em>Families of Eliahou semigroups linked to Farey intervals</em> (2026), arXiv:2604.25051.",
     "url": "https://arxiv.org/abs/2604.25051",
     "simple": "Eliahou-semigroup families; concentrated Bacher semigroups refute the ordinary $\\Phi_q$ bound at $(18,10)$ and $(78,5)$."},
    {"key": "herzog2014", "label": "Herzog et al. 2014",
     "cite": "J. Herzog et al., <em>On the defining equations of the tangent cone of a numerical semigroup ring</em>, J. Algebra (2014).",
     "url": "https://consensus.app/papers/details/w:b00db8ec-7257-42c1-8550-f80589877ee0/",
     "simple": "Defining equations and Betti numbers of the tangent cone of a numerical semigroup ring."},
    {"key": "betti2018", "label": "Betti numbers 2018",
     "cite": "<em>Betti Numbers for Numerical Semigroup Rings</em>, Springer Proc. Math. Stat. 238 (2018) 133–157.",
     "url": "https://doi.org/10.1007/978-3-319-90493-1_8",
     "simple": "A survey of Betti numbers of numerical semigroup rings."},
    {"key": "kw2025", "label": "González-Sánchez–Singh–Srinivasan 2025",
     "cite": "M. González-Sánchez, S. Singh, H. Srinivasan, <em>The Betti Numbers of Kunz–Waldi Semigroups</em> (2025), arXiv:2503.16736.",
     "url": "https://arxiv.org/abs/2503.16736",
     "simple": "Betti numbers of Kunz–Waldi semigroup rings and their Apéry posets."},
    {"key": "kw2026", "label": "González-Sánchez et al. 2026",
     "cite": "M. González-Sánchez et al., <em>KW Semigroups — Their Betti Numbers, Apéry Posets and Tangent Cones</em> (2026), arXiv:2605.27035.",
     "url": "https://arxiv.org/abs/2605.27035",
     "simple": "Betti numbers, Apéry posets and tangent cones of Kunz–Waldi semigroups."},
    {"key": "danna2023", "label": "D'Anna–Moscariello 2023",
     "cite": "M. D'Anna, A. Moscariello, <em>Bounds for invariants of numerical semigroups and Wilf's conjecture</em>, Math. Z. 304 (2023), Paper 35.",
     "url": "https://doi.org/10.1007/s00209-023-03295-6",
     "simple": "Bounds the type $t\\le(e-2)(|L|-q+1)+2$; gives $W_0\\ge(e-2)(q-1)-1\\ge0$ on the almost symmetric class (Paper 17 v3)."},
    {"key": "kaplan2021", "label": "Kaplan–O'Neill 2021",
     "cite": "N. Kaplan, C. O'Neill, <em>Numerical semigroups, polyhedra, and posets I: the group cone</em>, Combinatorial Theory 1 (2021).",
     "url": "https://arxiv.org/abs/1912.03741",
     "simple": "Faces of the group and Kunz cones are indexed by finite posets; defines the Apéry poset."},
    {"key": "chappelon2013", "label": "Chappelon–Ramírez Alfonsín 2013",
     "cite": "J. Chappelon, J. Ramírez Alfonsín, <em>On the Möbius function of the locally finite poset associated with a numerical semigroup</em> (2013).",
     "url": "https://arxiv.org/abs/1209.1880",
     "simple": "Computes the Möbius function of the semigroup poset $(\\mathbb Z,\\le_S)$; no Wilf bound."},
]

REF_BY_KEY = {r["key"]: r for r in REFERENCES}

IDEA = r"""**Wilf's conjecture** [[wilf1978]] asks whether $e\,|L|\ge c$ for every numerical semigroup $S\subseteq\mathbb N$. The programme studies the inequality through the **Eliahou number** $W_0$ [[eliahou2018]], the **Apéry set** $X=\operatorname{Ap}(S,m)$ and the **depth** $q=\lceil c/m\rceil$ [[ef2019]]. The table below fixes every symbol used on this page. Exact identities: $W=W_0+p_q(|L|-q)=p_q|L|-(c-n|L|)$ and $qW=|L|W_0-(|L|-q)(n|L|-c)$. The **completion inequality** is $|L|W_0\ge(|L|-q)(n|L|-c)$ for $n|L|<c$."""

FORMAL = r"""With the symbols of the table, the **Key Lemma** of the programme is $W_0(S)-\rho(S)\ge\Phi_q(n)$ for concentrated profiles, and its unshifted companion is $W_0(S)\ge\Phi_q(n)$ for all profiles. The strong concentrated form fails at $(q,n)=(12,5)$, $(14,4)$ and $(20,3)$; the ordinary form fails at the Bacher semigroups $(18,10)$ and $(78,5)$ [[bacher2026]]."""

METHODS = r"""The algebra is the standard graded quotient of the Apéry diagram and condensed Macaulay [[eliahou2018]]. Graph, poset and cone methods: the Apéry graph $G(S)$ [[eliahou2020]], divset models [[eliahou2024]], the Wilf game on the Apéry poset [[bruns2020]], the group and Kunz cones [[kaplan2021]], and Möbius-function studies of semigroup posets [[chappelon2013]]. Type and socle bounds: [[fgh1987]], [[marashdeh2026]]. Homological leads: Betti numbers and tangent cones of numerical semigroup rings [[herzog2014]], [[betti2018]], [[kw2025]], [[kw2026]]. Transforms and gluing: [[cisto2022]], [[singh2025]]. Ordinarization and near-miss families: [[schub2026]], [[bacher2026]]. Standard references and surveys: [[delgado2018]], [[delgado2020]], [[dhayni2016]], [[almi2023]], [[ema2021]], [[kliem2022]], [[dkm2026]], [[dk2026]]."""

SIMPLE_PROVED = [
    r"**Positioned semigroups (Paper 29 v1):** every positioned numerical semigroup satisfies the conjecture of Wilf; when $F\ge2m$ the proof gives $d\le2|L|$. The map of Proposition 37 for almost-positioned semigroups is sufficient for every $m+1\in S$ and necessary for all second-type gaps if and only if the semigroup is almost-positioned. The bound $d\le2|L|$ is equivalent to $3c\ge4g$, implies $W\ge0$, and fails first at $O_5$. No fixed affine bound $d\le c_0|L|+c_1$ holds; the cases $c_0=2$, $c_1=4,5$ reduce to exact genus 13 and 17 windows and are excluded.",
    r"**Cross-domain obstructions (Paper 28 v1):** the fractional weighted-matching bound $\tau(X)\ge|V|+\mu_f(G)$ on the Eliahou graph with its sharp special case $m\mid c$, and the failure of the value-level matching relaxation for every $q\ge26$; the exact Ap\'ery-module identity, the sharp semimodule threshold and the false Almir\'on--Moyano-Fern\'andez bound conjecture; good Wilf for Gorenstein two-branch value semigroups and the fiber-product formula; the Hilbert-function bounds $n+q-1\le|L|\le\binom{n+q-1}{q-1}$, the $E_6$ obstruction and the pure-power exclusion; an infinite rational violating family on bad Kunz faces; the carry-Kunz inequality, the decomposable-level identity and the subgroup bound $p_q\ge m-|H|$; the $m$-free Cauchy--Davenport and $d_q\le|L|$ refutations; and the Cisto transform monotonicity, two refuted remarks and the simultaneous-leaf family.",
    r"**Depths four to nine, every profile:** every numerical semigroup of depth $q\le9$ satisfies $W_0\ge\Phi_q(n)$ (depth 4: Paper 14 for all profiles and Paper 1 for concentrated profiles; depths 5 to 8: Paper 5 and Paper 6; depth 9: the project record with 150,656 exact dual certificates).",
    r"**Depths ten to twenty-eight, every profile where proved:** every depth-ten semigroup satisfies the corrected bound $W_0\ge B_{10}(n)$ for every $n$ (Paper 12 and the project record: 720,216 exact dual certificates, 359,856 for $n\le8$ and 360,360 for $n=9$). At depths eleven and twelve the same method gives $W_0\ge B_q(n)$ for every profile and every $n$ (Paper 12). At depths 13-16 the bound $W_0\ge B_q(n)$ holds for every profile and every $n$ (Paper 12 v20). At depth 17 it holds for every $n\ge1$ (Paper 12 v20: cap polytope, 175 cap certificates, 5,442 dual records); at depths 18 to 22 it holds for every profile and every $n$ (Paper 12 v20: 40,885 dual records). At depths 23, 24, 25, 26 and 27 it holds for every profile and every $n$ (Paper 12 v20: 12,413, 14,349, 16,579 and 5,107 exact dual records on 2,247, 2,687, 3,655 and 2,965 profiles at depths 23-26; at depth 27 the 4,048 residual profiles split into 2,092 certified in 4,630 records with minimum exact lower bound 14 and 1,956 margin-covered, and the 51 boundary profiles use 204 coarse-cell records). At depth 28 it holds for every profile and every $n$ (Paper 12 v20: the 4,984 residual profiles split into 2,651 certified in 4,946 exact dual records with minimum exact lower bound $52110783413/10000000000$ at $n=14$ and $p=(5,9,0^{24})$ and 2,333 margin-covered, with 212 boundary records for 53 profiles; no depth-28 profile is open, and two further independent packages certify the same 395 profiles with 1,313 and 854 records). The open cases start at depth 29. The diagonal-chain cap bound, the exact cap table for $17\le q\le200$ (19,228 records) and the margin bound reduce the residuals at depths 23-28. The support-$\{1,2\}$ $n=3$ minima at $q=9$ are $-9$, $0$ and $-1$ (three profiles), at $q=8$ they are $-6,1,-3$, and at $q=10$ they are $-10,-1,-6$; at $q=4$, $n=4$ the four minima are $4,0,-4,4$; all fifteen depth-3 profiles with $n=4,5,6$ have exact minima, and cell-wise $n=4$ lower bounds are recorded at $q=3,\dots,8$; 94 of the 148 non-concentrated Farey exception profiles are proved, leaving 54; and the Boolean truncation-defect condition is classified for every $q\ge4$ and $n\ge2$: for $n\ge5$ it holds if and only if $n=5$ with $q\in\{8,12\}$, or $n\ge6$ with $5\le q\le n-1$ or $q=an+b+1$, $1\le a\le n-3$, $1\le b\le n-2-a$; it fails for $n=2,3,4$ at every $q\ge4$; and for $n\ge5$ and $T=(n-1)(n-2)$ it holds at $q\ge T$ exactly at $q=T$ with equality, and fails strictly for $q>T$ (Paper 12 v20).",
    r"**Corrected bounds at every depth:** the concentrated bound $W_0-\rho\ge B_q(n)$ holds for every $q\ge4$ (Paper 6), and the general-profile band bound $W_0-\rho+nL_p\ge B_q(n)$ holds for every profile and every $q\ge4$ (Paper 8).",
    r"**Sharpness:** for every $q\ge7$ and $2\le n\le q-1$, the profile-corrected bound is never attained: $W_0-\rho+nL_p\ge B_q(n)+1$ (Paper 11). For concentrated profiles the exact band-polytope minimum is $L_q(n)=\min_{1\le k\le q}F_k(q,n)$, with $L_q(n)\ge B_q(n)+1$ and equality only at $(7,2)$ (Paper 11 v6).",
    r"**Bacher families (Paper 22 v2):** for collision-free $h$-regular semigroups the invariants $d_q$, $p_q$, $q$, $|L|$, $W_0$ and $W$ are given by exact formulas in the Farey parameters, with $q=\lfloor ha'/b'\rfloor$; the Bacher-class identity $F=\mathcal B_q^{(h)}(n)+nC$ classifies $F=\mathcal B_q(n)+1$ at the four triples $(4,3,4),(5,2,3),(5,2,5),(7,2,6)$; the explicit family $\widehat S(h,a/b,\Delta)$ with $h=q-1$ and $a/b=(q-2)/(q-3)$ satisfies $W_0-\rho=\Phi_q(n)$, and a non-concentrated family has profile $(1,n-1,0,\dots,0)$ and the same value; the Ap\'ery poset is multiset containment plus isolated top elements and $t=m-s+s_h$, $\alpha_q=s_h$; and the Theorem 17 formula is corrected to $E=s_h(h+\ell-1)/(\ell-1)-\ell>0$.",
    r"**Strong-failure threshold:** the smallest $\rho$ for which $W_0\ge\Phi_q(n)>W_0-\rho$ is $\rho_{\min}=1$, reached at $(q,n)=(25,8)$; the literal minimum over all strong failures is $0$ (Bacher semigroups [[bacher2026]]).",
    r"**Sparse ranges:** $W\ge0$ for $|L|\le19$ at every depth (Paper 20 v11), for all $q\ge2$ with $|L|\le3q-1$ (Paper 20), for $q\ge12$ with $|L|\le2q+18$ and for $q\ge10$ with $|L|\le2q+13$ (Paper 20), for $q\ge12$ with $|L|\le2q+12$ (Paper 11), for $q\ge26$ with $|L|\le2q+50$ and with $|L|\le3q+6$ (Paper 20 v11), for $q=41$ with $|L|\le141$ and for $42\le q\le50$ with $|L|\le3q+17$ (Paper 20 v11), for dominance-failing deficits at $q\ge41$ with $|L|\le\lfloor(7q-7)/2\rfloor$ (Paper 20 v11), for $q\ge41$ with $|L|\le3q+35$ (Paper 21 v14), for $19\le q\le25$ with $|L|\le2q+52$ (Paper 20 v11), and at the 14 small-depth layers $(5,21)$, $(6,22)$, $(7,24)$, $(8,30)$, $(9,31)$, $(10,42)$, $(11,45)$, $(12,49)$, $(13,50)$, $(14,53)$, $(15,56)$, $(16,59)$, $(17,62)$, $(18,65)$ (Paper 20 v11); the small depths $4\le q\le18$ with $|L|\le(20,23,27,31,35,39,45,48,52,56,62,65,68,70,73)$ at $q=4,\dots,18$ (Paper 20 v11); the sharper positive-target bound $D\le P_{\mathrm{pos}}+\alpha_q$, the $p_q=1$ bound $|L|\ge2q+46$ and the exclusion of the formal frontier signature at $q=26$, $|L|=88$ (Paper 20 v11); and $W\ge0$ for $19\le q\le25$ and $|L|\le2q+52$, so every counterexample at these depths has $|L|\ge2q+53$ (Paper 20 v11); and the $q=9$, $p_q=1$ frontier $|L|\ge54$ (Paper 21 v14).",
    r"**Two left primitives:** if $|P\cap L|=2$, then $W_0\ge0$ at every depth, so $W\ge0$ (Paper 4).",
    r"**Near-miss structure and top-heavy exclusion:** every minimal-depth counterexample is top-heavy ($\alpha_q\ge1$); conductor truncation gives exact identities for the change in $W_0$ and $W$; every minimal-depth counterexample has $|L|\ge41$ at $q=4$, $|L|\ge40$ at $q=5$, $|L|\ge43$ at $q=6$, $|L|\ge43$ at $q=7$ and $|L|\ge46,49,53$ at $q=8,9,10$ (Paper 15 v22); no semigroup with $|L|=15,\dots,39$ at $q=5$ or $|L|=18,\dots,41$ at $q=6$ satisfies the top-heavy signature conditions, the frontier cells being excluded by the Hilbert--Macaulay linear-programming obstruction, the sharpened level window and the level-freezing search; no type-I minimal-depth counterexample at $q=4$ has $n\le16$; all $415$ concentrated depth-four $K=8$ signatures have no $W<0$ realization; all $61$ $K=6$ signatures have no $W<0$ realization; every concentrated depth-four $K=9$ signature has no $W<0$ realization (all $941$ signatures: $403$ forced-both, every $p_4\ge1$ case, and the $13\,434$ reduced $p_4=0$ cases over $12\,625\,360\,209$ nodes); all $2\,043$ concentrated depth-four $K=10$ signatures have no $W<0$ realization; every concentrated depth-four $K=11$ signature has no $W<0$ realization (all $4\,015$ signatures: $1\,172$ forced-both over $46\,687$ cases and $48\,058\,881$ nodes, and $2\,586$ non-forced over $129\,065$ cases and $104\,804\,216$ nodes); every semigroup with $7\le q\le10$ and $m\le36$, with $7\le q\le9$ and $m\le38$, or with $q=10$ and $m\le37$, satisfies Wilf's inequality; concentrated depth-four signatures with seven left primitives satisfy Wilf\'s inequality for every multiplicity; both formal signatures are excluded by the linear program, by the optimal additive inequality with constant $3$ and by a perfect-basis obstruction; the constant $3$ is already optimal under the weaker condition $W_{\rm fake}<0$ by an explicit family and an audit of the earlier sample; for level-one concentrated semigroups we prove an exact identity, quadratic lower bounds under $W<0$, the top-primitive bound $p_q\ge m-q(\tau-1)-1$, the bound $m(L-q)<L(q\tau-q+1-n)$, a high-support exclusion at $q=4$ and two $q=4$ consequences; the level-three capacity bound for $p_3=0$ is sharp on the type-I frontier; an explicit family shows the full relaxation cannot bound $|L|$; the three $K=9$ non-forced reduction lemmas are formalized in Lean 4; version 21 excludes the depth-four cells through $|L|=39$, completes $K=6$ and $K=8$, and records the $K=7$ $p_4\ge6$ wall and the exact partial $K=12$ walls; version 22 excludes $(6,42)$, giving $|L|\ge43$ at $q=6$, extends the direct Kunz box through $m=39$ at $q=7,8$, completes $p_4=6,\dots,25$ for four $K=7$ signatures, records the updated $K=12$ and $K=13$ walls and the partial walls at $(4,40)$, $(5,39)$, $(7,43)$, $(10,38)$ and $(9,39)$, and gives the $n=16$ type-I screen with $82$ residual rows; version 23 excludes $(4,40)$ and $(5,39)$, giving $|L|\ge41$ at $q=4$ and $|L|\ge40$ at $q=5$, excludes the $n=16$ type-I row set, extends $K=7$ through $p_4=36$, updates the $K=12$ non-forced and direct Kunz walls, and proves uniform Macaulay inequalities (Paper 15 v23).",
    r"**Graph and type invariants (Paper 19 v7):** the graph--type identity $|V(G)|=m-1-t$, the sharpened type bounds $t\le(e-2)(|L|-q+1)+1$ and $t\le(e-2)(|L|-q)+1$ for $e<m$, the strict bound $t\le(e-2)\tau$ for $\tau\ge2$, the $\tau=1$ locus, the equality classifications at depths two and three, $|L|\ge q+2$ when $3\le e<m$ and $W\le0$, tree-edge dynamics, the offset inequality, Wilf for $|L|\le19$, Conjecture 4.9 of Marashdeh for $q\le2$ and on every gluing and dilation, exact sumset identities for $L$, the cases $K=5$ for all $m$, $K=6$ for $m\ge26$ and $K=7$ for $m\ge38$, refined deficit bounds for the $|L|=20$ cell, the direct Eliahou-negative family with unbounded $n$, the minimum-genus results for the questions of Delgado, the gluing and dilation transformation laws, the equality classifications through genus 33, the Eliahou-graph census through genus 29, $K_g=7$ and $K_g=8$ ($m\ge44$) implying $W\ge0$, the top-window lemma and identity B, and the fixed-genus bound $(e-1)|L|\ge2(m-1)$ for $m\le g\le2m-2$ with the single exception $(9,13)$.",
    r"**Conjecture L for general profiles (Paper 25 v2):** $F=W_0-\rho+nL_p\ge L_q(n)$ is proved at $(7,3)$ and $(10,3)$ by exact rational dual and box-tree certificates, with $\delta(7,3)=-19=L_7(3)=\Phi_7(3)$ and $-63\le\delta(10,3)\le-46$, so the prediction $\mathcal B_q(n)+\gcd(n,q)$ is false at both pairs; equality in Conjecture L holds at the seven pairs $(7,2..6),(8,2),(8,7)$ outside the band regime; $d=\gcd(n,q)$ divides $F$, $\mathcal B_q(n)$, $\Phi_q(n)$ and $L_q(n)$, which excludes $L_{16}(4)+1$; and no AMED semigroup ($e=m-1$) attains $\mathcal B_q(n)$, $\mathcal B_q(n)+1$, $L_q(n)$ or $L_q(n)+1$, while the exact AMED minimum $(n^2-n)(q-1)-q$ is attained for every $(q,n)$; the sharp $n=2$ bound $F\ge\Phi_q(2)=4-q$ is proved for every profile with the explicit family $S_q$, and the prediction $\mathcal B_q(2)+\gcd(q,2)$ is false for every $q\ge9$ (Version 2).",
    r"**The shallow target (Paper 27 v9):** the boundary cases $|L|=q$ (with $W_0=W=\rho$) and $|L|\le q+1$; exact tree-edge and one-step and multi-step truncation formulas for the target slack, with the minimal-genus dichotomy and the minimal-depth inequality; gluing descent; the target for every shifted-family semigroup ($|B|=2$, $n\ge q+1$ and $n\ge4$); the slack dictionary and logical relations with three open inequalities; two exact witnesses against universal scalar dominance; three sharpened forms and the combined criterion; the proof that the target implies Wilf's conjecture; the small-deficit target ($\Delta\le q$ at $q\ge4$, $\Delta\le q+1$ at $q\ge6$); the equality classification on $|L|=q+1$; the target and equality case for symmetric, pseudo-symmetric and almost symmetric semigroups; deficit-sum bounds and partial results for (C1), (C2) and (C3); the downset and duplication cases; the localization of every target counterexample to $q\ge4$, $n\ge3$, $|L|\ge2q+1$ for $q\in\{4,5\}$ or $|L|\ge2q+2$ for $q\ge6$, $W_0<0$ and $|W_0|>p_q$; the reduction of Wilf equality with $e<m$ to $e=n=4$ and $p_q=0$; the ideal--Ap\'ery injection $m-r\le(e-1)E_0$; and the $H$-, $G$- and $S4$ bounds at $E_0=1$; version 6 adds the target for $s\le1$ and $n\ge s$, equality exclusion on four further layers, the improved C1 pair bounds, and the $r=m$, almost symmetric, $q=2$ with $u>s$ and $\delta=2$ downset cases. Version 7 proves the conductor inequality $C(S)=(m+e)|L|-2c\ge0$ for every numerical semigroup with equality exactly for $T_{m,q}$, settles the downset inequality for all ideals with $r=m$, proves the $G$-margin bound $G_{\mathrm{margin}}\ge4$ when $E_0=1$ and $r\ge e$ together with general $G$-margin ranges, proves the strict target on the diagonal $\Delta-q+1\ge5$, $q\ge2(\Delta-q+1)+2$, on the boundary $D=q-3$ and on the slice $T=0$, $\rho=0$, proves the target for $q=4$, $n=3$ and for $p_q=0$, $n\le4$, on Delgado's four-parameter family and on the Eliahou--Fromentin $B_3$ family, records the all-profile target ranges, and proves the type bound $t\ge4$ when $4\le e<m$ and $W=0$. Version 8 proves the refined witness-pair bound $s\le\max\{2D^2/q^2+D/q,\,(2D+1)^2/(16q-24)\}$ for $q\ge4$ with its clean ranges and equality restriction, excludes equality on every layer $\Delta\le q+7$, proves the target on the slice $h\le3$, and proves the strict bound $\operatorname{slack}\ge4(e-1)+1$ for $E_0=1$, $r<e$, $q\ge3$, together with the $q=2$ and $r=1$ $S4$ formulas. Version 9 proves the target strictly on the slice $h=4$, proves the target on the whole $T=0$ slice with equality classification, proves LB2 and its sufficient criterion, closes the boundary $D=q-2$, excludes equality for $q=4$, $n=3$ and eighteen further layers, proves the refined lower bound and the diagonal complement results, exhibits the infinite $h=5$ slack-3 family, and reduces the $E_0$ corner shape $(1,2,2)$ to two local shapes. Version 10 proves the principal $S4$ bound for every principal ideal with its equality classification, the deficit-counting criterion for general $r$, a depth-two semigroup attaining the $H$-margin $2$ with $E_0=2$, the reduction of the $E_0$ shape $(1,1,2)$ to the finite box $q\le142$, $m\le2966$, and the elimination of the $E_0$ shape $(1,2,2)$.",
    r"**Obstructions to counterexamples (Paper 21 v14):** $|L|\le3q+36$ at $q\ge41$ (first open sparse layer $t=37$); the uniform order-three cycle bound and the uniform large-$q$ theorem; the non-realisability of the sharp formal $p_q=1$ signatures $\lambda_q$ and $\mu_q$; the corrected $p_q=1$ frontier with $|L|\ge40$ at $q=9$ and $|L|\ge3q+4$ at $q=30$; the sharp Ap\'ery defect inequality $D\le(e-1)\Delta-(e-2)$ for $3\le e<m$; the bound $|\PF(S)\cap[1,m-1]|\le e-2$; almost-symmetric bounds for $|X_q|$, $\alpha_q$, the type and $W$; the Cisto family with unbounded embedding-dimension drop; the sharpened Ap\'ery multiplicity bound with equality classification; Frobenius duality; the defect criterion $W\ge(e-2)q-\delta$ for $e<m$, the bound $|\mathrm{PF}(S)\cap[1,m-1]|\le e-3$ with its equality cases, the Cisto $h<m$ classification, and $\mathcal K\le|L|$ at $n=5$ for $q=2,3$; the local marginal inequality and ballot bounds at $n=5$ with the aggregate-strengthening refutation at $k=4$; the rank-3 H-rank theorem; and the $q=9$ $p_q=1$ frontier $|L|\ge54$ ($\Delta\le44$ closed; first open $\Delta=45$), the Kneser divisor closure, region allocation bound, single-selector CNF refinement, level-closure filters, infinite barrier families, an LRAT certificate layer and Lean audits. Version 8 records the audit repairs to the sparse boundary branch. Version 11 closes sparse layer $t=36$ and the $q=9$ layers $\Delta=43$ and $\Delta=44$ under corrected reflection clauses, with the reflection fixed-point erratum, a $600$-call base-only LRAT layer and the Lean $T36$ audit. Version 13 adds the Spirito large-second-generator branch split and threshold tests. Version 14 proves $W_0\ge0$ on the class $a_e=2g+1$, gives the exact transfers $S\mapsto S'$ and $S\mapsto T$, and classifies $W=0$ and $W_0=0$.",
    r"**Codimension-stratified bounds (Paper 26 v4):** $F=W_0-\rho+nL_p=n(n-1)(q-1)+q(n-1)D-nJ\ge n(n-1)(q-1)-qD$ for the codimension $D=m-e$; a piecewise-linear interpolant between the band numbers; exact minima at $D=0,1,2,3$; for $n=2$ the sharp bound $F\ge2\lceil q/(D+1)\rceil-D-3+\gcd(q,D+1)$ attained for every $1\le D\le q-1$, the sharp line $f(q,D)\ge4-q$, complete near-attainment tables for every depth and every fixed excess, and exact $W_0$ minima; the sharp bound on $W$ at $n=2$ and the classification of $W=0$ and $W=1$ in the strata $n\le2$, $D=0$ and $q=2$; the complete pseudo-symmetric classification at $n=2$ and symmetric $D=1$ realizability; the sharp gluing bound $W\ge m+2$ with non-attainment of the four extremal values; the tail-constant band envelope, the convex-hull equality constraint and the scalar obstruction; the exact $n=3$ minima at codimensions $D=4,5,6,7$ for every depth; and the sharpened level-gap bound on $W$.",
    r"**Eliahou–Fromentin Conjecture 4.2** [[ef2019]] is proved for concentrated profiles (Paper 1) and for all profiles (Paper 14).",
    r"**Incidence algebra and graph (Paper 16):** $Q(S)=\operatorname{Ap}(S,m)\setminus\{0\}$ has interval isomorphism to initial intervals of $S$, translation-invariant Möbius function $\mu_Q(x,y)=\mu_S(y-x)$, height at most $q$, $d_q\le N_\mu\le S_\mu$, and $G(S)$ has $m-1-t(S)$ vertices. Version 2 proves the sharp cycle-rank bound $\beta_1(G(S))\le\lfloor(m-1)^2/4\rfloor-m+e+t$, the bounds $N_\mu(Q)\ge|Q|+\operatorname{cov}(Q)$ and $d_q\le N_\mu(Q)\le m-1+c_2(Q)\le C(Q)$, the complete depth-two dictionary, the Möbius moments, the unitary-extension and two-primitive Möbius formulas, the depth-three profile theorem and Kunz parametrisation, the realisability classification up to size four, and unbounded Möbius values below the conductor.",
    r"**Homology and tangent cones (Paper 17 v5):** exact Hilbert series and genus formulas for the graded Betti numbers, the type bound $t(S)\ge|X_q|$, compressed Apéry quotients with explicit Betti numbers in the extremal family, and a Cohen–Macaulay criterion for the tangent cone. Version 3 adds $(H1)$&$(H2)$ iff $Q_1,Q_2$ are compressed, non-compressed depth-13 extremal profiles, the Delgado family and the witness $S_7$, exact numerical-duplication formulas (with the family $T_k$), and exact $W_0$ formulas showing $W_0\ge0$ for symmetric, pseudo-symmetric, irreducible and almost symmetric semigroups. Version 5 refutes the implication from a Cohen–Macaulay tangent cone to $W_0\ge0$ by the family $S_d=\langle14,14d+8,14d+9\rangle\cup[14(3d+1),\infty)$ with $W_0=-1$, $W=28d+7$ and $h$-vector $(1,6,3,4)$, and by a second example.",
    r"**Wave of December 23 (Papers 12 v20, 18 v7, 21 v10):** sparse layer $t=35$ closed, so every counterexample with $q\ge41$ has $|L|\ge3q+36$ (first open $t=36$); the $q=9$ layer $\Delta=43$ reduced to $46\,898$ calls and $\Delta=44$ to $74\,027$ calls, with the exact sweep of $\Delta=43$ open; exact $q=9$ minima $W_0\ge-9$ and $W_0\ge0$ for two profiles; $q=4$, $n=4$ minima $4,0,-4$; finite support minima at $q=4,5,7$; Boolean failure for $n=3,4$ at every $q\ge4$; coarse four-cell boundary theorem at $q\in\{8,\dots,16,26,27\}$; refutation of $W_0-\rho\ge B_q(q)$ for every $q\ge4$; exact Kunz scans at depths 26 to 29.",
    r"**Realisability of Apéry levels (Paper 18 v7):** a carry-form Kunz criterion, the Kneser divisor criterion for the level sumsets, non-realisability of the formal type-II depth-five signature at $m=71$, 51/51 realised depth-nine support-$\{1,2\}$ cells, and an explicit two-cluster family proving that $B_q(n)$ is asymptotically sharp on support-$\{1,2\}$ profiles (Paper 18 v7); version 5 adds the exact minima at the depth-six support-$\{1,2\}$ profiles (global minimum $-3$), the non-concentrated Farey minima $H(q,n)$ at $q=4,5,6$, the partial certification at $q=7..12$, the extended Farey table on $231$ cells up to $q=30$ and $1\,551$ cells up to $q=150$, the support-$\{1,2\}$ $n=3$ minima at $q=4..7$, and the free-chamber collision example (Paper 18 v7).",
    r"**Completion frontier (Paper 20 v11):** every numerical semigroup with $4\le q\le18$ and $|L|\le(20,23,27,31,35,39,45,48,52,56,62,65,68,70,73)$ at $q=4,\dots,18$ satisfies $W\ge0$; the $73$ completion layers through depth $18$ have $33$ new layers and $406\,296$ exact $(\lambda,m,\rho)$ tasks ($401\,811$ UNSAT, $4\,485$ empty); the layer $(4,21)$ remains open with $403$ residual pairs; the middle-depth bound gives $|L|\le2q+52$ for $19\le q\le25$; and the large-$C$ ranges $q\ge26$, $|L|\le2q+50$, $q=41$, $|L|\le141$, $42\le q\le50$, $|L|\le3q+17$, dominance-failing $q\ge41$, and $q\ge51$, $|L|\le3q+7$ hold.",

    r"**Monomial ideals and the cumulative Ap\'ery quotient (Paper 30 v1):** the cumulative Ap\'ery quotient has length $\ell(Q_w)=\sum_{j=1}^{\min(w,q-1)}p_j+\sum_{j=2}^q\sum_{r=\max(2,j-w+1)}^j\beta_{j,r}$, and $\ell(Q_w)=d_q$ for $w\ge q-1$ and $q\ge2$. A collision-free polynomial cover transfers the monomial-ideal statements from Cisto et al. to a monomial ideal in $n-1$ variables and gives $(n-1)d_q\le\ell(J_w/J_w^2)$. The compressed pure-power model has $J^2=JJ_0$ exactly when $2q>s(q-1)$. In one variable, the source monomial condition holds exactly for the $13$ semigroups $T_{m,1}$ of genus at most $13$; the census has $2\,413$ semigroups and $50$ equality cases for $W$.",
    r"**The universal genus bound (Paper 31 v2):** the bound $e+g\ge2m-1$ and $g\ge2m-e-1$ holds for every numerical semigroup, with equality exactly when $F\le2m-1$ and every minimal generator is at most $2m-1$. Its series form is $|L|\le(q-2)m+e+1-\rho$. For a counterexample to Wilf's conjecture it gives $3(|L|-1)<(3q-5)m$, which is weaker than $m\ge20$ at the open cells. The bound is redundant on the negative locus of $W_0$ (slack at least $6$, and at least $13$ under the known bounds) and is implied by the level and profile identities when $q\ge4$, $n\ge5$ and $W<0$. It is verified on all $2\,413$ semigroups of genus at most $13$ ($468$ equality cases, $1\,750$ minimal generators at least $2m$, minimum slack $1$ for $q\ge3$). The four frontier cells $(4,40)$, $(5,39)$, $(6,42)$ and $(7,43)$ have $13\,221\,060$, $17\,931\,541$, $20\,073\,441$ and $14\,104\,928$ formal rows. The cut removes no row and no key on the saved survivor rows, the $K=12$ data or the $40\,930$ completion frontier lines. Version 2 adds that every integer tuple with $q\ge4$, $e\ge3$, $0\le\rho\le m-1$ and $W<0$ has slack at least $1$.",
    r"**The $e$-tame matching hypothesis (Paper 32 v1):** the inequality $e(S)\vm(G(S))\ge2|X\cap D|$ implies $W(S)\ge0$ for every special semigroup. It holds for every numerical semigroup with matching number at most two or embedding dimension at most three, for special semigroups of depth two or multiplicity at most four, for two-generated, symmetric and pseudo-symmetric special semigroups (with exact margin formulas), for scalar lifts and for infinite loop-star and $e=3$ equality families. The audit covers $12\,335\,636$ semigroups in ten boxes plus $2\,909\,592$ boundary semigroups with minimum margin zero, and classifies all $2\,000\,853$ equality cases. A capping filtration and one-step formula reduce the hypothesis to terminal special Kunz vectors, and an infinite primitive terminal family shows that the depth is unbounded in terms of $m$. Residue injection is verified on the divset boxes, and the value-level walls F1 and F2 are killed by residue and Kunz structure. Exact checkers are in `checks/wilf-etame-matching/v1/`.",
    r"**Residue-injection tameness for three-variable downsets (Paper 33 v4):** the inequality $(|X_1|+1)\vm(G(X))\ge2|D(X)|$ holds with a residue injection for $|X_1|\le2$ (including unconditional RIT$_m$ for $|X_1|=2$), triangular and rectangular books, and the two-page families; it holds without injection for at most three corners, for two-page support with the exact corner bound, for odd cylinders, and for even cylinders with margin at least $4(2h+1)$ for even $n$ and $2(2h+1)$ for odd $n$. The simplex $S_d$ and the infinite wild family $Y_d$ admit no residue injection; every finite 2D downset satisfies $\vm(G(X))\ge\lfloor|X|/2\rfloor-1$ and the strong middle-layer bound $\gamma(Y)\ge\lfloor n/2\rfloor+1$; the equality family $P_{\mathbf d}$ has margin $0$; and 14 minimal wild orbits are recorded. Exact audits cover all $37\,801\,061$ downsets of size at most $32$ ($111\,314$ wild, no RIT violations, all containing one of the 14 minimal wild patterns), all $422\,119$ $c=4,5$ shapes of size at most $23$, size $\le20$, degree $\le4$ and four boxes. The LB2-geo bound is false; several other intermediate bounds fail. Version 4 proves the complete three-corner equality classification for all sizes (exactly the coordinate permutations of $P_{\mathbf d}$), proves that a coprime pair $p_i,p_j$ gives an injection for $P_{\mathbf d}$ and refutes the earlier injection test at $\mathbf p=(3,3,6)$, proves a row-reflection Lemma L2 and a sequential box-matching lemma, refutes the standalone bound $|U_+|\le4\nu_U$, extends the exact corner-bound wall through size $40$ (all $885\,638\,397$ shapes with $|X_1|=3$; all $3\,833\,050$ high-corner shapes fail injection), proves the saturation lemma and exact simplex-boundary theorem for $2\le d\le13$, and proves the prime moment obstruction with the reduction to $3t^2+5=2^A5^B$. Exact checkers for the fourth campaign are in `checks/wilf-etame-rit-n3/v4/`; the third-campaign checkers are in `checks/wilf-etame-rit-n3/v3/`.",
]

SIMPLE_REFUTED = [
    r"**Eliahou–Fromentin Conjecture 4.3 is false** [[ef2019]]: for every $m\ge10$, the semigroup $\langle m,m+2,m+3\rangle\cup[3m+2,\infty)$ has $W_0-\rho=-3$ (Paper 2).",
    r"**The LB2-geo matching bound is false** (Paper 33 v4): the two-box bound $\max_{i\ne j}\mathrm{LB2}(i,j)\ge\lceil(m-4)/2\rceil$ fails for a five-corner downset of size $107$ (maximum $51<52$) and for every even dilation of a fixed five-corner antichain, with $m(2s)=3816s^3+968s^2+68s+1$; the witnesses are tame, so injection-free tameness for $c=4,5$ remains open.",
    r"**A Cohen–Macaulay tangent cone does not force $W_0\ge0$:** for every $d\ge2$, $S_d=\langle14,14d+8,14d+9\rangle\cup[14(3d+1),\infty)$ has $W_0=-1$, $W=28d+7$ and a Cohen–Macaulay tangent cone (Paper 17 v5).",
    r"**The prediction $\mathcal B_q(n)+\gcd(n,q)$ for the minimum of $F$ is false** at $(7,3)$ and $(10,3)$ (Paper 25); the concentrated formal-signature family of Paper 15 is never realized for $q\ge4$, $A\ge2$ (Paper 20 v11).",
    r"**The excess term $x(0)$ in the floor formula for $q$ vanishes, and the proof formulas of Theorem 17 of Bacher are corrected** (Paper 22 v2).",
    r"**The strong concentrated form $W_0-\rho\ge\Phi_q(n)$ is false:** it fails at $(12,5)$ with $\rho=3330$ (the semigroup $\langle4677,5681,5682,5737,5747\rangle\cup[52794,\infty)$), at $(14,4)$ with $\rho=913$, and at $(20,3)$ with $\rho=278$. All these semigroups still satisfy Wilf's inequality (Paper 6).",
    r"**The ordinary bound $W_0\ge\Phi_q(n)$ is false:** concentrated Bacher semigroups [[bacher2026]] with $\rho=0$ fail it at $(18,10)$ and $(78,5)$ (Paper 6).",
    r"**The naive $B_3$ pattern at depth four is false** at $K=4$ and $K=5$, and for every $K\ge7$ through the Region-B near-miss family (Paper 9, Paper 10).",
    r"**The value-level matching relaxation cannot pass depth 25:** it fails at $(q,48,20)$ and $(q,51,21)$ for every $q\ge26$ (Paper 13).",
    r"**The earlier $p_q=1$ argument using Eliahou's $e\ge m/3$ is withdrawn as stated;** a counterexample satisfies $e<m/3$.",
    r"**Cycle-rank bound $\beta_1(G)\le m-e$ is false** at $S=\langle11,12,13,14,15,16,17,18\rangle\cup[22,\infty)$: $\beta_1(G)=4>3=m-e$, and the four linear cycle-rank bounds in $m,e,t,\lambda$ fail (Paper 16 v2).",
    r"**The Möbius-defect conjecture $W_0+\widehat\mu(Q)\ge0$ is false:** at depth two with $m=33$ one has $W_0=4$ and $\widehat\mu=-5$ (Paper 16 v2).",
    r"**The strong equality statement is false:** the equality $W_0+\widehat\mu(Q)=0$ occurs at $m=31$ with $W_0=14$ and $\widehat\mu=-14$, so the semigroup is neither two-generated nor symmetric (Paper 16 v2).",
    r"**Naive Cauchy–Davenport fails for composite $m$:** at $q=9$, $m=10$, $\rho=7$ one has $|L_4+L_4|=2<3=|L_4|+|L_4|-1$ (Paper 18).",
    r"**No universal Betti strengthening of the condensed Macaulay bound at depth four** (Paper 17).",
    r"**Nondecreasing Hilbert function does not imply a Cohen–Macaulay tangent cone:** witness $\langle14,22,23\rangle\cup[56,\infty)$ (Paper 17).",
    r"**Several proposed tangent-cone and CM bounds are false** (Paper 17, table of refuted statements).",
    r"**The support-$\{1,2\}$ conjecture $W_0\ge0$ is false:** two infinite families give $W_0=-(T^2-15T+6)/2$ for $T\ge15$ and $W_0=-\binom{b+1}{3}$ at depth seven (Paper 18).",
    r"**Eliahou–Fromentin Proposition 3.3 is false as stated:** the witness $\langle11,17,18\rangle\cup[44,\infty)$ is a $B_3$ set with $W_0=3\ne-1$ (Paper 19).",
    r"**Compression fails beyond depth four:** the corrected depth-$11/12$ extremal profiles and several concentrated profiles are non-compressed (Paper 17).",
    r"**The all-divisor Kneser screen is not necessary:** Kneser's inequality applies only to the actual stabilizer, and the realizable semigroup $m=4$, Kunz $(4,1,4)$ fails the all-divisor test (Paper 15 v22).",
    r"**The families $S_T$ and $S_{b,m}$ are not optimal for the support-$\{1,2\}$ minimum:** at $(q,n)=(28,3)$ the two-cluster family gives $W_0=-36<-3$; at $q=7$ it improves on $S_{b,m}$ for every $8\le n\le25$ (Paper 18 v7).",
    r"**Compression is not universal for negative-$W_0$ near-misses:** the Delgado family at $p\ge6$ and the odd-depth witness $S_7$ have no compressed quotient, and LP-extremality does not force compression at depth 13 (Paper 17 v5).",
    r"**The duplication bound $W_0(T)\ge2W_0(S)$ fails** at $S=\langle3,5,7\rangle$, $E=S$, $b=5$; $W_0$ is not monotone under oversemigroups; and $t\le e-1$ fails in the almost symmetric class at a genus-23 witness with $e=t=6$ (Paper 17 v5).",
    r"**The Cisto drop bound $\Delta e\ge-1$ is false:** the family $S_{m,k}$ has $\Delta e=4-k$ for $m\ge3k$, and $S_{17,6}$ gives $e=11\to9$ (Paper 21 v14).",
    r"**The inequalities $\delta\le(e-2)q$ and $u\le2t$ are false:** witnesses $\langle8,15,27\rangle$ and $\langle17,29,53\rangle$ (Paper 21 v14, Remark 11.8; exact checker in the public repository, `checks/counterexample-obstructions/verify_witnesses.py`).",
    r"**The centroid CAD query is not a valid closure lower bound:** the recorded value $c(1/50)=0$ at $q=5$ exceeds the true infimum $-6$, and $c(1/183)=-9$ at $q=9$ exceeds $-15$; the all-$m$ support minima at $q=4,5,7$ are withdrawn (Papers 12 v20, 18 v7).",
    r"**The stronger boundary inequality $W_0-\rho\ge B_q(q)$ is false for every $q\ge4$:** the explicit family $S_q$ has $W_0-\rho=B_q(q)-q(q-1)$ while $W_0>B_q(q)$ (Paper 12 v20).",
    r"**The arithmetic and capacity layer cannot bound $|L|$:** explicit formal top-heavy signatures at $q=5$ and $q=6$ satisfy all those conditions with $|L|\to\infty$ and $W_0<0$, so realisability arguments are required (Paper 15 v22).",
    r"**The colon-ideal transfer and five candidate bounds fail (Paper 30 v1):** the literal colon-ideal lemma fails in the semigroup ring in $681$ of $1\,412$ cases of genus at most $9$, with explicit witnesses at $m=4$ and $m=5$. The inequalities $e\ge(n-1)d_q$, $2e\ge d_q$, $e\ell\ge n d_q$, $e\ell\ge(n-1)d_q$ and $2e\ell\ge n d_q$ all fail; the last fails at $\langle13,14,16,18,19\rangle\cup[26,\infty)$ where $60<65$.",
    r"**The earlier injection test for $P_{\mathbf d}$ is false** (Paper 33 v4): the test predicted an injection when some $p_i=1$, or when $\mathbf p$ is neither constant nor all even. At $\mathbf p=(3,3,6)$ with $m=216$ there is no linear residue injection; seven exact non-injection certificates are recorded, including $(6,10,15)$ and $(6,14,21)$ with $\gcd(p_1,p_2,p_3)=1$ but no coprime pair. The revised test that some pair $p_i,p_j$ is coprime matches all $35$ sorted triples $2\le p_1\le p_2\le p_3\le6$; necessity is open.",
    r"**The standalone unlooped bound $|U_+|\le4\nu_U$ is false** (Paper 33 v4): the lower union of the four corners $(1,0,5)$, $(0,1,5)$, $(2,0,3)$ and $(0,2,3)$ has size $26$, $|L|=6$, $|U|=15$, $|U_+|=5$ and $\nu_U=1$, so $|U_+|=5>4\nu_U=4$; the combined inequality $|X|\le4(|Y|+\nu_U)$ still holds.",
    r"**The $e$-tame matching hypothesis leaves the completion inequality open (Paper 32 v1):** the hypothesis $e(S)\vm(G(S))\ge2|X\cap D|$ is proved for matching number at most two, embedding dimension at most three, depth two, multiplicity at most four, the symmetric and pseudo-symmetric classes, scalar lifts and two infinite equality families. A capping filtration reduces it to terminal special Kunz vectors; the $m=8$ terminal family shows that no depth bound in terms of $m$ exists. The residue-injection tameness conjecture is open for at least three variables and proved only for two variables. Residue and Kunz structure kills the two parameter walls F1 and F2."
]

SIMPLE_OPEN = [
    r"**Wilf's conjecture itself — what is needed and how close we are:** no proof and no counterexample. The series records 1,702 statements (977 proved, 579 checked, 51 refuted, 61 cited, 33 open, 1 missing), and 1,443 carry a Lean reference; the $\mathtt{lean/}$ directory holds 118 library Lean files, or 124 with the native examples. What is needed: a proof, or an exact counterexample, for Wilf's conjecture itself. The one missing statement is the completion inequality $p_q(S)(|L(S)|-q(S))\ge-W_0(S)$ for every numerical semigroup with $W_0(S)<0$. The identity $qW=|L|W_0-(|L|-q)(n|L|-c)$ makes this inequality equivalent to $W\ge0$, so it is the conjecture. Every other input is a Lean declaration in the final conditional theorem. How close: any counterexample must have $n\ge5$, $q\ge26$ or $|L|\ge3q$, $p_q\ge1$ and $a_e\le2g$; the proved ranges cover $|L|\le3q-1$ for every $q\ge2$, $|L|\le19$ at every depth, the direct Kunz box $7\le q\le8$, $m\le39$ and $7\le q\le9$, $m\le38$ or $q=10$, $m\le37$, $|L|\le3q+36$ for $q\ge41$, the combined frontier through depth 18, $W_0\ge B_q(n)$ through depth 28 for every profile, $94$ of the $148$ Farey exception profiles, with $|L|\ge2q+53$ at $19\le q\le25$, the class $a_e=2g+1$ is excluded, and every minimal-depth counterexample has $|L|\ge41,40,43,43$ at $q=4,5,6,7$, $|L|\ge46,49,53$ at $q=8,9,10$ and $|L|\ge54$ for $q=9$ with $p_q=1$ (Papers 12 v20, 15 v23, 20 v11, 21 v14).",
    r"**The shallow target $W_0(S)\ge -p_q(S)$ and three open inequalities (Paper 27 v9):** the remaining target cases have $q\ge4$, $n\ge3$, $s\ge2$, $n<s$, $W_0<0$ and $|W_0|>p_q$, with $h\ge4$, and lie outside the diagonal, the two slices, the special families and the $h\le3$ slice; version 9 closes the $h=4$ slice, the whole $T=0$ slice, the boundary $D=q-2$ and the diagonal complement threshold, and leaves $h\ge5$ with $T>0$ and $D\ge q-1$ open; version 10 eliminates the $E_0$ shape $(1,2,2)$ and reduces the shape $(1,1,2)$ to the finite box $q\le142$, $m\le2966$; the equality $W_0=-p_q$ is conjectured to occur exactly when $e=2$ and $p_q=0$; the shifted family is settled; and Wilf equality with $e<m$ is reduced to $e=n=4$, $p_q=0$, $q\ge4$, $\Delta\ge q+3$, $s\ge5$ and $m\ge9$. The three open inequalities are $eD_q\ge qs$, the criterion $q\alpha_q\le eD_\alpha+q(n-1)+\rho$, and the downset inequality for proper ideals; the cases $E_0=1$, $r=m$ and almost symmetric $S$ are proved, and the $\delta=2$ pairs with $W\ge0$ are settled. Version 8 proves $C(S)\ge0$, unconditional $G$-margin ranges, the refined witness-pair bound, equality exclusion through $\Delta\le q+7$ and the strict $S4$ bound for $E_0=1$. Version 10 proves $S4$ for every principal ideal, reduces the $E_0$ shape $(1,1,2)$ to the finite box $q\le142$, $m\le2966$ and eliminates the shape $(1,2,2)$; the restricted $H$ inequality remains open for $E_0\ge2$ with $q\ge3$, the $S4$ inequality remains open for $E_0\ge2$ and $r\ge2$, and the no-full-corner case of $E_0$ remains open beyond $m\le40$, $q\le50$. Paper 27 proves the exact logical implications, partial cases and the scalar corrections that make each implication hold.",
    r"**Corrected general-profile bound beyond depth twenty-eight:** proved for every profile at every depth at most $28$ (Paper 12 v20); all depths $q\ge29$ are open. The Boolean truncation-defect condition is classified for every $q\ge4$ and every $n\ge2$ (Paper 12 v20): for $n\ge5$ it holds exactly as in Theorem thm:boolclass, and it fails for $n=2,3,4$ at every $q\ge4$. At $q=9$ the profile $(1,2,0^6)$ has exact all-$m$ minimum $-1$; at $q=4$, $n=4$ the profile $(3,1,0)$ has minimum $4$; all depth-3 profiles with $n=4,5,6$ are settled; 94 of the 148 Farey exception profiles are proved, leaving 54. Still open: the all-$m$ support minima at $q=4,5,7$ for $n=3$, at $q=5,6,7$ for $n=4$, the $q=10$ profiles with $n=4$ (exact LP lower bounds only); the support-$\{1,2\}$ minima for $n\ge5$ and the $n=3$ minima at $q\ge11$; the remaining 54 non-concentrated Farey exception profiles; the inequality $W_0-\rho\ge H(q,n)$ for $q\ge13$; the nonattainment of $B_q(n)$ for $q>150$; and the support-$\{1,2\}$ conjecture with $p_2\ge1$.",
    r"**Sharp profile-dependent constant and realisability:** the sharp constant for general profiles at $q\ge10$, the residual type-I signatures at $q=4$ with $n\ge13$ (the exact $n=16$ screen leaves $82$ residual rows), the surviving $q=5$ ($|L|\ge40$) and $q=6$ ($|L|\ge43$) rows, the fixed-profile minimum of $W_0$ on support-$\{1,2\}$, and the support-$\{1,2\}$ sharp constant.",
    r"**General top-heavy exclusion:** the next depth-four layer $|L|\ge41$, the next frontier cells $(5,40)$, $(6,43)$ and $(7,43)$, the exact partial walls at $(7,43)$, $(10,38)$ and $(9,39)$; the direct Kunz box open at $q=10$ with $m\ge38$, at $q=9$ with $m\ge39$ and at $q=7,8$ with $m\ge40$; the residual $K=12$ walls ($106\,675$ of $116\,858$ forced-both cases with $10\,183$ residual, $279\,078$ of $348\,219$ non-forced cases with $69\,141$ residual) and the $K=13$ walls ($95\,622$ of $266\,204$ forced-both with $170\,582$ residual, $1\,882$ of $869\,973$ non-forced with $868\,091$ residual), different near-miss realizability at $p_4\ge37$ for four $K=7$ signatures, clean allocations with $K\ge4$, $r\ge3$, and the proof of $p_4\ge3K-3$ for $r=2$ (the case $r=2$ is sharp, Paper 10 v3).",
    r"**Sparse boundary:** the next small-depth layers $(4,21)$, $(5,24)$ and $|L|=28,32,36,40,46,49,53,57,63,66,69,71,74$ at $q=6,\dots,18$; the middle-depth layers $C\ge53$ for $19\le q\le25$; $|L|\ge2q+51$ for $26\le q\le40$; $|L|\ge142$ at $q=41$; $|L|\ge3q+18$ for $42\le q\le50$; $|L|\ge3q+7$ for $q\ge51$; dominance-failing deficits at $q\ge41$ from $\lfloor(7q-5)/2\rfloor$; the sparse layers $t\ge37$ for $q\ge41$ (the tail $q\ge150$ is closed); the branch $p_q=1$ at $q=9$ beyond $|L|=54$ (first open $\Delta=45$) and for $q\ge31$; the equality cases of $t=(e-2)\tau+1$; and Conjecture 4 of the $m=5$ report for $e\ge4$, $\Delta\ge5$.",
    r"**Open conjectures and problems:** $W_0\le0\Rightarrow\widehat\mu(Q)\ge0$ (Paper 16 v2); the classification of $W_0+\widehat\mu(Q)=0$, the bound $|\widehat\mu|\le-\tau_3$ at depth at least three, the realisable posets of size five, and a non-tautological depth-three linear strengthening; Conjecture L outside $(7,3)$ and $(10,3)$ and the attainment of $L_{10}(3)=-63$ (Paper 25); the case $q=4$, $p_q>0$ in the non-realisability remark (Paper 20 v11); the inequality $W_0\ge\rho$ on the class $a_e=2g+1$ (Paper 21 v14); the residual $K=12$ walls ($10\,183$ forced-both and $69\,141$ non-forced cases) and $K=13$ walls ($170\,582$ forced-both and $868\,091$ non-forced cases), and the $K=7$ $p_4\ge37$ wall (Paper 15 v23); the Cisto sign preservation in the genuine $h>m$ domain and $\mathcal K\le|L|$ at $n=5$ in general (Paper 21 v14); the sharpness of $\mathcal B_q(n)+1$ outside the collision-free $h$-regular class and Conjectures 23–26 of Bacher (Paper 22 v2); and the remaining members of the graph-type report.",
    r"**The monomial-ideal transport leaves the completion inequality open (Paper 30 v1):** the length and collision-defect formulas bound the associated monomial quotient, but the original embedding dimension $e$ is not bounded by $d_q$ or $|L|$; the five candidate bounds fail. A deeper link between $Q_w$ and the profile primes is open.",
    r"**The universal genus bound leaves the formal searches open (Paper 31 v2):** the bound $g\ge2m-e-1$ is exact for true semigroups but is implied on the negative locus of $W_0$, on every formal row with $W<0$, $q\ge4$ and $n\ge5$, and on every integer tuple with $W<0$, $q\ge4$ and $e\ge3$; it removes no row and no key on the saved survivor rows, the $K=12$ data and the $40\,930$ completion frontier lines. The cells $(4,40)$ and $(5,39)$ are now excluded by Paper 15 v23; $(6,42)$ is excluded by Paper 15 v22; the remaining next cells are $(4,41)$, $(5,40)$, $(6,43)$ and $(7,43)$, with exact partial walls at $(7,43)$, $(10,38)$ and $(9,39)$.",
    r"**Residue-injection tameness for three variables (Paper 33 v4):** the general three-variable statement is open. The theorem covers $|X_1|\le2$ (including unconditional RIT$_m$), the book families, at most three maximal monomials, two-page support with the exact corner bound, odd cylinders, and even cylinders with margin at least $4(2h+1)$ or $2(2h+1)$; the LB2-geo bound is false. The complete three-corner equality classification holds for all sizes; the coprime-pair injection test holds as a sufficient condition and matches the exact search on the 35-triple grid, with necessity open. The corner-bound wall holds through size $40$, and the simplex-boundary theorem for $2\le d\le13$ and the prime moment obstruction for $B_d$ are proved. Still open: injection-free tameness for $c=4,5$ beyond size $23$ and the case $c=4$ of LB2-geo, the general RIT/RIT$_m$ statements beyond size $32$, general box-matching sufficiency, the necessity of a coprime pair for $P_{\mathbf d}$, the equality classification for four or more maximal monomials, the branch $3t^2+5=2^A$ of the boundary simplex obstruction, the global finite-minimal-wild conjecture, and the four-variable case. The exact checkers are in `checks/wilf-etame-rit-n3/v4/` and `checks/wilf-etame-rit-n3/v3/`.",
]

QNOTE = ""

PROGRESS_ROWS = [
    ("4", "yes — Paper 14", "yes", "All profiles in Paper 14; concentrated profiles in Paper 1."),
    ("5", "yes — Paper 5", "yes", "Sharp concentrated bound in Paper 3."),
    ("6–7", "yes — Paper 5", "yes", "Exact dual certificates."),
    ("8", "yes — Paper 6", "yes", "123,264 profile-cell cases, three independent packages."),
    ("9", "yes — record", "yes", "$\\Phi_9$ for all profiles by 150,656 duals; $B_9$ in Paper 8."),
    ("10", "for $n\\ge10$", "yes — Paper 12", "720,216 dual certificates (359,856 for $n\\le8$, 360,360 for $n=9$); analytic top layer."),
    ("11–12", "yes — Paper 12", "yes — Paper 12", "All profiles by exact dual certificates: 90,376 (q=11) and 349,713 (q=12) profiles; top layer analytic."),
    ("13–16", "—", "yes — Paper 12", "All profiles at $q=13,14,15,16$ by exact dual certificates, the Case A/B/C reduction and Boolean propagation; open from $q=17$ at $n=9$ with $p_{16}=0$."),
    ("16–22", "—", "yes — Paper 12 v20", "Exact dual certificates, the cap polytope (175 cap certificates, 5,442 dual records) and Boolean propagation; 40,885 dual records at depths 18–22."),
    ("23–28", "—", "yes — Paper 12 v20", "Exact dual certificates and margin: 12,413, 14,349, 16,579 and 5,107 records on 2,247, 2,687, 3,655 and 2,965 profiles at depths 23-26; depth 27 has 4,048 residual profiles (2,092 certified in 4,630 records with minimum exact lower bound 14, and 1,956 margin-covered) and 51 boundary profiles in 204 coarse-cell records; depth 28 has 4,984 residual profiles (2,651 certified in 4,946 records with minimum exact lower bound $52110783413/10000000000$, and 2,333 margin-covered), 212 boundary records for 53 profiles and no open profile."),
    (r"$\ge29$", "open in general", "concentrated yes; general open", r"Open in general at every depth $q\ge29$. The cap table to $q=200$ and the margin bound cover $17\le q\le200$."),
]

RANGES = [
    (r"$|L|\le17$", r"$W\ge0$", r"this series"),
    (r"all $q\ge2$ and $|L|\le3q-1$", r"$W\ge0$", r"Paper 20"),
    (r"$q\ge12$ and $|L|\le2q+18$", r"$W\ge0$", r"Paper 20"),
    (r"$q\ge10$ and $|L|\le2q+13$", r"$W\ge0$", r"Paper 20"),
    (r"$q\ge26$ and $|L|\le2q+25$", r"$W\ge0$", r"Paper 20"),
    (r"$19\le q\le25$ and $|L|\le2q+47$", r"$W\ge0$", r"Paper 20 v11"),
    (r"$q\ge26$ and $|L|\le2q+50$", r"$W\ge0$", r"Paper 20 v11"),
    (r"$q\ge26$ and $|L|\le3q+6$", r"$W\ge0$", r"Paper 20 v11"),
    (r"$q=41$ and $|L|\le141$", r"$W\ge0$", r"Paper 20 v11"),
    (r"$42\le q\le50$ and $|L|\le3q+17$", r"$W\ge0$", r"Paper 20 v11"),
    (r"$q\ge41$, dominance-failing, $|L|\le\lfloor(7q-7)/2\rfloor$", r"$W\ge0$", r"Paper 20 v11"),
    (r"$q\ge41$ and $|L|\le3q+36$", r"$W\ge0$", r"Paper 21 v14"),
    (r"$4\le q\le18$ and $|L|\le(20,23,27,31,35,39,45,48,52,56,62,65,68,70,73)$", r"$W\ge0$", r"Paper 20 v11"),
    (r"$19\le q\le25$ and $|L|\le2q+52$", r"$W\ge0$", r"Paper 20 v11"),
    (r"$7\le q\le10$, $m\le36$; $7\le q\le8$, $m\le39$; $7\le q\le9$, $m\le38$; $q=10$, $m\le37$", r"$W\ge0$", r"Paper 15 v23"),
    (r"depth-four $|L|\le40$; concentrated depth-four $K=6$, $K=8$, $K=9$, $K=10$ and $K=11$ signatures", r"$W\ge0$; no $W<0$ realization", r"Paper 15 v23"),
    (r"$q=4,5$ and $|L|\le19$", r"$W\ge0$", r"Paper 20 v11"),
    (r"$q=6,7,8,9$ and $|L|\le20,22,28,29$", r"$W\ge0$", r"Paper 20"),
    (r"$q=10,\dots,18$ and $|L|\le40,43,\dots,63$", r"$W\ge0$", r"Paper 20"),
    (r"$4\le q\le40$ and $|L|\le3q-1$", r"$W\ge0$", r"Paper 13"),
    (r"$q\ge12$ and $|L|\le2q+12$", r"$W\ge0$", r"Paper 11"),
    (r"$n=|P\cap L|\le4$", r"$W\ge0$", r"[[svoray2026]]"),
    (r"$e\ge m/3$", r"$W\ge0$", r"[[eliahou2020]]"),
    (r"genus $g\le100$", r"$W\ge0$", r"[[delf2025]]"),
    (r"multiplicity $m\le18$", r"$W\ge0$", r"[[bruns2020]]"),
    (r"$|L|\le12$", r"$W\ge0$", r"[[ema2021]]"),
]

MILESTONES = [
    r"**December 19–20, 2026.** Depth four: Paper 1 (concentrated bound) and Paper 2 (Conjecture 4.3 refuted).",
    r"**December 20, 2026.** Papers 3–11 added: depth-five sharp bound, the $n=2$ theorem, depths 5–7 for all profiles, depth 8 for all profiles and the corrected concentrated bound, near-miss truncation, the band bound, top-heavy near-misses and the sparse range $4\le q\le25$, the depth-four classification and Region-B family, the strict band bound and the sparse range $q\ge12$, $|L|\le2q+12$.",
    r"**December 21, 2026.** Papers 12–15 added: depth ten for every $n$ and the strong-failure threshold $\rho_{\min}=1$; the sparse range to depth 40; the depth-four bound for every profile; top-heavy exclusion at $q=5$ and $q=6$. Papers 16–18 added: incidence algebras of the Apéry poset, homology and tangent cones, and realisability of Apéry levels. Paper 16 updated to v2 with cycle-rank bounds, Möbius moments, realisability and the refutation of the Möbius-defect conjecture. Later updates: the corrected bound at depths 13–15 (Paper 12 v7); $|L|\ge27$ at $q=5$ and $|L|\ge31$ at $q=6$ with the Kneser-screen correction and infinite formal top-heavy signatures (Paper 15 v3); $|L|\le2q+37$ at $q\ge26$ and $|L|\le3q+6$ at $q\ge41$ (Paper 20 v2); the exact band minimum and strict non-attainment at depths 11–12 (Paper 11 v4); asymptotic sharpness of $B_q(n)$ on support-$\{1,2\}$ profiles (Paper 18 v3); depth-13 non-compression, duplications and symmetric classes (Paper 17 v3); and the sharp clean-allocation bound $p_4\ge3K-3$ (Paper 10 v2). Latest: $|L|\ge31$ at $q=5$ and $|L|\ge33$ at $q=6$ by the Hilbert--Macaulay LP obstruction and ten excluded cells (Paper 15 v4); the sharpened $e<m$ type bound and Wilf for $|L|\le19$ (Paper 19 v2); the unbounded Cisto drop, Ap\'ery multiplicity bound, Frobenius duality, defect criterion and corrected $p_q=1$ frontier (Paper 21 v2). Latest: the large-$C$ frontier $|L|\le2q+50$ at $q\ge26$, $|L|\le19$ at every depth, the middle-depth bound $|L|\le3q+6$ for $q\ge26$, the dominance-failing bound $|L|\le\lfloor(7q-7)/2\rfloor$ at $q\ge41$, the finite bounds at $q=41$ and $42\le q\le50$, and the sharper positive-target bound with the $p_q=1$ frontier exclusion (Paper 20 v3). Latest: the boundary theorem and the corrected bound at depth 16 and at depth 17 except $n=9$, with the depth-17 support-$\{1,2\}$ boundary $n=16,17$ closed and the depth-18 boundary $n=17,18$ (Paper 12 v9). Latest: $|L|\ge32$ at $q=5$ and $|L|\ge35$ at $q=6$ with type-I $n\le12$, the $K=7$ classification, the direct Kunz search through depth ten and the additive exclusion of the formal signatures (Paper 15 v5); the strict $e<m$ type bound, Conjecture 4.9 for $q\le2$, sumsets and the cases $K=5,6,7$ (Paper 19 v3); and $|L|\le3q+7$ at $q\ge41$, the sharp defect inequality, the almost-symmetric theorems and $|L|\ge40$ at $q=9$ (Paper 21 v4). Latest: the exact calculus of the band-polytope bound with non-attainment of $L_q(3)$ (Paper 23 v1) and the classification of realisable mechanical Ap\'ery tables (Paper 24 v1); the published exact checkers for Remark 11.8 of Paper 21 and for Papers 23 and 24. Latest: $W\ge0$ for $19\le q\le25$, $|L|\le2q+44$ and the non-realisability of the concentrated formal-signature family (Paper 20 v5); the refutation of the Cohen–Macaulay tangent-cone conjecture (Paper 17 v5); the Q1 classification in the Bacher class and the corrected formulas (Paper 22 v2); depth-two equality, the Delgado genus minima and the gluing and dilation laws (Paper 19 v5); and Paper 25 on Conjecture L at $(7,3)$ and $(10,3)$ with equality outside the band regime, the integrality obstruction and the AMED class. Latest: the frontiers $|L|\ge36$ at $q=6$ and $|L|\ge37,42,45,49$ at $q=7,8,9,10$, the optimal additive constant $3$, the non-realisability of the LP family and the perfect-basis obstruction (Paper 15 v8); $|L|\le3q+17$ at $q\ge41$ and the Cisto $h<m$ class (Paper 21 v5); $|L|\le2q+47$ at $19\le q\le25$ and 14 small-depth layers (Paper 20 v6); depth 17 closed for every $n$ (Paper 12 v10); the sharp $n=2$ bound and the refutation of the prediction for every $q\ge9$ (Paper 25 v2); the graph census through genus 29 and the fixed-genus bound (Paper 19 v6); the new Paper 26 on codimension-stratified bounds; Paper 26 v2 with the gluing bound, all-depth near-attainment, exact $W_0$ minima and the equality and defect-one classifications; and Paper 15 v10 with the depth-four frontier $|L|\ge30$ and the direct box $m\le33$; Paper 18 v7 with the support-$\{1,2\}$ $n=3$ minima at $q=4..7$ and the non-concentrated Farey minima; and Paper 26 v3 with the tail-constant envelope, the $n=3$ layers at $D=4,5,6,7$ and the level-gap bound. Paper 15 v13 raises the top-heavy frontiers to $|L|\ge31$ at $q=4$, $|L|\ge37$ at $q=5$, $|L|\ge40$ at $q=6$ and $|L|\ge41,46,49,53$ at $q=7,8,9,10$, the direct Kunz box to $m\le35$ and $m=36$ at $q=7,8,9$, excludes all forced-both $K=9$ signatures, reduces $K=10$ and proves exact inequalities under actual $W<0$.",
    r"**December 23, 2026.** Second wave from the stopped swarms: sparse layer $t=35$ closed (Paper 21 v10); $q=9$ $\Delta=43$ filter reduction to $46\,898$ calls; two $q=9$ support minima settled, coarse boundary cells, Boolean $n=3,4$ failure and the centroid-query erratum (Paper 12 v16, Paper 18 v7).",
    r"**December 23, 2026 (wave 16).** Paper 15 v16 excludes $(4,33)$, $(6,41)$ and $(7,42)$ (giving $|L|\ge34,42,43$ at $q=4,6,7$), completes the concentrated depth-four $K=10$ classification, extends the direct Kunz box to $m\le38$ at $q=7,8,9$, and records the partial walls at $(5,38)$ and $(10,37)$ and the $K=9$ and $K=11$ residuals.",
    r"**December 23, 2026 (wave 17).** Paper 15 v17 excludes $(5,38)$ in 929 shards over 4,296,202,453 nodes, giving $|L|\ge39$ at $q=5$, audits the saved $K=11$ and $K=12$ data and the search engines, and leaves the partial wall at $(10,37)$.",
    r"**December 23, 2026 (wave 18).** Paper 15 v18 excludes the direct Kunz cell $(10,37)$ by 139,661,324 rows in 280 exact shards over 22,293,588,212 nodes, so every numerical semigroup with $7\le q\le9$, $m\le38$ or $q=10$, $m\le37$ satisfies Wilf's inequality; the exact checkers are in `checks/topheavy-boundary/v18/` and run with `bash verify.sh`.",
    r"**December 23, 2026 (wave 19).** Paper 15 v19 excludes all $1\,172$ forced-both concentrated depth-four $K=11$ signatures by an exact search over $46\,687$ $p_4=0$ cases in 16 deterministic shards over $48\,058\,881$ nodes with leaves $=0$ and found $=0$; the $2\,586$ non-forced $K=11$ signatures and $129\,065$ cases remain open; the exact checkers are in `checks/topheavy-boundary/v19/` and run with `bash verify.sh`.",
    r"**December 24, 2026 (wave 22).** Paper 15 v20 completes the concentrated depth-four classifications at $K=9$ and $K=11$: all $941$ $K=9$ signatures ($13\,434$ reduced $p_4=0$ cases in 16 shards over $12\,625\,360\,209$ nodes) and all $4\,015$ $K=11$ signatures ($129\,065$ non-forced cases in 32 shards over $104\,804\,216$ nodes) admit no $W<0$ realization; the checkers are in `checks/topheavy-boundary/v20/` and run with `bash verify.sh`. Paper 2 v2 fixes two proof slips found by the Lean audit.",
    r"**December 24, 2026 (wave 28).** Paper 15 v21 excludes the depth-four cells $(4,34),\dots,(4,39)$, giving $|L|\ge40$ at $q=4$, completes the concentrated depth-four $K=6$ and $K=8$ classifications, records the exact wall at $p_4\ge6$ for four $K=7$ signatures, reproduces the $K=12$ raw stream and records the exact partial $K=12$ walls; the checkers are in `checks/topheavy-boundary/v21/` and run with `bash verify.sh`.",
    r"**December 25, 2026 (wave 33).** Paper 15 v22 excludes the cell $(6,42)$, giving $|L|\ge43$ at $q=6$; extends the direct Kunz box through $m=39$ at $q=7,8$; completes the $K=7$ near-miss search through $p_4=25$; records the updated $K=12$ and $K=13$ partial walls, the exact partial walls at $(4,40)$, $(5,39)$, $(7,43)$, $(10,38)$ and $(9,39)$, the $n=16$ type-I screen with $82$ residual rows, and the general top-heavy audit; the checkers are in `checks/topheavy-boundary/v22/` and run with `bash verify.sh`.",
    r"**December 25, 2026 (wave 33b).** Paper 15 v23 excludes $(4,40)$ and $(5,39)$, giving $|L|\ge41$ at $q=4$ and $|L|\ge40$ at $q=5$; excludes all $82$ residual type-I rows at $n=16$; extends the $K=7$ search through $p_4=36$; updates the $K=12$ non-forced and direct Kunz walls; and proves uniform Macaulay inequalities; the checkers are in `checks/topheavy-boundary/v23/` and run with `bash verify.sh`.",
    r"**December 23, 2026 (wave 15).** Paper 12 v20 closes 12 further Farey exception profiles (94 proved, 54 open) with 632 orbit-averaged active-multiset cell records, proves the six exact support-$\{1,2\}$ $n=3$ minima at $q=8$ and $q=10$ ($-6,1,-3$ and $-10,-1,-6$), records exact LP lower bounds for the four $q=10$, $n=4$ profiles, and adds the independent m3 and m4 depth-28 certificate packages.",
    r"**December 23, 2026 (wave 14).** Paper 12 v19 completes depth 28: the 4,984 residual profiles split into 2,651 certified in 4,946 exact dual records (minimum exact lower bound $52110783413/10000000000$) and 2,333 margin-covered, with no profile open; the earlier 395-profile open list is closed (35 restored legacy records, 264 closed-form type and degree duals, 27 rounded-marginal free records, 68 scaled linear-programming repairs, one 460-cell bundle for $p=(1,9,0^{24})$); the earlier list overcounted by 35 legacy records (true prior list 360); the exact reduction audit, the symmetry census with 311 orbits, 4,448 Farey cells and reflection counterexamples, and the Lean v3 certificate layer are added.",
    r"**December 23, 2026 (wave 13b).** Paper 12 v18 adds the depth-28 residual package outside an explicit 395-profile open list, six further Farey exception profiles (82 proved, 66 open) and the Lean certificate layer; Paper 21 v12 closes sparse layer $t=36$ (first open $t=37$, $Q(37)=150$) and the $q=9$ layers $\Delta=43$ and $\Delta=44$ under corrected reflection clauses ($|L|\ge54$, first open $\Delta=45$), with the reflection fixed-point erratum, a $600$-call LRAT layer and the Lean $T36$ audit.",
    r"**December 23, 2026 (wave 13).** Paper 12 v17 completes depth 27, proves the depth-28 boundary, settles the $q=9$ profile $(1,2,0^6)$ at $-1$ and the $q=4$, $n=4$ profile $(3,1,0)$ at $4$, gives the exact depth-3 minima for $n=4,5,6$ and cell-wise $n=4$ bounds, resolves 41 further Farey exception profiles (76 proved, 72 open), and classifies the Boolean truncation-defect condition for every $q\ge4$ and $n\ge2$ (sporadic region and the $q>200$ small-$n$ strip included).",
    r"**December 22, 2026.** New Paper 27 on the shallow target $W_0(S)\ge -p_q(S)$: boundary cases, tree-edge and truncation formulas, gluing descent, the shifted family, logical relations with three open inequalities, two exact witnesses, sharpened forms, the implication to Wilf's conjecture and exact checkers in the public repository; v2 adds the small-deficit target, equality on $|L|=q+1$, structured classes, deficit bounds and partial results for the three open inequalities. Version 7 adds the conductor inequality $C(S)\ge0$, the $G$-margin ranges, the diagonal, boundary and slice targets, the special families, the all-profile ranges and the type bound $t\ge4$ for $4\le e<m$, $W=0$. Version 8 proves the refined witness-pair bound $s\le\max\{2D^2/q^2+D/q,\,(2D+1)^2/(16q-24)\}$ for $q\ge4$ with its clean ranges and equality restriction, excludes equality on every layer $\Delta\le q+7$, proves the target on the slice $h\le3$, and proves the strict bound $\operatorname{slack}\ge4(e-1)+1$ for $E_0=1$, $r<e$, $q\ge3$, together with the $q=2$ and $r=1$ $S4$ formulas. Version 9 closes the $h=4$ slice and the boundary $D=q-2$, proves the whole $T=0$ slice with equality classification, proves LB2, excludes equality for $q=4$, $n=3$ and eighteen further layers, proves the diagonal complement results, exhibits the infinite $h=5$ slack-3 family, and reduces the $E_0$ corner shape $(1,2,2)$ to two local shapes. Wave 11 updates four papers: Paper 12 v14 extends the corrected bound to depths 23–25 and proves the cap chain and margin reduction; Paper 15 v14 excludes $(4,31)$, $(5,37)$, $(6,40)$, $(7,41)$ and closes the $K=10$ forced-both case; Paper 20 v11 closes the $73$ completion layers through depth $18$; Paper 21 v10 proves $|L|\le3q+34$ at $q\ge41$ and the $q=9$, $p_q=1$ frontier $|L|\ge52$. Wave 12: Paper 12 v16 completes depth 26 and proves the fixed-$n$ Boolean truncation threshold for every $n\ge5$; Paper 15 v15 excludes the cell $(4,32)$, giving $|L|\ge33$ at $q=4$, and formalizes the three $K=9$ non-forced reduction lemmas in Lean 4. Paper 27 v10 proves the principal $S4$ bound, the deficit-counting criterion, a depth-two $H$-margin equality example, the reduction of the $E_0$ shape $(1,1,2)$ to $q\le142$, $m\le2966$, and the elimination of the $E_0$ shape $(1,2,2)$.",
    r"**December 24, 2026 (wave 32).** Paper 32 creates the e-tame matching paper: $e(S)\vm(G(S))\ge2|X\cap D|$ implies Wilf's inequality for special semigroups; proved for matching number at most two, embedding dimension at most three, depth two, multiplicity at most four, symmetric and pseudo-symmetric special semigroups, scalar lifts and two infinite equality families; exact audit of $12\,335\,636$ plus $2\,909\,592$ semigroups; capping reduction to terminal vectors; residue injection and value-level walls; the two parameter walls F1 and F2 are killed by residue and Kunz structure; checkers are in `checks/wilf-etame-matching/v1/`.",
    r"**December 24, 2026 (wave 32b).** Paper 33 creates the three-variable residue-injection tameness paper: reduction to $|X_1|=3$, infinite triangular and rectangular book families, the simplex and wild-family obstructions, the cycle-boundary inequality, the book semigroup $S_r$ at embedding dimension four, injection-free tameness for at most three maximal monomials, exhaustive audits through size $20$ and degree $4$ and four boxes, and explicit failures of intermediate bounds; checkers are in `checks/wilf-etame-rit-n3/v1/`.",
    r"**December 25, 2026 (wave 34).** Paper 33 v3 proves the 2D sum-graph matching theorem and the strong middle-layer bound, settles even cylinders, makes RIT$_m$ unconditional for two-variable downsets with $|X_1|=2$, refutes LB2-geo with an $m=107$ counterexample and an infinite even-dilation family, and extends the exact RIT/RIT_m wall through size $32$ ($37\,801\,061$ downsets, $111\,314$ wild shapes, containment in the 14 minimal wild patterns); checkers are in `checks/wilf-etame-rit-n3/v3/`.",
    r"**December 25, 2026 (wave 35).** Paper 33 v4 proves the complete three-corner equality classification for all sizes, the coprime-pair injection criterion and the refutation of the earlier injection test with seven exact non-injection certificates, extends the equality wall through size $80$, proves row-reflection Lemma L2 and the sequential box-matching lemma, refutes the standalone bound $|U_+|\le4\nu_U$, extends the exact corner-bound wall through size $40$ ($885\,638\,397$ shapes, $3\,833\,050$ high-corner shapes, none injective), proves the saturation lemma and the exact simplex-boundary theorem for $2\le d\le13$, and proves the prime moment obstruction with the reduction to $3t^2+5=2^A5^B$; checkers are in `checks/wilf-etame-rit-n3/v4/`.",
]

TIMELINE = [
    (1, "Dec 19–20", "Depth four, concentrated profiles",
     r"Start here. At depth four, when the primitives below the conductor lie in the first level (profile $(k,0,0)$), the Eliahou number satisfies $W_0-\rho\ge-\binom{k}{3}$. This gives Eliahou–Fromentin Conjecture 4.2 in that case (Paper 1)."),
    (2, "Dec 19–20", "Conjecture 4.3 is refuted",
     r"Depth-four semigroups can have negative Eliahou number, and the description in Eliahou–Fromentin Conjecture 4.3 is false: $\langle m,m+2,m+3\rangle\cup[3m+2,\infty)$ has $W_0-\rho=-3$ for every $m\ge10$ (Paper 2)."),
    (3, "Dec 20", "Depth five, sharp bound",
     r"At depth five the sharp bound $W_0-\rho\ge\Phi_5(n)$ holds for concentrated profiles, with a clean equality case; the naive depth-five analogue fails (Paper 3)."),
    (4, "Dec 20", "Two left primitives",
     r"If $n=|P\cap L|=2$, then $W_0\ge0$ at every depth, so $W\ge0$: there are no near-misses with two left primitives (Paper 4)."),
    (5, "Dec 20", "Depths 5–7 for every profile",
     r"For every profile, $W_0\ge\Phi_q(n)$ at depths 5, 6 and 7, by truncation, Macaulay bands and exact rational dual certificates (Paper 5)."),
    (6, "Dec 20", "Depth eight and the corrected concentrated bound",
     r"Every depth-eight semigroup satisfies $W_0\ge\Phi_8(n)$. The concentrated bound $\Phi_q$ fails from depth eight on, so the corrected universal concentrated bound $W_0-\rho\ge\mathcal B_q(n)$ takes its place at every $q\ge4$ (Paper 6)."),
    (7, "Dec 20", "Truncation and top-heavy structure",
     r"Exact formulas for the change of $W_0$ and $W$ under conductor truncation; every minimal-depth counterexample is top-heavy; the Gap-J principle (Paper 7)."),
    (8, "Dec 20", "The band bound for every profile",
     r"$W_0-\rho+nL_p\ge\mathcal B_q(n)$ for every profile and every $q\ge4$, its sharpness criterion, and the depth-nine bound $W_0\ge\mathcal B_9(n)$ (Paper 8)."),
    (9, "Dec 20", "Top-heavy near-misses and sparse ranges",
     r"An exact interval criterion for $p_q$; the depth-four $n=3$ classification; Region-B and mixed-$B_3$ near-miss families; $W\ge0$ for $4\le q\le25$ and $|L|\le3q-1$ (Paper 9)."),
    (10, "Dec 20", "Depth-four classification and Region B",
     r"The depth-four classification with three left primitives; clean regions for $K=3,4,5$; an infinite Region-B family for every $K\ge7$; sharpness of $p_4\ge3K-3$ (Paper 10)."),
    (11, "Dec 20", "Strict band bound and the band-polytope minimum",
     r"The strict bound $W_0-\rho+nL_p\ge\mathcal B_q(n)+1$ for $q\ge7$; the exact band-polytope minimum $L_q(n)\ge\mathcal B_q(n)+1$ with equality only at $(7,2)$; strict non-attainment at depths 11 and 12; the sparse range $q\ge12$, $|L|\le2q+12$ (Paper 11)."),
    (12, "Dec 21", "Depth ten and the strong-failure threshold",
     r"The corrected bound $W_0\ge\mathcal B_q(n)$ at depth ten for every $n$, at depths 11–28 for every profile, and the Boolean truncation-defect settled for all $q\ge17$ with the fixed-$n$ asymptotics; the strong-failure threshold is $\rho_{\min}=1$, at $(25,8)$; v14 proves the diagonal-chain cap bound, extends the exact cap table to $q\le200$ and reduces the residuals by the margin bound; v15 completes depth 26 (2,965 profiles) and proves the fixed-$n$ Boolean truncation threshold for every $n\ge5$; v16 corrects the support minima, settles two $q=9$ profiles, proves Boolean failure for $n=3,4$, the coarse boundary theorem and the boundary-family refutation; v19 completes depth 28 (4,984 residual profiles: 2,651 certified in 4,946 exact dual records and 2,333 margin-covered; 212 boundary records for 53 profiles; no profile open) v20 closes 12 further Farey exception profiles (94 proved, 54 open), proves the six exact support-$\{1,2\}$ $n=3$ minima at $q=8$ and $q=10$ ($-6,1,-3$ and $-10,-1,-6$), and adds independent m3 and m4 depth-28 packages (Paper 12 v20)."),
    (13, "Dec 21", "Sparse ranges to depth forty",
     r"Every semigroup with $4\le q\le40$ and $|L|\le3q-1$ satisfies $W\ge0$; the value-level matching relaxation fails for every $q\ge26$ (Paper 13)."),
    (14, "Dec 21", "Conjecture 4.2 in full",
     r"Every numerical semigroup of depth four satisfies $W_0\ge-\binom n3$, with no restriction on the profile: Eliahou–Fromentin Conjecture 4.2 proved in full (Paper 14)."),
    (15, "Dec 21", "Top-heavy exclusion at depths five and six",
     r"Every minimal-depth counterexample has $|L|\ge41$ at $q=4$, $|L|\ge40$ at $q=5$, $|L|\ge43$ at $q=6$, $|L|\ge43$ at $q=7$ and $|L|\ge46,49,53$ at $q=8,9,10$; the direct Kunz box reaches $7\le q\le10$, $m\le36$, $7\le q\le9$, $m\le38$ and $q=10$, $m\le37$; all $2\,043$ concentrated depth-four $K=10$ signatures are excluded; v15 excludes $(4,32)$ and formalizes the three $K=9$ non-forced reduction lemmas in Lean 4; v16 excludes $(4,33)$, $(6,41)$ and $(7,42)$, completes $K=10$, extends the direct Kunz box to $m\le38$, and records the partial walls; v17 excludes $(5,38)$, giving $|L|\ge39$ at $q=5$; v18 excludes $(10,37)$, completing the combined box; v19 excludes all $1\,172$ forced-both $K=11$ signatures; v20 completes $K=9$ (all $941$ signatures) and $K=11$ (all $4\,015$ signatures); v21 excludes the depth-four cells $(4,34),\dots,(4,39)$ so $|L|\ge40$ at $q=4$, completes $K=6$ and $K=8$, records the $K=7$ $p_4\ge6$ wall and the exact partial $K=12$ walls (Paper 15 v22)."),
    (16, "Dec 21", "The Apéry poset and Eliahou's graph",
     r"The Apéry set is order-convex and every interval of $Q(S)$ is an initial interval of $S$; $\mu_Q(x,y)=\mu_S(y-x)$; $|V(G)|=m-1-t$; cycle-rank bounds and Möbius moments (Paper 16)."),
    (17, "Dec 21", "Hilbert series, Betti numbers and tangent cones",
     r"An exact Hilbert series identity and genus formula for the graded Betti numbers; the type bound $t\ge|X_q|$; compressed Apéry quotients at every depth; a Cohen–Macaulay tangent-cone criterion (Paper 17)."),
    (18, "Dec 21", "Realisability of Apéry levels",
     r"A carry-form Kunz criterion for realisability; the refutation of the support-$\{1,2\}$ bound $W_0\ge0$; the asymptotic sharpness of $\mathcal B_q(n)$ on support-$\{1,2\}$ profiles (Paper 18)."),
    (19, "Dec 21", "Graph and type invariants",
     r"The type form of Eliahou's matching bound; $t\le(e-2)(|L|-q)+1$ and the strict bound $t\le(e-2)\tau$; a refutation of Eliahou–Fromentin Proposition 3.3; $|L|\le19$; Marashdeh Conjecture 4.9 for $q\le2$ (Paper 19)."),
    (20, "Dec 21", "The completion frontier",
     r"$W\ge0$ for $|L|\le3q-1$ at every depth $q\ge2$, for $|L|\le19$ at every depth, and the frontier table at depths 4–18; v11 closes the 73 completion layers through depth 18 (33 new), giving the combined frontier $(20,23,27,31,35,39,45,48,52,56,62,65,68,70,73)$; the layer $(4,21)$ remains open (Paper 20 v11)."),
    (21, "Dec 21", "Obstructions to counterexamples",
     r"The carry-charging criterion, $|L|\le3q+36$ at $q\ge41$, the uniform order-three cycle bound, the uniform large-$q$ theorem, the $q=9$ $p_q=1$ frontier $|L|\ge54$, the Kneser divisor closure, the region allocation bound, the infinite barrier families, an LRAT certificate layer and the rank-3 H-rank theorem; v10 closes sparse layer $t=35$; v11 closes sparse layer $t=36$ and the $q=9$ layers $\Delta=43$ and $\Delta=44$ under corrected reflection clauses, with the reflection fixed-point erratum, a $600$-call LRAT layer and the Lean $T36$ audit; v13 adds the large-second-generator branch split after Spirito, the profile-forcing lemma, the boundary example $\langle4,6,11\rangle$, the direct Kunz window at $(10,37)$, threshold sharpness at $e=10,11,12$ the equality classification for $m=e(e+1)/2$; v14 treats the class $a_e=2g+1$ with exact identities, boundary, transfers, $W_0\ge0$ and equality classifications (Paper 21 v14)."),
    (22, "Dec 22", "Farey-interval Bacher families",
     r"Exact formulas for $d_q$, $p_q$, $e$, $q$, $|L|$, $W_0$ and $W$ on collision-free $h$-regular semigroups, the Bacher-class identity for $F$, and near-misses (Paper 22)."),
    (23, "Dec 22", "The band-polytope calculus",
     r"The five bounds form the chain $C_q(n)<R_q(n)\le\mathcal B_q(n)\le L_q(n)\le\Phi_q(n)$ with all equalities; closed form of $L_q(n)$; minimizers from the difference identity $E_k$; non-attainment of $L_q(3)$ for $q\ge8$; the obstruction $E_6$ at $(8,3)$ (Paper 23)."),
    (24, "Dec 22", "Mechanical Apéry tables",
     r"Mechanical necessity and realisability, and the classification of negative-gap Boolean activation tables for $8\le q\le16$: the 65 offset-survivors, all mechanical (Paper 24)."),
    (25, "Dec 22", "Conjecture L",
     r"$F=W_0-\rho+nL_p\ge L_q(n)$; $L_q(n)\ge\mathcal B_q(n)$ with equality exactly when $q\le6$, $n=1$ or $n\ge q$; proofs at $(7,3)$ and $(10,3)$; equality outside the band regime (Paper 25)."),
    (26, "Dec 22", "Codimension-stratified bounds",
     r"$F=n(n-1)(q-1)+q(n-1)D-nJ\ge n(n-1)(q-1)-qD$; piecewise-linear interpolation in the codimension $D=m-e$; exact minima at $D=0,1,2,3$ (Paper 26)."),
    (27, "Dec 22", r"The shallow target $W_0\ge-p_q$",
     r"Boundary cases $|L|=q$ and $|L|\le q+1$, tree-edge and truncation formulas, gluing descent, the comparison with three open inequalities, and the proof that $W_0\ge-p_q$ implies Wilf's conjecture; v2 adds the small-deficit target, equality on $|L|=q+1$, structured classes, deficit bounds, partial (C1)-(C3) results and a tighter counterexample localization; v5 settles the shifted family, reduces Wilf equality to $e=n=4$ and $p_q=0$, and proves the ideal--Apéry and $E_0=1$ downset bounds; v6 adds the target for $s\le1$ and $n\ge s$, four equality layers, sharper C1 pair bounds and new downset classes ; v7 adds the unconditional conductor inequality, the $G$-margin theorem and ranges, the diagonal, boundary and slice targets, the two special families, the all-profile ranges and the type bound (Paper 27 v7); v8 adds the refined witness-pair bound, the $h\le3$ target slice, equality exclusion through $\Delta\le q+7$ and the strict $S4$ bound (Paper 27 v8); v9 closes the $h=4$ slice and the boundary $D=q-2$, proves the whole $T=0$ slice, LB2 and the diagonal complement results, excludes equality on eighteen further layers, exhibits the infinite $h=5$ slack-3 family and reduces the $E_0$ corner shape $(1,2,2)$ (Paper 27 v9); v10 proves the principal $S4$ bound, the criterion $\Phi(S,r)\ge0$, the depth-two $H$-margin equality example $S_5$, the finite box $q\le142$, $m\le2966$ for shape $(1,1,2)$, and eliminates shape $(1,2,2)$ (Paper 27 v10)."),
    (28, "Dec 24", "Cross-domain obstructions",
     r"Seven relaxations from neighbouring fields and one exact obstruction for each: the fractional weighted-matching bound, the $q=25$ matching wall, the Ap\'ery-module identity and semimodule classification, good Wilf for Gorenstein value semigroups, the two Hilbert functions, the $E_6$ obstruction, rational Kunz faces, the carry-Kunz inequality, the subgroup bound $p_q\ge m-|H|$, and the Cisto tree transforms (Paper 28)."),
    (29, "Dec 24", "Positioned semigroups and second-type gaps",
     r"Every positioned numerical semigroup satisfies the conjecture of Wilf; for $F\ge2m$ the second-type gap bound $d\le2|L|$ holds. The almost-positioned map of Proposition 37 is characterized, $O_5$ is the unique smallest failure of $d\le2|L|$, no global affine bound exists, and the $c_0=2$, $c_1=4,5$ windows are excluded by exact checks (Paper 29)."),
    (30, "Dec 24", "Monomial ideals and the cumulative Ap\'ery quotient",
     r"The cumulative Ap\'ery quotient has length $d_q$ at top level. The literal colon-ideal transfer fails in the semigroup ring. A collision-free polynomial cover transfers the monomial-ideal statements. The one-variable census has $2\,413$ semigroups and $13$ monomial semigroups. Five candidate lower bounds on the original embedding dimension fail (Paper 30)."),
    (31, "Dec 24", "The universal genus bound and its redundancy",
     r"The bound $e+g\ge2m-1$ and $g\ge2m-e-1$ is exact for every numerical semigroup, with equality exactly when $F\le2m-1$ and every minimal generator is at most $2m-1$. On a counterexample it gives $3(|L|-1)<(3q-5)m$, weaker than $m\ge20$ at the open cells. It is redundant on the negative locus of $W_0$ and on every formal row with $W<0$, $q\ge4$ and $n\ge5$, and it removes no row or key on the saved data. The four open cells $(4,40)$, $(5,39)$, $(6,42)$ and $(7,43)$ are enumerated exactly; version 2 proves the integer vacuity theorem for $q\ge4$, $e\ge3$ and $W<0$ (Paper 31 v2)."),
    (32, "Dec 24", "The e-tame matching hypothesis",
     r"The inequality $e(S)\vm(G(S))\ge2|X\cap D|$ implies Wilf's inequality for every special semigroup. It is proved when the matching number is at most two or the embedding dimension is at most three, at depth two, for multiplicity at most four, for two-generated, symmetric and pseudo-symmetric special semigroups, for scalar lifts and for two infinite equality families. The exact audit covers $12\,335\,636$ semigroups plus $2\,909\,592$ boundary semigroups with minimum margin zero and classifies all $2\,000\,853$ equality cases. A capping filtration reduces the hypothesis to terminal special Kunz vectors, and an infinite primitive terminal family shows that the depth is unbounded. Residue injection is verified on the divset boxes, and the value-level walls F1 and F2 are killed by residue and Kunz structure (Paper 32)."),
    (33, "Dec 24", "Residue-injection tameness for three-variable downsets",
     r"The inequality $(|X_1|+1)\vm(G(X))\ge2|D(X)|$ holds for $|X_1|\le2$, for triangular and rectangular books, and for every downset with at most three maximal monomials. The simplex $S_d$ and the infinite family $Y_d$ admit no residue injection; the book $B_r$ is the full model of $S_r$ at embedding dimension four. Exact audits cover size at most $20$, degree at most $4$ and four boxes. Version 2 proves the two-page corner bound and sharp families, certifies all 422,119 c=4,5 shapes of size at most 23, proves odd cylinders, constructs P_d, records 14 minimal wild orbits and extends the wall through size 26. Version 3 proves the 2D sum-graph matching theorem and strong middle-layer bound, settles even cylinders, refutes LB2-geo and extends the wall through size 32; Version 4 proves the complete three-corner equality classification for all sizes, the coprime-pair injection criterion and the refutation of the earlier injection test, extends the equality wall through size $80$, proves row-reflection Lemma L2 and the sequential box-matching lemma, refutes the standalone bound $|U_+|\le4\nu_U$, extends the corner-bound wall through size $40$ ($885\,638\,397$ shapes, all $3\,833\,050$ high-corner shapes non-injective), proves the saturation lemma and the exact simplex-boundary theorem for $2\le d\le13$, and proves the prime moment obstruction with the reduction to $3t^2+5=2^A5^B$; the general three-variable statement is open (Paper 33 v4)."),
]
CONJECTURES = [
    (r"**Wilf's conjecture:** $W(S)=e|L|-c\ge0$ for every numerical semigroup $S$.", r"[[wilf1978]]", "open",
     r"Thirty-three papers: bounds through depth $28$, sparse ranges $|L|\le3q-1$ for all $q\ge2$, $q\ge12$ with $|L|\le2q+18$, $q\ge10$ with $|L|\le2q+13$, $q\ge26$ with $|L|\le2q+50$ and with $|L|\le3q+6$, $q=41$ with $|L|\le141$, $42\le q\le50$ with $|L|\le3q+17$, dominance-failing $q\ge41$ with $|L|\le\lfloor(7q-7)/2\rfloor$, $|L|\le19$ at every depth, $|L|\ge2q+53$ at $19\le q\le25$, top-heavy exclusion $|L|\ge41$ at $q=4$, $|L|\ge40$ at $q=5$, $|L|\ge43$ at $q=6$, $|L|\ge43$ at $q=7$ and $|L|\ge46,49,53$ at $q=8,9,10$, the sparse range $|L|\le3q+36$ at $q\ge41$, the $q=9$ $p_q=1$ frontier $|L|\ge54$, refutations of stronger bounds, and one missing statement, the conjecture itself written as the completion inequality (equivalent to $W\ge0$ by the identity $qW=|L|W_0-(|L|-q)(n|L|-c)$). Paper 15 v23 excludes $(4,40)$ and $(5,39)$, giving $|L|\ge41$ at $q=4$ and $|L|\ge40$ at $q=5$, and excludes type-I signatures at $q=4$ through $n=16$; it extends $K=7$ through $p_4=36$ and records the updated $K=12$ walls ($10\,183$ forced-both and $69\,141$ non-forced residual cases) and $K=13$ walls ($170\,582$ forced-both and $868\,091$ non-forced cases). Paper 27 proves that the shallow target $W_0(S)\ge -p_q(S)$ implies Wilf's conjecture, settles it on every shifted-family semigroup, gives its boundary cases, reduces Wilf equality with $e<m$ to $e=n=4$ and $p_q=0$, and localizes every counterexample to $q\ge4$, $n\ge3$, $|L|\ge q+2$, $W_0<0$ and $|W_0|>p_q$. Version 6 extends the target to $s\le1$ and $n\ge s$, excludes equality through four more layers, sharpens the C1 pair bounds and proves new downset classes. Version 7 proves the conductor inequality $C(S)\ge0$ and the $G$-margin ranges, the diagonal, boundary and slice targets, the Delgado and $B_3$ families, the all-profile ranges and the type bound $t\ge4$ for $4\le e<m$, $W=0$. Version 8 proves the refined witness-pair bound $s\le\max\{2D^2/q^2+D/q,\,(2D+1)^2/(16q-24)\}$ for $q\ge4$ with its clean ranges and equality restriction, excludes equality on every layer $\Delta\le q+7$, proves the target on the slice $h\le3$, and proves the strict bound $\operatorname{slack}\ge4(e-1)+1$ for $E_0=1$, $r<e$, $q\ge3$, together with the $q=2$ and $r=1$ $S4$ formulas. Paper 29 proves the conjecture of Wilf for every positioned numerical semigroup and, when $F\ge2m$, the second-type gap bound $d\le2|L|$; the affine windows $c_0=2$, $c_1=4,5$ are excluded by exact checks. Paper 30 shows that the monomial-ideal route through the cumulative Ap\'ery quotient gives no new bound on the original embedding dimension. Paper 31 shows that the universal genus bound $g\ge2m-e-1$ is redundant on the formal searches and leaves the completion inequality open. Paper 32 proves the e-tame matching hypothesis $e(S)\vm(G(S))\ge2|X\cap D|$ for matching number at most two, embedding dimension at most three, depth two, multiplicity at most four, symmetric and pseudo-symmetric special semigroups, scalar lifts and two infinite equality families, and shows that it implies Wilf's inequality for special semigroups; the general hypothesis is open. Paper 33 proves residue-injection tameness for three-variable downsets with $|X_1|\le2$, for book families, for at most three maximal monomials, for odd and even cylinders, and for two-page support with the corner bound; version 4 classifies the three-corner equality cases in all sizes, proves the coprime-pair injection criterion, refutes the earlier injection test and LB2-geo, extends the corner-bound wall through $40$ and the simplex-boundary theorem through $d=13$, and leaves the general three-variable case open. Paper 27 v10 proves the principal $S4$ bound, the deficit-counting criterion for general $r$, a depth-two $H$-margin equality example, the reduction of the $E_0$ shape $(1,1,2)$ to $q\le142$, $m\le2966$, and the elimination of the $E_0$ shape $(1,2,2)$."),
    (r"**Eliahou–Fromentin Conjecture 4.2:** at depth $q=4$, $W_0(S)\ge-\binom n3$ for every profile.", r"[[ef2019]]", "proved",
     r"Concentrated profiles in Paper 1; all profiles in Paper 14."),
    (r"**Eliahou–Fromentin Conjecture 4.3:** the description of the semigroups where the minimum of $W_0-\rho$ is attained [[ef2019]].", r"[[ef2019]]", "refuted",
     r"Paper 2: for every $m\ge10$, $\langle m,m+2,m+3\rangle\cup[3m+2,\infty)$ has $W_0-\rho=-3$."),
    (r"**Eliahou's problem:** characterise the numerical semigroups with negative Eliahou number $W_0$.", r"[[eliahou2018]]", "partial",
     r"Depth-four classification and near-miss families (Paper 1, Paper 2, Paper 9, Paper 10); corrected universal bounds at every depth; the general characterisation is open."),
    (r"**Moscariello–Sammartano equality question:** if $W(S)=0$, is $e=2$, or $e=m$ with the other generators the block $km+1,\dots,km+m-1$?", r"[[moscariello2015]]", "open",
     r"The equality case of the depth-five concentrated bound is classified (Paper 3); Paper 27 v9 proves the $h=4$ slice and the $D=q-2$ boundary and reduces the case $e<m$ to $e=n=4$ and $p_q=0$; the general question is open."),
    (r"**Marashdeh Conjecture 4.9:** $t(S)\le e(S)-1+\sigma(S)$ for every numerical semigroup $S\ne\mathbb N$.", r"[[marashdeh2026]]", r"proved for $q\le2$",
     r"Paper 19 v7: proved for every numerical semigroup with $q\le2$, with the equality cases; Paper 19 v7 proves it on every proper gluing and every dilation, proves Conjecture 5.2 when $\min(k_1,k_2)\ge8\max(F_1,F_2)$ and reduces Conjecture 7.6; open on $K\ge e$ with $q\ge3$. The related bound $D\le(e-1)\Delta-(e-2)$ is proved in Paper 21 v14."),
    (r"**Delgado 2017 Questions 63, 64, 58 and 67:** the minimum genus for a given Eliahou number, the minima of $\mathrm{GE}_n$, and bounds on $n$ among Eliahou-negative semigroups.", r"[[delgado2018]]", r"Questions 63, 64, 67 resolved; 58 for $E=-1..-4$",
     r"Paper 19 v7: the minimum genus is 99 for $E=-2$ and 109 for $E=-3$; the minima of $\mathrm{GE}_n$ for $n=-1,-2,-3,-4$ are 43, 99, 109, 109; $\min\mathrm{GE}_n\ge134$ for $n\le-5$; and a direct family gives unbounded $n$ with $E<0$."),
    (r"**Bacher 2026 Conjectures 23–26:** on collision-free $h$-regular semigroups.", r"[[bacher2026]]", r"open",
     r"Paper 22 v2 records the corrected formulas and the Q1 classification at $\mathcal B_q(n)+1$; Paper 19 v7 checks Conjectures 24–26 on all 778 Eliahou-negative semigroups of conductor at most 200."),
    (r"**Zhai's question:** the possible limits of $L/c$ for a fixed embedding dimension.", r"[[zhai2013]]", "partial (literature)",
     r"Outside this series: Svoray 2026 [[svoray2026]] determines the limits for $e=3$."),
    (r"**Fixed-multiplicity problem:** determine the multiplicities $m$ for which every numerical semigroup of multiplicity $m$ satisfies Wilf's conjecture.", r"[[bruns2020]]", r"proved for $m\le18$",
     r"Complementary direction: the series works by depth $q$ rather than multiplicity $m$."),
]

BIBTEX = """@misc{AdrabiFahidWilf,
  author    = {Adrabi, Abderrahim and Fahid, Brahim},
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
]

MATH_RE = re.compile(r"\$\$(.+?)\$\$|\$([^$]+?)\$", re.S)
CITE_RE = re.compile(r"\[\[([a-z0-9_]+(?:,[a-z0-9_]+)*)\]\]")


def esc(s: str) -> str:
    return html.escape(s, quote=True)


def cite_tokens(text: str) -> str:
    def repl(m):
        keys = m.group(1).split(",")
        parts = []
        for k in keys:
            r = REF_BY_KEY.get(k)
            if not r:
                parts.append(f"[{esc(k)}]")
                continue
            title = esc(re.sub(r"<[^>]+>", "", r["cite"]))
            if r.get("url"):
                parts.append(f'<a class="cite" href="{esc(r["url"])}" target="_blank" rel="noopener" title="{title}">[{esc(r["label"])}]</a>')
            else:
                parts.append(f'<span class="cite" title="{title}">[{esc(r["label"])}]</span>')
        return " ".join(parts)
    return CITE_RE.sub(repl, text)


def link_papers(text: str) -> str:
    return re.sub(r"\bPaper (\d{1,2})\b", r'<a class="plink" href="#paper-\1">Paper \1</a>', text)


def tex_text(s: str) -> str:
    for a, b in TEX_FIX:
        s = re.sub(a, b, s)
    s = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s)
    s = re.sub(r"\*([^*\n]+)\*", r"<em>\1</em>", s)
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
    s = re.sub(r"[ \t\n]+", " ", s)
    return s


def fix_math(tex: str) -> str:
    return tex.replace("\\vm", "\\operatorname{vm}").replace("\\PF", "\\operatorname{PF}")


def collect_math(texts):
    out = []
    for t in texts:
        for m in MATH_RE.finditer(t):
            tex = m.group(1) if m.group(1) is not None else m.group(2)
            out.append([fix_math(tex), m.group(1) is not None])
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
    try { return katex.renderToString(tex, {displayMode: display, throwOnError: false, strict: 'ignore', trust: false, macros: {'\\vm': '\\operatorname{vm}', '\\PF': '\\operatorname{PF}'}}); }
    catch (e) { return '<code>' + String(tex).replace(/[&<>]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;'}[c])) + '</code>'; }
  });
  process.stdout.write(JSON.stringify(out));
});
"""
    p = subprocess.run(["node", "-e", node_src, str(KATEX_JS)], input=json.dumps(formulas), capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit("node katex failed: " + p.stderr[:500])
    return json.loads(p.stdout)


def md_text(seg: str, state: dict) -> str:
    """Render **bold**, `code` and *em* in a text segment; bold/code state crosses math tokens."""
    out = []
    i = 0
    n = len(seg)
    while i < n:
        if state["code"]:
            j = seg.find("`", i)
            if j < 0:
                out.append(esc(seg[i:]))
                break
            out.append(esc(seg[i:j]))
            out.append("</code>")
            state["code"] = False
            i = j + 1
            continue
        jb = seg.find("**", i)
        jc = seg.find("`", i)
        j = min([x for x in (jb, jc) if x >= 0], default=-1)
        chunk = seg[i:] if j < 0 else seg[i:j]
        chunk = re.sub(r"(?<!\*)\*([^*\n]+)\*(?!\*)", r"<em>\1</em>", chunk)
        out.append(chunk)
        if j < 0:
            break
        if j == jc and (jb < 0 or jc < jb):
            state["code"] = True
            out.append("<code>")
            i = j + 1
        else:
            out.append("</strong>" if state["bold"] else "<strong>")
            state["bold"] = not state["bold"]
            i = j + 2
    return "".join(out)


def render_mixed(text: str, cache) -> str:
    text = cite_tokens(text)
    text = link_papers(text)
    out, last = [], 0
    state = {"bold": False, "code": False}
    for m in MATH_RE.finditer(text):
        out.append(md_text(text[last:m.start()], state))
        tex = fix_math(m.group(1) if m.group(1) is not None else m.group(2))
        disp = m.group(1) is not None
        h = cache.get((tex, disp))
        if h is None:
            h = esc(tex)
        if disp:
            out.append('<div class="math-display">' + h + "</div>")
        else:
            out.append(h)
        last = m.end()
    out.append(md_text(text[last:], state))
    if state["bold"]:
        out.append("</strong>")
    if state["code"]:
        out.append("</code>")
    res = "".join(out).strip()
    res = re.sub(r"<strong>\s*</strong>", "", res)
    return res


def extract(tex_name):
    s = (REPO / "paper" / f"{tex_name}.tex").read_text(encoding="utf-8")
    a = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", s, re.S).group(1).strip()
    macros = re.findall(r"\\newcommand\{?\\([A-Za-z]+)\}?\s*\{([^{}]*)\}", s)
    for name, body in macros:
        a = re.sub(r"\\" + name + r"(?![A-Za-z])", lambda _m, b=body: b, a)
    return a


def extract_title(tex_name):
    s = (REPO / "paper" / f"{tex_name}.tex").read_text(encoding="utf-8")
    m = re.search(r"\\title\{(.+?)\}\s*(?:\n|$)", s)
    t = m.group(1).strip() if m else tex_name
    return t.replace("\\'e", "é").replace("\\'E", "É").replace("--", "–")


def latest_pdf(slug):
    cands = []
    for p in (REPO / "pdf").glob(f"{slug}-v*.pdf"):
        m = re.search(r"-v(\d+)\.pdf$", p.name)
        if m:
            cands.append((int(m.group(1)), p.name))
    return max(cands)[1] if cands else f"{slug}-v1.pdf"


def table(headers, rows, cls="tbl"):
    th = "".join(f"<th>{h}</th>" for h in headers)
    trs = "".join("<tr>" + "".join(f"<td>{c}</td>" for c in r) + "</tr>" for r in rows)
    return f'<div class="table-wrap"><table class="{cls}"><thead><tr>{th}</tr></thead><tbody>{trs}</tbody></table></div>'


ADRABI_AFFILIATION = "Faculty of Sciences, Mohammed V University in Rabat, Morocco; Faculty of Educational Sciences, Mohammed V University in Rabat, Morocco"
FAHID_AFFILIATION = "Higher School of Technology, Scientific Research and Innovation Laboratory, Ibn Tofail University, Kenitra, Morocco"

CSS = r"""
:root{
  --bg:#fbfdfb;--bg-2:#f4f8f5;--surface:#ffffff;--ink:#26332d;--ink-strong:#0d1a14;
  --muted:#5d6e65;--faint:#8a9a92;--line:#e0e8e3;--line-2:#c8d6ce;
  --accent:#1a6b43;--accent-2:#1d5db3;--ok:#1b7a45;--bad:#b42318;--open:#1d5db3;--ref:#6b3fc6;--warn:#a15c07;
  --bg-glow:rgba(26,107,67,.06);--nav-bg:rgba(251,253,251,.92);--sel-bg:rgba(26,107,67,.18);--code-bg:#eef3ef;--bib-bg:#f4f8f5;
  --mono:"JetBrains Mono","IBM Plex Mono","Fira Code",ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono","Liberation Mono",monospace;
}
:root[data-theme="dark"]{
  --bg:#080c0a;--bg-2:#0b110e;--surface:#0e1512;--ink:#c8d6ce;--ink-strong:#f0f7f3;
  --muted:#7f9087;--faint:#52635a;--line:#1a2721;--line-2:#26372f;
  --accent:#7ee787;--accent-2:#79c0ff;--ok:#7ee787;--bad:#ff7b72;--open:#79c0ff;--ref:#d2a8ff;--warn:#e3b341;
  --bg-glow:rgba(126,231,135,.07);--nav-bg:rgba(8,12,10,.86);--sel-bg:rgba(126,231,135,.25);--code-bg:#101815;--bib-bg:#050807;
}
*{box-sizing:border-box}
html{scroll-behavior:smooth;color-scheme:light}html[data-theme="dark"]{color-scheme:dark}
body{margin:0;font:14.5px/1.72 var(--mono);background:var(--bg);background-image:radial-gradient(1000px 500px at 50% -180px,var(--bg-glow),transparent 65%);color:var(--ink);-webkit-font-smoothing:antialiased}
::selection{background:var(--sel-bg);color:var(--ink-strong)}
a{color:var(--accent);text-decoration:none}
a:hover{color:var(--ink-strong);text-decoration:underline;text-underline-offset:3px;text-decoration-color:var(--faint)}
.wrap{max-width:1060px;margin:0 auto;padding:0 28px}
nav{position:sticky;top:0;z-index:20;background:var(--nav-bg);backdrop-filter:blur(10px);border-bottom:1px solid var(--line)}
nav .wrap{display:flex;align-items:center;gap:18px;min-height:56px;padding-top:8px;padding-bottom:8px;flex-wrap:wrap}
.brand{display:flex;align-items:center;gap:7px;font-weight:650;color:var(--ink-strong);white-space:nowrap;letter-spacing:-.01em}
.brand .prompt{color:var(--accent)}
.brand-dim{color:var(--muted);font-weight:400}
.navlinks{margin-left:auto;display:flex;gap:15px;align-items:center;font-size:12px;flex-wrap:wrap;justify-content:flex-end}
.navlinks a{color:var(--muted);font-weight:500}
.navlinks a:hover{color:var(--accent);text-decoration:none}
.navlinks a.gh{color:var(--accent-2);border-left:1px solid var(--line-2);padding-left:12px}
.theme-toggle{border:0;background:none;color:var(--accent-2);font:inherit;font-size:12px;cursor:pointer;padding:0;border-left:1px solid var(--line-2);padding-left:12px}
.theme-toggle:hover{color:var(--accent)}
.hero{padding:82px 0 56px}
.eyebrow{display:inline-block;font-size:11px;font-weight:500;letter-spacing:.14em;text-transform:uppercase;color:var(--accent)}
.eyebrow::before{content:"// ";color:var(--faint)}
h1{font-size:clamp(30px,4.4vw,50px);line-height:1.1;letter-spacing:-.04em;margin:18px 0 18px;max-width:940px;color:var(--ink-strong);font-weight:600}
h1::before{content:"$ ";color:var(--accent);font-weight:400}
.hero p.sub{font-size:16px;line-height:1.65;color:var(--muted);max-width:820px;margin:0 0 20px}
.authors{font-size:13px;font-weight:600;color:var(--ink)}
.authors div{margin:2px 0}
.authors span{color:var(--muted);font-weight:400}
.hero-actions{display:flex;gap:18px;flex-wrap:wrap;margin-top:28px}
.btn{display:inline-flex;align-items:center;padding:0;border:0;border-radius:0;background:none;color:var(--accent);font-weight:600;font-size:12.5px;box-shadow:none}
.btn::before{content:"[";color:var(--faint);margin-right:1px}
.btn::after{content:"]";color:var(--faint);margin-left:1px}
.btn:hover{color:var(--ink-strong);text-decoration:none}
.btn.primary{color:var(--accent)}
.status-list{list-style:disc;padding-left:20px;margin:34px 0 0;max-width:900px;font-size:13.5px;color:var(--muted)}
.status-list li{margin:0 0 5px}
.status-list li::marker{color:var(--accent)}
.status-list strong{color:var(--ink-strong);font-weight:600}
section{padding:52px 0;border-top:1px solid var(--line)}
h2{font-size:clamp(21px,2.5vw,28px);letter-spacing:-.025em;line-height:1.2;margin:0 0 10px;color:var(--ink-strong);font-weight:600}
h2::before{content:"# ";color:var(--accent);font-weight:400}
h3{font-size:12px;font-weight:600;letter-spacing:.1em;text-transform:uppercase;color:var(--muted);margin:26px 0 10px}
h3::before{content:"› ";color:var(--accent)}
.sec-sub{color:var(--muted);max-width:800px;margin:0 0 24px;font-size:13.5px;line-height:1.65}
.prose{max-width:900px;font-size:14.5px;line-height:1.8;color:var(--ink)}
.prose p{margin:0 0 14px}
.math-display{overflow-x:auto;margin:8px 0}
.table-wrap{overflow-x:auto;overflow-y:hidden;margin:14px 0 24px;border-top:1px solid var(--line);border-bottom:1px solid var(--line)}
table{border-collapse:collapse;width:100%;background:transparent;font-size:13px}
table.tbl{min-width:520px}
th,td{text-align:left;padding:10px 12px;border-bottom:1px solid var(--line);vertical-align:top}
th{background:transparent;font-weight:600;color:var(--muted);font-size:11px;text-transform:uppercase;letter-spacing:.08em;border-bottom-color:var(--line-2)}
td{color:var(--ink)}
td:first-child{color:var(--ink-strong)}
tr:last-child td{border-bottom:0}
.timeline{list-style:none;margin:0;padding:0;border-left:1px solid var(--line-2)}
.timeline li{position:relative;padding:0 0 22px 24px;scroll-margin-top:74px}
.timeline li:before{content:"";position:absolute;left:-4px;top:7px;width:7px;height:7px;border-radius:0;background:var(--accent)}
.tl-head{display:flex;gap:10px;flex-wrap:wrap;align-items:baseline}
.tl-date{font:500 11.5px var(--mono);color:var(--accent);letter-spacing:.02em}
.tl-title{font-weight:600;color:var(--ink-strong)}
.tl-text{color:var(--muted);font-size:13.5px;line-height:1.7}
.tl-pdf{font-size:12px;white-space:nowrap;color:var(--accent-2)}
.prose p,.prose li,.tl-text,.res-lead,.res-body,.conc-stmt,.conc-ours,.ref-cite,.ref-simple,td,th{overflow-wrap:anywhere}
.katex-display{overflow-x:auto;overflow-y:hidden;max-width:100%}
.katex{max-width:100%;overflow-x:auto;overflow-y:hidden;vertical-align:middle}
.res-lead .katex,.res-body .katex,.res-list .katex,.conc-list .katex,.conc-stmt .katex,.conc-ours .katex,.tl-text .katex,.ref-cite .katex,.ref-simple .katex,.bullet-list .katex,.prose p .katex{display:inline-block}
.res-list,.conc-list,.bullet-list,.tl-text{min-width:0;max-width:100%}
.res-jump{list-style:disc;padding-left:20px;margin:0 0 18px;font-size:12.5px;font-weight:500}
.res-jump li{margin:0 0 4px}
.res-jump li::marker{color:var(--accent)}
.res-jump a{color:var(--accent-2)}
.res-jump b{color:var(--ink-strong);font-weight:600}
.res-heading{display:flex;align-items:center;gap:8px;margin:24px 0 9px;font-size:12px;text-transform:uppercase;letter-spacing:.1em;color:var(--muted);font-weight:600}
.res-heading::before{content:""}
.res-dot{width:7px;height:7px;border-radius:0;flex:none}
.res-heading.proved .res-dot{background:var(--ok)}
.res-heading.refuted .res-dot{background:var(--bad)}
.res-heading.open .res-dot{background:var(--open)}
.res-list.open li::marker{color:var(--open)}
.res-heading.open .res-dot{background:var(--open)}
.res-count{margin-left:auto;font:500 11px var(--mono);color:var(--faint);letter-spacing:0}
.res-list{list-style:disc;padding-left:20px;margin:0}
.res-list li{margin:0 0 9px;font-size:13.8px;color:var(--ink);line-height:1.7}
.res-list.proved li::marker{color:var(--ok)}
.res-list.refuted li::marker{color:var(--bad)}
.res-list.open li::marker{color:var(--open)}
.res-lead{font-weight:600;color:var(--ink-strong)}
.res-body{color:var(--ink)}
.conc-list{list-style:disc;padding-left:20px;margin:0}
.conc-list li{margin:0 0 12px;font-size:13.8px;color:var(--ink);line-height:1.7}
.conc-list li::marker{color:var(--faint)}
.badge{font-size:11px;font-weight:600;padding:0;border-radius:0;background:none;color:var(--open)}
.badge::before{content:"[";color:var(--faint);margin-right:1px}
.badge::after{content:"]";color:var(--faint);margin-left:1px}
.badge.proved{background:none;color:var(--ok)}
.badge.done{background:none;color:var(--ok)}
.badge.refuted{background:none;color:var(--bad)}
.badge.partial{background:none;color:var(--warn)}
.badge.not-started{background:none;color:var(--muted)}
.conc-who{color:var(--muted);font-size:12.5px}
.conc-stmt{font-weight:600;color:var(--ink-strong)}
.conc-ours{color:var(--muted);font-size:12.5px}
.conc-label{font:500 10.5px var(--mono);text-transform:uppercase;letter-spacing:.08em;color:var(--accent);margin-right:5px}
.progress-list{list-style:disc;padding-left:20px;margin:0 0 18px}
.progress-list li{margin:0 0 8px;font-size:13.8px;color:var(--ink);line-height:1.7}
.progress-list li::marker{color:var(--accent)}
.progress-list strong{color:var(--ink-strong);font-weight:600}
.bullet-list{list-style:disc;padding-left:20px;margin:0 0 20px}
.bullet-list li{margin-bottom:8px;font-size:13.8px;color:var(--ink);line-height:1.7}
.bullet-list li::marker{color:var(--accent)}
.bullet-list strong{color:var(--ink-strong);font-weight:600}
.paper-list{list-style:disc;padding-left:20px;margin:0 0 18px}.paper-list li{margin:0 0 10px;font-size:13.8px;color:var(--ink);line-height:1.65}.paper-list li::marker{color:var(--accent)}.paper-list strong{color:var(--ink-strong);font-weight:600}
code{overflow-wrap:anywhere;color:var(--ink-strong);background:var(--code-bg);padding:1px 4px;border-radius:2px}
.refs{list-style:none;margin:0;padding:0}
.ref-item{border-bottom:1px solid var(--line);padding:12px 0;scroll-margin-top:74px}
.ref-num{font:500 11.5px var(--mono);color:var(--faint);margin-right:4px}
.ref-cite{font-size:13.8px;color:var(--ink)}
.ref-simple{display:block;color:var(--muted);font-size:12.5px;margin-top:3px;line-height:1.65}
pre.bib{position:relative;background:var(--bib-bg);color:var(--ink);border:1px solid var(--line-2);border-radius:0;padding:18px;overflow-x:auto;font:12px/1.65 var(--mono)}
pre.bib code{white-space:pre;background:none;padding:0;color:inherit}
.copy{position:absolute;right:10px;top:10px;background:transparent;color:var(--muted);border:1px solid var(--line-2);border-radius:0;padding:3px 8px;font:11px var(--mono);cursor:pointer}
.copy:hover{color:var(--accent);border-color:var(--accent)}
footer{border-top:1px solid var(--line);padding:24px 0;color:var(--muted);font-size:12px}
footer .wrap{display:flex;justify-content:space-between;gap:12px;flex-wrap:wrap}
.omm b{color:var(--ink)}
.statusbar{display:flex;height:14px;border-radius:0;overflow:hidden;border:1px solid var(--line-2);background:var(--surface);margin:12px 0 9px}
.statusbar span{display:block;height:100%}
.legend{display:flex;gap:14px;flex-wrap:wrap;font-size:12px;color:var(--muted);margin-bottom:16px}
.legend i{display:inline-block;width:10px;height:10px;border-radius:0;margin-right:5px}
table.defs td:first-child{white-space:nowrap;font-weight:600;width:120px}
table.tbl td .katex{font-size:0.96em}
.cellstate{font-weight:600;font-size:12.5px}
.cellstate.yes{color:var(--ok)}.cellstate.no{color:var(--warn)}.cellstate.part{color:var(--muted)}
a.cite{font-size:0.92em;white-space:nowrap}
a.plink{white-space:nowrap}
@media(max-width:900px){.hero{padding:56px 0 44px}}
@media(max-width:640px){.wrap{padding:0 18px}.navlinks{gap:10px;font-size:11.5px}.hero{padding:44px 0 36px}section{padding:40px 0}h1{font-size:30px}}
"""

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
    n_lean_files = len([p for p in (REPO / "lean").rglob("*.lean") if "native" not in p.parts])

    papers = [{"slug": s, "tag": t, "kicker": k, "simple": sm, "title": extract_title(s),
               "abstract": extract(s), "pdf": latest_pdf(s)}
              for s, t, k, sm in PAPERS]

    texts = [p["abstract"] for p in papers] + [p["simple"] for p in papers] + [p["title"] for p in papers] + [IDEA, FORMAL, METHODS]
    texts += SIMPLE_PROVED + SIMPLE_REFUTED + SIMPLE_OPEN + MILESTONES
    texts += [f'{d} {t} {x}' for (_, d, t, x) in TIMELINE]
    texts += [c[0] + " " + c[3] for c in CONJECTURES]
    texts += [d[0] + " " + d[1] for d in DEFS]
    texts += [r["cite"] + " " + r["simple"] for r in REFERENCES]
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


    def lis(items):
        return "".join(f"<li>{render_mixed(t, cache)}</li>" for t in items)

    timeline_items = []
    for pno, date, title, text in TIMELINE:
        pdf = papers[pno - 1]["pdf"]
        timeline_items.append(
            f'<li id="paper-{pno}"><div class="tl-head"><span class="tl-date">{esc(date)}</span>'
            f'<span class="tl-title">{render_mixed(title, cache)}</span></div>'
            f'<div class="tl-text">{render_mixed(text, cache)}'
            f' <a class="tl-pdf" href="pdf/{pdf}">Read the paper (PDF)</a></div></li>')
    timeline_html = "".join(timeline_items)

    def result_list(items, cls):
        out = []
        for t in items:
            mm = re.match(r"^\*\*(.+?)\*\*:?\s*(.*)$", t, re.S)
            if mm:
                lead, body = mm.group(1), mm.group(2)
            else:
                lead, body = "", t
            lead_html = f'<strong class="res-lead">{render_mixed(lead, cache)}</strong> ' if lead else ""
            out.append(f"<li>{lead_html}{render_mixed(body, cache)}</li>")
        return f'<ul class="res-list {cls}">' + "".join(out) + "</ul>"
    proved_cards = result_list(SIMPLE_PROVED, "proved")
    refuted_cards = result_list(SIMPLE_REFUTED, "refuted")
    open_cards = result_list(SIMPLE_OPEN, "open")

    status_counts = {"proved": 0, "done": 0, "partial": 0, "open": 0, "not-started": 0}
    paper_items = []
    for p in papers:
        status_cls, status_label, status_detail = FORMALIZATION_STATUS.get(
            p["slug"], ("not-started", "not started", "no formalization status row yet"))
        status_counts[status_cls] += 1
        paper_items.append(
            f'<li><strong>{render_mixed(p["title"], cache)}</strong> — {esc(p["tag"])}. '
            f'<span class="badge {status_cls}" title="{esc(status_detail)}">Lean: {esc(status_label)}</span> '
            f'<a href="pdf/{esc(p["pdf"])}">PDF</a> · '
            f'<a href="paper/{esc(p["slug"])}.tex">source</a></li>')
    papers_html = '<ul class="paper-list">' + "".join(paper_items) + '</ul>'
    formalization_summary = (
        f'<p class="sec-sub">Lean formalization status: '
        f'{status_counts["proved"]} proved · {status_counts["done"]} done · {status_counts["partial"]} partial · '
        f'{status_counts["open"]} open · {status_counts["not-started"]} not started.</p>')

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
    progress_table = table([render_mixed("Depth $q$", cache), render_mixed("All-profile $W_0\\ge\\Phi_q(n)$", cache),
                            render_mixed("Corrected $W_0\\ge B_q(n)$", cache), "Notes"], prog_rows)

    ranges_rows = [(render_mixed(a, cache), render_mixed(b, cache), render_mixed(c, cache)) for a, b, c in RANGES]
    ranges_table = table(["Condition", "Result", "Source"], ranges_rows)

    conc_cards = []
    for stmt, who, state, ours in CONJECTURES:
        cls = "open"
        sl = state.lower()
        if sl.startswith("proved"):
            cls = "proved"
        elif sl.startswith("refuted"):
            cls = "refuted"
        elif sl.startswith("partial"):
            cls = "partial"
        conc_cards.append(
            f'<li><span class="conc-stmt">{render_mixed(stmt, cache)}</span> '
            f'<span class="badge {cls}">{render_mixed(state, cache)}</span> '
            f'<span class="conc-who">({render_mixed(who, cache)})</span>. '
            f'<span class="conc-ours"><span class="conc-label">What this series adds</span>'
            f'{render_mixed(ours, cache)}</span></li>')
    conc_html = '<ul class="conc-list">' + "".join(conc_cards) + '</ul>'

    ref_items = []
    for i, r in enumerate(REFERENCES, 1):
        link = f'<a href="{esc(r["url"])}" target="_blank" rel="noopener">{render_mixed(r["cite"], cache)}</a>' if r.get("url") else render_mixed(r["cite"], cache)
        ref_items.append(
            f'<li class="ref-item" id="ref-{esc(r["key"])}">'
            f'<span class="ref-num">[{i}]</span> <span class="ref-cite">{link}</span>'
            f'<span class="ref-simple">{render_mixed(r["simple"], cache)}</span></li>')
    references_html = '<ol class="refs">' + "".join(ref_items) + "</ol>"

    order = [("proved", "#1b7a45"), ("checked", "#0f766e"), ("cited", "#6b3fc6"),
             ("refuted", "#b42318"), ("open", "#1d5db3"), ("missing", "#a15c07")]
    bar_parts, legend_parts = [], []
    for s, col in order:
        c = by_status.get(s, 0)
        if not c:
            continue
        pct = 100.0 * c / n_nodes
        bar_parts.append(f'<span style="width:{pct:.2f}%;background:{col}" title="{s}: {c}"></span>')
        legend_parts.append(f'<span><i style="background:{col}"></i>{s} {c}</span>')
    status_bar = '<div class="statusbar">' + "".join(bar_parts) + '</div><div class="legend">' + "".join(legend_parts) + "</div>"

    seo_description = f"{len(papers)} papers on Wilf's conjecture: Apéry bounds through depth 28, counterexamples, sparse ranges and exact Lean formalizations."
    jsonld = {
        "@context": "https://schema.org",
        "@type": "CollectionPage",
        "name": TITLE,
        "description": seo_description,
        "url": SITE_URL,
        "inLanguage": "en",
        "author": [
            {"@type": "Person", "name": "Abderrahim Adrabi",
             "affiliation": [{"@type": "CollegeOrUniversity", "name": "Mohammed V University in Rabat, Morocco"}]},
            {"@type": "Person", "name": "Brahim Fahid",
             "affiliation": [{"@type": "CollegeOrUniversity", "name": "Higher School of Technology, Ibn Tofail University, Kenitra, Morocco"}]}
        ],
        "about": {"@type": "Thing", "name": "Wilf's conjecture"},
        "hasPart": [
            {"@type": "ScholarlyArticle", "name": p["title"], "url": f"{SITE_URL}pdf/{p['pdf']}"}
            for p in papers
        ]
    }
    jsonld_text = json.dumps(jsonld, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")

    idea_html = render_mixed(IDEA, cache)
    formal_html = render_mixed(FORMAL, cache)
    methods_html = render_mixed(METHODS, cache)

    page = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<meta name="theme-color" content="#fbfdfb">
<title>__SEOTITLE__</title>
<meta name="description" content="__SEODESC__">
<meta name="robots" content="index,follow,max-image-preview:large">
<meta name="author" content="Abderrahim Adrabi, Brahim Fahid">
<meta name="keywords" content="Wilf's conjecture, numerical semigroups, Apéry set, Eliahou number, Lean 4, formalized mathematics">
<link rel="canonical" href="__SITEURL__">
<meta property="og:title" content="__SEOTITLE__">
<meta property="og:description" content="__SEODESC__">
<meta property="og:type" content="website">
<meta property="og:url" content="__SITEURL__">
<meta property="og:site_name" content="Wilf's conjecture series">
<meta property="og:locale" content="en_US">
<meta name="twitter:card" content="summary">
<meta name="twitter:title" content="__SEOTITLE__">
<meta name="twitter:description" content="__SEODESC__">
<script type="application/ld+json">__JSONLD__</script>
<link rel="stylesheet" href="assets/katex/katex.min.css">
<style>__CSS__</style>
</head>
<body>
<nav>
  <div class="wrap">
    <a class="brand" href="#top"><span class="prompt">❯</span> wilf <span class="brand-dim">/ conjecture series</span></a>
    <div class="navlinks">
      <a href="#problem">Problem</a>
      <a href="#papers">Papers</a>
      <a href="#timeline">Timeline</a>
      <a href="#results">Results</a>
      <a href="#conjectures">Conjectures</a>
      <a href="#progress">Progress</a>
      <a href="#lean">Lean</a>
      <a href="#references">References</a>
      <button class="theme-toggle" type="button" aria-label="Change color scheme" title="Change color scheme">theme: light</button>
      <a class="gh" href="https://github.com/abderrahim-lectures/wilf-conjecture" target="_blank" rel="noopener">GitHub</a>
    </div>
  </div>
</nav>

<header class="hero" id="top">
  <div class="wrap">
    <span class="eyebrow">Research series · 2026</span>
    <h1>__TITLE__</h1>
    <p class="sub">__NPAPERS__ self-contained papers on Wilf's conjecture: explicit Apéry bounds through depth twenty-eight, exact refutations, near-miss structure, and sparse ranges up to depth forty, with Lean checks and exact certificates.</p>
    <div class="authors">
      <div>Abderrahim Adrabi <span>· __ADRABI_AFFIL__</span></div>
      <div>Brahim Fahid <span>· __FAHID_AFFIL__</span></div>
    </div>
    <div class="hero-actions">
      <a class="btn primary" href="#results">Results in simple terms</a>
      <a class="btn" href="#papers">Papers</a>
      <a class="btn" href="#timeline">Timeline</a>
      <a class="btn" href="https://github.com/abderrahim-lectures/wilf-conjecture" target="_blank" rel="noopener">Source on GitHub</a>
    </div>
    <ul class="status-list">
      <li><strong>Wilf's conjecture is open.</strong> The series proves the results below; the general conjecture is not proved.</li>
      <li><strong>__NPAPERS__</strong> self-contained papers.</li>
      <li><strong>__NREFS__</strong> references.</li>
      <li><strong>__LEAN__</strong> statements with a Lean reference.</li>
    </ul>
  </div>
</header>

<section id="problem">
  <div class="wrap">
    <h2>The problem and notation</h2>
    <p class="sec-sub">The conjecture, the symbols used throughout the series, and the formal core of the programme.</p>
    <div class="prose">__IDEA__</div>
    __DEFS__
    <div class="prose"><p>__FORMAL__</p><p>__METHODS__</p></div>
  </div>
</section>

<section id="papers">
  <div class="wrap">
    <h2>Papers</h2>
    <p class="sec-sub">The series papers in order, with PDF and source links and Lean formalization status.</p>
    __FORM_SUMMARY__
    __PAPERS__
  </div>
</section>

<section id="timeline">
  <div class="wrap">
    <h2>Timeline of discoveries</h2>
    <p class="sec-sub">The series in the order the results were found. Each step states what was proved, refuted or corrected, and links to the paper, so a reader can follow the arguments from the first paper to the last.</p>
    <ol class="timeline">__TIMELINE__</ol>
  </div>
</section>

<section id="results">
  <div class="wrap">
    <h2>Results in simple terms</h2>
    <p class="sec-sub">The short version of what the series proves, refutes and leaves open. Each entry links to the paper and, where relevant, to the reference.</p>
    <ul class="res-jump">
      <li><a href="#res-proved">Proved <b>__NPROVED__</b></a></li>
      <li><a href="#res-refuted">Refuted or corrected <b>__NREFUTED__</b></a></li>
      <li><a href="#res-open">Still open <b>__NOPEN__</b></a></li>
    </ul>
    <h3 class="res-heading proved" id="res-proved"><span class="res-dot"></span>Proved <span class="res-count">__NPROVED__</span></h3>
    __SIMPLE_PROVED__
    <h3 class="res-heading refuted" id="res-refuted"><span class="res-dot"></span>Refuted or corrected <span class="res-count">__NREFUTED__</span></h3>
    __SIMPLE_REFUTED__
    <h3 class="res-heading open" id="res-open"><span class="res-dot"></span>Still open <span class="res-count">__NOPEN__</span></h3>
    __SIMPLE_OPEN__
  </div>
</section>

<section id="conjectures">
  <div class="wrap">
    <h2>Conjectures of other authors and their state</h2>
    <p class="sec-sub">Problems stated in the literature, one bullet each: the conjecture, its author (linked to the reference), its present state, and what this series contributes.</p>
    __CONJECTURES__
  </div>
</section>

<section id="progress">
  <div class="wrap">
    <h2>Progress</h2>
    <p class="sec-sub">Where the bounds stand and how far the verification reaches. The bar shows the status of every statement.</p>
    __STATUSBAR__
    <h3>Depth map</h3>
    __PROGRESS_TABLE__
    <h3>Verified ranges</h3>
    __RANGES_TABLE__
    <h3 id="log">Log</h3>
    <ul class="progress-list">__MILESTONES__</ul>
  </div>
</section>

<section id="lean">
  <div class="wrap">
    <h2>Lean checks and computations</h2>
    <p class="sec-sub">The repository holds native Lean 4 checks with no Mathlib and the Lean 4 + Mathlib files of the programme.</p>
    <ul class="bullet-list">
      <li><strong>Native Lean searches.</strong> <code>lean/native/keylemma_search.lean</code> is exhaustive over all subsets B ⊆ [1, m−1] for m ≤ 20: 1,048,574 subsets and 41,380 concentrated configurations with q ≥ 4, with 0 violations and 759 equality cases. <code>lean/native/completion.lean</code> checks 13,767 Kunz semigroups.</li>
      <li><strong>OMM Lean files.</strong> __LEANFILES__ files under <code>lean/</code> formalize the band, quotient, Macaulay and level-additivity steps over Mathlib and TauCeti; __LEAN__ statements carry a Lean reference and many link to a file in the repository.</li>
      <li><strong>Exact arithmetic.</strong> Every rational LP certificate and every finite search is checked in exact integer or rational arithmetic; the depth-8 theorem rests on three independent certificate packages, the depth-10 bound on 720,216 exact dual certificates, and the sparse range up to depth 40 on the residue-aware cycle DP.</li>
    </ul>
    <a class="btn" href="https://github.com/abderrahim-lectures/wilf-conjecture/tree/main/lean" target="_blank" rel="noopener">Browse the Lean checks</a>
  </div>
</section>

<section id="references">
  <div class="wrap">
    <h2>References</h2>
    <p class="sec-sub">Every citation on this page links to the corresponding entry. External links open the DOI or arXiv page.</p>
    __REFERENCES__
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
    <div><a href="https://github.com/abderrahim-lectures/wilf-conjecture" target="_blank" rel="noopener">github.com/abderrahim-lectures/wilf-conjecture</a></div>
  </div>
</footer>
<script>
(function () {
  var root = document.documentElement, key = 'wilf-theme';
  function apply(t) {
    root.setAttribute('data-theme', t);
    var b = document.querySelector('.theme-toggle');
    if (b) b.textContent = 'theme: ' + t;
  }
  var saved = 'light';
  try { saved = localStorage.getItem(key) || 'light'; } catch (e) {}
  apply(saved === 'dark' ? 'dark' : 'light');
  document.addEventListener('click', function (e) {
    if (!e.target.closest('.theme-toggle')) return;
    var t = root.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
    apply(t);
    try { localStorage.setItem(key, t); } catch (err) {}
  });
})();
</script>
</body>
</html>
"""
    page = (page.replace("__TITLE__", html.escape(TITLE))
                .replace("__SEOTITLE__", html.escape(SEO_TITLE))
                .replace("__SEODESC__", html.escape(seo_description))
                .replace("__SITEURL__", html.escape(SITE_URL))
                .replace("__JSONLD__", jsonld_text)
                .replace("__IDEA__", idea_html).replace("__DEFS__", defs_html)
                .replace("__FORMAL__", formal_html).replace("__METHODS__", methods_html)
                .replace("__SIMPLE_PROVED__", proved_cards).replace("__SIMPLE_REFUTED__", refuted_cards)
                .replace("__SIMPLE_OPEN__", open_cards)
                .replace("__NPROVED__", str(len(SIMPLE_PROVED)))
                .replace("__NREFUTED__", str(len(SIMPLE_REFUTED)))
                .replace("__NOPEN__", str(len(SIMPLE_OPEN)))
                .replace("__TIMELINE__", timeline_html)
                .replace("__CONJECTURES__", conc_html).replace("__STATUSBAR__", status_bar)
                .replace("__PROGRESS_TABLE__", progress_table).replace("__RANGES_TABLE__", ranges_table)
                .replace("__MILESTONES__", lis(MILESTONES))
                .replace("__REFERENCES__", references_html)
                .replace("__BIB__", html.escape(BIBTEX))
                .replace("__NPAPERS__", str(len(papers)))
                .replace("__NODES__", str(n_nodes)).replace("__DEPS__", str(n_deps))
                .replace("__CITES__", str(n_cites)).replace("__LEAN__", str(n_lean))
                .replace("__LEANFILES__", str(n_lean_files))
                .replace("__REFUTED__", str(n_refuted))
                .replace("__OPENC__", str(n_open)).replace("__MISSING__", str(n_missing))
                .replace("__PAPERS__", papers_html)
                .replace("__FORM_SUMMARY__", formalization_summary)
                .replace("__NREFS__", str(len(REFERENCES)))
                .replace("__CSS__", CSS)
                .replace("__ADRABI_AFFIL__", html.escape(ADRABI_AFFILIATION))
                .replace("__FAHID_AFFIL__", html.escape(FAHID_AFFILIATION)))
    out = REPO / "docs" / "index.html"
    out.write_text(page, encoding="utf-8")

    today = time.strftime("%Y-%m-%d", time.gmtime())
    sitemap_urls = [SITE_URL] + [SITE_URL + "pdf/" + p["pdf"] for p in papers]
    sitemap = ('<?xml version="1.0" encoding="UTF-8"?>\n'
               '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
               + "".join(f"  <url><loc>{html.escape(u)}</loc><lastmod>{today}</lastmod></url>\n" for u in sitemap_urls)
               + "</urlset>\n")
    (REPO / "docs" / "sitemap.xml").write_text(sitemap, encoding="utf-8")
    (REPO / "docs" / "robots.txt").write_text(
        "User-agent: *\nAllow: /\n\nSitemap: " + SITE_URL + "sitemap.xml\n", encoding="utf-8")
    print("wrote", out, f"{out.stat().st_size/1024:.0f} KB", "formulas", len(formulas),
          "papers", len(papers), "refs", len(REFERENCES), "nodes", n_nodes, "deps", n_deps,
          "cites", n_cites, "lean", n_lean, "leanfiles", n_lean_files, "open", n_open,
          "missing", n_missing, "refuted", n_refuted)
    # Guard (owner directive 2026-12-21): a raw Python string with \\command
    # reaches KaTeX as a line break (\\) and drops the command; fail the build
    # instead of publishing broken formulas.
    bad = (page.count("katex-error") + page.count('<mspace linebreak="newline"></mspace>')
           + page.count('mathcolor="#cc0000"'))
    if bad:
        raise SystemExit(f"make_site: {bad} KaTeX error/newline/unknown-macro artifact(s) in docs/index.html; check math macros and backslashes")


if __name__ == "__main__":
    main()
