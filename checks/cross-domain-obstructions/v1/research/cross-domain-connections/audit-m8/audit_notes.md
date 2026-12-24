# Audit notes (member m8, live log)

All scripts in this directory use exact Python integers / `fractions.Fraction`.
Reproduction: `bash research/cross-domain-connections/audit-m8/run_all.sh`.

## 1. Core invariants and identities (self-checked)

Reference: `ns_ref.py` (Apéry-set based; computes m,c,q,rho,A,P,e,n,p_q,d_q,d,
delta(A*), raw alpha_i, profile, W,W0 and asserts all identities).

Verified on:
- known witnesses: `<3,7>`, `<4,5,7>`, `<14,22,23>U[56,inf)` (q=4,rho=0,W0=-1,W=35),
  `<60,91,94,98>U[240,inf)` (W0=-4,W=596), `<19,26,27>U[90,inf)` (q=5,rho=5,W0=-1,W=71),
  `<4677,5681,5682,5737,5747>U[52794,inf)` (q=12,rho=3330,W0=1983,W=7798779),
  `<2000,2239,2240>U[38380,inf)` (q=20,rho=1620,W0=1414, W0-rho=-206);
- all 33,282 numerical semigroups of genus <= 18 (`genus_tree.py 18`, counts
  match A007323 1,1,2,4,7,12,23,39,67,118,204,343,592,1001,1693,2857,4806,8045,13467;
  total 33,282 = project count): every identity in `NS.__init__` holds; W>=0 for all;
  brute-force primitive-set check for all with c+m<=400.
- Prop 3.4 delta inequalities (both bounds) and the A*-restricted form
  delta(x)+delta(y)>=delta(x+y)+q-min(rho,1): 0 violations on genus<=15
  (`verify_delta_ineq.py 15`: 6,964 semigroups, 22,938 A* pairs, 2,165,252 full pairs).

Key identities (all exact):
  W = e|L|-c = e*delta(A*) - q*d + rho,   W0 = n*delta(A*) - q*d + rho,
  W = W0 + p_q*delta(A*) = W0 + p_q(|L|-q),
  q*W = |L|W0 - (|L|-q)(n|L|-c),
  W0 = q*p_q - (c - n|L|),   W = |L|*p_q - (c - n|L|).   [Gamma := c-n|L|]
Consequence: in the completion region Gamma>0, W>=0 <=> p_q >= Gamma/|L|,
W0>=0 <=> p_q >= Gamma/q.

## 2. Divset / graph audits (direction 1)

- `divset_model_check.py 18`: constructed the canonical divset model (Eliahou 2024
  Prop 2.14) for all 33,281 nontrivial semigroups of genus<=18; verified divisor
  closure, injectivity, f(X) subset A, f(D(X))=A cap D; computed vm(X).
  All canonical models are TAME; the general-rho bound
  W >= (n+1)vm(q-eps)/2 - q*d + rho (eps=min(rho,1)) holds everywhere (0 violations).
- First wild canonical models appear at the near-misses:
  `<14,22,23>U[56,inf)`: |X|=10, X1=2, n=2, d=7, vm=4, (n+1)vm-2d=-2, bound W>=-4 (W=35);
  `<60,91,94,98>U[240,inf)`: |X|=20, X1=3, n=3, d=16, vm=6, bound -16 (W=596);
  `<19,26,27>U[90,inf)`: q=5,rho=5, |X|=15, d=12, vm=7, bound -13 (W=71).
- General-rho matching bound proved: W >= (n+1)vm(X)(q-eps)/2 - q|D(X)| + rho.
  At rho=0 it reduces to Eliahou 2024 Prop 4.1. At rho>=1 tameness
  (n+1)vm>=2q|D|/(q-1) gives only W>=rho.
- LP strengthening of vm: min sum delta_u over delta_u>=0, delta_u+delta_v-delta_uv>=q-eps
  for all uv in X*. LP >= vm(q-eps)/2. Strict example: X=[x1x2,x1x3,x2x3]
  (squarefree degree 2, n=3, |D|=3): vm=2 (vm/2=1) but LP=3/2
  (primal delta_xi=1/2, delta_xixj=0; dual y_e=1/2 on the triangle). Exact certificates.
- Source caveat: the local copy `sources/eliahou-2024-divsets.txt`
  (hal-04234167v5) has Section 6 "The case deg(X)>=3" EMPTY ("[...]"); only
  deg(X)=2 (Prop 5.2) and the tameness reduction are proved there. The
  |P|>=m/4 & m|c theorem is asserted in the abstract/intro; its deg>=3
  classification is not checkable from the local source. (Published version:
  Comm. Algebra 53 (2025) 2025-2048, not in sources.)

## 3. Semimodules audit (direction 3, member m3)

Independent audit `audit_m3.py` (different implementation: gap-subset
enumeration of all Gamma-semimodules containing 0):
- formula W(F)=G+3-2g for the Frobenius gap: 0 failures on all 33,281 nontrivial
  semigroups genus<=18; W(F)<=0 and equality iff m=2 or Apéry (0,4,5): 0 failures.
- all Gamma-semimodules containing 0 for all semigroups genus<=12:
  1,412 semigroups, 514,198 semimodules (matches m3's count); c(Delta)<=m delta(Delta)
  0 failures; classification "all W(Delta)>=0 iff Gamma=<2,2k+1> or <3,4,5>"
  0 failures; <3,4,5> table matches.
- AMF (arXiv:2012.01358) erratum: Conjecture 4.9 (Bound conjecture) is FALSE.
  Simplest counterexample Gamma=O_4={0}U[4,inf): c=4,e=4,delta=1,W=0; gaps
  1,2,3 with W(1)=W(2)=0, W(3)=-1 (Delta={0,3}U[4,inf), gaps {1,2}, c=3,
  delta=1, 2*1-3=-1). Family O_m, m>=4: W(g)=4-m (g<=m-2), W(m-1)=3-m;
  min=3-m, max=4-m. Literal min-form fails for 481/33,281 genus<=18;
  exists-form fails for 79 (first O_5: max=-1<0).
- AMF Table 2 for <6,8,35> equals -W(g) under their formula W(g)=2delta-c
  (all 23 gaps); Prop 4.4 and <3,4> agree with +W(g)=2delta-c: sign inconsistency.
- Natural semimodule inequality W(Delta)=e(Delta)delta-c fails already for
  2-generated Gamma: Gamma=<3,4>, Delta_5: e=2, c=3, delta=1, W=-1.

## 4. Mathlib / TauCeti inventory (checked 2026-12-24)

- Mathlib (/opt/mathlib): no file matching *NumericalSemigroup*/*NumericalMonoid*;
  no declaration containing `NumericalSemigroup`.
- TauCeti v4.36 copies in `sources/`:
  `tauceti-NumericalSemigroup-Basic.lean`: AddSubmonoid.IsNumericalSemigroup,
  numericalGaps, numericalGenus, numericalConductor, numericalFrobenius,
  numericalMultiplicity, isNumericalSemigroup_iff_setGcd etc.
  `tauceti-NumericalSemigroup-Apery.lean`: AddSubmonoid.aperySet, mem_aperySet,
  finite_aperySet, IsNumericalSemigroup.bijOn_mod_aperySet / ncard_aperySet,
  existsUnique_mem_aperySet_mul_add_eq, Selmer-type formulas.
  Missing: primitive set P / embedding dimension, L, depth q, rho, profile,
  level sets, alpha_i, W0, W, divset model, Kunz coordinates, Macaulay/condensed
  Macaulay, Gamma-semimodules, good semigroups.
- No Lean definition is introduced by m8: all claims here are exact integer
  computations and algebraic identities; a Lean statement of the core identity
  `W = W0 + p_q(|L|-q)` would need only TauCeti Basic/Apery plus the missing
  primitive-set definition (library task LIB-numerical-semigroup).

## 5. Pending audits
- m1 (divsets): pending final report.
- m2 (good semigroups): verify MZ arXiv:1907.01315 Example 3.8.
- m4 (Hilbert functions), m5 (polytopes), m6 (sumsets), m7 (trees): pending.

## 6. Polytope / Kunz-face audit (direction 5, member m5)

Independent audit `audit_m5.py` (fresh implementation of Kunz slacks, tight set,
BGOW face formulas e=m-|rhs vars|, t=m-1-|lhs vars|, M=max(mx_i+i), c=M-m+1,
g=sum x, W=(e-1)c-e g):
- Lemma 2.1 identity x_i+x_j+delta-x_k=(eps_i+eps_j-eps_k)h/m and tight-set
  criterion (i,j in A, k in B): reproduced for ALL nonempty proper A and
  h=m+max A at m in {5,6,7,9,12}; all x_i>=1; all Kunz inequalities >=0.
- Theorem 3.1 family m=4r, A_r={1,3,..,2r-1} u {2r}, h=6r: formulas
  e=r+2, t=3r-2, c=8r+1, g=(17r-8)/2, W=-(r^2+8r-18)/2 verified for r=3..9;
  integer y^(r) (1 on A, 2 on B) is a valid Kunz vector with the SAME tight
  set, c=8r, g=7r-3, e=r+2, W=r^2-3r+6>0.
- Examples m=9 (W=-44/9), m=11 (W=-29/11), m=12 rational (W=-15/2) and m=12
  integer same-face point (c=24,g=18,e=5,W=6) all reproduced exactly.
- Two-level table m=5..12 reproduced exactly: bad/negative counts
  0,0,0,0,12,0,75,5 and best values -92 (m=9,A={1,3,4}), -74 (m=11,
  A={1,2,4,5}), -180 (m=12,A={1,3,5,6}).
Verdict: m5's arithmetic and formulas PASS. The BGOW printed-criterion quote
(BGOW paper not in sources/) remains a literature claim to check against the
original; the mathematics of the counterexample family is verified.

## 7. Cross-domain synthesis: divset relaxation separates from LP/Hilbert

`synthesis_divset_vs_lp.py`:
- level superadditivity L(x+y)>=L(x)+L(y) (rho=0; L=q-delta): verified on all
  6,446 special semigroups of genus<=18, 0 violations.
- Formal LP/Hilbert family of Prop 6.2 (topheavy-beyond-3): q in {4,5,6}, A>=4,
  alpha=(1,A,0,C_2,...,C_{q-1}), C_r=binom(A+r-1,r), p_1=A+1, n=e=A+1,
  m=binom(A+q-1,q-1), W=W0<0.
  * q=5: in any divset model variables have L=1, alpha_2=0 forces deg2 level 3,
    deg3 level>=4, deg4=deg2*deg2 level>=6>5 impossible; hence
    |D(X)| <= C_2+C_3 < C_2+C_3+C_4 = m-A-1 = |A cap D|: NO divset model.
  * q=6: deg2 level3, deg3 level>=4, deg4 level=6, deg>=5 level>=7>6
    impossible; |D(X)| <= C_2+C_3+C_4 < C_2+C_3+C_4+C_5 = m-A-1: NO divset model.
  * q=4: X=simplex deg<=3 in A variables with levels deg1->1,deg2->3,deg3->4
    IS a valid abstract graded divset for all A>=4 (checked A=4,5,10); still
    non-realisable as an actual numerical semigroup at A=4 (exact search,
    results/topheavy-beyond-3.md: 52,359 nodes).
  Hence the graded-divset relaxation is strictly stronger than the combined
  LP/Hilbert-Macaulay/capacity relaxation on the q=5,6 formal families.

## 8. Good semigroups audit (direction 2, member m2)

- Ran `bash research/cross-domain-connections/good-semigroups/run.sh`
  (exit 0, output matches run_output.txt): Example 3.8 of Maugeri-Zito
  arXiv:1907.01315v2 verified from the 27 small elements: local, closed, G1, G3,
  conductor minimal (20,14); c_S=34, l=11=(11,0), g=23; I_A(S) has 10 elements;
  tracks = {(4,3)} (size 1) and one size-4 track; bedim=2; eta={(4,3),(8,inf),
  (13,11)} hits all tracks. edim=3 is quoted from MZ (GAP check), not re-proved
  here; hence W_good=3*11-34=-1. My earlier mid-edit run showed a transient
  track-routine bug (claimed {(22,inf)} was a singleton track; false since
  (22,15)=(4,3)+(18,12) in S is reducible); m2 fixed it before the report.
- Enumeration: 1827 local good semigroups with c1+c2<=12 (SAT, validated vs brute
  force c1+c2<=7): 54 symmetric, symmetry<=>c_S=2g mismatches 0,
  l<=c_S/2 violations 0 (conjectural combinatorial lemma, honestly labelled).
- Result B (Gorenstein two-branch value semigroups satisfy good Wilf):
  proof uses D'Anna distance theorem, Delgado symmetry (g=l=delta, c_S=2delta),
  MZ edim(S)>=edim(R)>=2. Cited inputs not verified locally (papers not in
  sources/); algebra check: local duality step Ext^1(Rbar/R,omega)~=R/C and
  length(R/C)=length(Rbar/R) is correct. Fine as a conditional theorem.
- Result C (fiber product R1 x_k R2): S={(0,0)} u (T1^+ x T2^+),
  c=(c1,c2), l=n1+n2-1, g=g1+g2+1, edim=e1+e2,
  W_good = W1+W2+e1(n2-1)+e2(n1-1): I re-derived all formulas from the
  definitions (including I_A(S) = {(a,inf): a min gen of T1} u
  {(inf,b): b min gen of T2}); finite checks in verify_fiber.py pass.
- Obstruction: fiber transfer only gives W(T)>=-2(n-1) (T2=<2,3>), not W>=0;
  slack e1(n2-1)+e2(n1-1) vanishes only at n1=n2=1 (W=0).

## 9. Tree transforms audit (direction 7, member m7)

- Ran `bash research/cross-domain-connections/tree-transforms-m7/run.sh`
  (exit 0, ALL EXACT CHECKS PASSED, ~7 s).
- Independent `audit_m7.py`:
  * T=<12,14,16,19,20,22,29>_{38}: m=12,c=38,q=4,g=20,|L|=18,e=7,P matches,
    W=W0=88, SG(T)=[10,27,37]; S=<10,12,14,16,29,31,33,35>_{38}: e=8,W=106,
    A(S)=T with h=19 (verified from the Cisto definition).
    ERRATA in m7 report: (i) T is not the 8-element set {0,12,...}U[38,inf)
    displayed: T also contains 24,26,28,30,31,32,33,34,35,36 (L=18 elements);
    same omission for S, S_B, S_A displayed sets; (ii) rho(T)=10, not 2
    (rho(S)=2 is correct; rho(T)=4*12-38=10, consistent with W0=88).
  * S_B=<6,7,9,10>_{12}: m=6,c=12,g=7,|L|=5,e=4,W=8, SG=[3,8,11];
    A(<3,10,14>_{12})=S_B verified; S_A=<6,9,11,13,16>_{15}: m=6,c=15,g=9,
    |L|=6,e=5,W=15, SG=[10,14]; B(<3,13,17>_{15})=S_A verified.
  * Family S_{m,k}=<m,...,m+k-1>: all formulas (q=ceil((m-1)/(k-1)), c=qm,
    rho=0, |L|=q+dq(q-1)/2, P={m..m+d}, e=n=k, p_q=0, W=W0>0) and
    SG cap [1,m-1]=empty verified on 155 pairs (k=3..7, 2k-1<=m<=39;
    m7 also checks m=50,71,100).
  * Restricted totals 2<=|L|<=g-2 for g=4..18 reproduced exactly:
    2,6,13,28,53,95,176,313,535,942,1612,2736,4660,7873,13186.
  * Leaf counts A/B (table in report) not independently re-enumerated; they come
    from m7's passing verifier.

## 10. Additive combinatorics / sumsets audit (direction 6, member m6)

Independent `audit_m6.py`:
- Carry-Kunz inequality (1.1), exact carry-sumset inclusion (1.2) and the
  decomposable-level identity (2.1): checked on all 1,412 semigroups of
  genus<=12 (plus derivations read by hand): 0 failures. (m6 checked 7,918
  Kunz-box semigroups.)
- Witness invariants reproduced exactly:
  * <26,34,47,72>: m=26,c=268,q=11,rho=18,n=4,|L|=133,d_q=26,p_q=0,W0=W=264;
    level-2 residue set {8,21}, sumset {3,16} size 2 < min(26,3) (m-free
    Cauchy-Davenport refuted).
  * <32,49,52,53>U[128,inf): m=32,c=128,q=4,rho=0,n=4,|L|=19,d_q=20,p_q=12,
    W0=-4,W=176 (d_q-|L|=1; attains B_4(4)=-4).
  * <405,481,482,486,506>U[1772,inf): m=405,c=1772,q=5,rho=253,n=5,|L|=61,
    d_q=70,p_q=335,W0=208,W=18968 (d_q-|L|=9; W0-rho=-45=Phi_5(5)).
  * <61,86,87>U[549,inf): m=61,c=549,q=9,rho=0,n=3,|L|=105,d_9=36,p_9=25,
    W0=-9,W=2391, raw_alpha=(1,2,3,0,4,5,0,6,7,33), project alpha_9=8;
    B_9(3)=-57, W0-B_9(3)=48.
- q=9 witness level sets: A_1={25,26}, A_2={50,51,52}, A_4={14..17},
  A_5={39..43}, A_7={3..8}, A_8={28..34} all AP mod 61: reproduced exactly.
  Exact-level Kneser/C-D tight for 21/21 unordered pairs; Pollard two-summand
  equality 77/77 with 0 violations; |rA_1|=r+1 for r=1..10.
- Proposition 4 (subgroup generation bound): proof read and checked; correct
  (any primitive summand in an Apéry decomposition is <c; H proper => |H|<=m/2
  => e>=m/2+n).
- Note: m6's sentence "B_q(n) proved for all profiles at q<=28" is consistent
  with results/corrected-depth-7.md (depth 28 completed there).
