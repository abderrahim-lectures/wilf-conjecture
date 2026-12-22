#!/usr/bin/env python3
"""Add the corrected-q1112-2 nodes to axiom-path/axiom-path.json (idempotent).
Reads/writes under an exclusive flock on axiom-path/.axiom-path.lock, re-reads
the current file, replaces nodes with the same id, appends new ones.
Run from the repository root."""
import json, os, tempfile, fcntl
P = 'axiom-path/axiom-path.json'
LOCK = 'axiom-path/.axiom-path.lock'
R = 'research/corrected-q1112-2'
M = '.ultramath/smxxp7k8a'

NODES = [
 dict(id='check_m3_d8_verifier', kind='example', status='checked',
      name='Exact verifier for the all-depth strict band gap and tie classification (m3, d8)',
      statement=("python3 "+M+"/m3/verify_all.py (exact integers): hockey-stick identity "
                 "B_q^(k)(n)=n(n-1)(q-1)+sum_{r=2}^k B_r(n(k-r)-q) for q<=25,n<=9; tie divisibility "
                 "solutions of C_k | n^2(k+1) in the finite box are exactly (n,k,C_k,t)="
                 "(3,4,15,3),(3,7,36,2),(3,16,153,1) giving ties (6,3,4),(11,3,7),(25,3,16); direct argmin "
                 "q=7..60 has multiple minimizers only at (11,3,[7,8]),(25,3,[16,17]); "
                 "Phi_q(n)-B_q(n)>=2 checked for q<=69 with exact boundary recurrence; witness invariants "
                 "<9,11,59,61>_[58] (W0-rho=-3=B_7(2)+1) and <31,36,37>_[160] (W0-rho+nLp=B_6(3)=-12). "
                 "Output: ALL D8 STRICT-GAP / TIE / EQUALITY CHECKS PASSED. Coordinator re-run exit 0."),
      depends_on=['def_W0', 'def_phi_q'], refs=['Eliahou2018'], lean=M+'/m3/verify_all.py'),

 dict(id='thm_m3_strict_band_gap_all_q_ge7', kind='theorem', status='proved',
      name='Strict profile-corrected band gap for every depth q>=7: W_0-rho+nL_p >= B_q(n)+1',
      statement=("For every numerical semigroup S of depth q>=7 and every n=|P cap L| with 2<=n<=q-1: "
                 "W_0(S)-rho(S)+n L_p(S) >= B_q(n)+1. Proof: (i) profile expansion gives "
                 "W_0-rho+nL_p=n(n-1)(q-1)+sum_{r=2}^q[-q h_r^{(W_r)}+n sum_{w=1}^{W_r-1} h_r^{(w)}]; "
                 "(ii) threshold integration over lambda_{r,w}=h_r^{(w)}/B_r and the cap bound "
                 "lambda_{r,w}<=C(P_w+r-2,r)/B_r gives W_0-rho+nL_p >= int m_p(theta) dtheta >= B_q(n); "
                 "(iii) equality forces lambda to be a convex combination of extremal Boolean arrays E_k "
                 "over minimizers k of B_q^{(k)}(n); (iv) Lemma A excludes lambda=E_k (3<=k<=q-2) since "
                 "floor((rb+rho)/m)=r+A for all r=2..k forces (k-2)(A-1)<2, impossible for q>=7; "
                 "(v) Lemma B excludes convex combinations of E_k,E_{k+1} unless (k-2)(A-2)<4, killing the "
                 "only ties (11,3,7): 10>=4 and (25,3,16): 98>=4. Extends Theorem D of corrected-general-q10 "
                 "(which had 7<=q<=150) to all q>=7 and repairs the false Step 3 equivalence there."),
      depends_on=['def_W0', 'def_phi_q', 'thm_general_profile_band_bound', 'lem_band_hilbert_general',
                  'check_m3_d8_verifier'],
      refs=['Eliahou2018'], lean=M+'/m3/verify_all.py'),

 dict(id='lem_m3_global_tie_classification', kind='lemma', status='proved',
      name='Global minimizer ties of B_q^{(k)}(n)',
      statement=("Let B_q^{(k)}(n)=(q-k)(n^2-C(n+k-1,k)). Over all n>=3 the minimizing index k in {1..q} "
                 "is non-unique exactly for (q,n,k)=(6,3,4),(11,3,7),(25,3,16), always an adjacent pair; "
                 "for q>=7, 3<=n<=q-1, the only ties are (11,3) with minimizers {7,8} and (25,3) with "
                 "{16,17}. Proof: g(j)=(q-j)(C_j-n^2) with C_j=C(n+j-1,j) has strictly decreasing ratio "
                 "g(j+1)/g(j)=((q-j-1)/(q-j))*(1+(n-1)C_j/((j+1)(C_j-n^2))) on C_j>n^2; a tie at (k,k+1) "
                 "is equivalent to C_k | n^2(k+1) with t=n^2(k+1)/C_k and (n-1)(q-k)=k+n-t; f_k(n)=C_k/n^2 "
                 "is strictly increasing in n, bounding n and k to a finite box n<=20, k<=16 enumerated "
                 "exactly; n=2 has integer lambda entries and no convex combination."),
      depends_on=['def_phi_q', 'check_m3_d8_verifier'], refs=[], lean=M+'/m3/verify_all.py'),

 dict(id='cor_m3_concentrated_equality_all_q', kind='corollary', status='proved',
      name='Concentrated band-polytope equality all q>=7: L_q(n)=B_q(n)+1 iff (q,n)=(7,2)',
      statement=("For q>=7 and 2<=n<=q-1, the concentrated band-polytope minimum L_q(n) satisfies "
                 "L_q(n)>=B_q(n)+1 with equality iff (q,n)=(7,2); equivalently B_q(n) is strictly "
                 "non-attained by concentrated profiles in this range. Moreover Phi_q(n)-B_q(n)>=2 for "
                 "q>=8, 2<=n<=q-1, and Phi_7(2)-B_7(2)=1. Sharpness: <9,11,59,61>_[58] has q=7,n=2,L_p=0, "
                 "W_0-rho=-3=B_7(2)+1; at q=6 the equality W_0-rho+nL_p=B_6(3)=-12 is attained by "
                 "<31,36,37>_[160]. Consistent with homology-resolutions-3 m2 concentrated bound."),
      depends_on=['thm_m3_strict_band_gap_all_q_ge7', 'def_phi_q', 'check_m3_d8_verifier'],
      refs=[], lean=M+'/m3/verify_all.py'),

 dict(id='thm_m2_q6n3_support12_exact_minima', kind='theorem', status='proved',
      name='Exact fixed-(q,n) minima for support-{1,2} at q=6,n=3: (-3,2,-1), global -3',
      statement=("Over all support-{1,2} numerical semigroups (p_j=0 for j>=3) with q=6 and n=3, the "
                 "minima of W_0 for profiles p=(p_1,p_2,0,0,0), p_1+p_2=3, are: -3 for (3,0,0,0,0) "
                 "(attained at (m,rho;u_1,u_2)=(23,0;16,17) and (26,0;18,19)); 2 for (2,1,0,0,0) "
                 "(at (23,8;13,-8)); -1 for (1,2,0,0,0) (at (19,8;-8,-7)). Global minimum -3 > B_6(3)=-12, "
                 "attained by <23,39,40> U [138,inf), <26,44,45> U [156,inf), <23,36,38> U [130,inf), "
                 "<19,30,31> U [106,inf). Closes the gap -12<=min W_0<=-3 of realisability-additive-3. "
                 "Proof: C=W_0-rho=30,27,24+sum (6,3,0,-3,-6)_j eta_j; exact CAD cell decomposition for "
                 "alpha<=1/3 gives min C=-3,0,0 (and 3 for (1,1) at alpha<=1/48); exact cell-free LP duals "
                 "give C>=-12,-15,-18 for alpha>1/3; exhaustive enumeration m<=47 (120209/410849/456445 "
                 "semigroups) gives minima -3,2,-1; assembly: alpha>1/3 and W_0<=-4 (resp <=1, <=-2) forces "
                 "m<3rho<=24 (resp <48), covered by the finite enumeration."),
      depends_on=['def_W0', 'def_phi_q', 'ex_support12_q6_witness', 'check_m2_d2_verifier'],
      refs=[], lean=M+'/m2/run_all.sh'),

 dict(id='check_m2_d2_verifier', kind='example', status='checked',
      name='Exact coordinator re-run of the q=6,n=3 support-{1,2} verifiers (CAD + LP + finite)',
      statement=("bash "+M+"/m2/run_all.sh (exact int/Fraction) passes: verify_lp.py (3 cell-free duals "
                 "C>=-18,-15,-12 with full all-variable feasibility); finite_q6n3 47 (counts "
                 "120209/410849/456445, minima -3/2/-1, eta=(0,3,0,4,5), d_q=15); witness_check.py "
                 "(generators <23,39,40>, <26,44,45>, <23,36,38>, <19,30,31> from definitions); "
                 "cad_verify.py (4 arrangements, cells 17649/9733/2255/11693, minC -3,0,0,3, Euler checks). "
                 "Coordinator re-run log research/corrected-q1112-2/logs/verify_m2_d2.txt."),
      depends_on=['def_W0', 'def_phi_q'], refs=[], lean=M+'/m2/run_all.sh'),

 dict(id='check_m4_d4_farey_extension', kind='example', status='checked',
      name='Extended exact Farey minima H(q,n) (q<=30, n<=12), non-unit cells, collision example',
      statement=("python3 "+M+"/m4/verify.py (exact int/Fraction) recomputes H(q,n)=min_beta G_beta(q,n) "
                 "for 10<=q<=30, 2<=n<=min(12,q+2) (360 cells), agrees with the m5 table on q=10..22,n<=10, "
                 "and verifies H(q,n)>=B_q(n)+1-n(n-1) (q>=7, n<=q-1; B_q=n(n-1) for n>=q). The only cells "
                 "whose every optimal Farey interval avoids 0 and all unit fractions are "
                 "(22,3),(22,4),(22,5) on (2/13,3/19) and (28,3)..(28,10) on (2/17,3/25) (11 cells; e.g. "
                 "H(28,10)=-136680908, H(22,3)=-270, H(30,10)=-923893685). Family B hypotheses checked at "
                 "(28,10,101/850) and (22,3,5/32). Collision example: S=<101,160,240> U [960,inf) has "
                 "m=101,c=960,q=10,rho=50,n=3,p=(1,2,0^7),L_p=2,|L|=58,d_q=13,W_0=94,W_0-rho=44, while "
                 "the free-chamber value at the same (alpha,u,v)=(50/101,59/101,139/101) is 9 (3a=2b=480); "
                 "so the full-multiset relaxation is not an equality. Coordinator re-ran verify.py and "
                 "independently recomputed the table for q=10,11,12,13,22,28,30."),
      depends_on=['def_W0', 'def_phi_q', 'thm_beta_line_family_m5', 'check_farey_H_nonconc_m5'],
      refs=[], lean=M+'/m4/verify.py'),

 dict(id='check_m1_d6_perfect_basis', kind='example', status='checked',
      name='Exact verifier for the perfect-basis saturation obstruction (m1, d6)',
      statement=("python3 "+M+"/m1/verify.py (exact ints) passes: union-size identity "
                 "|U|=C(m+s,s)+(s-1)C(m+s-2,s) for 2<=m<=12, 2<=s<=8; exhaustive non-existence of "
                 "saturated concentrated level-1 semigroups for (q,A)=(3,2),(3,3),(4,2),(4,3),(5,2),"
                 "(5,3),(6,2),(6,3),(7,2) (341055 subsets at (6,3), 0 found); the non-saturated witness "
                 "<13,19,21,22> with alpha=(1,3,0,6,3); the topheavy-beyond-3 Proposition 6.2 hypotheses "
                 "for q=4,5,6, A=4..8; the 84-case exceptional (q,A)=(3,2) enumeration for the p_q=1 "
                 "saturation pattern (0 found). Output: ALL CHECKS PASSED. Coordinator re-run exit 0."),
      depends_on=['def_W0'], refs=[], lean=M+'/m1/verify.py'),

 dict(id='thm_m1_perfect_basis_saturation_obstruction', kind='theorem', status='proved',
      name='Perfect-basis obstruction: saturated top-heavy profiles are non-realisable; p_q bound',
      statement=("Let S be concentrated level-1: P={m} U (m+Delta), Delta subset [1,tau-1], tau=m-rho, "
                 "|Delta|=A>=2. (a) If alpha_1=A, alpha_2=0, alpha_j=C(A+j-2,j-1) (3<=j<=q) and p_q=0, "
                 "then m=C(A+q-1,q-1) and Delta is a perfect (q-1)-basis of Z/mZ (every element uniquely a "
                 "sum of at most q-1 elements of Delta); the Bajnok-Berson-Just bound (elementary proof: "
                 "the s+1 disjoint sets -A, hA-A, (s-1)A have total size C(m+s,s)+(s-1)C(m+s-2,s)>|G|) "
                 "forbids |A|>=2, s>=2. Hence the pattern is non-realisable for every q>=3, A>=2. "
                 "(b) With p_q top primitives and the same saturation counts, p_q >= (q-2)C(A+q-3,q-1); "
                 "for p_q=1 the only unexcluded pair is (q,A)=(3,2), killed by 84-case exact enumeration. "
                 "Consequently the LP-feasible equality family of topheavy-beyond-3 Proposition 6.2 is "
                 "non-realisable (this last point overlaps thm_m4_saturation_nonrealisable of "
                 "completion-pq-gapj-5; the perfect-basis route is independent and yields the p_q=1 and "
                 "general-p_q statements)."),
      depends_on=['def_W0', 'check_m1_d6_perfect_basis', 'thm_m4_saturation_nonrealisable'],
      refs=[], lean=M+'/m1/verify.py'),

 dict(id='check_m7_d5_lean_band_table', kind='example', status='checked',
      name='Lean 4 verification of the general semigroup-to-band-table passage (m7, d5)',
      statement=("bash "+M+"/m7/verify.sh (lake env lean GeneralBandTable.lean against the lean/ build) "
                 "exits 0; #print axioms for all 12 listed theorems gives only [propext, Classical.choice, "
                 "Quot.sound]; no sorry/admit/native_decide/new axiom. The file defines betaQ/hQ/bQ/LpQ "
                 "over the project NS API and checks at arbitrary depth q>=2 and arbitrary profile the "
                 "level partition of Pleft, alpha_j=sum_{r<=j} betaQ j r, degree-one values, the "
                 "profile expansion, band survivor identification, the condensed band inequality "
                 "(instantiated from Depth5Gen.bandMacaulay_gen), hQ<=C(n+r-2,r), normalized degree "
                 "monotonicity, and agreement with the concentrated BandIdentity.bandH."),
      depends_on=['def_W0', 'def_phi_q'], refs=[], lean=M+'/m7/verify.sh'),

 dict(id='thm_m7_lean_general_band_table', kind='theorem', status='proved',
      name='Kernel-checked general band table: profile expansion and condensed Macaulay bands at all depths',
      statement=("In Lean 4 over the project NS definitions (Pleft=P cap [0,c), alpha, p, q, rho, W0), "
                 "for every numerical semigroup S with q>=2 and every profile: betaQ S j r counts Apéry-"
                 "level elements of shortest exact Pleft-length r (level q counting X_q\\P); "
                 "hQ S r w = sum_{j=r}^{min(q,r+w-1)} betaQ S j r; bQ S j = sum_{r=2}^j betaQ S j r; "
                 "LpQ = sum_{j=1}^{q-1}(j-1) p_j; alpha_j=sum_{r=1}^j betaQ S j r; betaQ 1 1=p_1-1, "
                 "betaQ j 1=p_j (2<=j<=q-1), betaQ q 1=0; W0-rho = n(n-1)(q-1)-n LpQ+sum_{j=2}^q "
                 "(n(q-j)-q) bQ j; condensed_band_inequality: r h_r^{(w)} <= (h_1^{(w)}+r-1) h_{r-1}^{(w)}; "
                 "hQ S r w <= C(n+r-2,r); normalized degree monotonicity. Kernel-checked with axioms "
                 "propext, Classical.choice, Quot.sound only."),
      depends_on=['def_W0', 'def_phi_q', 'lem_band_hilbert_general', 'check_m7_d5_lean_band_table'],
      refs=[], lean=M+'/m7/GeneralBandTable.lean:NumericalSemigroup.GeneralBandTable.condensed_band_inequality'),

 dict(id='check_m6_cap_certificates', kind='example', status='checked',
      name='Cap-LP dual certificates q=17..26 (175 records) and the q=17 closure package',
      statement=("Coordinator audit script research/corrected-q1112-2/audit_m6_q17.py (exact int/Fraction, "
                 "exit 0): 175 cap-LP dual certificates certs/cap_certs.jsonl for q=17..26, 3<=n<=q-2, "
                 "each dual feasible on every variable and with bound <= Slack_q(n) on the support-window "
                 "cap polytope lambda_{r,w}<=C(Ptilde_w+r-2,r)/B_r (Ptilde_w=n-1 for w<J, n for w>=J); "
                 "cap_table.json Jmin summary; 5442 profile dual records new_q17.jsonl.gz + "
                 "new_q17_extra.jsonl.gz covering 195 profiles (164 residual n=9 profiles supported in "
                 "levels 1..4 and boundary support-{1,2} p_2>=1 profiles at n=16,17: 15+16), 0 missing, "
                 "0 extra, 0 bad coverage, 162 free + 33 cell-wise (160 Farey cells each), minimum exact "
                 "lower bound 9. Log research/corrected-q1112-2/logs/audit_m6_q17.log."),
      depends_on=['def_W0', 'def_phi_q'], refs=[], lean=R+'/audit_m6_q17.py'),

 dict(id='thm_q17_all_profiles_B17', kind='theorem', status='proved',
      name='Depth 17 complete: W_0(S) >= B_17(n) for every depth-17 semigroup and every n>=1',
      statement=("For every numerical semigroup S of depth q=17 and every n=|P cap L|>=1: W_0(S)>=B_17(n), "
                 "with B_17(1..18)=(0,-49,-414,-2195,-9420,-34776,-116133,-348648,-980466,-2614808,-6537278,"
                 "-15452032,-34767382,-74883928,-155117070,-310234528,-601080101,-1166802786). Proof: "
                 "n=1 elementary, n=2 all-depth; p_16>0 by the all-q top-layer theorem; p_16=0, n=9: "
                 "Jmax>=5 by cap certificate (17,9,J=5) bound 77843<=95931=Slack_17(9) and truncation "
                 "defect with depth 16, Jmax<=4 by 164 exact dual records; n=16,17: support-{1,2} p_2>=1 "
                 "by 31 exact dual records, otherwise the boundary theorem with depth 16; n=3..8,10..15 by "
                 "homology-resolutions-3 Theorem 2.4 (independently cap J=2 for n=7,10..15); n>=18 by "
                 "Corollary 4.4 and B_17=Phi_17. Closes the q=17 open cases of homology-resolutions-3."),
      depends_on=['def_W0', 'def_phi_q', 'thm_hom3_depth16_bound', 'thm_m6_top_layer_analytic_all_q_ge10',
                  'cor_general_profiles_large_n_p0', 'thm_hom3_boundary_theorem',
                  'check_m6_cap_certificates'],
      refs=['Eliahou2018'], lean=R+'/audit_m6_q17.py'),

 dict(id='check_m8_sparse_layers_q10_18', kind='example', status='checked',
      name='Exact verifiers for the sparse-completion layers q=10..18 (m8, d7)',
      statement=("verify_all.py re-derives every deficit-partition scan, checks every vertex cover "
                 "explicitly (admissible edges covered, capacity < T), re-checks structural kills "
                 "L22/T2/T3 hypotheses, residual-set equality with residuals.jsonl, task coverage over "
                 "all rho in [0,m-2], CNF SHA-256, and runs cadical on every task. Saved full logs: "
                 "verify_full.log (certs_layer1+certs_layer2+certs_mid42: 73930 task records, 51m30s, "
                 "VERIFICATION PASSED), verify_layer3.log (certs_layer3: 62826 records, 15m45s, "
                 "VERIFICATION PASSED). Coordinator re-ran --sample 100 certs_layer3 and --sample 50 "
                 "certs_layer2: full scans re-derived (430134 and 368834 partitions; residuals and "
                 "coverage exact), sampled tasks UNSAT/empty. Status counts in tasks.jsonl: layer2 "
                 "34181 unsat+207 empty; layer3 62361 unsat+465 empty."),
      depends_on=['def_completion_inequality', 'def_W0'], refs=['KliemStump2022'], lean=M+'/m8/verify_all.py'),

 dict(id='thm_m8_sparse_layers_q10_18', kind='theorem', status='proved',
      name='Sparse completion layers q=10..18: W>=0 for |L|<=(44,47,51,52,55,58,61,64,67)',
      statement=("Every numerical semigroup with 10<=q<=18 and |L| <= (44,47,51,52,55,58,61,64,67)_{q=10..18} "
                 "satisfies W>=0; equivalently every counterexample with 10<=q<=18 has |L| >= "
                 "(45,48,52,53,56,59,62,65,68). New layers settled: (10,43),(11,46),(12,50),(13,51),(14,54),"
                 "(15,57),(16,60),(17,63),(18,66) and (10,44),(11,47),(12,51),(13,52),(14,55),(15,58),"
                 "(16,61),(17,64),(18,67), extending the completion-pq-gapj-5 frontier "
                 "(42,45,49,50,53,56,59,62,65). Exact counts for the two new layer sets: 798968 partitions, "
                 "24831 crude pairs, 15420 matching kills, 4639 structural kills, 4772 residual pairs, "
                 "97214 rho-tasks (96542 unsat + 672 empty, no SAT witness); correction: the structural "
                 "totals 3618/5416/9034 printed in the member report are miscounted (multiple kill reasons "
                 "per pair); the verifier-log values 1854, 2785, 4639 are used here."),
      depends_on=['def_completion_inequality', 'def_W0', 'thm_m6_next_layers_q5_18',
                  'check_m8_sparse_layers_q10_18'],
      refs=['KliemStump2022'], lean=M+'/m8/verify_all.py'),

 dict(id='check_m5_d1_small_depth_layers', kind='example', status='checked',
      name='Exact verifier for the small-depth completion layers q=5..9 (m5, d1)',
      statement=("python3 "+M+"/m5/verify.py --recheck 3 (exact integers, cadical): for each of the 30 "
                 "claimed layers (5,21);(6,22..27);(7,24..31);(8,30..35);(9,31..39), recomputes all "
                 "deficit partitions, h, P_pos, P_any, the B3 negative-margin m-range, B_match and the "
                 "exact task set, requires exact task-set equality with results/<q>_<L>.jsonl, re-checks "
                 "every empty domain by rebuilding the CNF, and re-solves a deterministic sample of unsat "
                 "tasks with cadical. TOTAL records=191793 unsat=189351 empty=2442; ALL LAYERS VERIFIED. "
                 "lib_exact.py/solver_core.py/run_layer.py are byte-identical to the audited "
                 "research/completion-pq-gapj-4/m5 copies. q4_L21_analysis.py: 33 partitions, 606 neg "
                 "pairs, 203 B_match kills, 403 residual pairs, 15234 rho-tasks, 998+5602+130 excluded, "
                 "8504 open tasks at q=4,|L|=21."),
      depends_on=['def_W0', 'def_completion_inequality'], refs=['KliemStump2022'],
      lean=M+'/m5/verify.py'),

 dict(id='thm_m5_small_depth_completion_layers_q5_9', kind='theorem', status='proved',
      name='Small-depth completion layers: W>=0 at q=5..9 through |L|=(21,27,31,35,39); counterexample |L|>=(21,22,28,32,36,40) at q=4..9',
      statement=("Every numerical semigroup with q=5, |L|<=21; q=6, |L|<=27; q=7, |L|<=31; q=8, |L|<=35; "
                 "q=9, |L|<=39 satisfies W>=0. Combined with |L|<=20 for all depths (graph-type-2 Thm 2.1) "
                 "and the completion-pq-gapj-5 layers (5,21),(6,22),(7,24),(8,30),(9,31), every "
                 "counterexample has |L| >= (21,22,28,32,36,40) at q=(4,5,6,7,8,9). The 30 certified "
                 "layers are (5,21); (6,22..27); (7,24..31); (8,30..35); (9,31..39); five of them "
                 "coincide with completion-pq-gapj-5 §3.2 (independent re-derivation) and the 25 new layers "
                 "are (6,23..27), (7,25..31), (8,31..35), (9,32..39). Method: deficit partitions of "
                 "Delta=L-q with parts <= q-1; Kliem-Stump m>=20; rho<=m-2; W=m*Delta+rho-D*L; "
                 "T=floor(m*Delta/L)+1; admissibility (s0=a+b-q, c in {s0-1,s0,s0+1}); B3; exact "
                 "B_match; full-Kunz CNF for every remaining (lambda,m,rho) with sum y>=T. 191793 tasks: "
                 "189351 unsat + 2442 empty, no SAT witness. The layer q=4,|L|=21 remains open (8504 "
                 "reduced tasks)."),
      depends_on=['def_W0', 'def_completion_inequality', 'thm_m6_next_layers_q5_18',
                  'check_m5_d1_small_depth_layers'],
      refs=['KliemStump2022'], lean=M+'/m5/verify.py'),
]


def main():
    os.makedirs('axiom-path', exist_ok=True)
    with open(LOCK, 'a+') as lk:
        fcntl.flock(lk.fileno(), fcntl.LOCK_EX)
        try:
            data = json.load(open(P))
            nodes = data['nodes']
            idx = {n['id']: i for i, n in enumerate(nodes) if isinstance(n, dict)}
            added = 0
            for nd in NODES:
                if nd['id'] in idx:
                    nodes[idx[nd['id']]] = nd
                else:
                    idx[nd['id']] = len(nodes)
                    nodes.append(nd)
                    added += 1
            tmp = P + '.tmp'
            with open(tmp, 'w') as fh:
                json.dump(data, fh, indent=1, ensure_ascii=False)
            os.replace(tmp, P)
            print('updated nodes; added', added, '; total', len(nodes))
        finally:
            fcntl.flock(lk.fileno(), fcntl.LOCK_UN)

if __name__ == '__main__':
    main()
