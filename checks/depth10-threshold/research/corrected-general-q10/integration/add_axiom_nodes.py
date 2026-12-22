#!/usr/bin/env python3
"""Add the corrected-general-q10 nodes to axiom-path/axiom-path.json and
correct two superseded statements.  Re-reads the file each time; idempotent.
Run from the repository root:  python3 research/corrected-general-q10/integration/add_axiom_nodes.py
"""
import json, os, sys
P = 'axiom-path/axiom-path.json'

R = 'research/corrected-general-q10'

NODES = [
 dict(id='thm_d5_top_layer_analytic_Bq_q10_12', kind='theorem', status='proved',
      name='Analytic top-layer theorem for q=10,11,12: p_{q-1}>0 implies W_0>=B_q(n)',
      statement=("Let q in {10,11,12} and S a numerical semigroup of depth q with p_{q-1}=s>0, n=sum_j p_j>=2. "
                 "Then W_0(S)>=B_q(n). Proof: top-layer transfer gives the exact identity W_0(S)-W_0(U)=s(l_U+n)-q delta "
                 "with delta<=s(p_1+p_2), the chain bound l_U>=1+sum_{j<=q-2}(q-j)p_j, and the universal profile-corrected "
                 "band bound W_0(U)-rho>=B_q(k)-k L_p(U) (k=n-s). The resulting LB(p) is linear in the profile coefficients "
                 "c_1=-s, c_2=-k-2s, c_j=-k(j-1)+s(q-j) (decreasing for j>=3), so its minimum is min(LB_2,LB_{q-2}) at "
                 "p_1=1 with the remaining mass on level 2 or level q-2. Both one-variable inequalities LB_2(k,s)>=B_q(k+s), "
                 "LB_{q-2}(k,s)>=B_q(k+s) are checked exactly for n<=q; for n>=q (B_q=Phi_q) the increments in s are "
                 "C(n+q-2,q-2)+2-3k and C(n+q-2,q-2)+k-2 (both >=0), reducing to n=q and to (k>=q,s=1), i.e. the binomial "
                 "inequalities C(k+q-2,q-2)>=k^2+2k-2 and C(k+q-2,q-2)>=k(q-3)(k-1)-k+2 for k>=q>=10 (induction from k=10). "
                 "Exact verifier: "+R+"/top_layer/verify_top_layer_Bq.py (ALL EXACT TOP-LAYER B_q CHECKS PASSED)."),
      depends_on=['def_W0', 'def_phi_q', 'thm_top_layer_transfer', 'thm_general_profile_band_bound',
                  'lem_Bq_equals_Phi_criterion'],
      refs=['Eliahou2018'],
      lean=R+'/top_layer/verify_top_layer_Bq.py'),

 dict(id='check_q10_base_certificates', kind='example', status='checked',
      name='Exact q=10 base (p_9=0) rational LP dual certificates',
      statement=("Files "+R+"/base/certs/*.jsonl.gz: exact rational dual certificates for the q=10 base relaxation "
                 "(profiles p=(p_1..p_8), p_1>=1, sum p_j=n, p_9=0; all 56 rho/m Farey cells of order 9) for n=3..10. "
                 "Concentrated profile settled by the concentrated band bound. Independent exact checker "
                 +R+"/integration/audit_q10.py rebuilds the model from the definitions (own code), checks coverage of every "
                 "profile-cell, y<=0, A^T y<=c, and L_B=L_Phi+Phi_10(n)-B_10(n)>-1. Certified margins mu(n)=min lb(W_0-B_10(n)): "
                 "mu(3)=25/2 at (1,2,0^6) open (1/2,5/9); mu(4)=255/7, mu(5)=4547/77, mu(6)=7037/55, mu(7)=103951/429, "
                 "mu(8)=59673/143, mu(9)=191621/286 (all at profile (n-1,1,0^6), open cell (0,1/9)); mu(10) from base_n10. "
                 "Reproduction: bash research/corrected-general-q10/verify.sh."),
      depends_on=['thm_q10_corrected_general_profile_B10'], refs=[],
      lean=R+'/integration/audit_q10.py'),

 dict(id='check_q10_p9_direct_certificates', kind='example', status='checked',
      name='Cell-free exact certificates for n=10, p_9>0 at q=10',
      statement=("Cell-free (lambda-free) relaxation for profiles p=(p_1..p_9), p_1>=1, sum p_j=10, p_9>0: windows "
                 "j in [max(r,S_tau+min(0,n_1+1-r),2), min(10,S_tau+r-1)] valid for every rho/m; 12,870 profiles with one "
                 "exact rational dual each; objective L_0=K_10(10)-10 L_p+sum(n(10-j)-10)x <= G_10(S). Independent verifier "
                 +R+"/p9_direct/verify_free_p9.py: COVERAGE OK 12870 profiles, min exact LB(G_10)=34240 at "
                 "(1,8,0,0,0,0,0,0,1), all LB>-1, hence W_0>=Phi_10(10)=B_10(10)=-48520 for all q=10, n=10, p_9>0."),
      depends_on=['thm_q10_corrected_general_profile_B10'], refs=[],
      lean=R+'/p9_direct/verify_free_p9.py'),

 dict(id='thm_q10_corrected_general_profile_B10', kind='theorem', status='proved',
      name='Depth-ten corrected general-profile bound W_0>=B_10(n) for all n and all profiles',
      statement=("For every numerical semigroup S with q(S)=10 and every n=|P cap L|>=1: W_0(S)>=B_10(n), where "
                 "B_10(1..12)=(0,-12,-81,-312,-940,-2502,-5908,-12742,-25578,-48520,-92257,-167816) and B_10(n)=Phi_10(n) "
                 "for n>=10. Proof by cases: n=1 (W_0=rho>=0); n=2 (all-depth W_0>=0, prop_general_profiles_n2_allq); "
                 "p_9>0 (analytic top-layer theorem thm_d5_top_layer_analytic_Bq_q10_12, independently re-proved at n=10 by "
                 "cell-free certificates check_q10_p9_direct_certificates); p_9=0, 3<=n<=10 (exact base dual certificates "
                 "check_q10_base_certificates); p_9=0, n>=11 (Corollary 4.4: W_0>=Phi_10(n)=B_10(n) by the criterion "
                 "lem_Bq_equals_Phi_criterion)."),
      depends_on=['def_W0', 'def_phi_q', 'thm_d5_top_layer_analytic_Bq_q10_12',
                  'check_q10_base_certificates', 'check_q10_p9_direct_certificates',
                  'cor_general_profiles_large_n_p0', 'prop_general_profiles_n2_allq',
                  'thm_general_profile_band_bound'],
      refs=['Eliahou2018', 'EliahouFromentin2019'],
      lean=R+'/integration/verify_numbers.py'),

 dict(id='thm_d2_Bq_strict_nonattainment_qge7', kind='theorem', status='proved',
      name='Strict non-attainment of the profile-corrected band bound for 7<=q<=150, 2<=n<=q-1',
      statement=("For 7<=q<=150 and 2<=n<=q-1 every depth-q numerical semigroup with |P cap L|=n satisfies "
                 "W_0-rho+n L_p >= B_q(n)+1. Equality W_0=B_q(n) would force 1<=delta:=W_0-rho+n L_p-B_q(n)=n L_p-rho, "
                 "hence L_p>=1 and rho<=n L_p-1; no equality occurs in the exhaustive m<=10, q<=10 enumeration. The +1 is sharp "
                 "at q=7,n=2: S=<9,11,59,61> U [58,inf), W_0-rho=-3, B_7(2)=-4. Proof: threshold integration forces equality "
                 "to be a convex combination of minimizing E_k arrays; repeated-element level growth at r=2 and r=k "
                 "contradicts (q-k)(k-2)>=k; the only multiple minimizers for 7<=q<=150, 3<=n<=q-1 are (11,3){7,8} and "
                 "(25,3){16,17}, excluded by (k-2)(q-k-2)<4. Exact verifier: "+R+"/sharpness/verify_d4.py."),
      depends_on=['thm_general_profile_band_bound', 'def_W0'], refs=['Eliahou2018'],
      lean=R+'/sharpness/verify_d4.py'),

 dict(id='thm_d2_I_full_profile_dependent_bound', kind='theorem', status='proved',
      name='Sharper profile-dependent band constant from all Macaulay rows',
      statement=("For fixed profile p with n=sum p_j>=2 put P_w=sum_{j<=w}p_j, eta_{r,w}=C(P_w+r-2,r)/C(n+r-2,r), "
                 "w_r(theta)=min{w: eta_{r,w}>=theta}, cap_r=q+2-r-w_r, K_p(theta)=max{k: k-r+1<=cap_r(theta) for 2<=r<=k}. "
                 "Then W_0-rho >= I_full(p)-n L_p with I_full(p)=int_0^1 min_{k<=K_p(theta)} B_q^(k)(n) dtheta an exact finite "
                 "rational sum. I_full >= I_row2 (m2's row-2 bound), strict on 973/1182 checked profiles (q=7..11, n=3,4; "
                 "q=12, n=3,4); min_p(I_full-n L_p)=R_q(n) on that grid, attained at step profiles. q=10,n=3: "
                 "p=(1,0,0,0,0,0,0,1,1) gives I_full=65/4 vs I_row2=41/3 (L_p=9); p=(1,0,0,0,0,0,1,0,1) gives 209/20 vs 4. "
                 "Type-window refinement: if J=min{j:p_j>0} and an exact r-sum of B is Apery then r(J-1)<q, i.e. beta_{j,r}=0 "
                 "for r(J-1)>=q (example q=10,n=3,p=(1,0,0,0,2,0,0,0,0): W_0-rho>=0 while I_full-n L_p=-100)."),
      depends_on=['thm_general_profile_band_bound', 'thm_general_profile_Rq_bound'], refs=[],
      lean=R+'/sharpness/verify_d4.py'),

 dict(id='check_d2_small_cell_minima', kind='example', status='checked',
      name='Exact small-cell minima of W_0-rho (m<=10, q<=10; m<=8, q<=12)',
      statement=("Exact Kunz enumeration m<=10, q<=10 (52,441,296 semigroups, 63 (q,n) rows; "
                 +R+"/sharpness/small_cell_min_m10_q10.out): at q=10 min(W_0-rho)=0,10,20,30,42,56,72 for n=3..9 "
                 "(B_10=-81,-312,-940,-2502,-5908,-12742,-25578); m<=8, q<=12 in small_cell_min_m8_q12.out. Shifted "
                 "concentrated families attain Phi_q(n): (10,3) m=91 W_0-rho=-46=Phi; (10,4) m=820 -204; (11,3) m=111 -57; "
                 "(12,3) m=133 -69; (10,9) Phi=-24229 vs B=-25578 (gap 1349). With cited strong concentrated bounds these are "
                 "exact global concentrated minima, so B_q(n) is strictly below the attained value and is not sharp there. "
                 "Global minimum over non-concentrated profiles at q>=10 remains open. Verifier: "+R+"/sharpness/verify_d4.py."),
      depends_on=['thm_d2_Bq_strict_nonattainment_qge7'], refs=[],
      lean=R+'/sharpness/verify_d4.py'),

 dict(id='thm_strong_only_rho_min_one', kind='theorem', status='proved',
      name='Global strong-only failure threshold rho_min = 1',
      statement=("The minimum of rho(S) over strong-only failures W_0(S)>=Phi_q(n)>W_0(S)-rho(S) equals 1. rho=0 is impossible "
                 "(then W_0-rho=W_0). rho=1 is attained by the concentrated semigroup S=<m> U Gamma U [c,inf) with "
                 "m=1461141688539, c=25m-1=36528542213474, Gamma={1643762763044,1643762764044,1643762787044,1643763339044,"
                 "1643776587044,1644094539044,1651725387044}: q=25, n=8, rho=1, 23 Gamma subset [c,c+m), all 2,035,800 "
                 "multiset sums of <=23 elements of Gamma have distinct residues mod m, c-1 not in S, |L|=6,033,186, "
                 "d_q=2,035,800, p_q=1,461,139,652,739, |L|=6033186, W_0=8|L|-25 d_q+1=Phi_25(8)=-2,629,511, W_0-1<Phi_25(8), "
                 "W=8,815,297,684,558,484,668>0. Two independent exact checkers (C++ and Python): "+R+"/rho/run.sh. "
                 "Supersedes the restricted statement 'smallest known strong-only rho is 278 at (20,3)'."),
      depends_on=['prop_min_strong_failure_rho_zero', 'def_W0', 'def_phi_q'],
      refs=['Eliahou2018'], lean=R+'/rho/run.sh'),

 dict(id='thm_completion_sparse_qge12_L_le_2q_plus_11', kind='theorem', status='proved',
      name='Completion inequality for q>=12 and |L|<=2q+11',
      statement=("Every numerical semigroup with q>=12 and |L|<=2q+11 satisfies W=|P||L|-c>=0 (equivalently the completion "
                 "inequality |L|W_0>=(|L|-q)(n|L|-c)). q=12..25 follows from the prior sparse range |L|<=3q-1; for q>=26 the "
                 "deficit partition lambda of Delta=|L|-q, t=q-1, has D_Ap<=P_t(lambda)<=3; for s=Delta-t in {9,10,11,12} and "
                 "P_t>=11, lambda=(q-2,mu) or (q-1,mu) with l(mu)>=10 (21 shapes) and the exact margin m(q+C)-B_3(2q+C)>=100>0 "
                 "for q>=26, m>=20. Hence any Wilf counterexample has q<=11 with |L|>=3q, or q>=26 with |L|>=2q+12. "
                 "Exact verifier: "+R+"/completion/verify_completion_extension.py."),
      depends_on=['thm_wilf_sparse_q_le_25_L_le_3q_minus_1', 'def_completion_inequality'],
      refs=['Eliahou2018'], lean=R+'/completion/verify_completion_extension.py'),

 dict(id='prop_completion_pq1_correction', kind='proposition', status='proved',
      name='Correction of the p_q=1 argument and localization of minimal-depth counterexamples',
      statement=("The p_q=1 argument recorded in results/closest-key-lemmas.md section 4 is invalid as stated: it uses "
                 "Eliahou's e>=m/3 in the wrong direction (e>=m/3 only implies W>=0; a counterexample satisfies e<m/3), so "
                 "the cases n=5 and q<=11 are withdrawn as stated. Corrected exact algebra (Proposition 2, verifier "
                 +R+"/completion/verify_completion_extension.py): a minimal-depth counterexample (W<0) has "
                 "H=h+1=m-p_q-alpha_q, and q>e implies q alpha_q > e(n-1); for p_q=1, q alpha_q > n^2-1. Open: p_q=1 outside "
                 "the sparse ranges, the top-heavy branch alpha_q>=1 in general, and |L|=2q+12 (residual q>=121, m=21, "
                 "lambda=(q-2,2,2,2,1^8))."),
      depends_on=['def_completion_inequality', 'm8_miss_general_concentrated_completion'],
      refs=['Eliahou2020'], lean=R+'/completion/verify_completion_extension.py'),

 dict(id='lem_d7_distinct_apery_offsets', kind='lemma', status='proved',
      name='Distinct Apery offsets of B=(P cap L)\\{m}',
      statement=("Write b+rho=u_b m+y_b m with y_b in [0,1). The y_b are pairwise distinct elements of "
                 "{0,1/m,...,(m-1)/m}\\{rho/m}; hence for any s-subset S_0 of B, s(s-1)/(2m)<=sum_{S_0} y_b<=s-s(s+1)/(2m). "
                 "Exact checks: "+R+"/realizability/ (31,288 enumerated semigroups, 0 failures)."),
      depends_on=['def_W0', 'def_apery'], refs=[], lean=R+'/realizability/verify.sh'),

 dict(id='lem_d7_level_filtration', kind='lemma', status='proved',
      name='Level filtration of Apery residues and refutation of naive Cauchy-Davenport',
      statement=("With level(w_i)=x_i+[i+rho>=m] and L_r={i: level(w_i)<=r}: |L_r|=1+sum_{j<=r} alpha_j (r<=q-1), "
                 "L_a+L_b subset L_{a+b+1} mod m, and Kneser's inequality holds. The naive Cauchy-Davenport form "
                 "|L_a+L_b|>=|L_a|+|L_b|-1 is FALSE (119,273 failure instances; e.g. m=10, rho=1, p=(2,1), L_1={0,5}); "
                 "m-free linear sumset cuts are invalid without stabilizer branching. Verifier: "+R+"/realizability/verify.sh."),
      depends_on=['def_apery'], refs=[], lean=R+'/realizability/verify.sh'),

 dict(id='lem_d7_genus_identity', kind='lemma', status='proved',
      name='Genus and W_0 identities in Kunz coordinates',
      statement=("g=sum_{i=1}^{m-1} x_i = c-|L| and W_0=(n-1)c-n g+q p_q. Exact checks on 31,288 enumerated semigroups, "
                 "0 failures ("+R+"/realizability/verify.sh)."),
      depends_on=['def_W0', 'def_apery'], refs=[], lean=R+'/realizability/verify.sh'),

 dict(id='conj_d7_support12_p2_nonneg', kind='conjecture', status='open',
      name='Support {1,2} with p_2>=1 implies W_0>=0 (checked)',
      statement=("If the profile support is {1,2} (p_j=0 for 3<=j<=q-1) and p_2>=1, then W_0(S)>=0 for all q>=4. Evidence: "
                 "663 exact enumerated examples q=6..12 (min W_0=6 at q=6,m=10,rho=0,p=(1,2)); 9,012 random sparse examples "
                 "m<=208 (min W_0=10); all explicit families positive. Since B_q(n)<=0, proving this would settle "
                 "W_0>=B_q(n) for every support-{1,2} profile with p_2>=1 at all q. Also: 48 of the 51 non-concentrated q=9 "
                 "Model-A residual cells are explicitly realized by generators ("+R+"/realizability/data/residual51_witnesses.json); "
                 "the other 3 were not found (m<=100..300 searches), not claimed empty."),
      depends_on=['def_W0'], refs=[], lean=R+'/realizability/verify.sh'),

 dict(id='thm_d6_lean_dual_checker_sound', kind='theorem', status='proved',
      name='Lean 4 kernel-checked soundness of the exact rational LP dual checker',
      statement=("Lean 4 (files "+R+"/lean/): DualCertificate.checkDual_sound: if checkDual N rows ubs c free const y "
                 "target = true then for every x:N->Q with x_k>=0 off free and rowEval x row_i<=ub_i one has "
                 "target < const + sum_k c_k x_k; DualCertificate.checkDual_int_sound (target -1, integer G) gives 0<=G; "
                 "DualCertificateString.checkString_sound for the compact ASCII encoding. Axioms only "
                 "[propext, Classical.choice, Quot.sound]. CertQ10Batch.lean / CertQ10Small.lean verify 12 actual q=10 "
                 "base certificates by native_decide; B10Arithmetic.lean proves B_10(1..12), Phi_10 and the exact top-layer "
                 "margin requirements. Reproduction: bash research/corrected-general-q10/lean/verify.sh."),
      depends_on=['check_q10_base_certificates'], refs=[], lean=R+'/lean/DualCertificate.lean'),

 dict(id='thm_d6_lean_band_envelope_general', kind='theorem', status='proved',
      name='Lean 4 formalization of the general-profile Macaulay-band envelope',
      statement=("BandEnvelopeGeneral.lean (m3) proves BqR n q <= tableValue n q lam for every band table satisfying "
                 "IsBandTableGen (nonneg, <=1, degree monotonicity, width monotonicity; no stabilization), for all n>=2, "
                 "q>=4, where BqR n q = min_{1<=k<=q}(q-k)(n^2-C(n+k-1,k)). Steps: Boolean suffix-width row identity, "
                 "t_{r+1}>0 => t_r>=t_{r+1}+1, hockey-stick sum_Icc_identity_Q, threshold integration. Axioms only "
                 "[propext, Classical.choice, Quot.sound]. The semigroup -> band-table passage (Lemma 1.2 of "
                 "results/general-profiles.md) is not formalized."),
      depends_on=['thm_general_profile_band_bound'], refs=[], lean=R+'/lean/BandEnvelopeGeneral.lean'),

 dict(id='check_q10_integration_numbers', kind='example', status='checked',
      name='Exact integration number checks for q=10 (B_10 table, criterion, witnesses, top-layer requirements)',
      statement=("research/corrected-general-q10/integration/verify_numbers.py (exact integers/Fractions): B_10(1..12) table "
                 "and minimizing k; criterion B_q(n)=Phi_q(n) iff q<=6 or n=1 or n>=q checked for q<=20,n<=25; trivial margins "
                 "mu(1)=0, mu(2)=12; top-layer gain p(3p+1)/2>=2; B_10 <= Phi_10 and C_10 <= B_10 <= Phi_10; witness checks "
                 "(Bacher (18,10),(78,5); strong (20,3) W_0=72, rho=278; (20,3) rho=382 W_0=176); q=10 boundary "
                 "B_10(10)=Phi_10(10)=-48520. Output: ALL INTEGRATION NUMBER CHECKS PASSED."),
      depends_on=['def_phi_q'], refs=[], lean=R+'/integration/verify_numbers.py'),
]


def main():
    data = json.load(open(P))
    nodes = data['nodes']
    newids = {n['id'] for n in NODES}
    nodes = [n for n in nodes if n.get('id') not in newids]
    # corrections to superseded nodes
    for n in nodes:
        if n.get('id') == 'prop_completion_pq1_cases':
            if not n.get('statement', '').startswith('WITHDRAWN'):
                n['statement'] = ('WITHDRAWN as stated (invalid use of Eliahou e>=m/3; see prop_completion_pq1_correction): '
                                  + n.get('statement', ''))
            n['status'] = 'open'
        if n.get('id') == 'ex_strong_failure_q20_n3_rho278':
            n['name'] = 'Strong failure at (q,n)=(20,3) with rho=278'
            if 'Superseded' not in n.get('statement', ''):
                n['statement'] = n.get('statement', '') + (' Superseded as "smallest known": strong-only failures exist '
                                                          'with rho=1 (thm_strong_only_rho_min_one).')
    nodes.extend(NODES)
    data['nodes'] = nodes
    tmp = P + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(data, f, ensure_ascii=False, indent=1)
    os.replace(tmp, P)
    print('wrote', P, 'with', len(nodes), 'nodes')

if __name__ == '__main__':
    main()
