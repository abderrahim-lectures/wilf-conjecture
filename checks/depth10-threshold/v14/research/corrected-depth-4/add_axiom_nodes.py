#!/usr/bin/env python3
"""Add the corrected-depth-4 nodes to axiom-path/axiom-path.json (idempotent)."""
import json, os, tempfile, fcntl
P='axiom-path/axiom-path.json'; LOCK='axiom-path/.axiom-path.lock'; L='research/corrected-depth-4'

def example(id,name,stmt,dep,lean):
    return dict(id=id,kind='example',status='checked',name=name,statement=stmt,depends_on=dep,refs=[],lean=lean)
def theorem(id,name,stmt,dep,lean):
    return dict(id=id,kind='theorem',status='proved',name=name,statement=stmt,depends_on=dep,refs=[],lean=lean)

NODES=[
 example('check_m2_depth23_25_verifier','Exact verifier for depths 23,24,25 dual certificates (m2)',
  "bash research/corrected-depth-4/audit_m2_depth23_25/run_all.sh (exact int/Fraction; coordinator rerun log under research/corrected-depth-4/logs): checks 175 cap certs, B_q(n)=Phi_q(n) for q=23..26 n=q..q+39, truncation-defect interval q<=60; checks q=23 cert 12413 records/2247 profiles (2213 free+34x300 cells), q=24 14349/2687 (2653 free+34x344), q=25 16579/3655 (3619 free+36x360); all exact dual-feasible, LB>-1, exact min LB 24,24,26; coverage missing=0 extra=0 badcov=0 dup=0; SHA 1ce84374.., aaf09215.., 1ac878b0... q=26 partial 2940/2965 not claimed.",
  ['def_W0','def_phi_q'],L+'/audit_m2_depth23_25/run_all.sh'),
 theorem('thm_m2_depth23_25_all_profiles_Bq','Depths 23,24,25 complete: W_0(S)>=B_q(n) for every numerical semigroup and every n>=1',
  "For every numerical semigroup S of depth q in {23,24,25} and every n=|P cap L|>=1, W_0(S)>=B_q(n). Conditional only on the accepted depth-22 theorem, 175 cap certs q<=26, top-layer theorem q>=10, Corollary 4.4 for n>=q+1, concentrated all-depth bound and q>=11 boundary theorem. Induction uses the corrected-q1112-3 Theorem F case split; residual and boundary support-{1,2} p2>=1 profiles are certified by the exact free/cell dual records (q23 2247 profiles/12413 recs; q24 2687/14349; q25 3655/16579, min LB 24,24,26). q=26 is open (25 boundary profiles missing).",
  ['def_W0','def_phi_q','thm_m5_depth18_22_all_profiles_Bq','check_m2_depth23_25_verifier'],L+'/audit_m2_depth23_25/run_all.sh'),
 example('check_m6_chain_margin_verifier','Exact diagonal-chain cap table q=17..200 and margin propagation (m6)',
  "bash research/corrected-depth-4/audit_m6_chain_margin/run.sh (exact int/Fraction): CH_layer==CH_closed on random cases; verifies 19228 cap-table records q=17..200 (independent layer-cake implementation, SHA e134bcc8...), reproduces 175 audited cap LP dual bounds and q<=26 cap_table; residual totals q=23..26 2204/2642/3608/2916; verifies 7640 margin cells, 294 J_eff rows, telescoping identity on 699 semigroups, reduced residual list 6138 profiles (SHA 7f8ccac6...); coordinator additionally checked all 175 LP bounds, all 299 q=35..60 rows, and all 6138 profile-cap residuals.",
  ['def_W0','def_phi_q'],L+'/audit_m6_chain_margin/run.sh'),
 theorem('thm_m6_cap_chain_bound','Diagonal-chain reduction of the cap LP and exact cap table q=17..200',
  "For lambda in C(q,n,J), the diagonal b_r=lambda_{r,W_r}, a_r=lambda_{r,W_r-1} is a monotone chain with caps 1 for r<=q+1-J and (n-2)/(n+r-2) later, and F_q(n;lambda)=-(n-1)n-C(n+q-3,q-1)+q sum B_r b_r - sum_{r<=q-1}(q+n-1)B_r a_r. Layer cake gives max F <= CH(q,n,J) with r0=q+1-J, H_r=q C(n+r-2,r)-(n-1)C(n+r-2,r-1)+n(n-1), M_r=max(0,H_2..H_r), theta_r=1 (r<=r0), (n-2)/(n+r-2) (r>r0), theta_{q+1}=0, CH=-(n-1)n-C(n+q-3,q-1)+M_{r0}(1-theta_{r0+1})+sum_{r=r0+1}^q M_r(theta_r-theta_{r+1}). CH is a relaxation (not universally equal to the LP optimum). Exact table q=17..200 has 19228 records; J_min exists with CH(q,n,J_min)<=Slack_q(n)<CH(q,n,J_min-1).",
  ['def_W0','def_phi_q','check_m6_chain_margin_verifier'],L+'/audit_m6_chain_margin/run.sh'),
 theorem('thm_m6_margin_propagation','Exact surplus recursion and margin propagation along conductor truncations',
  "For depth i with p_{i-1}=0 and conductor truncation T: W_0(S)-B_i(n)=[W_0(T)-B_{i-1}(n)]+Slack_i(n)-F_i(n;lambda(S)). For a profile with J'=max{j:p_j>0}<=q-2, iterating gives W_0(S)-B_q(n)>=sum_{i=J'+2}^q [Slack_i(n)-CH(i,n,J')] =: M(q,n,J') (and the sharper profile-cap version), so M>=0 certifies W_0>=B_q(n). Exact calculation shrinks q=23..26 residual lists from 11370 to 6138 profiles.",
  ['thm_m6_cap_chain_bound','check_m6_chain_margin_verifier'],L+'/audit_m6_chain_margin/run.sh'),
 example('check_m1_completion_verifier','Exact completion-layer scan and full-Kunz CNF task verifier q=5..18 (m1)',
  "bash research/corrected-depth-4/audit_m1_completion/run.sh (exact int + cadical): re-runs 73 layer scans, compares residual lists, checks 406296 (pair,rho) records cover exactly every residual rho in 0..m-2, all statuses unsat (401811) or empty (4485), re-solves deterministic cadical samples, confirms 8 zero-residual layers. Coordinator reran exit 0.",
  ['def_W0'],L+'/audit_m1_completion/run.sh'),
 theorem('thm_m1_completion_layers_q5_18','73 verified completion layers q=5..18, combined frontier L_max(4..18)=(20,23,27,31,35,39,45,48,52,56,62,65,68,70,73)',
  "Every numerical semigroup at the 73 layers listed in the m1 package satisfies W>=0: 65 CNF-certified layers (19569 residual pairs, 406296 tasks all unsat/empty) + 8 scan-only zero-residual layers. Relative to corrected-q1112-2 Theorem 9.1 and corrected-q1112-3 Theorem E, 33 layers are new: (5,22),(5,23); (13,54..56); (14,57..62); (15,60..65); (16,63..68); (17,66..70); (18,69..73). Combined L_max(q) for q=4..18 is 20,23,27,31,35,39,45,48,52,56,62,65,68,70,73. Layer (4,21) remains open; its branch-and-bound artifacts are exploratory only.",
  ['def_W0','thm_m8_next_completion_layers_q10_18','check_m1_completion_verifier'],L+'/audit_m1_completion/run.sh'),
 example('check_m3_boolean_verifier','Exact Boolean truncation-defect analytic proof verifier and table to q=200 (m3)',
  "python3 research/corrected-depth-4/audit_m3_boolean/verify.py (exact ints): checks identities and Lemma 1/2 ranges q<=200, large-n q>=5 n>=q+1 equality, q=4 failure, middle interval q>=17 ceil((q+2)/2)<=n<=q-2 equality, boundary formulas n=q, n=q-1 and n=2, exact q<=60 table, full q=61..200 table (18830 cells, SHA cb478fa5...) and sharp-threshold finite checks n=5..20.",
  ['def_phi_q'],L+'/audit_m3_boolean/verify.py'),
 theorem('thm_m3_boolean_truncation_all_q','Boolean truncation-defect theorem for all q on large-n, middle interval, and exact boundary failures',
  "For q>=5 and n>=q+1, max(max_k F_q^(k)(n), M_noB_q(n))=Slack_q(n)=0. For every q>=17 and ceil((q+2)/2)<=n<=q-2, max(max_k F_q^(k)(n),M_noB_q(n))=F_q^(q-2)(n)=Slack_q(n)>0. For q=4 every n>=2 fails (Slack=-n(n-1)/2<0). For q>=5, n=q fails with maxF=Catalan(q-2)>Slack=0; for q>=7, n=q-1 fails with maxF=2 C(2q-5,q-3)/(q-1), Slack=maxF-(q-1)^2 (q=5,6 Slack 0, maxF 5,14). For n=2 and every q>=4, B_q(2)=-floor((q-3)^2/4), Slack=-1+floor((q-3)^2/4)-floor((q-4)^2/4), maxF=q-3, so it fails.",
  ['def_phi_q','thm_m3_strict_band_gap_all_q_ge7','check_m3_boolean_verifier'],L+'/audit_m3_boolean/verify.py'),
 theorem('thm_m3_fixed_n_eventual_failure','Fixed-n asymptotics: the Boolean truncation-defect inequality fails eventually for every fixed n>=2',
  "For fixed n=m+1>=3 as q->infinity: Delta_q(n)=C_m q^{m+1}+D_m q^m+O(q^{m-1}), Slack_q(n)=C_m(m+1)q^m+O(q^{m-1}), max_k F_q^(k)(n)=E_m q^m+O(q^{m-1}) with C_m=m^m/((m+1)^{m+1}m!), D_m=(m^m/(2(m+1)^{m-1})-1)/m!, E_m=(m-1)^{m-1}/(m^m(m-1)!), hence Slack/maxF -> R_n=(n-1)^{2n-3}/(n^{n-1}(n-2)^{n-2})<1 and (BT) fails for all sufficiently large q. n=2 fails for all q>=4 exactly. Exact threshold q>(n-1)(n-2) observed for n=5..20 but open in general.",
  ['thm_m3_boolean_truncation_all_q','check_m3_boolean_verifier'],L+'/audit_m3_boolean/verify.py'),
 example('check_m5_boolean_verifier','Independent Boolean truncation-defect analytic verifier and q=17..200 table (m5)',
  "bash research/corrected-depth-4/audit_m5_boolean/run.sh (exact ints): checks large-n and middle-interval analytic equalities, q=4 exception, boundary failures, fixed-n asymptotic ratio >1, and exact table q=17..200 (19886 cells, certificate SHA eace6f39...).",
  ['def_phi_q'],L+'/audit_m5_boolean/run.sh'),
 theorem('thm_m5_boolean_large_n_interval','Independent proof of Boolean truncation-defect on large n and middle interval, plus fixed-n failure',
  "For all q>=5, n>=q+1, max(max_k F, M_noB)=Slack=0; q=4 fails all n>=5 (indeed all n>=2 by m3). For all q>=17 and ceil((q+2)/2)<=n<=q-2, maxF=Slack=F_q^(q-2) and M_noB is dominated. For each fixed n>=2 the asymptotic ratio maxF/Slack exceeds 1, so (BT) fails eventually. Exact table q=17..200 verified; no counterexample on the infinite ranges.",
  ['def_phi_q','check_m5_boolean_verifier'],L+'/audit_m5_boolean/run.sh'),
 example('check_m7_lean_boolean_archive','Lean 4 kernel-checked Boolean truncation-defect archive (m7)',
  "bash research/corrected-depth-4/audit_m7_lean_boolean/run_all.sh (exit 0): Lean build; large_n_equality/large_n_holds and middle_interval_equality/middle_interval_holds plus Bq_eq_Phi/Bq_mid/Slack_mid/maxF_mid depend only on [propext, Classical.choice, Quot.sound]; full_table_4_60 uses native_decide with reflection axiom; interval_8_16, boundary_5_60, q4_fails_2_65; exact Python verifier q<=80 and SHA sums pass.",
  ['def_phi_q','thm_m3_boolean_truncation_all_q'],L+'/audit_m7_lean_boolean/run_all.sh'),
 example('check_m8_support_farey_verifier','Exact verifier for q=8 support-{1,2} minima and 35/148 Farey resolutions (m8)',
  "bash research/corrected-depth-4/audit_m8_support_farey/scripts/verify.sh fast (and full CAD rerun): reproduces 148 open non-concentrated profiles and exact H(q,n); checks q8 LP duals (-29,-38,-44), q8 CAD queries M=120 Rmax=22,38,40, finite enumeration minima; q9 partial dual/CAD/assembly; 780 cell-wise exact duals; 23 full-alpha CAD records; 35 resolved (14 cellwise +22 CAD -1 overlap), 113 remaining. Coordinator also verified all 299 extended rows of m6 and errata.",
  ['def_W0','def_phi_q'],L+'/audit_m8_support_farey/scripts/verify.sh'),
 theorem('thm_m8_q8_support12_minima','Exact support-{1,2}, n=3 minima at q=8 and partial q=9',
  "For support-{1,2}, n=3, q=8 semigroups the exact minima of W_0 over all multiplicities and conductors are (-6,1,-3) for profiles (3,0^6),(2,1,0^5),(1,2,0^5), attained at <34,60,61> U [272,inf), <39,66,68> U [302,inf), <30,51,52> U [231,inf). Proof: LP duals (-29,-38,-44), exact CAD alpha<=1/3 queries with M=120 and Rmax=(22,38,40), exact finite enumeration m<=120. Authoritative full-universe counts (unfiltered C++, gcd not required because S contains [c,inf)): 6,342,410 / 20,688,842 / 21,901,143 at q=8 and 35,778,893 / 115,053,605 / 120,292,030 at q=9; coprime-filtered counts are a subset with the same minima. At q=9, exact minima 0 for (2,1,0^6) and -1 for (1,2,0^6) are proved; (3,0^6) is open.",
  ['def_W0','check_m8_support_farey_verifier'],L+'/audit_m8_support_farey/report.md'),
 theorem('thm_m8_farey_35_resolved','Non-concentrated Farey conjecture W_0-rho>=H(q,n): 35 of 148 open profiles proved, 113 open',
  "Of the 148 open non-concentrated exception profiles at q=7..12,n>=3, 35 are proved: 14 by exact all-cell type-window LP duals (780 Fraction duals, all lb>H-1), 22 by full-alpha exact 3D CAD lower bounds (all n=3 exceptions q=7..11 and 4 of 6 at q=12), with one overlap at q=9,n=3,p=(2,0,1,0^5). Remaining 113 explicitly listed; no counterexample found.",
  ['def_W0','def_phi_q','thm_m6_nonconc_farey_q456','check_m8_support_farey_verifier'],L+'/audit_m8_support_farey/report.md'),
]

def main():
    with open(LOCK,'a+') as lk:
        fcntl.flock(lk,fcntl.LOCK_EX)
        d=json.load(open(P)); nodes=d['nodes']; byid={n['id']:i for i,n in enumerate(nodes)}
        added=replaced=0
        for nn in NODES:
            if nn['id'] in byid: nodes[byid[nn['id']]]=nn; replaced+=1
            else: nodes.append(nn); added+=1
        fd,tmp=tempfile.mkstemp(dir='axiom-path',suffix='.tmp'); os.close(fd)
        with open(tmp,'w') as f: json.dump(d,f,indent=1,sort_keys=True)
        os.replace(tmp,P)
        print('axiom-path upsert: added=%d replaced=%d total_nodes=%d'%(added,replaced,len(nodes)))
if __name__=='__main__': main()
