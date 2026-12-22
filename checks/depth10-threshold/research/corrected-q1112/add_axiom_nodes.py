#!/usr/bin/env python3
"""Add the corrected-q1112 nodes to axiom-path/axiom-path.json (idempotent).
Re-reads the file, replaces nodes with the same id, appends new ones, and
updates superseded statements. Run from the repository root."""
import json, os, tempfile
P='axiom-path/axiom-path.json'
R='research/corrected-q1112'
M3='.ultramath/smxwy35aq/m3'
M5='.ultramath/smxwy35aq/m5/.ultramath/smxwy35aq/m5'
M6='.ultramath/smxwy35aq/m6'

NODES = [
 dict(id='check_m6_top_layer_allq_verifier', kind='example', status='checked',
      name='Exact verifier for the all-q top-layer theorem (q>=10)',
      statement=("Exact integer verifier "+M6+"/scripts/verify_top_layer_allq.py, run by the coordinator: "
                 "checks unimodality T_{j+1}-T_j=U_j((q-j-1)k-q)/(j+1), j0=q-ceil(q/k), hockey-stick, "
                 "finite base C(k+q-1,q-1)-M_q(k)>=RHS for q=10..17,k=2..50 and tail k>=51, Lemma B "
                 "C(k+M-2,k)>=max(2k^2+2k-2, k(2M-2)(k-1)+k^2-k+2) for M>=9, s-increment identities, "
                 "k=1 case, and reduction algebra/vertices. Output: ALL EXACT TOP-LAYER ALL-q CHECKS PASSED."),
      depends_on=['def_W0','def_phi_q'], refs=[], lean=M6+'/scripts/verify_top_layer_allq.py'),

 dict(id='thm_m6_top_layer_analytic_all_q_ge10', kind='theorem', status='proved',
      name='Analytic top-layer theorem for all q>=10: p_{q-1}>0 implies W_0>=B_q(n)',
      statement=("For every q>=10 and every numerical semigroup S of depth q with p_{q-1}=s>0 and n=sum p_j>=2: "
                 "W_0(S)-rho(S)>=LB(p)>=min(LB_2(k,s),LB_{q-2}(k,s))>=Phi_q(k+s)>=B_q(k+s), k=n-s. "
                 "Proof: top-layer transfer (all q>=4) and the universal band bound reduce to the linear profile "
                 "LB(p) with coefficients c_1=-s, c_2=-k-2s, c_j=-k(j-1)+s(q-j) (strictly decreasing); the "
                 "remaining scalar inequalities reduce via Pascal differences "
                 "C(k+s+q-2,q-2)+2-3k and C(k+s+q-2,q-2)+k-2 to s=1, then to "
                 "C(k+q-1,q-1)-M_q(k)>=max(2k^2+2k-2,k(q-3)(k-1)+k^2-k+2) with "
                 "M_q(k)=max_j(q-j)C(k+j-1,j), bounded by C(k+j0-1,k) (hockey-stick) and Lemma B; "
                 "finite q=10..17,k<=50 and k>=51 tail checked exactly. Extends "
                 "thm_d5_top_layer_analytic_Bq_q10_12 to all q>=10."),
      depends_on=['def_W0','def_phi_q','thm_top_layer_transfer','thm_general_profile_band_bound',
                  'check_m6_top_layer_allq_verifier'],
      refs=['Eliahou2018'], lean=M6+'/scripts/verify_top_layer_allq.py'),

 dict(id='check_m3_support12_boundary_certs', kind='example', status='checked',
      name='Exact rational dual certificates for 40 support-{1,2} boundary profiles (q=11,12)',
      statement=("Certificates "+M3+"/certs_support12_boundary.jsonl.gz: 2980 profile-cell records for the 40 "
                 "support-{1,2}, p_2>=1 profiles at (q,n)=(11,10),(11,11),(12,11),(12,12), 9+10+10+11 profiles "
                 "and 576+640+840+924 cases; min exact L_B = 451342/221, 230968799/83980, 1211449857/167960, "
                 "25295111/2261. Independently re-verified by coordinator code "+R+"/audit_m3_analytic.py "
                 "(own LP reconstruction, bad=0, exact coverage) and by member verifier "+M3+"/check_boundary.py."),
      depends_on=['def_W0','def_phi_q'], refs=[], lean=R+'/audit_m3_analytic.py'),

 dict(id='thm_m3_truncation_defect_residual_q1112', kind='theorem', status='proved',
      name='Truncation-defect bound for q=11,12 residual profiles (7<=n<=q)',
      statement=("Let q in {11,12}, S depth q with p_{q-1}=0, 7<=n<=q, T the conductor truncation. Assuming "
                 "W_0(T)>=B_{q-1}(n), one has W_0(S)>=B_q(n). Proof: G_q(S)=G_{q-1}(T)-F_q(n;lambda), "
                 "F_q(n;lambda)=int_0^1 F_q(n;lambda^theta)dtheta <= max Boolean F_q; Slack_q=Delta_q-Delta_{q-1}. "
                 "(a) n<=q-2: max_k F_q^(k)(n)=Slack_q exactly (1001,2002,3432 at q=11; 1638,3640,7072,11934 at q=12). "
                 "(b) n in {q-1,q}: F_q^(q-1)=0, F=F_q^(q-2)>0 (4862 at q=11, 16796 at q=12), other values <= M_neg "
                 "(-5148,-19448,-22100,-75582); with rho=mu_{q-2}+mu_{q-1}<=lambda_{q-2,3}, F_q<=M_neg(1-rho)+F rho; "
                 "rho<=rho_0=(n-2)/(n+q-4) if P_3<n, or rho<=max_{b3} Inc(b3)/B_r=(25/34,13/17,14/19,29/38) if P_3=n,p_3>=1; "
                 "both give <=Slack. (c) remaining support-{1,2},p_2>=1 profiles at n=q-1,q certified by "
                 "check_m3_support12_boundary_certs; concentrated by TCB. Verifier: "+R+"/audit_m3_analytic.py."),
      depends_on=['def_W0','def_phi_q','lem_general_truncation_identity','lem_band_hilbert_general',
                  'thm_general_profile_band_bound','check_m3_support12_boundary_certs'],
      refs=['Eliahou2018'], lean=R+'/audit_m3_analytic.py'),

 dict(id='check_coord_cellfree_q11_residual', kind='example', status='checked',
      name='Coordinator cell-free + cell-wise exact certificates for all q=11 residual profiles',
      statement=("Files "+R+"/certs/q11_n7..11.jsonl.gz: 91,762 records covering all 90,376 profiles p_1+...+p_9=n, "
                 "p_1>=1, n=7..11 (64-cell profile cases 5,784,064). One integer dual per profile certifies all "
                 "rho/m in [0,1) (cell-free windows); the support-{1,2} profiles with negative free bound get all 64 "
                 "cell duals. Independent verifier "+R+"/verify_certs.py reconstructs the model from definitions, "
                 "checks y<=0, A^T y<=c and L_B>-1: n=7..10 margins 21,16,9,0 at profiles (4,3,0^7),(4,4,0^6),"
                 "(4,5,0^5),(4,6,0^4); n=11 margin 0 at concentrated (11,0^8); all > -1. Output logs/verify_q11_all.txt."),
      depends_on=['def_W0','def_phi_q'], refs=[], lean=R+'/verify_certs.py'),

 dict(id='check_coord_cellfree_q12_n7_n8', kind='example', status='checked',
      name='Coordinator cell-free exact certificates for q=12, n=7,8',
      statement=("Files "+R+"/certs/q12_n7.jsonl.gz and q12_n8.jsonl.gz: 16,943 records covering all 16,445 "
                 "profiles (n=7: 5005, n=8: 11440; 84 cells; 1,381,380 profile-cell cases); min exact L_B=21 at "
                 "(4,3,0^8) for n=7 and 16 at (4,4,0^7) for n=8; independent verifier "+R+"/verify_certs.py; "
                 "logs/verify_q12_n7_8.txt."),
      depends_on=['def_W0','def_phi_q'], refs=[], lean=R+'/verify_certs.py'),

 dict(id='check_coord_q12_boundary_support12', kind='example', status='checked',
      name='Coordinator exact duals for q=12 support-{1,2} boundary profiles (n=11,12)',
      statement=("File "+R+"/certs/q12_boundary_support12.jsonl.gz: 1266 records (6 free + 1260 cell) covering the "
                 "21 support-{1,2},p_2>=1 profiles at q=12,n=11,12 (84 cells each; 1650 profile-cell cases); "
                 "verified by "+R+"/verify_boundary_support12.py (independent model): min L_B=44 at (5,6,0^8) "
                 "for n=11 and 25295111/2261 at (11,1,0^8) for n=12; logs/verify_q12_boundary_support12.txt."),
      depends_on=['def_W0','def_phi_q'], refs=[], lean=R+'/verify_boundary_support12.py'),

 dict(id='check_q1112_baseline_certs_n3_6', kind='example', status='checked',
      name='Baseline exact q=11,12 base certificates for 3<=n<=6',
      statement=("Existing files research/corrected-general-q10/m6_ext/out/base_q{11,12}_n{3,4,5,6}.jsonl.gz "
                 "(378,224 profile-cell records, non-concentrated profiles) verified by "
                 "research/corrected-general-q10/m6_ext/scripts/verify_gen_certs.py: min lb_B = 46/3,500/9,2127/22,"
                 "120994/715 (q=11 n=3..6) and 157/7,7471/99,45803/264,14077/65 (q=12 n=3..6); concentrated "
                 "profiles by thm_corrected_concentrated_band_bound."),
      depends_on=['def_W0','def_phi_q'], refs=[], lean='research/corrected-general-q10/m6_ext/scripts/verify_gen_certs.py'),

 dict(id='thm_q11_q12_corrected_general_profile_B11_B12', kind='theorem', status='proved',
      name='Depth eleven and twelve corrected general-profile bounds W_0>=B_11(n), W_0>=B_12(n) for all n and profiles',
      statement=("For every numerical semigroup S with q(S)=11 or 12 and every n=|P cap L|>=1: "
                 "W_0(S)>=B_q(n), where B_11(1..12)=(0,-16,-108,-447,-1410,-3932,-9912,-22752,-48458,-97040,"
                 "-184635,-352572) and B_12(1..12)=(0,-20,-144,-612,-2070,-5934,-15918,-38768,-87354,-184556,"
                 "-369270,-705288). Proof by cases: n=1,2; p_{q-1}>0 by thm_m6_top_layer_analytic_all_q_ge10 "
                 "(or thm_d5_top_layer_analytic_Bq_q10_12); p_{q-1}=0 concentrated by TCB; 3<=n<=6 by "
                 "check_q1112_baseline_certs_n3_6; 7<=n<=q by thm_m3_truncation_defect_residual_q1112 "
                 "(independently confirmed by check_coord_cellfree_q11_residual, check_coord_cellfree_q12_n7_n8 "
                 "and check_coord_q12_boundary_support12); n>=q+1 by Corollary 4.4 and lem_Bq_equals_Phi_criterion. "
                 "All exact checkers: bash research/corrected-q1112/verify.sh."),
      depends_on=['def_W0','def_phi_q','thm_m3_truncation_defect_residual_q1112',
                  'thm_m6_top_layer_analytic_all_q_ge10','check_q1112_baseline_certs_n3_6',
                  'check_coord_cellfree_q11_residual','check_coord_cellfree_q12_n7_n8',
                  'check_coord_q12_boundary_support12','thm_corrected_concentrated_band_bound',
                  'cor_general_profiles_large_n_p0','prop_general_profiles_n2_allq','lem_Bq_equals_Phi_criterion'],
      refs=['Eliahou2018','EliahouFromentin2019'], lean=R+'/exact_checks.py'),

 dict(id='refute_support12_W0_nonneg', kind='example', status='refuted',
      name='Refutation of support-{1,2}, p_2>=1 => W_0>=0 (q=7, m=14)',
      statement=("S=<14,36,37> U [98,inf) has m=14,c=98,q=7,rho=0,n=3, profile (1,2,0,0,0,0), |L|=23, p_7=4, "
                 "d_7=10, W_0=3*23-7*10=-1<0 and W=63>0. Refutes the conjecture W_0>=0 for support-{1,2}, p_2>=1; "
                 "does not refute W_0>=B_q(n) (B_7(3)=-24) or Wilf. Family: S_{b,m}=<m,2m+m/2+4^{t-1}:1<=t<=b> U "
                 "[7m,inf), m=2(3*4^{b-1}+1), has q=7, n=b+1, p_2=b, W_0=-C(b+1,3)<0 (b=2,3,4: m=26,98,386). "
                 "Exact verifier: "+R+"/verify_support12_refutation.py."),
      depends_on=['def_W0'], refs=['Eliahou2018'], lean=R+'/verify_support12_refutation.py'),

 dict(id='thm_coord_completion_boundary_2q12', kind='theorem', status='proved',
      name='Independent completion boundary check: |L|<=2q+12, q>=12 implies W>=0',
      statement=("Every numerical semigroup with q>=12 and |L|<=2q+12 satisfies W>=0. For 13<=q<=25 prior sparse "
                 "range |L|<=3q-1 covers it; q=12 and q=26,27 are exhaustive partition checks (1303/25743/30913 "
                 "partitions) using B3 admissibility and the necessary Eliahou e<m/3; q>=28: 19 extremal shapes "
                 "with P_t>=11; all margins positive except (q-2,2^3,1^8),m=21,q>=121, where D=11 gives "
                 "e=21-D=10>=21/3 and Eliahou 2020 Theorem 1 gives W>=0. Exact verifier: "
                 +R+"/verify_completion_2q12.py."),
      depends_on=['def_completion_inequality','thm_wilf_sparse_q_le_25_L_le_3q_minus_1',
                  'thm_completion_sparse_qge12_L_le_2q_plus_11'],
      refs=['Eliahou2020','KliemStump2022'], lean=R+'/verify_completion_2q12.py'),

 dict(id='lem_m5_residue_doubling', kind='lemma', status='proved',
      name='Residue-doubling / involution lemma for deficit partitions',
      statement=("If the deficit partition lambda has unique maximum L=q-1-u at residue i_0, D_max=max(lambda\\{L}), "
                 "2D_max<q-1 and q-1>D_max+2u+3, then every decomposition w_i+w_j=w_r uses i_0. If 2i_0!=0 mod m, "
                 "Apéry minimality 2w_{i_0}>=w_{2i_0 mod m} contradicts k_{i_0}<=u+1 and k_r>=q-1-D_max; if "
                 "2i_0=0 mod m, the involution x->x+i_0 pairs residues and D<=m/2-1, giving W>=mC/2+2q+C>0 for "
                 "|L|=2q+C. Source: "+M5+"/proof.md Lemma 1; verifier verify_completion_q26.py."),
      depends_on=['def_W0'], refs=['KliemStump2022'], lean=M5+'/verify_completion_q26.py'),

 dict(id='thm_m5_completion_sparse_qge26_L_le_2q_plus_25', kind='theorem', status='proved',
      name='Completion inequality for q>=26 and |L|<=2q+25 (and all C=12..25)',
      statement=("Every numerical semigroup with q>=26 and |L|<=2q+25 satisfies W=|P||L|-c>=0 (equivalently the "
                 "completion inequality). More generally for every C in [12,25], q>=26 and |L|<=2q+C imply W>=0. "
                 "Proof: prior Theorem 1 for C<=11; deficit partition lambda of Delta=q+C, D<=min(P_any,P_pos+m-1-h); "
                 "P_t<=10 gives W>=10C>0; P_t>=11 classified by Lemma 2 (lambda_2>=t/2 or lambda=(q-1-u,mu)); "
                 "analytic regime q>=2C+4 via residue-doubling, finite q=26..2C+3 by exact enumeration "
                 "(PartA 1094, PartB 185702, bad=0); full partition check C=12..16 (2176, bad=0). "
                 "Boundary C=12 residual shape (q-2,2^3,1^8) is empty by lem_m5_residue_doubling since m=21 is odd. "
                 "Verifier: "+M5+"/verify_completion_q26.py; coordinator run log "
                 +R+"/logs/verify_m5_completion_q26.txt."),
      depends_on=['def_completion_inequality','thm_completion_sparse_qge12_L_le_2q_plus_11',
                  'lem_m5_residue_doubling','check_m5_completion_q26_verifier'],
      refs=['KliemStump2022','Eliahou2020'], lean=M5+'/verify_completion_q26.py'),

 dict(id='thm_m5_small_depth_frontier_Lmax', kind='theorem', status='proved',
      name='Small-depth sparse frontier L_max(q) for 4<=q<=25',
      statement=("Every numerical semigroup with 4<=q<=25 and |L|<=L_max(q)=2q+C_q satisfies W>=0, where "
                 "C_q=(4,4,7,7,11,10,15,13,17,16,19,19,20,21,22,23,24,25,25,25,25,25) for q=4..25, i.e. "
                 "L_max(q)=(12,14,19,21,27,28,35,35,41,42,47,49,52,55,58,61,64,67,69,71,73,75). Improves "
                 "|L|<=3q-1 for every q in {4,6,7,...,25} (equal at q=5) and closes q=12,|L|=36. Exact verifier: "
                 +M5+"/verify_completion_q26.py (small-depth frontier segment table)."),
      depends_on=['def_completion_inequality','thm_wilf_sparse_q_le_25_L_le_3q_minus_1',
                  'check_m5_completion_q26_verifier'],
      refs=['KliemStump2022'], lean=M5+'/verify_completion_q26.py'),

 dict(id='check_m5_completion_q26_verifier', kind='example', status='checked',
      name='Exact verifier for the m5 extended completion range and small-depth frontier',
      statement=("Running "+M5+"/verify_completion_q26.py passes: 208 Kunz vectors, boundary C=12 shape stats, "
                 "8056 analytic candidate shapes, finite range PartA=1094 PartB=185702 bad=0, full partition check "
                 "C=12..16 (2176, bad=0), small-depth frontier C_q table q=4..25. Coordinator run output saved in "
                 +R+"/logs/verify_m5_completion_q26.txt."),
      depends_on=['def_W0','def_completion_inequality'], refs=[], lean=M5+'/verify_completion_q26.py'),
]

def main():
    data=json.load(open(P))
    nodes=data['nodes']; idx={n['id']:i for i,n in enumerate(nodes) if isinstance(n,dict)}
    for nd in NODES:
        if nd['id'] in idx:
            nodes[idx[nd['id']]]=nd
        else:
            idx[nd['id']]=len(nodes); nodes.append(nd)
    # update superseded statements/status
    for n in nodes:
        if n.get('id')=='conj_d7_support12_p2_nonneg':
            n['status']='refuted'
            n['statement']=("REFUTED by refute_support12_W0_nonneg: S=<14,36,37> U [98,inf) has q=7, "
                            "p=(1,2,0,0,0,0), W_0=-1<0 (W=63>0); family S_{b,m} gives W_0=-C(b+1,3). "
                            "Original statement: if support is {1,2} and p_2>=1, then W_0(S)>=0 for all q>=4 "
                            "(evidence: 663 enumerated examples, 9012 random m<=208; 48/51 q=9 cells realized).")
            n['depends_on']=sorted(set(n.get('depends_on',[])+['refute_support12_W0_nonneg']))
        if n.get('id')=='thm_d5_top_layer_analytic_Bq_q10_12':
            if 'extended to all q>=10 by thm_m6_top_layer_analytic_all_q_ge10' not in n['statement']:
                n['statement']+=' Extended to all q>=10 by thm_m6_top_layer_analytic_all_q_ge10.'
        if n.get('id')=='thm_completion_sparse_qge12_L_le_2q_plus_11':
            if 'Extended by thm_m5_completion_sparse_qge26_L_le_2q_plus_25' not in n['statement']:
                n['statement']+=' Extended by thm_m5_completion_sparse_qge26_L_le_2q_plus_25 and thm_m5_small_depth_frontier_Lmax.'
    tmp=P+'.tmp'
    json.dump(data,open(tmp,'w'),indent=1,ensure_ascii=False)
    os.replace(tmp,P)
    print('updated nodes; total',len(nodes))

if __name__=='__main__':
    main()
