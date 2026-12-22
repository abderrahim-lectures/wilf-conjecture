#!/usr/bin/env python3
"""Append the closest-key-lemmas nodes to axiom-path/axiom-path.json
without touching existing nodes (the file is edited concurrently)."""
import json, os, tempfile

P = 'axiom-path/axiom-path.json'
data = json.load(open(P))
nodes = data['nodes']
ids = {n['id'] for n in nodes}

new_nodes = [
 {
  "id": "thm_general_profile_band_bound",
  "kind": "theorem",
  "name": "General-profile profile-corrected band bound",
  "statement": "For every numerical semigroup S of depth q>=4 and n=|P cap L|>=1: W_0(S)-rho(S)+n L_p(S) >= B_q(n):=min_{1<=k<=q}(q-k)(n^2-C(n+k-1,k)), where L_p=sum_{j=1}^{q-1}(j-1)p_j. Proof: exact general-profile beta identity, condensed Macaulay bands (normalized lambda_{r,w}=h_r^{(w)}/B_r monotone in w and r), threshold integration to Boolean suffix arrays t_2>...>t_k>=1, and the hockey-stick evaluation F(boolean)>=(q-k)(n^2-C(n+k-1,k)). Independent proofs by members m6 and m4/m2; exact enumeration 24,741 semigroups m<=7 in research/closest-key-lemmas/verify_analytic.py.",
  "status": "proved",
  "depends_on": ["def_W0", "def_phi_q", "lem_general_profile_identity", "lem_band_hilbert_general"],
  "refs": ["Eliahou2018"],
  "lean": "research/closest-key-lemmas/verify_analytic.py:check_band_enum"
 },
 {
  "id": "lem_Bq_equals_Phi_criterion",
  "kind": "lemma",
  "name": "Criterion B_q(n)=Phi_q(n)",
  "statement": "For q>=4, n>=1, B_q(n)=min_{1<=k<=q}(q-k)(n^2-C(n+k-1,k)) equals Phi_q(n)=n^2-C(n+q-2,q-1) iff q in {4,5,6} or n=1 or n>=q; for q>=7 and 2<=n<=q-1 the k=q-2 term is strictly below Phi_q(n). Checked exactly for q<=30,n<=40 and proved by the binomial differences in results/closest-key-lemmas.md Lemma 1.2.",
  "status": "proved",
  "depends_on": ["def_phi_q"],
  "refs": [],
  "lean": "research/closest-key-lemmas/verify_analytic.py:check_criterion"
 },
 {
  "id": "thm_general_profile_Cq_bound",
  "kind": "theorem",
  "name": "Universal profile-free corrected bound C_q(n)",
  "statement": "For every numerical semigroup S of depth q>=4 and every profile, W_0(S) >= C_q(n):=n^2-C(n+q-1,q-1). Proof by member m4 (accepted): profile band bound (9) gives W_0-rho>=B_q(n)-nL_p; for p_{q-1}=0 L_p<=(q-3)(n-1) and the binomial lemma D_k(q,n)>=0 gives C_q(n); p_{q-1}>0 reduces by top-layer transfer; q=4 from the depth-4 all-profile theorem. Exact verifier research/closest-key-lemmas/m4/verify_bound.py passes.",
  "status": "proved",
  "depends_on": ["thm_general_profile_band_bound", "thm_top_layer_transfer", "thm_general_q4"],
  "refs": [],
  "lean": "research/closest-key-lemmas/m4/verify_bound.py:check_key_lemma"
 },
 {
  "id": "thm_general_profile_Rq_bound",
  "kind": "theorem",
  "name": "Refined profile-free all-profile band bound R_q(n)",
  "statement": "For every numerical semigroup S of depth q>=4 and every profile, W_0(S)-rho(S) >= R_q(n):=min_{3<=k<=q}(q-k)(n-C(n+k-1,k)). Proof by member m2 (accepted): threshold integration with the row-two Macaulay cap lambda_{2,w}<=P_w(P_w-1)/(n(n-1)), summation by parts, separable concavity in (P_1,...,P_{q-2}), step-profile minimum, and k=2 dominance. Certificates/verifier: research/closest-key-lemmas/m2/profile_band_refined.md and verify_profile_band_bound.py (all exact checks pass).",
  "status": "proved",
  "depends_on": ["def_W0", "def_phi_q", "lem_general_profile_identity", "lem_band_hilbert_general"],
  "refs": ["Eliahou2018"],
  "lean": "research/closest-key-lemmas/m2/verify_profile_band_bound.py:main"
 },
 {
  "id": "thm_bacher_asymptotic_sharpness_Bq",
  "kind": "theorem",
  "name": "Asymptotic sharpness of B_q(n) and Phi_q failure in the Bacher family",
  "statement": "For Bacher concentrated semigroups b=h, a=h+k, q=h+k-1, n/h->alpha, r=1+alpha: E0/s_h->-(k-1)r/alpha, B_q/s_h->-(r^k/alpha) max_{s>=1} s r^{-s}, E0/B_q->L(alpha,k)=((k-1)/s*) r^{s*-k+1}, s*=floor(1/alpha)+1; L<=1 with equality iff k=ceil(1/alpha)+1. Hence E0/B_q->1 along explicit families (no c<1 improvement) and E0/Phi_q->(k-1)r^{2-k}>1 for 0<alpha<1; q=4 equality E0(3,5/3,n)=-C(n,3). Proof by member m2 (accepted) with rigorous truncation/tail bound; minor rate erratum noted in results/closest-key-lemmas.md. Verifier research/closest-key-lemmas/m2/verify_bacher_asymptotics.py passes.",
  "status": "proved",
  "depends_on": ["thm_corrected_concentrated_band_bound"],
  "refs": ["Bacher2026"],
  "lean": "research/closest-key-lemmas/m2/verify_bacher_asymptotics.py:main"
 },
 {
  "id": "thm_depth9_general_profile_B9",
  "kind": "theorem",
  "name": "Depth-nine corrected general-profile bound W_0>=B_9(n) for n<=8",
  "statement": "For every numerical semigroup S with q(S)=9 and 1<=n=|P cap L|<=8, W_0(S)>=B_9(n), with (B_9(1..8))=(0,-9,-57,-208,-610,-1512,-3334,-6736). Proof: n=1,2 base; for 3<=n<=8 and p_8>0 top-layer transfer to p_8=0 using the certified margins mu(n) (only (n,p_8)=(8,1) needs margin 13, supplied by mu(7)=147); p_8=0, 3<=n<=8 certified by 150,656 exact rational duals over 3,424 profiles x 44 rho/m Farey cells (min certified slack >0; see check_q9_B9_certificates).",
  "status": "proved",
  "depends_on": ["def_W0", "def_phi_q", "lem_general_profile_identity", "lem_band_hilbert_general", "thm_top_layer_transfer", "prop_general_profiles_n2_allq", "cor_general_profiles_large_n_p0"],
  "refs": ["Eliahou2018", "EliahouFromentin2019"],
  "lean": "research/closest-key-lemmas/audit_q9_parallel.py"
 },
 {
  "id": "check_q9_B9_certificates",
  "kind": "example",
  "name": "Exact depth-nine B_9 certificate audit",
  "statement": "research/closest-key-lemmas/audit_q9_parallel.py and audit_q9_cross.py reconstruct the q=9 type/level/Macaulay relaxation from the definitions (two independent builders), check coverage of all 3,424 profiles with p_8=0, n=3..8 and all 44 rho/m cells (150,656 cases), verify every rational dual y<=0 and A^T y<=c, and verify L_Phi+(Phi_9-B_9)>-1 and the exact top-layer margin inequality (1.11). Reproduction: ...",
  "status": "checked",
  "depends_on": ["thm_depth9_general_profile_B9"],
  "refs": [],
  "lean": "research/closest-key-lemmas/audit_q9_parallel.py"
 },
 {
  "id": "thm_Bq_sharpness_concentrated",
  "kind": "theorem",
  "name": "Sharpness and nonattainment of the concentrated B_q(n) bound",
  "statement": "For concentrated S of depth q>=4 and n>=2, W_0-rho>=B_q(n) is attained iff B_q(n)=Phi_q(n) (i.e. q<=6 or n>=q), by the shifted family of Theorem 5 of results/wilf-proof.md; for q>=7 and 2<=n<=q-1 equality is impossible (all minimizing Boolean arrays have k>=q-1, while equality would force pair sums at level q-k+2>=4 in contradiction with B subset I_1 having pair sums only in I_2 union I_3), so W_0-rho>=B_q(n)+1. At q=7,8,9 the strong Phi_q bound holds and is sharp, so the sharp constant there is Phi_q(n)>B_q(n).",
  "status": "proved",
  "depends_on": ["thm_corrected_concentrated_band_bound", "thm_depth8_all_profiles_m1", "thm_general_profiles_q6", "thm_general_profiles_q7_proved_ranges", "thm_q9_concentrated_strong_smxw5r45s"],
  "refs": ["Eliahou2018"],
  "lean": "research/closest-key-lemmas/verify_analytic.py:check_suffix_nonattainment"
 },
 {
  "id": "prop_min_strong_failure_rho_zero",
  "kind": "proposition",
  "name": "Literal minimal strong-failure rho is 0",
  "statement": "The strong concentrated form W_0-rho>=Phi_q(n) fails at rho=0: the Bacher semigroups at (q,n)=(18,10) and (78,5) have rho=0, W_0=-3142150<-3124450=Phi_18(10) and W_0=-1667445<-1663715=Phi_78(5). Since rho>=0 always, the literal minimal failure rho is 0. Restricted to strong-only failures (W_0>=Phi_q(n)>W_0-rho), the smallest known rho is 278 at (q,n)=(20,3), S=<339,379,380> U [6502,inf); global minimality in that restricted sense remains open.",
  "status": "proved",
  "depends_on": ["ex_concentrated_phi_q18_n10_bacher", "ex_concentrated_phi_q78_n5_bacher", "ex_strong_phi_q20_n3_coordinator"],
  "refs": ["Bacher2026"],
  "lean": "research/closest-key-lemmas/verify_analytic.py:check_witnesses"
 },
 {
  "id": "prop_completion_pq1_cases",
  "kind": "proposition",
  "name": "Completion inequality for p_q=1 in two ranges",
  "statement": "The completion inequality |L|W_0>=(|L|-q)(n|L|-c) (equivalently W>=0 when n|L|<c) holds for every numerical semigroup with p_q=1 in the cases (a) n=5 (Eliahou |P|>=m/3 gives m<=18<=19, Kliem-Stump) and (b) q<=11 (W<0 forces |L|<3q by Eliahou, and the sparse exact ranges cover |L|<=3q-1 for q=4..11). The general completion inequality for n>=5 remains open and is equivalent to Wilf's conjecture.",
  "status": "proved",
  "depends_on": ["def_completion_inequality", "m8_miss_general_concentrated_completion", "thm_m5_wilf_L_le_17"],
  "refs": ["Eliahou2020", "KliemStump2022", "Svoray2026"],
  "lean": ""
 }
]

added = []
for nd in new_nodes:
    if nd['id'] in ids:
        # update in place if same id? leave existing untouched to avoid concurrent clobber
        continue
    nodes.append(nd); ids.add(nd['id']); added.append(nd['id'])

# write atomically
fd, tmp = tempfile.mkstemp(dir=os.path.dirname(P))
os.close(fd)
with open(tmp, 'w') as f:
    json.dump(data, f, indent=1, ensure_ascii=False)
    f.write('\n')
os.replace(tmp, P)
print('added', len(added), added)
