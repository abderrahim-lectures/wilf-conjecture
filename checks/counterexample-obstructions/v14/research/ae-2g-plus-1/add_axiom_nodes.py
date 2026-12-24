#!/usr/bin/env python3
"""Add/replace the ae-2g-plus-1 package nodes in axiom-path/axiom-path.json.

Idempotent by node id under an exclusive flock; atomic replace.  Run from
anywhere:
    python3 research/ae-2g-plus-1/add_axiom_nodes.py
"""
import fcntl, json, os, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PATH = ROOT.joinpath("axiom-path", "axiom-path.json")

NEW = [
 dict(id="lem_ae2g_class_identities", kind="lemma", status="proved",
      name="Series identities and boundary classification for a_e=2g+1",
      statement=(
        "Let S be a nontrivial numerical semigroup with a_e=2g(S)+1. Then: "
        "(1) F(S)=a_e-m=2g+1-m, c=2g+2-m, ell=|L|=g-m+2, c=2ell+m-2, q=ceil(c/m), rho=qm-c=qm-2ell-m+2, "
        "q=1+ceil((2ell-2)/m), 0<=rho<=m-2 for q>=2; "
        "(2) W=(e-2)ell-m+2 and the duality defect is c-2ell=m-2; "
        "(3) W0=(n-2)ell-m+2+q p_q = W-p_q(ell-q); "
        "(4) a_e=2m is impossible (2m=m+m is decomposable; also parity 2g+1 odd vs 2m even); "
        "a_e<2m iff a_e=2m-1 iff S={0} union [m,infinity)=<m,m+1,...,2m-1>, then g=m-1,e=m,F=m-1,c=m,q=1,rho=0,ell=1,n=0,p_1=m,d_1=0,W0=W=0; "
        "for q>=2, I_q=[c,c+m) subset S, d_q=m-p_q, n+p_q=e. "
        "Proved from S6 Prop 2.3, Remark 2.5, Cor 2.6 and the L/S' symmetric count (m1, m2, coordinator)."),
      depends_on=["prop_s6_symmetric_bijection","thm_s6_ae_2g_plus_1_wilf","def_W0"],
      refs=["HellusHublRechenauer2026"],
      lean="research/ae-2g-plus-1/verify_ae2g.py"),
 dict(id="thm_ae2g_w0_nonnegative", kind="theorem", status="proved",
      name="W_0>=0 on the whole class a_e=2g+1 (and W_0>=1 for n>=3)",
      statement=(
        "For every numerical semigroup S with a_e=2g+1 (including N), W0(S)>=0. More precisely: W0=0 if S=N, or m=2, or q=1; "
        "if m>=3 and n=1 then W0=m-2>=1; if n>=3 then W0>=1 (q>=4 gives >=8; q=3 gives >=2; q=2 case split gives >=1); "
        "if n=2 then W0>=0 by the all-depth n=2 theorem (Appendix A self-contained chain/pairing proof, matching thm_n2_W0_nonneg_general_m2). "
        "Consequence: a_e=2g+1 semigroups have no W0-negative near-misses and satisfy the completion inequality p_q(ell-q)>=-W0 trivially (indeed W>=0 by S6 Theorem 4.1). "
        "Proved by m2 (repaired E<=3 branch) using W0=(n-2)ell+q p_q-m+2 and S6 Remark 4.2 applied to the symmetric partner S'."),
      depends_on=["lem_ae2g_class_identities","thm_n2_W0_nonneg_general_m2","lem_s6_universal_genus_bound"],
      refs=["HellusHublRechenauer2026"],
      lean=".ultramath/smy1nr3ar/m2/REPORT.md"),
 dict(id="lem_ae2g_sym_partner_invariants", kind="lemma", status="proved",
      name="Exact transfer formulas S -> S'=S\\{a_e} on a_e=2g+1",
      statement=(
        "Let S be in the class a_e=2g+1 with e>=2, m, ell,n,p_q,d_q,q,rho,W0,W and S'=S\\{a_e}. Then S' is symmetric with "
        "m'=m, F'=a_e=2g+1, g'=g+1, c'=c+m, q'=q+1, rho'=rho, ell'=ell+m-1. "
        "Let eps=1 if m=2 else 0. Then e'=2 if m=2 and e'=e-1 if m>=3; P'={2,a_e+2} if m=2 and P'=P\\{a_e} if m>=3; "
        "n'=e-1, p'_{q'}=eps, d'_{q'}=m-eps. Moreover W0'=(e-3)(g+1)=W' for m>=3 and W0'=W'=0 for m=2. "
        "Exact increments: Delta ell=m-1, Delta q=+1, Delta rho=0, Delta n=p_q-1, Delta d=p_q-eps, "
        "Delta W0=(p_q-1)ell+(e-1)(m-1)-m-q p_q+(q+1)eps, "
        "Delta W=(e-1)(m-1)-m-ell for m>=3 and 0 for m=2. "
        "Hypotheses: all nontrivial class semigroups (both a_e<2m and a_e>2m); e=2 iff m=2."),
      depends_on=["prop_s6_symmetric_bijection","lem_ae2g_class_identities","def_W0"],
      refs=["HellusHublRechenauer2026"],
      lean="research/ae-2g-plus-1/verify_ae2g.py"),
 dict(id="lem_ae2g_T_invariants", kind="lemma", status="proved",
      name="Exact transfer formulas S -> T=S union {F(S)} on a_e=2g+1",
      statement=(
        "Let S be nontrivial in the class a_e=2g+1. Case a_e>2m: T=S union {F(S)} has m_T=m, "
        "s_+=min(S cap (m,infinity))=min(a_2,2m), delta=s_+-m in [1,m], c_T=c-delta, "
        "q_T=q-eps_q, rho_T=rho+delta-m eps_q where eps_q=1 iff rho+delta>=m; ell_T=ell+1-delta; e_T=e and P(T)=(P\\{a_e}) union {a_e-m} (Lemma 5.2); "
        "let r_T=|P cap [c_T,c)| (old primitive generators in the strip; c-1=F(S) is not a primitive); then "
        "p_T=p_q+r_T, d_T=d_q-r_T, n_T=n-r_T (top index q_T), e(T)=e; "
        "W(T)-W=e-(e-1)delta; W0(T)-W0=n(1-delta)+r_T(q_T-ell_T)+eps_q d_q+delta-m eps_q. "
        "Case a_e<2m: exactly a_e=2m-1 and S={0} union [m,infinity); T={0} union [m-1,infinity) has m_T=m-1, e_T=m-1, c_T=m-1, "
        "F_T=m-2, g_T=m-2, q_T=1, rho_T=0, ell_T=1,n_T=0,p_T=m-1,d_T=0,W0_T=W_T=0 for m>=3, and T=N for m=2 (W=0). "
        "a_e=2m never occurs. Also in the a_e>2m case D={a_e-2m} union {a_e-a_i:2<=i<=e-1} is exactly PF(T) of size e-1 and is distinguished."),
      depends_on=["lem_ae2g_class_identities","thm_s6_closing_largest_gap_wilf","lem_s6_universal_genus_bound"],
      refs=["HellusHublRechenauer2026"],
      lean="research/ae-2g-plus-1/verify_ae2g.py"),
 dict(id="lem_ae2g_kunz_characterization", kind="lemma", status="proved",
      name="Exact Kunz characterization and S'/T image laws for a_e=2g+1",
      statement=(
        "For m>=2 and a valid Kunz vector x=(x_1,...,x_{m-1}), w_i=i+m x_i, g=sum x_i, S satisfies a_e=2g+1 iff "
        "(C1) a:=max_i w_i=2g+1 at a unique residue r, and (C2) w_i+w_j=a+m for all i!=0,r with i+j==r mod m "
        "(K1: x_i+x_j=x_r+1 if i+j=r<m, x_i+x_j=x_r if i+j=r+m>m). Then q(S)=x_r, rho=m-1-r, "
        "S' has Kunz vector x'_r=x_r+1, x'_i=x_i (i!=r), and for q>=2 T=S union {F(S)} has x^T_r=x_r-1 (decreasing x_r by 1), "
        "x^T_i=x_i (i!=r), with P(T)=(P(S)\\{a_e}) union {F(S)}; boundary q=1 is the interval semigroup. "
        "Proof m2 Theorem K/S/T; exact iff verified on 14,016 Kunz vectors (m<=7, x_i<=6) and 59,726 paired class vectors."),
      depends_on=["lem_ae2g_class_identities","lem_ae2g_sym_partner_invariants","lem_ae2g_T_invariants"],
      refs=["HellusHublRechenauer2026"],
      lean=".ultramath/smy1nr3ar/m2/verify.py"),
 dict(id="thm_ae2g_family_two_gen", kind="theorem", status="proved",
      name="Two-generated symmetric-partner family in a_e=2g+1",
      statement=(
        "Let m>=2, b>m, gcd(m,b)=1, F'=mb-m-b, S'=<m,b>, S=S' union {F'}=<m,b,F'>. Then S has a_e=2g+1, "
        "g=((m-1)b-m-1)/2, c=(m-1)b-2m+1, ell=(m-1)(b-3)/2. Write b=km+a (1<=a<=m-1); then q=k(m-1)+a-2, rho=a-1, "
        "Ap(S,m)={0,b,2b,...,(m-2)b,F'}. For m>=4: P(S)={m,b,F'}, e=3,n=2,p_q=1,d_q=m-1, profile p_1=p_{j_b}=p_q=1 with "
        "j_b=k if 2a<=m and k+1 if 2a>m, W0=(m-1)(k-1)+(a-1)>=0, W=W0+ell-q, W0=0 iff b=m+1. For m=2, S=<2,b-2> and W0=W=0. "
        "Top-heavy alpha_q=1 iff b<=2m-1 (m>=4). a_e<2m only (m,b)=(2,5),(3,4) plus trivial (2,3); a_e>2m otherwise. "
        "Proved m5 Theorem 3.1; checked 1,107 coprime pairs."),
      depends_on=["prop_s6_symmetric_bijection","lem_ae2g_class_identities"],
      refs=["HellusHublRechenauer2026"],
      lean=".ultramath/smy1nr3ar/m5/verify_all.py"),
 dict(id="thm_ae2g_families_outside_class", kind="theorem", status="proved",
      name="Exact invariants of MEMORY near-miss/depth4/depth5/sparse families and their class obstruction",
      statement=(
        "Exact family theorems (m5): (a) <m,m+2,m+3> union [3m+2,inf) for m>=10 has c=3m+2,q=4,rho=m-2,ell=11,n=3,d_4=9,e=m-6,g=3m-9, "
        "W0=m-5,W0-rho=-3,W=8m-68, a_e=4m+1=2g+1-2(m-9); outside class for m>=10 and class exactly at m=9 (S_9=<9,11,12> union[29,inf), g=18,W0=8,W=15). "
        "(b) <m,(3m-5)/2,(3m-3)/2> union [5m-5,inf) for odd m>=19 has c=5m-5,q=5,rho=5,ell=23,n=3,d_5=15,e=m-12,g=5m-28,W0=-1,W=18m-271, "
        "completion margin positive, and a_e<=6m-6<10m-55=2g+1 (outside class). "
        "(c) tail-filled dilation of S_0=<147,253,255,262,265> union[648,inf): m=147k,c=648k,q=5,rho=87k,ell=27,n=5,d_5=34,e=147k-29, "
        "W0=87k-35,W=3321k-783, a_e=795k-1<2g+1=1296k-53 (outside class for all k>=1). "
        "(d) paper equality family <m> union[4m-z,inf) intersects the class only at m=2,z=0 (<2,9>); <m> union[4m,inf) m>=3 is outside. "
        "All named MEMORY/Bacher near-misses have 2ell != c-m+2 and/or defect c-2ell != m-2, hence lie outside the class."),
      depends_on=["lem_ae2g_class_identities"],
      refs=["HellusHublRechenauer2026"],
      lean=".ultramath/smy1nr3ar/m5/verify_all.py"),
 dict(id="check_ae2g_exhaustive_verifier", kind="example", status="checked",
      name="Exact verifier: source locators, genus<=18 enumeration, all class identities/transfers",
      statement=(
        "research/ae-2g-plus-1/verify_ae2g.py (audit_exact_only.py: 0 float/complex/true-division/banned-import violations): "
        "22/22 source locators verbatim; independent Kunz vs semigroup-tree enumeration coincide through genus 12 (1413 incl N); "
        "exhaustive genus<=18: 33,281 proper semigroups, 921 class (903 a_e>2m, 18 a_e<2m, 0 a_e=2m), "
        "Lemma 2.1 checked on all 33,281, Prop 2.2 equivalence on all 33,281, Prop 2.3 equivalence on all genus<=12 and class partners all genus<=18; "
        "all class identities and S' and T transfer formulas checked on all 921 class, plus 79+58+200+476 boundary/source/two-gen family instances "
        "(814 class instances total); Lemma 5.2 P(T), Thm 5.3 W(T)>=0, D=PF(T) distinguished and Lemma 5.1 bound checked on all 903 a_e>2m cases "
        "(and family cases); all W0,W,W(T) nonnegative; min W0=0, min W0-rho=0; 27 named family rows (25 exact semigroups + 2 huge Bacher recorded rows) "
        "tested; certificate SHA recorded in research/ae-2g-plus-1/certificates/certificate.json and class records SHA-256 63dbfe46219983d0ff86c33b36314bde8fca7532977a6ad8149da69cf6ce7845."),
      depends_on=["lem_ae2g_class_identities","thm_ae2g_w0_nonnegative","lem_ae2g_sym_partner_invariants","lem_ae2g_T_invariants"],
      refs=[],
      lean="research/ae-2g-plus-1/verify_ae2g.py"),
 dict(id="wall_ae2g_open_nodes_and_duality_defect", kind="example", status="checked",
      name="Exact wall: class identity defect=m-2, residual cells and open axiom nodes",
      statement=(
        "Scan of axiom-path/axiom-path.json records 26 open + 1 missing nodes, including m8_miss_general_concentrated_completion, "
        "cand_d7_W0_ge_minus_pq, conj_stg_open_d_le_2ell_plus_c1, open_tb9_q5_L38_residual, open_tb9_m37_q10_residual, open_tb7_k9_p4zero_residual, open_tb9_K11_residual. "
        "Class identities c-2ell=m-2 and 2ell=c-m+2 hold on every class semigroup. Exact parameter ranges for class intersection with residual cells: "
        "q=5,|L|=38 requires m in {19,20,21,22,23,24}; q=4,|L|=30 requires m in {20,...,28}; q=6,|L|=35 requires m in {14,15,16}. "
        "Exact wall for the open node d<=2|L|+c1 on e<m class: the genuine class semigroup P=[17,18,21,22,23,24,25,26,27,28,29,30,31,32,33,37] "
        "(m=17,e=16,ell=3,q=2,rho=13,d=c-2ell=15,W0=13,W=27) has d-2ell=9, so any universal d<=2ell+c1 on this class needs c1>=9; "
        "this does not close conj_stg or Wilf. The general open node m8_miss remains OPEN; class and its S' and T images are excluded from counterexamples "
        "by S6 Theorem 4.1/5.3 + thm_ae2g_w0_nonnegative and do not close the general n>=3 completion case outside the class. "
        "Named MEMORY/Bacher negative-W0 families all satisfy the completion inequality with positive margin and leave the class (2ell!=c-m+2)."),
      depends_on=["lem_ae2g_class_identities","thm_ae2g_w0_nonnegative","check_ae2g_exhaustive_verifier"],
      refs=[],
      lean="research/ae-2g-plus-1/certificates/certificate.json"),
 dict(id="conj_ae2g_W0_ge_rho", kind="conjecture", status="open",
      name="Conjecture W0>=rho on the class a_e=2g+1 (stronger than W0>=0)",
      statement=(
        "For every nontrivial numerical semigroup S with a_e=2g+1, W0(S)>=rho(S), equivalently n|L|>=q d_q. "
        "Verified with min(W0-rho)=0 on all 921 class semigroups of genus<=18, on all 814 large-genus family instances, on all 59,726 paired class Kunz vectors of m2, "
        "and on all two-generated symmetric-partner members tested; equality examples include the n=1 boundary family (W0=rho=m-2) and <3,5,7>,<5,7> (equality W0=rho). "
        "If true, it strengthens thm_ae2g_w0_nonnegative and immediately gives W0>=rho>=0; proof remains open."),
      depends_on=["thm_ae2g_w0_nonnegative","lem_ae2g_class_identities"],
      refs=["HellusHublRechenauer2026"],
      lean="research/ae-2g-plus-1/verify_ae2g.py"),
 dict(id="thm_ae2g_m8_parametrization", kind="theorem", status="proved",
      name="Parametrization and W0<=W identities via t=g-m+1 (m8)",
      statement=(
        "For S ne N with a_e=2g+1 put t=g-m+1>=0 and s=m-e. Then exactly g=m-1+t, F=m+2t-1, c=m+2t, ell=t+1, "
        "a_e=2m+2t-1, q=1+ceil(2t/m), rho=(q-1)m-2t, W=(e-2)t+e-m=(e-1)ell-g, "
        "Delta=ell-q=t-ceil(2t/m)>=0, W0=n(t+1)+q p_q-m-2t=(n-2)t+(q-1)p_q-s, and 0<=W0<=W. "
        "Proof (m8 Theorem1): direct substitution from a_e=2g+1 and Cor 2.6, ell=c-g=t+1, W=e ell-c; "
        "m8 also proves W0>=0 by s<=t (from e+g>=2m-1) and n<=t: n>=3 gives W0>=(n-3)t>=0, n=2 uses the Apery chain lemma and u<=q to get W0>=(q-1)(p_q-1)>=0, n<=1 classified."),
      depends_on=["lem_ae2g_class_identities","thm_ae2g_w0_nonnegative"],
      refs=["HellusHublRechenauer2026"],
      lean=".ultramath/smy1nr3ar/m8/REPORT.md"),
 dict(id="thm_ae2g_equality_classification", kind="theorem", status="proved",
      name="Exact W=0 and W0=0 equality classifications on a_e=2g+1 (m8)",
      statement=(
        "For S ne N with a_e=2g+1: "
        "(a) W(S)=0 iff S=<2,2g+1> or S={0} union [m,infinity)=<m,...,2m-1>. "
        "(b) W0(S)=0 iff S={0} union [m,infinity), or S=<2,2g+1>, or S=<m,m+1,m^2-m-1> for m>=4 (the last has e=3,n=2,p_q=1,q=m-2,rho=0,W0=0,W=(m-2)(m-3)/2>0). "
        "In particular W0=0 does not imply W=0. "
        "Verified exhaustively in the coordinator package genus<=18 (921 class: W=0 in 35 cases, W0=0 in 38 cases, classification exact) and by m8 through genus<=21 (2114 class: W=0 41, W0=0 45)."),
      depends_on=["thm_ae2g_m8_parametrization","thm_ae2g_w0_nonnegative","thm_ae2g_family_two_gen"],
      refs=["HellusHublRechenauer2026"],
      lean=".ultramath/smy1nr3ar/m8/verify_identities.py"),
 dict(id="thm_ae2g_constructions", kind="theorem", status="proved",
      name="Gluing/dilation/symmetric-gluing constructions for a_e=2g+1 (m8)",
      statement=(
        "(a) No proper gluing S=k1 S1+k2 S2 (k1,k2>=2, gcd=1, ki in Sj) lies in the class: a_e(S)<=2g(S)-3 (deficit 2g+1-a_e>=4); 1686 test gluings 0 in class, min deficit 4. "
        "(b) For a dilation S=dT+aN (d>=2,a>=1,gcd(a,d)=1): S is in the class iff (a=2 and d odd) or (d=2,T=N,a>=3 odd); in both cases e(S)=2 and S=<2,odd>, conversely every <2,odd> is a class dilation. 544 test dilations exact, all 42 class dilations e=2; broader sweep 48984/653 all e=2. "
        "(c) For symmetric gluing S0=k1 S1+k2 S2 with symmetric S1,S2, k1,k2>=2, gcd=1, k1 in S2,k2 in S1,k1 notin P2,k2 notin P1, and g0>=2, S=S0 union {F0} is in the class with e=e1+e2+1,g=g0-1,F=F0-m,ell=g0-m+1,t=g0-m,W=(e1+e2-1)t+(e1+e2+1)-m>=0 (strict for t>=1); 30 tested pairs all class and all t>=1, min W=18. The t=0 exclusion for this gluing family is open."),
      depends_on=["prop_s6_symmetric_bijection","lem_ae2g_class_identities","thm_ae2g_w0_nonnegative"],
      refs=["HellusHublRechenauer2026"],
      lean=".ultramath/smy1nr3ar/m8/verify_constructions.py"),
]

def main():
    lockpath = str(PATH) + ".lock"
    with open(lockpath, "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        with open(PATH) as f:
            data = json.load(f)
        nodes = data["nodes"]
        idx = {n["id"]: i for i, n in enumerate(nodes)}
        added = updated = 0
        for nd in NEW:
            if nd["id"] in idx:
                nodes[idx[nd["id"]]] = nd
                updated += 1
            else:
                nodes.append(nd)
                idx[nd["id"]] = len(nodes) - 1
                added += 1
        fd, tmp = tempfile.mkstemp(dir=str(PATH.parent), prefix=".axpath-", suffix=".tmp")
        with os.fdopen(fd, "w") as f:
            json.dump(data, f, indent=1, ensure_ascii=False)
            f.write("\n")
        os.replace(tmp, PATH)
        print("add_axiom_nodes_ae2g: added=%d updated=%d total=%d" % (added, updated, len(nodes)))

if __name__ == "__main__":
    main()
