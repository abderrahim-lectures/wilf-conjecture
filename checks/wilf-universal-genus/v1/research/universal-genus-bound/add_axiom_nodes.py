#!/usr/bin/env python3
"""Add/replace the universal-genus-bound package nodes in axiom-path/axiom-path.json.
Idempotent by node id under an exclusive flock; atomic replace.
Run from anywhere:  python3 research/universal-genus-bound/add_axiom_nodes.py
"""
import fcntl, json, os, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
PATH = ROOT.joinpath("axiom-path", "axiom-path.json")

NEW = [
 dict(id="lem_ugb_counting_bound", kind="lemma", status="proved",
      name="Universal genus bound e+g >= 2m-1 and equality criterion",
      statement=(
        "For every numerical semigroup S with m=m(S)>=2, e(S)+g(S)>=2m(S)-1 and "
        "g(S)>=2m(S)-e(S)-1. Proof: every s in S cap [m,2m-1] is a minimal generator "
        "(a sum of two positive S elements is >=2m), every n in [1,m-1] is a gap, and "
        "each n in [m,2m-1] is either in S (hence minimal generator) or gap; hence the "
        "2m-1 integers [1,2m-1] are covered by gaps and minimal generators. Equality "
        "e+g=2m-1 holds iff F(S)<=2m-1 and max P(S)<=2m-1 (the two conditions are "
        "independent; max P<=2m-1 fails e.g. for <2,5> and <3,5,7>). For N (m=1,e=1,g=0) "
        "e+g=1=2m-1. Source: Hellus-Hubl-Rechenauer arXiv:2604.21948v1 Remark 4.2 lines "
        "330-385, esp. 358-372; the counting step needs no F>m hypothesis."),
      depends_on=["lem_s6_universal_genus_bound","def_apery"],
      refs=["HellusHublRechenauer2026"],
      lean="research/universal-genus-bound/verify_ugb.py"),
 dict(id="cor_ugb_series_form", kind="corollary", status="proved",
      name="Exact series slack identity ell <= (q-2)m+e+1-rho and source boundary cases",
      statement=(
        "For proper S (S != N), g=c-ell=qm-rho-ell and e=n+p_q, hence "
        "g-(2m-e-1)=(q-2)m+e+1-rho-ell; the universal inequality is exactly "
        "ell <= (q-2)m+e+1-rho, equivalently g>=m-1+(m-e). For q>=3 the slack is >=1 "
        "(then ell<=(q-2)m+e-rho), since q>=3 gives c>2m and F>=2m is a gap above 2m-1. "
        "Boundary cases of S6 Remark 4.2: F=m is impossible; F<m gives "
        "S={0} U [m,infinity)=<m,...,2m-1>, e=m,g=m-1,F=m-1,c=m,q=1,rho=0,ell=1,n=0,p_1=m, "
        "where the first inequality is equality and the fractional chain "
        "g>=1+(m-2)e/(e-1) fails for every m>=3 by (m-2)/(m-1)>0 (equality only m=2); "
        "for F>m, e<=m, the middle comparison "
        "(2m-e-1)-(1+(m-2)e/(e-1))=(e-2)(m-e-1)/(e-1) holds iff e=2 or m>e (equality iff "
        "e=2 or m=e+1) and fails at m=e>=3 (e.g. <3,5,7>), where the m=e paragraph gives "
        "g>=m>1+(m-2)e/(e-1) directly from F>m and m(m-1)>m^2-m-1=(m-1)+(m-2)m. Verified on 2413 proper semigroups genus<=13 "
        "(bad=0, equality=468, record SHA 2e57802b...) and 249 named-family instances."),
      depends_on=["lem_ugb_counting_bound","def_W0"],
      refs=["HellusHublRechenauer2026"],
      lean="research/universal-genus-bound/verify_ugb.py"),
 dict(id="thm_ugb_counterexample_consequences", kind="theorem", status="proved",
      name="Consequences of the series cut for a Wilf counterexample; residual vacuity",
      statement=(
        "Let S be a Wilf counterexample (W=e*ell-c<0). Then m>=20 (Kliem-Stump), n>=5 "
        "(Svoray), e<m/3 (Eliahou 2020), 0<=rho<=m-2. Combining the series cut with "
        "e<m/3 and rho>=0 gives 3(ell-1)<(3q-5)m, i.e. "
        "m>=floor(3(ell-1)/(3q-5))+1, equivalently ell<=floor(((3q-5)m+2)/3) at fixed m; "
        "this is a new linear relation between m and |L| but with m>=20 it forces m>=21 "
        "only first at ell>=48 (q=4), 68 (q=5), 88 (q=6), 108 (q=7), 128 (q=8), so it "
        "gives at the listed open cells only m>=17 (4,40), m>=12 (5,39), m>=10 (6,42), "
        "m>=8 (7,43), all dominated by m>=20. Also W<0 and ell>=q give the necessary "
        "interval q<=ell<=min((q-2)m+e+1-rho, floor((qm-rho-1)/e)). Any formal top-heavy "
        "N1 row (m>=20,n>=5,e>=5,rho<=m-2) has slack>=(q-3)m+8-ell>=20q-52-ell, so the "
        "universal cut is automatic whenever ell<=20q-52 (all q>=5 open cells and the "
        "C<=60 completion frontier, ell<=112<=468). Substituting ell<=U into W=e*ell-c "
        "gives only an upper bound on W (W is increasing in ell); no new lower bound on "
        "W, W0 or e follows. Negative-locus redundancy (m5 Theorem 3, coordinator rechecked): "
        "if q>=4, 0<=rho<=m-2, n>=3 and W0<0, then with R=(q-2)m+e+1-rho one has "
        "nR-c >= (n(q-3)-q+1)m+n^2+n p_q+3n-2>0, hence Delta_U=R-ell > R-c/n >= "
        "n+3-2/n >=16/3, so integer Delta_U>=6; if n>=5 then ell<c/n<=qm/5 and "
        "Delta_U>((4q-15)/5)m+8>=m/5+8 (>=13 at m>=20), so every Wilf counterexample "
        "automatically satisfies the cut with slack>=13. Stronger W<0 redundancy (m1 Theorem 1): "
        "for any N4 formal row with q>=4, n>=5, p_q>=0, 0<=rho<=m-1 and W<0, put "
        "A=qm-eL=rho-W>=1 and A0=q(m-p_q)-nL=A+p_q(L-q)>=1; then nL<=qm-1 gives "
        "L<=(qm-1)/5<(q-3)m+2<=(q-2)m+e+1-rho, so the cut is implied by N4 + W<0 + "
        "q>=4,n>=5 and prunes zero rows on every top-heavy target row. Integer vacuity (m6): "
        "for any integers q>=4,m>=1,0<=rho<=m-1,e>=3,L>=0 with W=eL-(qm-rho)<0, "
        "slack=c-L-2m+e+1 > c(e-1)/e-2m+e+1 >= m(q-3-(q-1)/e)+(e-1)/e+e+1 >0, so "
        "integer slack>=1; sharp at q=3 (m,e,rho,L)=(200,5,198,80) slack -72 and q=2 "
        "formal row with slack -5. Hence no residual branch of Wilf's conjecture is "
        "eliminated or sharpened by the cut."),
      depends_on=["cor_ugb_series_form","def_wilf","def_W0"],
      refs=["HellusHublRechenauer2026","Eliahou2020","Svoray2026"],
      lean="research/universal-genus-bound/src/analytic_ug.py"),
 dict(id="check_ugb_genus13_named", kind="example", status="checked",
      name="Exact genus<=13, named-family, huge-row and formal-row verification",
      statement=(
        "research/universal-genus-bound/verify_ugb.py: 10/10 verbatim source locators; "
        "2413 proper semigroups of genus 1..13 (counts 1,2,4,7,12,23,39,67,118,204,343,"
        "592,1001; record SHA 2e57802b...) all satisfy e+g>=2m-1 and the series form; "
        "equality 468 proper (469 incl N) exactly iff F<=2m-1 and max P<=2m-1; "
        "1750 have a generator >=2m; F>m fractional chain passes 2400 cases, F<m,m>=3 "
        "fails 12 cases, m=2 ordinary equality. Named: 25 exact semigroups + 2 huge "
        "Bacher recorded rows + 249 parametric family instances, zero failures. "
        "Full formal signature lists: q4 L39 10,209,541 rows (min slack35), q4 L40 "
        "13,221,060 (min35, m range[51,254]), q5 L38 13,310,588 (min65), q5 L39 "
        "17,931,541 (min67), q6 L42 20,073,441 rows/339,768 keys min slack92 (m range[36,108]), q7 L43 14,104,928 rows/341,239 keys min slack109 (m range[31,79]); all rows satisfy level/profile "
        "identities (row_verify) and have W<0 and nonnegative universal slack; "
        "negative control synthetic row with slack -5 is detected (bad_rows=1)."),
      depends_on=["lem_ugb_counting_bound","cor_ugb_series_form"],
      refs=["HellusHublRechenauer2026"],
      lean="research/universal-genus-bound/verify_ugb.py"),
 dict(id="check_ugb_pruning_and_lp_ilp", kind="example", status="checked",
      name="Exact pruning measurement: zero rows/keys pruned on all open cells; LP/ILP integration",
      statement=(
        "Universal cut slack=(q-2)m+e+1-rho-L added to the signature/ILP relaxation "
        "and as constant row to row-level sharpened/width LP (exact Farkas certificate "
        "z=1 when slack<0; redundant when slack>=0): prunes 0 rows and 0 keys on every "
        "listed open cell/data set: q4 L39 full 10,209,541 rows/83,931 keys, LP surv "
        "11,881/838, sharp 6,702/564, width 2,733/302; q4 L40 full 13,221,060/99,576; "
        "q5 L38 full 13,310,588/167,939, LP surv 56,258/3464, width 30,425/2373, "
        "historical residual chunks159-928 19,250 rows/1569 keys (min slack69), "
        "completed0-158 11,175/805; q5 L39 full 17,931,541/209,522 (min67); q6 L42 "
        "full 20,073,441/339,768; q7 L43 full 14,104,928/341,239; q6 L41 LP surv 136,837/7934 and width "
        "66,668/5219; K12 forced 116,858 cases/2037 sigs residual12,013 (slack "
        "a3+2a4+3p4-rho min555) and nonforced 348,219/5421 residual91,506 (min535): "
        "0 pruned; completion C=44..60 40,930 OPEN lines worst-case slack>=356 and "
        "q=26 p_q=1 frontier signature slack>=404: 0 pruned. Key-level coarse LP "
        "cannot express the cut on type variables; induced key deletion measured 0. "
        "Cuts verified algebraically on 86,400 K12 substitutions; all counts/logs "
        "SHA-pinned in research/universal-genus-bound/certificates."),
      depends_on=["cor_ugb_series_form","thm_ugb_counterexample_consequences"],
      refs=["HellusHublRechenauer2026"],
      lean="research/universal-genus-bound/verify_ugb.py"),
 dict(id="wall_ugb_open_cells_zero_pruning", kind="example", status="checked",
      name="Exact wall: universal cut leaves all residual frontiers unchanged",
      statement=(
        "No open cell is closed by the universal genus cut. Exact walls recorded: "
        "q4 L40 full list 13,221,060 rows/99,576 keys SHA af914bdd... (all W<0; min "
        "slack row slack35 m66 W=-1; min-m row m51 slack66 W=-2; no LP/search chain "
        "run in this package); q5 L39 17,931,541 rows/209,522 keys SHA 7734698c...; "
        "q6 L42 20,073,441 rows/339,768 keys min slack92 (m range[36,108]); q7 L43 14,104,928 rows/341,239 keys min slack109 (m range[31,79]); K12 residual walls 12,013 forced / 91,506 "
        "nonforced unchanged; q26 p_q=1 frontier signature non-realisable and "
        "|L|>=2q+61 wall unchanged; q5 L38 historical residual 19,250 rows. All "
        "smallest witnesses re-verified exactly in certificates/witnesses.json. "
        "Open frontiers remain: q4 |L|>=40, q5 |L|>=39, q6 |L|>=42, q7 |L|>=43, "
        "K12 residuals, direct Kunz beyond box, type-I n>=16; Wilf's conjecture and "
        "the general completion inequality remain open."),
      depends_on=["check_ugb_pruning_and_lp_ilp"],
      refs=[],
      lean="research/universal-genus-bound/certificates/universal_genus_certificate.json"),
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
                nodes.append(nd); idx[nd["id"]] = len(nodes) - 1; added += 1
        fd, tmp = tempfile.mkstemp(dir=str(PATH.parent), prefix=".axpath-", suffix=".tmp")
        with os.fdopen(fd, "w") as f:
            json.dump(data, f, indent=1, ensure_ascii=False); f.write("\n")
        os.replace(tmp, str(PATH))
        print("AXIOM_NODES_OK added=%d updated=%d total=%d" % (added, updated, len(nodes)))
if __name__ == "__main__":
    main()
