#!/usr/bin/env python3
"""Add/update the monomial-ideal-apery nodes in axiom-path/axiom-path.json.

Idempotent by node id: existing ids are replaced by the current definitions.
Uses an exclusive flock and atomic replacement.  Does not change any open
completion/Wilf node.  Usage: python3 research/monomial-ideal-apery/add_axiom_nodes.py
"""
import fcntl, json, os, tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
PATH = os.path.join(ROOT, "axiom-path", "axiom-path.json")

NEW = [
 dict(id="lem_mia_s4_lemma45", kind="lemma", status="cited",
      name="Cisto et al. 2019, Lemma 4.5: monomial semigroup quotient lengths",
      statement="For a monomial generalized numerical semigroup S (n(S)=1) with corresponding zero-dimensional monomial ideal I=<x^alpha: alpha in S\\{0}> in R=k[x_1,...,x_d], e(S)=ell(I/I^2) and c(S)=ell(R/I). Located at sources/generalized-wilf-gns-2019.txt lines 514-515. In d=1 this applies only to the ordinary semigroup T_{m,1}={0} union [m,inf): I=(x^m), ell(R/I)=ell(I/I^2)=m=e=c. Its exact tests and the failure of the equalities for non-monomial semigroups are certified in research/monomial-ideal-apery/verify_s4_monomial.py and verify_d1_genus13.py.",
      depends_on=["def_monomial_quotient"], refs=["CistoEtAl2019"]),
 dict(id="lem_mia_s4_lemma48", kind="lemma", status="cited",
      name="Cisto et al. 2019, Lemma 4.8: colon-ideal length bound",
      statement="Let I in R=k[x_1,...,x_{d-1},y] be a zero-dimensional monomial ideal, R'=R/(y), I'=(I+(y))/(y). Then ell(R'/I') <= ell((I:y)^2/(I^2:y)). The proof uses I^2:y=I(I:y), (I^2:y) subset (I:y)^2, and the injection phi(m)=y^{t-1}m from a monomial basis of R'/I' into (I:y)^2/(I^2:y), where t=min{k: y^k m in I^2:y}. Located at sources/generalized-wilf-gns-2019.txt lines 610-611 (proof lines 612-666). Certified on 1910 polynomial monomial ideals in research/monomial-ideal-apery/verify_s4_monomial.py. Its naive semigroup-ring transport to Q_w fails: see wall_mia_naive_colon_transport.",
      depends_on=["def_monomial_quotient"], refs=["CistoEtAl2019"]),
 dict(id="prop_mia_s4_prop410", kind="proposition", status="cited",
      name="Cisto et al. 2019, Proposition 4.10: equality iff complete intersection",
      statement="For a zero-dimensional monomial ideal I in k[x_1,...,x_d], d*ell(R/I)=ell(I/I^2) iff I is a complete intersection; for a monomial ideal this means the minimal monomial generators are d pure powers of distinct variables. Located at sources/generalized-wilf-gns-2019.txt lines 667-668 (proof lines 669-715). Certified on 1910 ideals in research/monomial-ideal-apery/verify_s4_monomial.py.",
      depends_on=["thm_s4_monomial_gns_wilf"], refs=["CistoEtAl2019"]),
 dict(id="prop_mia_s4_prop71", kind="proposition", status="cited",
      name="Cisto et al. 2019, Proposition 7.1: reduction-number-one box formula",
      statement="If I in k[x_1,...,x_d] is a zero-dimensional monomial ideal and J=<x_1^{a_1},...,x_d^{a_d}> where a_i is the smallest integer with x_i^{a_i} in I, and I^2=I J, then ell(I/I^2)-d*ell(R/I)=prod_i a_i - ell(R/I)=ell(R/J)-ell(R/I). Located at sources/generalized-wilf-gns-2019.txt lines 903-908; Example 7.2 lines 910-916 (I=<x^5,x^3y^3,y^5>, ell(I/I^2)=46, ell(R/I)=21, ell(R/J)=25). Certified on 448 polynomial monomial ideals satisfying I^2=IJ and on Example 7.2 in research/monomial-ideal-apery/verify_s4_monomial.py.",
      depends_on=["def_monomial_quotient"], refs=["CistoEtAl2019"]),

 dict(id="check_mia_s4_monomial", kind="example", status="checked",
      name="Exact S4 monomial-ideal box tests and monomial GNS",
      statement="Exact integer enumeration of all 1910 zero-dimensional monomial ideals with pure-power bounds <=8 (d=1), <=6 (d=2), <=3 (d=3): Lemma 4.5, Theorem 4.7, Lemma 4.8 and Proposition 4.10 hold in all 1910 cases; 448 satisfy I^2=IJ and Proposition 7.1 holds in all 448; equality in Theorem 4.7 occurs exactly for the 8+36+27 complete intersections; source Example 4.6 gives ell(R/I)=10, ell(I/I^2)=26, and Example 7.2 gives (46,21,25); all 38 monomial GNS in N^2 with ell(R/I)<=7 satisfy 2*ell(R/I)<=ell(I/I^2). Verifier: research/monomial-ideal-apery/verify_s4_monomial.py (records SHA bfe38ac95a5bb9e97e63136cceb30d6a93f4fb05374d1c7b3af939bbd3e64fa1).",
      depends_on=["lem_mia_s4_lemma45","thm_s4_monomial_gns_wilf","lem_mia_s4_lemma48","prop_mia_s4_prop410","prop_mia_s4_prop71"],
      refs=["CistoEtAl2019"]),

 dict(id="check_mia_d1_genus13", kind="example", status="checked",
      name="d=1 S4 specialization and exact genus<=13 numerical-semigroup census",
      statement="Exact enumeration of all 2413 non-N numerical semigroups of genus <=13 (counts 1,1,2,4,7,12,23,39,67,118,204,343,592,1001 for genus 1..13, independently matched by Kunz enumeration). All satisfy W=e*|L|-c>=0 (min W=0; 50 equality cases), completion/Wilf equivalence, and S4 d=1 Theorem 4.7/Proposition 4.10/Proposition 7.1 on the canonical ideal I_S=(x^m). For d=1, n(S4)=|L|=ell; S4 monomial semigroups are exactly the 13 ordinary T_{m,1} with ell=1,c=m,e=m; the canonical ideal has ell(R/I)=ell(I/I^2)=m, so ell(I/I^2)=e holds for 398 maximal-embedding-dimension semigroups and ell(R/I)=c for 13, but both Lemma 4.5 equalities hold only for the 13 monomial ones. Verifier: research/monomial-ideal-apery/verify_d1_genus13.py (records SHA 528a8ce49d7f5259d23df0d25bf6ad85fd7885c9f68fa6c24908b216c9d3ca88).",
      depends_on=["lem_mia_s4_lemma45","thm_s4_monomial_gns_wilf","def_W0"], refs=["CistoEtAl2019"]),

 dict(id="lem_mia_qw_length", kind="lemma", status="proved",
      name="Total length of the cumulative Apery quotient equals d_q for w>=q-1",
      statement="Let S be a numerical semigroup with q=q(S)>=2 and let Q_w=R/(J_Ap+J_hi^(w)+(U)) be the standard graded cumulative Apery quotient (R=K[t^b u:b in {0} union (P cap L)]). Then for every w>=q-1, ell(Q_w)=d_q=m-p_q. More generally ell(Q_w)=sum_{j=1}^{min(w,q-1)}p_j + sum_{j=2}^q sum_{r=max(2,j-w+1)}^j beta_{j,r}; using h_1^(w)=sum_{j<=w}p_j-1, h_r^(w)=sum_{j=r}^{min(q,r+w-1)}beta_{j,r} and the exact partition sums b_j=sum_{r>=2}beta_{j,r}=alpha_j-p_j (j<q), alpha_q=b_q, the specialization w>=q-1 gives ell(Q_w)=n+(m-e)=m-p_q=d_q. Hypothesis q>=2 is necessary: for q=1 (ordinary T_{m,1}), Q_w=K has length 1 while d_q=0. Verified on all 2400 q>=2 semigroups of genus<=13 at w=q-1,q (4800 checks; direct monomial-basis check on 1980 cases) and on 68 checks in 34 named families. Verifier: research/monomial-ideal-apery/verify_qw_length.py (records SHA 913586880eb30f6b4a6c73e31c0bf3c81735b2f5ab8fe85bed58d1513e2f7a92).",
      depends_on=["lem_hilbert","def_W0"], refs=["CistoEtAl2019"]),

 dict(id="prop_mia_polynomial_band_cover", kind="proposition", status="proved",
      name="Polynomial cover of Q_w and conditional verbatim transfer of S4",
      statement="Let B=(P cap L)\\{m}, s=n-1, P=k[Y_b:b in B], pi:P->R, Y_b->t^b u, and let J_w=pi^{-1}(I^(w)) be the monomial ideal of monomials killed in Q_w. Then P/J_w is zero-dimensional and pi induces a surjective graded map P/J_w -> Q_w; hence ell(P/J_w)>=ell(Q_w). If no surviving length-exact multiset collisions occur (equivalently ell(P/J_w)=ell(Q_w); for q>=2,w>=q-1 equivalently ell(P/J_w)=d_q), then Q_w=P/J_w and all S4 ideal statements hold verbatim for J_w in s variables: Lemma 4.5, Theorem 4.7 giving (n-1)d_q <= ell(J_w/J_w^2), Lemma 4.8 for every variable Y_b, Proposition 4.10 (equality in Theorem 4.7 iff J_w complete intersection) and Proposition 7.1 when J_w^2=J_w J_w^{(0)}. The general multiset cover P/J_w satisfies all S4 statements (as any zero-dimensional monomial ideal) with collision defect delta_w=ell(P/J_w)-ell(Q_w)>=0. Verified on 311 (semigroup,w) cases genus<=8: all 311 satisfy S4 statements, 265 collision-free, 46 with positive collision defect; 227 satisfy I^2=IJ and Prop 7.1; first collision at S=<5,6,7,8> union [10,inf), q=2,w=1 (collision 6+8=7+7, ell(P/J)=6 vs d_q=5); named T_k defect k-1 for k=2..6. Verifier: research/monomial-ideal-apery/verify_band_cover.py (records SHA 7446426efec2115ac633ad517b3c9c0be12c5a76bfe709a5aff9585675ead96c).",
      depends_on=["lem_mia_qw_length","thm_s4_monomial_gns_wilf","lem_mia_s4_lemma48","prop_mia_s4_prop410","prop_mia_s4_prop71","def_monomial_quotient"],
      refs=["CistoEtAl2019"]),

 dict(id="wall_mia_naive_colon_transport", kind="proposition", status="refuted",
      name="Naive S4 Lemma 4.8 transport to semigroup-ring Q_w fails",
      statement="The literal analogue of S4 Lemma 4.8 in R=K[t^b u:b in {0} union (P cap L)] is false: for I=I^(w) and y=t^b u (b in B=A\\{m}), y need not be prime in R, so I^2:y=I(I:y) and (I^2:y) subset (I:y)^2 can fail, and even when containment holds ell(R/(I+(y)))<=ell((I:y)^2/(I^2:y)) can fail. Smallest equality/containment witness: S={0} union <4,5,6> + tail = N\\{1,2,3,7} (m=4,c=8,q=2,rho=0,e=3,n=3,ell=4,d_q=4,p_q=0,W0=W=4), w=1, b=5: I=< (0,1),(4,1),(12,2)>; (11,2) lies in I^2:y but in neither I(I:y) nor (I:y)^2, due to the collision (12,2)+(4,1)=(5,1)+(11,2)=(16,3). Inequality failure with containment: S=N\\{1,2,3,4,9} (m=5,c=10,q=2,e=4,n=4,ell=5,d_q=5,W0=W=10), w=1,b=7: lhs=3>2=rhs. Exact scan all 1412 (semigroup,w,b) cases genus<=9: I^2:y=I(I:y) fails 681, containment fails 403, inequality fails 218 of the 1009 containment cases. Verifier: research/monomial-ideal-apery/verify_qw_colon_wall.py (records SHA cee8294c16f610aabfb2b06794ba41edb395ad57eea0b51a1635ae112bc0aea5).",
      depends_on=["lem_mia_s4_lemma48","lem_mia_qw_length"], refs=["CistoEtAl2019"]),

 dict(id="lem_mia_compressed_prop71", kind="lemma", status="proved",
      name="Compressed pure-power band ideal: Prop 7.1 condition and exact identity",
      statement="For P=k[Y_1,...,Y_s] and J=(Y_1,...,Y_s)^q (the compressed Q_w model, all monomials of degree q), ell(P/J)=C(s+q-1,s), ell(J/J^2)=C(s+2q-1,s)-C(s+q-1,s), pure bounds a_i=q, ell(P/J^(0))=q^s, and Theorem 4.7/Prop 4.10 hold with equality iff s=1 or q=1. The Prop 7.1 hypothesis J^2=J J^(0) holds iff 2q>s(q-1) (for integer s,q>=1); when it holds ell(J/J^2)-s*ell(P/J)=q^s-ell(P/J). In particular for s=2 (compressed concentrated n=3 shifted family with B={0,1}, q=4..8) ell(J/J^2)=q(3q+1)/2 and the identity reads q(3q+1)/2 - 2*C(q+1,2)=q^2-C(q+1,2). Verified on 80 (s,q) families s<=8,q<=10, 16 exact library boxes, and 5 shifted compressed semigroups q=4..8. Verifier: research/monomial-ideal-apery/verify_band_algebra.py (records SHA 242605506c354f257ef2d414a03fb5c2c36514ca3c3519c551118e6aeac438ae).",
      depends_on=["prop_mia_s4_prop71","thm_s4_monomial_gns_wilf","prop_mia_s4_prop410"], refs=["CistoEtAl2019"]),

 dict(id="check_mia_band_algebra", kind="example", status="checked",
      name="Exact compressed pure-power and shifted-family certificates",
      statement="Exact verification of the compressed pure-power ideal J=(Y)^q for 80 pairs (s,q) with 1<=s<=8,1<=q<=10: Theorem 4.7 in all 80, equality iff s=1 or q=1 in all 80, Prop 7.1 condition true in 27 (identity verified) and false in 53 (explicit degree-2q box monomial obstruction); 16 small boxes checked by the independent monomial library. Shifted compressed concentrated semigroups with n=3,B={0,1} for q=4,5,6,7,8 have Q_w Hilbert functions [1,2,...,q], total length d_q=C(q+1,2) and W0-rho=-1,-6,-12,-19,-26. Verifier: research/monomial-ideal-apery/verify_band_algebra.py.",
      depends_on=["lem_mia_compressed_prop71"], refs=["CistoEtAl2019"]),

 dict(id="check_mia_named_families", kind="example", status="checked",
      name="Exact named-family tests for identities, W0 bounds and Q_w length",
      statement="Exact tests on 51 named semigroups/witnesses: T_{m,1} (m=2..16), <3,4>, <3,5>, <5,7>_24, q=4 witnesses <14,22,23>_56, <16,25,26>_64, <17,26,28>_68, <17,27,28>_68, <19,26,27>_90, <22,24,27>_90, genus-221 <60,91,94,98>_240, key-lemma q=12 n=5 witness, odd-m family m=19..29, Delgado/S_k even family k=2..6, T_k duplication family k=2..6, a_e=2g+1 family m=3..9, and Bacher witnesses (18,10),(78,5). All 51 satisfy W=e*ell-c>=0 and the completion equivalence, W0>=-p_q and W0+p_q>=0, with 0 failures. Q_w length identity checked in 68 cases (34 moderate names at w=q-1,q), 0 failures. Band cover checked in 26 names (S4 all ok; collision defect 0 except T_k duplication k-1 for k=2..6; one box skipped). Verifier: research/monomial-ideal-apery/verify_named_families.py (rows SHA bca807c17f236566acbf4eb00b1b09c3ae636cd7ea2c9d8b5c988396b9fc2bea).",
      depends_on=["def_W0","lem_mia_qw_length","prop_mia_polynomial_band_cover"], refs=["CistoEtAl2019"]),

 dict(id="check_mia_candidates_census", kind="example", status="checked",
      name="Exact candidate-inequality tests on the genus<=13 census",
      statement="On all 2413 non-N numerical semigroups of genus<=13: completion/Wilf e*ell>=c holds in 2413 (min W=0, 50 W=0 cases); W0>=0 in all 2413; W0>=-p_q and W0+p_q>=0 in all 2413; d_q>=n in all 2413; e>=m/3 in all 2413. Refuted candidates with first census witnesses: e>=(n-1)d_q fails 2023 (first gaps {1,2,5}, m=3,q=2,e=2,n=2,d_q=3); 2e>=d_q fails 8 (first gaps {1,2,3,4,7,8,9,13,14,19}, m=5,q=4,e=2,ell=10,d_q=5); e*ell>=n d_q fails 332 (first gaps {1,2,3,4,7,9}, m=5,q=2,e=3,n=3,ell=4,d_q=5); e*ell>=(n-1)d_q fails 129 (first gaps {1,2,3,4,5,6,9,11,13}, m=7,q=2,e=4,n=4,ell=5,d_q=7). Verifier: research/monomial-ideal-apery/verify_candidates_census.py (records SHA 94366c10aca75d794b0d686845275d8a2cc2d0db4e28887023f45d3a116bb486).",
      depends_on=["def_W0","cand_d7_W0_ge_minus_pq"], refs=["CistoEtAl2019"]),

 dict(id="check_mia_residual_cells", kind="example", status="checked",
      name="Exact tests on the open top-heavy cell (q,|L|)=(5,38) and q=26 p_q=1 formal frontier",
      statement="Open node open_tb9_q5_L38_residual: all 30,425 width-feasible signature rows at q=5,|L|=38 (file SHA a72ee2b5e316a59b6cf7658f06430523c7ad4e8ce911d863b019ec54840668e6; schema parse_row in research/topheavy-beyond-9/D5_q5_L38/scripts/analytic_core.py) have W0=W in [-54,-1]; d_q>=n holds in all 30,425; the candidate bounds W0>=-p_q, W0+p_q>=0, e*ell>=c, e>=(n-1)d_q, 2e>=d_q, e*ell>=n d_q, 2e*ell>=n d_q all fail on formal rows (first row [38,0,2,9,9,2,9,0,12,9,13,83,0,104,12,63,0,0] decodes to m=104,e=12,n=12,d_q=104,p_q=0,rho=63,ell=38,W=-1). Open node ex_m8_pq1_formal_frontier at q=26,p_q=1,rho=0..17 has W0=rho-80,W=rho-18, d_q=20; d_q>=n, e*ell>=n d_q, 2e*ell>=n d_q, e*ell>=(n-1)d_q hold, while W0>=-p_q, W0+p_q>=0 and completion/Wilf fail on all 18 formal rows (not claimed realisable). Verifier: research/monomial-ideal-apery/verify_residual_cells.py.",
      depends_on=["open_tb9_q5_L38_residual","ex_m8_pq1_formal_frontier","cand_d7_W0_ge_minus_pq","key_lemma_wilf_completion"], refs=["CistoEtAl2019"]),

 dict(id="check_mia_lower_bound_walls", kind="example", status="checked",
      name="Exact smallest q=2 witness for 2e|L|>=n d_q and census first witnesses",
      statement="The candidate inequality 2*e*ell>=n*d_q fails for actual numerical semigroups. Exact q=2 enumeration of all binary Kunz families m=3..13 (2089 rows up to first failure) first fails at m=13: k=(1,2,1,2,1,1,2,2,2,2,2,2) (A={1,3,5,6}, r*=12,rho=0), S=<13,14,16,18,19> union [26,inf), q=2,rho=0,e=5,n=5,ell=6,d_q=13,p_q=0,W0=W=4, where 2*e*ell=60<65=n*d_q. No failure with m<=12 in the q=2 class; not claimed globally minimal over all q. The first genus<=13 census witnesses for the other refuted bounds are recorded in check_mia_candidates_census. Verifier: research/monomial-ideal-apery/verify_lower_bound_walls.py.",
      depends_on=["check_mia_candidates_census","check_mia_named_families"], refs=["CistoEtAl2019"]),

 dict(id="lem_mia_two_sided_box", kind="lemma", status="proved",
      name="Two-sided box lemma for zero-dimensional monomial ideals",
      statement="For every zero-dimensional monomial ideal I in k[x_1,...,x_d] with pure-power bounds a_i=min{a>=1: x_i^{a_i} in I} and J_0=<x_i^{a_i}>, one has d*ell(R/I) <= ell(I/I^2) <= (d-1)*ell(R/I)+prod_i a_i = (d-1)*ell(R/I)+ell(R/J_0). The lower equality holds iff I is a complete intersection (S4 Prop. 4.10); the upper equality holds iff I^2=I J_0 (S4 Prop. 7.1 hypothesis), and then ell(I/I^2)=d*ell(R/I)+prod_i a_i-ell(R/I). Proof: every monomial of I minus I^2 is either a product x_i^{a_i}m with m notin I (at most d*ell(R/I) choices) or a box monomial with all exponents <a_i (at most prod a_i choices); S4 Prop. 7.1 gives the exact equality case. Certified on all 1910 monomial ideal boxes in research/monomial-ideal-apery/verify_two_sided_box.py (upper equality 448 cases = exact I^2=IJ_0 count; lower equality 71 cases = complete intersections).",
      depends_on=["prop_mia_s4_prop410","prop_mia_s4_prop71","thm_s4_monomial_gns_wilf"],
      refs=["CistoEtAl2019"]),
 dict(id="check_mia_two_sided_box", kind="example", status="checked",
      name="Exact verification of the two-sided box lemma on 1910 ideals",
      statement="Exact integer check of d*ell(R/I) <= ell(I/I^2) <= (d-1)*ell(R/I)+prod a_i on all 1910 zero-dimensional monomial ideals of verify_s4_monomial.py (d=1 B=8:8, d=2 B=6:923, d=3 B=3:979): 0 lower/upper failures; lower equality exactly for 8+36+27=71 complete intersections; upper equality exactly for 448 ideals with I^2=I J_0; exact Prop 7.1 value identity in all 448. Verifier: research/monomial-ideal-apery/verify_two_sided_box.py (records SHA 3865fff1d5086ba6138811f6fcc6bb885cd93ea59af40481fb3aad840d487c0e).",
      depends_on=["lem_mia_two_sided_box"], refs=["CistoEtAl2019"]),
]

def main():
    os.makedirs(os.path.dirname(PATH), exist_ok=True)
    lockp = PATH + ".lock"
    with open(lockp, "w") as lf:
        fcntl.flock(lf, fcntl.LOCK_EX)
        data = json.load(open(PATH))
        nodes = data["nodes"]
        idx = {n.get("id"): i for i, n in enumerate(nodes)}
        added = 0; replaced = 0
        for nd in NEW:
            if nd["id"] in idx:
                nodes[idx[nd["id"]]] = nd; replaced += 1
            else:
                nodes.append(nd); idx[nd["id"]] = len(nodes) - 1; added += 1
        tmp = tempfile.NamedTemporaryFile("w", dir=os.path.dirname(PATH),
                                          delete=False, suffix=".json.tmp")
        json.dump(data, tmp, indent=1)
        tmp.close()
        os.replace(tmp.name, PATH)
    print(f"axiom-path updated: {added} added, {replaced} replaced, {len(nodes)} total")

if __name__ == "__main__":
    main()
