#!/usr/bin/env python3
"""Add the etame-rit-n3b nodes to axiom-path/axiom-path.json (idempotent).

Reads/writes under an exclusive flock, re-reads the current file, replaces
nodes with the same id, appends new ones.  Run from the repository root.
"""
import json, os, tempfile, fcntl
P = 'axiom-path/axiom-path.json'
LOCK = 'axiom-path/.axiom-path.lock'

NODES = [
 dict(id='thm_etame_rit_n3b_Pd_equality', kind='theorem', status='proved',
      name='Infinite sharp equality family P_d (c=3, m=4D, vm=2D-2, margin 0) and injection when min p_i=1',
      statement=(
        "For d=(d1,d2,d3) in N^3, p_i=d_i+1, D=p1p2p3, w_i=2d+e_i, "
        "P_d = union_{i=1}^3 [0,w_i] = C disjoint-union (C+p1 e1) disjoint-union "
        "(C+p2 e2) disjoint-union (C+p3 e3), C=[0,d]. Then |P_d|=m=4D, |X1|=3, "
        "exactly 3 corners w_i, |V|=4D-4, vm=2D-2, RIT margin 0. Proof: box "
        "complement involution covers 2D-2 vertices in [0,w_i]; arm vertices are "
        "independent, looped vertices lie in C\\{0}, and any true matching covers "
        "at most 2D-2.|L|+|L| unlooped endpoints. If min_i p_i=1, permute p=(1,k,L), "
        "m=4kL; choose b=2L+1 mod 4L with gcd(b,k)=1 (CRT), then phi(i,j,l)=k i+b j+2k l "
        "mod 4kL is bijective (four blocks S+H with H={0,k,2kL,2kL+k}; difference "
        "set q in {0,+-1,+-2L,+-2L+-1}; mod k forces Delta j=0, then 2 Delta l=q mod 4L "
        "forces Delta l=0). P_(2,2,2) (m=32) is non-injective by coordinate-sum "
        "32,32,32 =0 mod 32 versus sum residues 16 mod 32. Partial tripod "
        "classification X(d;a)=union_i [0,d+a_i e_i] with a_i<=p_i: M=0 iff a_i=p_i "
        "for all i. Exact: all c=3 equality shapes m<=20 are 16 labeled P_d shapes "
        "(6 S3-orbits); all residue-injective equality shapes m<=16 are 16 labeled "
        "P_d plus B_4 (6 orbits)."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_corner_le_3'], refs=[],
      lean='research/etame-rit-n3b/m4_equality/verify_m4_classification.py'),

 dict(id='prop_etame_rit_n3b_Pd_injectivity_tests', kind='proposition', status='checked',
      name='Exact P_p injectivity controls beyond min(p)=1',
      statement=(
        "Exact bitmask searches on P_p: no linear residue injection for "
        "(2,2,2),(2,2,4),(2,2,6),(2,2,8),(2,4,4),(3,3,3); explicit verified "
        "injections for (2,2,3),(2,2,5),(2,2,7),(2,3,6),(2,5,6),(3,3,5),(3,3,7),"
        "(3,5,5). Conjecture (open): P_p injective iff some p_i=1 or p is neither "
        "constant >=2 nor all-even."),
      depends_on=['thm_etame_rit_n3b_Pd_equality'], refs=[],
      lean='research/etame-rit-n3b/m4_equality/verify_p_injectivity_extra.py'),

 dict(id='thm_etame_rit_n3b_RITm_window_simplex_Yd', kind='theorem', status='proved',
      name='RIT_m forbidden-window lemma; RIT_m for all full simplices and for Y_d',
      statement=(
        "Window lemma: for |X|=k, |X1|=p, D=|D(X)|, vm>0, put c0=p+1. If RIT_m "
        "fails at modulus M=k+s then (c0+s)vm<2D; hence only M=k,...,k+t-1 with "
        "t=min{s:(c0+s)vm>=2D} can fail and all M>=k+t hold automatically. For p=3 "
        "wild, t=ceil(|M|/vm); t=1 makes RIT_m equivalent to non-injectivity mod k. "
        "Theorem: Delta_D satisfies RIT_m for every D>=2 and every M>=m_D. D=2 is "
        "tame; D=3,4,5 have t=2 and exhaustive exact searches at m_D,m_D+1 show no "
        "injection; D>=6: injection with m_D>M/2 forces kernel index M, B_D={z: "
        "sum z_i^+<=D, sum z_i^-<=D} has volume 10D^3/3 and 24(m_D+3)<10D^3, so "
        "Minkowski's convex-body theorem forbids injection for m_D<=M<=m_D+3; "
        "M>=m_D+4 is automatic since 4vm>m_D. Theorem: for every odd d>=3, "
        "Y_d=B_{d+1} union {(1,1,0)} has margin -2, t=1, and RIT_m for all M>=m "
        "using non-injectivity mod m (Theorem 9)."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_Yd_family'], refs=[],
      lean='research/etame-rit-n3b/m7_ritm/verify_simplices.py'),

 dict(id='prop_etame_rit_n3b_RITm_wall_m26', kind='proposition', status='checked',
      name='Exhaustive RIT/RIT_m wall through |X|<=26 and 2D matching partial result',
      statement=(
        "Exact C++ enumeration of all 3,010,856 nonempty 3-variable downsets of "
        "size <=26 (MacMahon counts matched 1..26): 5,595 wild |X1|=3 shapes; sizes "
        "13:3,17:126,18:45,19:118,20:28,21:525,22:153,23:775,24:171,25:2853,26:798; "
        "|margin| in {2:4339,4:1191,6:61,8:4}; t=1 for 5,594, t=2 only Delta_3; "
        "5,596 window modulus injection searches, 0 violations; size<=20 records "
        "match wild_m20.json exactly. 2D partial: explicit box/row/column matchings "
        "prove 2 vm >= m-3 except balanced 2x2 dilations; verified all 28,569 "
        "two-variable downsets |X1|=2 size<=30; three-family sufficiency refuted at "
        "m=32 by X=(8,8,4,4,2,2,2,2) (B=R=C=14<15, verified matching covers 22). "
        "Gap: (2D-matching) for balanced dilations and general RIT_m."),
      depends_on=['thm_etame_rit_n3b_RITm_window_simplex_Yd','thm_etame_RIT_n3_size_le_20'],
      refs=[], lean='research/etame-rit-n3b/m7_ritm/verify_exhaustive.py'),

 dict(id='thm_etame_rit_n3b_2D_sumgraph_cylinders', kind='theorem', status='proved',
      name='2D sum-graph matching theorem and injection-free RIT for odd cylinders',
      statement=(
        "Theorem A: for every nonempty finite 2D downset Y of size n, the bipartite "
        "sum graph B(Y) (two copies, y_L--z_R iff y+z in Y) has matching number "
        "beta >= floor(n/2)+1. Proof via min vertex cover A=Y\\C_L, B=Y\\C_R with "
        "row thresholds alpha_i+beta_j>=lambda_{i+j}, diagonal sum E>=n/2, and "
        "exclusion of even-n equality using lambda_{2i}=lambda_{2i+1}, "
        "alpha_j=beta_j=0 for j>=k, and (3) at (k-1,k),(k,k-1) contradicting "
        "alpha_{k-1}+beta_{k-1}=lambda_{2k-2}. Corollary B: B'(Y) (left Y\\{0}, "
        "right Y\\Corners) has matching number >=beta-1. Theorem C: for c=2h+1 odd "
        "and X=Y x [0,c] with |X1|=3, explicit layer-pair matchings give "
        "vm(G(X))>=2(h+1)beta-2 and RIT margin M(X)>=4(h+1)(2 beta-n), which is "
        ">=8(h+1) (n even) or >=4(h+1) (n odd), so X is RIT-tame with no injection "
        "hypothesis; corners(X)=corners(Y) is unbounded on staircases. Even c: "
        "identical reduction with middle layer G_2(Y) and gamma=vm(G_2(Y)), giving "
        "M>=4h(2 beta-n) conditional on Lemma L2 (gamma>=n/2)."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_corner_le_3'], refs=[],
      lean='research/etame-rit-n3b/m2_cyl/verify_cyl.py'),

 dict(id='conj_etame_rit_n3b_L2', kind='conjecture', status='open',
      name='Middle-layer lemma L2: vm(G_2(Y)) >= n/2 for every finite 2D downset Y',
      statement=(
        "Open: for every nonempty finite 2D downset Y of size n, the loopy graph "
        "G_2(Y) on vertex set Y (loop at y iff 2y in Y, true edge {y,z} iff y+z in Y) "
        "has vm >= n/2. Verified exactly for all 1,596 2D downsets of size <=18 "
        "(min 2 gamma-n =1); the unlooped subgraph need not be bipartite: "
        "Y=(6,6,4,3) has unlooped triangle (0,3),(1,2),(2,0)."),
      depends_on=['thm_etame_rit_n3b_2D_sumgraph_cylinders'], refs=[],
      lean='research/etame-rit-n3b/m2_cyl/verify_cyl.py'),

 dict(id='prop_etame_rit_n3b_minimal_wild_delete', kind='proposition', status='proved',
      name='Minimal-wild deletion lemma: every inclusion-minimal wild divset has margin -2 for |X1|>=2; 14 minimal orbits in recorded data',
      statement=(
        "Lemma: let X be an inclusion-minimal wild divset. Then D(X) nonempty, "
        "vm>=1, every maximal monomial w has deg>=2, and deleting w keeps |X1|, "
        "decreases D by 1, keeps vm (h=0), and raises M by 2. Proof: maximal w "
        "is not a vertex; deleting it only deletes edges, vm decreases by h>=0; "
        "minimality gives M+2-(|X1|+1)h>=0; if h>=1 then <=M+1-(|X1|+1)<=-1 "
        "contradiction; hence M>=-2. For |X1|=3 M is even negative so M=-2; for "
        "|X1|=2 M in {-2,-1}; |X1|<=1 is never wild. Exact: among 2,348 wild "
        "S3-orbits in the union of source datasets (size<=20, degree<=4, boxes "
        "4x4x4/5x4x3/5x3x3/4x4x3) there are exactly 14 inclusion-minimal wild "
        "orbits: T3={(i,j,0):i+j<=3} at m=10 (vm=4,M=-2, killed mod10 by "
        "coordinate sum (10,10,0)=0 vs 45=5 mod10), and 13 orbits at m=17 inside "
        "the degree<=3 simplex with degree profile (1,3,6,7), vm=6, M=-2 (killed "
        "by moment certificates mod17). Every recorded wild orbit contains one. "
        "All 2,348 orbits have moment/divisor-balance/cycle-boundary non-injectivity "
        "certificates: 1720 moment, 508 divbal, 4 divbal_all, 116 cand_cb. 2D: "
        "all 9,246 n1=2 downsets area<=25: 635 wild all contain T3, unique minimal "
        "T3; all 24,900 T3-free n1=2 shapes area<=50 and 43,846 area<=60 are tame."),
      depends_on=['def_etame_RIT_n3','prop_etame_RIT_n3_carry_inequality'], refs=[],
      lean='research/etame-rit-n3b/m5_minimal/verify_all.py'),

 dict(id='thm_etame_rit_n3b_two_page_corner_bound', kind='theorem', status='proved',
      name='Unconditional two-page corner bound and new sharp families P_r, P_r^+',
      statement=(
        "Theorem: if X (|X1|=3) is contained in the union of two coordinate planes "
        "through 0, then C(X)<=floor(2 sqrt(m)-1), with no residue-injection "
        "hypothesis. Proof: 2D page column heights a_j,b_i with a=a0,b=b0, distinct "
        "height counts q,r, eps_A=1 iff a0>a1, eps_B similarly; |A|>=a+q(q-1)/2 "
        "and |A|>=2a+q(q-1)/2 when eps_A=0; m=|A|+|B|-min(a,b); "
        "C=q+r-eps_A-eps_B+eps_axis<=q+r; integer case split (C<=q+r-1; "
        "eps_A=eps_B=0; exactly one eps=1 with eps_axis=1) gives 4m>=(C+1)^2. "
        "Sharp families: B_r (m=r^2,C=2r-1, injection (1,r,r+1)), P_r with "
        "corners m=r^2+r+1,C=2r, injection (1,-(r+1),-r) mod m, and P_r^+=P_r union "
        "{(r+1,0,0)} with m=r^2+r+2,C=2r, same map formula; all r>=2. Gap: general "
        "3D-supported residue-injective corner bound remains open."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_book_families'], refs=[],
      lean='research/etame-rit-n3b/m1_corner/sharp_families.py'),

 dict(id='prop_etame_rit_n3b_corner_wall_m30', kind='proposition', status='checked',
      name='Exact corner-bound wall through m=30 and larger-box controls',
      statement=(
        "Exact exhaustive enumeration (MacMahon totals matched for all m<=30): "
        "m=4..20 all |X1|=3 shapes tested for exact residue injection; injective "
        "counts 1,6,18,43,91,165,273,426,630,890,1269,1584,2142,2643,3615,4042,5181 "
        "for m=4..20, max corners 3,3,3,4,4,5,5,5,5,6,6,6,7,7,7,7,7; m=21..30 all "
        "shapes with C>floor(2sqrt(m)-1) tested and none injective (counts "
        "111,328,985,2547,375,1095,3051,8043,20857,49695). Box controls: 4x4x3 "
        "(24,695 nonempty; 30 high-corner, none injective) and 5x4x3 (116,423; 89 "
        "high-corner, none injective). No counterexample to the corner bound."),
      depends_on=['thm_etame_rit_n3b_two_page_corner_bound'], refs=[],
      lean='research/etame-rit-n3b/m1_corner/corner_ext.cpp'),

 dict(id='thm_etame_rit_n3b_c45_two_box_matching', kind='theorem', status='proved',
      name='Two-box complement matching lemma LB2 for c=4,5 and exact c=4,5 tameness wall',
      statement=(
        "Lemma 1: for corners w_i != w_j of a divset X and L the looped vertices, "
        "U=V\\L, there is a true matching in G(X) with #U-endpoints |U cap B_{w_i}| "
        "+ E(i,j), E(i,j)=#{u in U cap B_{w_j}: u notin B_{w_i}, w_j-u notin B_{w_i}}, "
        "so vm(G(X))>=LB2(i,j)=|B_{w_i}|-2+|L\\B_{w_i}|+E(i,j). Proof: union of the "
        "nonfixed parts of the involutions pi_{w_i} (inside B_{w_i}) and pi_{w_j} "
        "(outside B_{w_i}); endpoint sets disjoint, U-endpoint counts exact. "
        "Corollary: max_{i!=j} LB2(i,j)>=ceil((m-4)/2) implies injection-free RIT. "
        "Exact: all 422,119 |X1|=3 shapes with c in {4,5} and |X|<=23 are tamely "
        "certified by explicit matching certificates (154,915 c=4; 267,204 c=5; "
        "41+333 exact fallbacks; counts SHA-256 0984ea7a...). For |X|<=22 every "
        "c=4,5 shape satisfies 2vm>=|V|+2; exact min RIT margins 2 (c=4) and 0 "
        "(c=5); 2vm=|V|+2 for 159 labeled c=4 (30 corner types) and 78 c=5 "
        "(13 types). Greedy shortcut refuted at c=4 m=27 witness "
        "[(1,1,3),(0,2,0),(1,0,5),(3,0,2)] (greedy 11<12 needed, exact vm=14, "
        "margin 10); Delta<=c alone fails by abstract K_{1,4} with looped centre. "
        "General c=4,5 RIT remains open via LB2-geo."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_corner_le_3'], refs=[],
      lean='research/etame-rit-n3b/m8_c45/verify_lb2_and_targets.py'),

 dict(id='conj_etame_rit_n3b_LB2_geo', kind='conjecture', status='open',
      name='LB2-geo: for c=4,5 some ordered pair of corners has LB2(i,j)>=ceil((m-4)/2)',
      statement=(
        "Open: for every divset X in N^3 with |X1|=3 and c in {4,5} maximal "
        "monomials there exist distinct corners w_i,w_j with LB2(i,j)>=ceil((m-4)/2) "
        "(equivalently max LB2>=...). Verified exhaustively for all c=4,5 shapes "
        "|X|<=18 (49,679 shapes, min LB2-need 0), scaled staircases t<=30, "
        "five-permutation families N<=30, and 400 deterministic random antichains "
        "(coords<=15); for |X|<=23 RIT is certified directly without it."),
      depends_on=['thm_etame_rit_n3b_c45_two_box_matching'], refs=[],
      lean='research/etame-rit-n3b/m8_c45/verify_lb2_and_targets.py'),

 dict(id='prop_etame_rit_n3b_audit_errata', kind='proposition', status='checked',
      name='Independent audit: no false theorem in etame-rit-n3; listed errata and gaps',
      statement=(
        "Independent audit of results/etame-rit-n3.md and member packages, with "
        "from-scratch enumerators/DP/bitset injection and a separate C degree<=4 "
        "RIT_m checker: all central finite claims match (198,832 downsets, 320 "
        "wild, all 320 wild_m20.json records, corner table m<=17, m=19->20 wall "
        "336 maps 48x8+288x12, 161,421 degree<=4 / 12,521 wild / 2,241 orbits, "
        "4x4x3 24,696/52 wild, degree<=3 2497/787/182, Y_d symbolic moment "
        "identities, m2 24 integrality certificates). Errata: (1) copied m2_e4 "
        "lacks verify_realization_scan.py and gen_by_size.py, so its advertised "
        "run_all.sh fails; restored copy passes (7538 injective, 7535 realizable, "
        "3 exceptions; 374 S/458 models); (2) B values in m2 integrality certs are "
        "in {+-1,+-4,+-5}, not {4,5} (8 of 24 have |B|=1); (3) stale sentence "
        "'Y_d non-injectivity not proved' contradicts Theorem 9; (4) m5 tested 14 "
        "values d=3..29, not 16; (5) X14 has 6 border monomials (3 suffice); "
        "(6) m7 RIT3.lean native_decide adds an auxiliary axiom, not clean "
        "#print axioms; (7) verify_walls.py did not assert exact 336 and 48/288; "
        "(8) two-corner lemma quotient-order sentence; (9) Y_d proof uses "
        "Lebesgue's theorem x^2+1=y^n as an external classical input."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_size_le_20',
                  'thm_etame_RIT_n3_degree_le_4','thm_etame_RIT_n3_Yd_family'],
      refs=[], lean='research/etame-rit-n3b/m3_audit/audit_census.py'),

 dict(id='thm_etame_rit_n3b_lean_m6', kind='theorem', status='proved',
      name='Lean 4 formalization (m6 base): cycle-boundary, degree-bounded matching, c<=3 RIT, book B_r basics',
      statement=(
        "Lean 4.37.0 file RITAnalytic.lean (1669 lines, no sorry/admit, no "
        "native_decide, imports Mathlib only) proves with clean #print axioms "
        "[propext, Classical.choice, Quot.sound]: cycle_boundary_ineq "
        "(gcd(m,a.alpha)<=#{u in X:u+alpha notin X}); degree_bounded_matching_card "
        "(matching size >= |V|/(Delta+1) for finite simple graphs with no isolated "
        "vertices); c_le_3_RIT and c_le_3_margin_nonneg (injection-free RIT for "
        "3-variable divsets with |X1|=3 and <=3 maximal monomials); bookP_card, "
        "bookP_injective, bookP_isDivset, bookP_corners (2r-1), bookP_n1 (=3), "
        "bookP_Dcount (=r^2-4) for the triangular book B_r (r>=2), with injection "
        "i+r j+(r+1)k mod r^2. Not in this file: exact vm(B_r), wild Y_d, simplex "
        "Minkowski obstruction."),
      depends_on=['def_etame_RIT_n3','prop_etame_RIT_n3_carry_inequality',
                  'thm_etame_RIT_n3_corner_le_3','thm_etame_RIT_n3_book_families'],
      refs=[], lean='research/etame-rit-n3b/m6_lean/RITAnalytic.lean:cycle_boundary_ineq'),

 dict(id='check_etame_rit_n3b_package', kind='example', status='checked',
      name='Single-command reproduction package for etame-rit-n3b',
      statement=(
        "bash research/etame-rit-n3b/run_all.sh runs every integrated exact "
        "verifier package (m4 equality, m7 RIT_m, m2 cylinders, m5 minimal wild, "
        "m1 corner bound, m8 c=4,5, m3 audit core, m6 Lean compile) and checks "
        "saved counts/hashes/certificates; exact integer/rational arithmetic only "
        "in every certificate assertion; prints ALL ETAME-RIT-N3B CHECKS PASSED."),
      depends_on=['def_etame_RIT_n3'], refs=[],
      lean='research/etame-rit-n3b/run_all.sh'),

 dict(id='thm_etame_rit_n3b_lean_pr', kind='theorem', status='proved',
      name='Lean 4 formalization of the unbalanced two-page family P_r: counts, injection, matching lower bound, margin >= 2',
      statement=(
        "Lean 4.37.0 files PFamily.lean and PFamMatching.lean on top of the m6 "
        "RITBase prove with clean #print axioms [propext, Classical.choice, "
        "Quot.sound] and no sorry/admit/native_decide: PFam_card (r^2+r+1), "
        "PFam_isDivset, PFam_n1=3, PFam_Dcount=r^2+r-3, PFam_corners=2r, "
        "PFam_injective for phi(i,j,k)=i-(r+1)j-rk mod r^2+r+1 (r>=2); explicit "
        "reflection matchings on weighted triangles: SMatch_card=(r^2+r-2)/2, "
        "exists_PFam_matching, PFam_vm_ge ((r^2+r-2)/2 <= vm(P_r)), "
        "PFam_margin_ge_two (margin>=2). Gap: exact vm upper bound / exact "
        "margin=2 not formalized; P_r^+ not formalized."),
      depends_on=['thm_etame_rit_n3b_two_page_corner_bound','thm_etame_rit_n3b_lean_m6'],
      refs=[], lean='research/etame-rit-n3b/m1_lean_pr/PFamily.lean:PFam_card'),

 dict(id='thm_etame_rit_n3b_lean_yd', kind='theorem', status='proved',
      name='Lean 4 formalization of wild family Y_d: exact vm=(q^2-4)/2 (q even), margin -2, moment sums',
      statement=(
        "Lean 4.37.0 file RITY.lean (salvaged from m2 of smy2bui35) proves with "
        "clean #print axioms [propext, Classical.choice, Quot.sound] and no "
        "sorry/admit/native_decide: Yd_card (q^2+1), Yd_isDivset, Yd_n1=3, "
        "Yd_Dcount=q^2-3, Yd_lower_matching, Yd_upper_bound, Yd_vm "
        "(vm(Y_d)=(q^2-4)/2 for q=2k, k>=2), Yd_margin=-2, and exact moment "
        "sum identities triSum_one, triSum_two, triSum_three. Gap: "
        "non-injectivity mod q^2+1 (moment elimination + Lebesgue x^2+1=y^n) "
        "not formalized; exact vm(B_r) in both parities not separately stated."),
      depends_on=['thm_etame_rit_n3b_RITm_window_simplex_Yd','thm_etame_rit_n3b_lean_m6'],
      refs=[], lean='research/etame-rit-n3b/m2_lean_yd/RITY.lean:Yd_vm'),

 dict(id='prop_etame_rit_n3b_lean_simplex_partial', kind='proposition', status='checked',
      name='Lean simplex ground: B_D convex and symmetric, cell volume/disjointness; Minkowski route not completed',
      statement=(
        "Lean 4.37.0 partial file Dev.lean proves BD_symm and BD_convex for the "
        "saturated difference body B_D={z in R^3: sum z_i^+<=D, sum z_i^-<=D}, "
        "measurableSet_cell, volume_cell_real, cell_disjoint, and multiset "
        "counting lemmas. The attempted cell-index injectivity file Dev3.lean "
        "does not compile (11 errors) and is not integrated. Not formalized: "
        "vol(B_D)=10D^3/3, the Minkowski inclusion/inequality, and finite "
        "D=2..5 non-injectivity; Mathlib has Minkowski's convex-body theorem in "
        "Mathlib/MeasureTheory/Group/GeometryOfNumbers.lean."),
      depends_on=['thm_etame_RIT_n3_cyclic_obstructions','thm_etame_rit_n3b_lean_m6'],
      refs=[], lean='research/etame-rit-n3b/m3_lean_simplex_partial/Dev.lean:BD_convex'),

 dict(id='conj_etame_rit_n3b_open', kind='conjecture', status='open',
      name='Open problems after etame-rit-n3b',
      statement=(
        "Still open: general RIT/RIT_m for 3-variable downsets; corner bound "
        "C<=floor(2sqrt(m)-1) for residue-injective 3D-supported downsets (proved "
        "only for two-page support; exact through m=30); injection-free RIT for "
        "c=4,5 (proved c<=3; LB2-geo open; exact through m=23); Lemma L2 and "
        "even-cylinder RIT; equality classification beyond finite boxes (P_d and "
        "B_r infinite families known; c=3 equality m<=20, injective equality "
        "m<=16, c=4,5 near data m<=22); full Lean formalization of exact vm(B_r) "
        "in both parities, Y_d non-injectivity, the simplex Minkowski obstruction, "
        "and exact margin upper bounds for P_r; "
        "general minimal-wild classification (14 orbits in recorded data) and "
        "T3-free 2D tameness."),
      depends_on=['conj_etame_RIT_n3_open','conj_etame_rit_n3b_L2',
                  'conj_etame_rit_n3b_LB2_geo','conj_etame_RIT_n3_corner_bound'],
      refs=[], lean='research/etame-rit-n3b/run_all.sh'),
]

def main():
    os.makedirs('axiom-path', exist_ok=True)
    with open(LOCK, 'w') as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        data = json.load(open(P))
        nodes = data['nodes']
        by_id = {n['id']: i for i, n in enumerate(nodes)}
        for nd in NODES:
            if nd['id'] in by_id:
                nodes[by_id[nd['id']]] = nd
            else:
                by_id[nd['id']] = len(nodes)
                nodes.append(nd)
        fd, tmp = tempfile.mkstemp(dir='axiom-path', suffix='.json.tmp')
        with os.fdopen(fd, 'w') as f:
            json.dump(data, f, indent=1, sort_keys=True, ensure_ascii=False)
            f.write('\n')
        os.replace(tmp, P)
        print(f'axiom-path nodes now {len(nodes)} (+{len(NODES)} etame-rit-n3b ids ensured)')

if __name__ == '__main__':
    main()
