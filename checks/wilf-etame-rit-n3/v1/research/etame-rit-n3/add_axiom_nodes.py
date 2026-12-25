#!/usr/bin/env python3
"""Add the etame-rit-n3 nodes to axiom-path/axiom-path.json (idempotent).

Reads/writes under an exclusive flock, re-reads the current file, replaces
nodes with the same id, appends new ones.  Run from the repository root.
"""
import json, os, tempfile, fcntl
P = 'axiom-path/axiom-path.json'
LOCK = 'axiom-path/.axiom-path.lock'

NODES = [
 dict(id='def_etame_RIT_n3', kind='definition', status='checked',
      name='RIT/RIT_m for 3-variable monomial downsets; G(X), vm(G(X)), wild margin',
      statement=(
        "A divset X in N^3 is finite and divisor-closed (u in X, v<=u => v in X). "
        "X_1 = X cap {e_1,e_2,e_3}; D(X) = {u in X: deg(u)>=2}; m=|X|. G(X) is "
        "the loopy graph on endpoints of pairs {u,v} of nonzero elements of X with "
        "u+v in X (loop if u=v); vm(G(X)) is the maximum number of vertices covered "
        "by a matching (loops cover one vertex, true edges two), equivalently "
        "|loops| + max true matching sum (1_{u nonloop}+1_{v nonloop}). RIT: if "
        "phi(i,j,k)=ai+bj+ck mod m is injective on X and |X|=m, then "
        "(|X_1|+1) vm(G(X)) >= 2|D(X)|. RIT_m: if |X|<=m and phi mod m is injective "
        "on X, then (|X_1|+1+(m-|X|)) vm(G(X)) >= 2|D(X)|."),
      depends_on=['def_eliahou_tame_matching'], refs=[],
      lean='research/etame-rit-n3/ritlib.py'),

 dict(id='thm_etame_RIT_n3_partial_reduction', kind='theorem', status='proved',
      name='RIT for n=3 holds when |X_1|<=2 (reduction to univariate chains and the m8 n=2 theorem)',
      statement=(
        "Let X be a 3-variable downset with |X|=m and an injective linear map "
        "phi: Z^3 -> Z/m on X. If |X_1|=0 then X={0} and RIT is 0>=0. If |X_1|=1 "
        "then X is a univariate chain {0,x,...,x^{m-1}}; D=m-2, vm=m-2 (pair x^i "
        "with x^{m-1-i} to target x^{m-1}), and (1+1)(m-2)=2(m-2). If |X_1|=2 then "
        "X lies in a coordinate plane and is a two-variable downset; m8's two-corner "
        "lemma plus matching lemma give 3 vm(G(X)) >= 2(m-3)=2|D(X)|. Thus only "
        "|X_1|=3 is open for n=3."),
      depends_on=['def_etame_RIT_n3','thm_etame_e_le_3','thm_etame_abstract_divset_obstruction'],
      refs=[], lean='research/etame-rit-n3/verify_partial.py'),

 dict(id='thm_etame_RIT_n3_book_families', kind='theorem', status='proved',
      name='Infinite book families B_r and R_{r1,r2,c} satisfy RIT; unbounded maximal-monomial count',
      statement=(
        "Book B_r (r>=2): X={(i,0,k):i+k<=r-1} union {(0,j,k):j+k<=r-1}, size r^2, "
        "|X_1|=3, D=r^2-4, corners 2r-1 (unbounded). phi(i,j,k)=i+rj+(r+1)k mod r^2 "
        "is bijective (base-r digit regions high<=low and high>=low cover [0,r-1]^2). "
        "Exact vm is r^2/2-2 (r even) or (r^2-3)/2 (r odd); the degree-partition "
        "matching lemma proves at least these bounds (Hall saturation of looped "
        "degrees; sharp) so RIT margin is 0 (r even) or 2 (r odd). Rectangular books "
        "R_{r1,r2,c}=({(i,0,k):0<=i<r1,0<=k<c} union {(0,j,k):1<=j<r2,0<=k<c}) have "
        "|R|=c(r1+r2-1), injection (1,-1,r1+r2-1) mod c(r1+r2-1), explicit matching "
        "covering (r1+r2-2)c-2 vertices, and margin >=2c(r1+r2-3)>0. Thus injectivity "
        "does not bound the number of maximal monomials, and RIT is sharp infinitely "
        "often."),
      depends_on=['def_etame_RIT_n3'], refs=[],
      lean='research/etame-rit-n3/verify_book.py'),

 dict(id='prop_etame_RIT_n3_minimal_wild', kind='proposition', status='checked',
      name='Smallest wild 3-variable downset: m=13, unique S3 orbit, no injection mod 13; first injection mod 15',
      statement=(
        "Every 3-variable downset of size <=12 with |X_1|=3 satisfies 4 vm >= 2D "
        "(margin >=0) combinatorially. At m=13 there are exactly 3 wild shapes, one "
        "S_3 orbit represented by X={(i,j,0):i+j<=3} union {(i,j,1):i+j<=1}; each "
        "has m=13, |X_1|=3, D=9, V=6, loops=2, edges=9, corners=6, vm=4, margin "
        "4*4-2*9=-2. None admits an injection mod 13 (exhaustive over (Z/13)^3); "
        "all admit one mod 15, with RIT_m margin (4+2)*4-18=6."),
      depends_on=['def_etame_RIT_n3'], refs=[],
      lean='research/etame-rit-n3/verify_small_rit.py'),

 dict(id='thm_etame_RIT_n3_size_le_20', kind='theorem', status='checked',
      name='Exact verification of RIT/RIT_m for all 3-variable downsets of size <=20',
      statement=(
        "Exhaustive exact enumeration of all 198,832 nonempty 3-variable downsets "
        "of size <=20 (MacMahon plane-partition counts matched; 190,752 have "
        "|X_1|=3). Every |X_1|=3 shape with 2*vm<D (320 wild shapes: 3 at m=13, "
        "126 at 17, 45 at 18, 118 at 19, 28 at 20) fails injection mod |X|; all "
        "others are certified tame by directly verified matching certificates. "
        "All 320 wild shapes satisfy RIT_m at their minimal injective modulus m0>=m "
        "(minimum RIT_m margin 5). Wild canonical SHA-256 "
        "82d93c703763584b73eecd3d1ac8e268acf68e94da2441d5ec1c7f709c24ff63. "
        "The unique margin -8 wild shape at m=20 is the degree<=3 simplex; all 45 "
        "m=18 wild and 120 of 126 m=17 wild are simplex-minus-top. On this range "
        "all residue-injective shapes satisfy RIT; this is exact finite evidence, "
        "not a general proof."),
      depends_on=['def_etame_RIT_n3','prop_etame_RIT_n3_minimal_wild'], refs=[],
      lean='research/etame-rit-n3/verify_small_rit.py'),

 dict(id='prop_etame_RIT_n3_m19_wall', kind='proposition', status='checked',
      name='m=19 -> m=20 completion wall and minimal-modulus histogram',
      statement=(
        "Of the 118 wild size-19 shapes, exactly 18 are injective mod 20. Across "
        "all 336 injection maps mod 20, each has a unique free residue and exactly "
        "one immediately addable monomial with that residue; every one-element "
        "downset completion has RIT margin 8 or 12 (48 occurrences of 8, 288 of "
        "12), never negative. Minimal injective modulus gap histograms: "
        "m=13 {2:3}; m=17 {2:24,3:54,4:18,5:27,7:3}; m=18 {2:6,4:18,6:21}; "
        "m=19 {1:18,3:24,4:12,5:33,6:12,7:15,9:3,11:1}; "
        "m=20 {4:6,5:6,6:6,8:6,10:4}."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_size_le_20'], refs=[],
      lean='research/etame-rit-n3/verify_walls.py'),

 dict(id='conj_etame_RIT_n3_corner_bound', kind='conjecture', status='open',
      name='Corner bound C <= floor(2*sqrt(m)-1) for residue-injective 3-variable downsets',
      statement=(
        "Open intermediate conjecture: if X is a 3-variable downset with |X|=m, "
        "|X_1|=3 and an injective linear map Z^3 -> Z/m on X, then the number C of "
        "maximal monomials satisfies C <= floor(2*sqrt(m)-1). Verified for all "
        "residue-injective shapes of size <=17 (injective counts 1,6,18,43,91,165,"
        "273,426,630,890,1269,1584,2142,2643 for m=4..17; max corners "
        "3,3,3,4,4,5,5,5,5,6,6,6,7,7 equal the bound). Sharp at the book family "
        "(C=2r-1 for m=r^2). The bound alone does not imply RIT: the 3 wild m=13 "
        "shapes have C=6=bound and margin -2."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_book_families'], refs=[],
      lean='research/etame-rit-n3/verify_corner_bound.py'),

 dict(id='prop_etame_RIT_n3_two_corner_slice_refuted', kind='proposition', status='refuted',
      name='The claim that some axis has all slices two-corner is FALSE at m=14',
      statement=(
        "Refuted: the injective 3-variable downset X with slices "
        "((4,2,1),(3,2),(1),(1)) (size 14, |X_1|=3) admits the injection "
        "(a,b,c)=(1,11,9) mod 14, and for each of the three coordinate axes the "
        "maximum number of corners of a 2D slice is 3 (>2). Thus injectivity mod "
        "|X| does not force a two-corner slicing in any coordinate direction, "
        "although the shape is tame (certified margin >=0)."),
      depends_on=['def_etame_RIT_n3'], refs=[],
      lean='research/etame-rit-n3/verify_corner_bound.py'),

 dict(id='thm_etame_RIT_n3_cyclic_obstructions', kind='theorem', status='proved',
      name='Cyclic uniform marginals, centroid obstruction, negative-pair exclusion, and simplex Minkowski obstruction',
      statement=(
        "Verified in the m5 package (coordinator rerun): if phi_a is injective on "
        "X with |X|=m then phi_a(X)=Z/m; for every q|m it is uniform mod q "
        "(m/q occurrences) giving power-moment congruences; for odd m, if the "
        "vector sum S=sum_{u in X}u is a unit multiple of some nonzero u0 in X "
        "mod m, no injection exists; for every nonzero u in X there is unique v "
        "with phi(v)=-phi(u) and u+v not in X (if m even and phi(u)=m/2 then "
        "2u not in X); the full simplex S_d={u in N^3:|u|<=d} has no injection "
        "mod |S_d| for any d>=2 (exact d=2..5; d>=6 by saturated difference body "
        "conv(S_d-S_d) of volume 10d^3/3 > 8|S_d| and Minkowski's theorem)."),
      depends_on=['def_etame_RIT_n3'], refs=[],
      lean='research/etame-rit-n3/m5_cyclic/verify_cyclic.py'),

 dict(id='thm_etame_RIT_n3_Yd_family', kind='theorem', status='proved',
      name='Infinite wild non-injective family Y_d for every odd d>=3',
      statement=(
        "For odd d>=3, q=d+1 even, m=q^2+1, X_d=book of size q^2 and "
        "Y_d=X_d union {(1,1,0)}: |Y_d|=m, |(Y_d)_1|=3, |D|=m-4, "
        "vm(G(Y_d))=(q^2-4)/2, RIT margin -2 (wild). Y_d has no linear "
        "injection mod m. Proof: moment sums k=1,2,3 reduce modulo q^2+1 to "
        "L0=-(q-3)(2s+c), Q0=2(7s^2-2ab+(2q+1)cs+(q-1)c^2), and C0=10*(...); "
        "any prime p>=7 dividing m forces c=-2s, ab=s^2/2, 15 q s^3=0 hence "
        "a=b=c=0 mod p, contradicting surjectivity; m=5^e with e>=2 is "
        "excluded by Lebesgue's theorem x^2+1=y^n. Verified exact moment "
        "identities, prime-elimination checks, brute d=3,5 (m6 package)."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_book_families'],
      refs=[], lean='research/etame-rit-n3/m6_alg/verify_all.py'),

 dict(id='prop_etame_RIT_n3_carry_inequality', kind='proposition', status='proved',
      name='Cycle-boundary/carry inequality gcd(phi(alpha),m) <= b_alpha',
      statement=(
        "If X is a divset with |X|=m and phi_a injective on X, then for every "
        "nonzero alpha in Z^3, with b_alpha=#{u in X: u+alpha notin X}, one has "
        "gcd(phi_a(alpha),m) <= b_alpha. Proof: translation by phi_a(alpha) "
        "has g=gcd(phi_a(alpha),m) cycles on Z/m; transported via phi_a it is "
        "a permutation tau of X with g cycles, tau(u)=u+alpha whenever "
        "u+alpha in X, and no cycle stays inside X (else u+(m/g)alpha=u with "
        "residues equal, forcing alpha=0), so each cycle meets the boundary. "
        "For alpha=e_i this gives gcd(a_i,m) <= |{u in X:u+e_i notin X}|."),
      depends_on=['def_etame_RIT_n3'], refs=[],
      lean='research/etame-rit-n3/m6_alg/verify_all.py'),

 dict(id='thm_etame_RIT_n3_realization', kind='theorem', status='proved',
      name='Exact realization criterion for residue-injective |X1|=3 divsets as e=4 full models; book S_r',
      statement=(
        "Let X be a 3-var divset with |X|=m, |X1|=3, phi(u)=a.u mod m bijective, "
        "iota inverse. X is the full divset model of an e=4 numerical semigroup "
        "of multiplicity m iff there are integers k_i>=1 such that for "
        "W_i=a_i+m k_i and U(u)=u.W, U(iota(phi(u)+phi(v)))<=U(u)+U(v) for all "
        "nonzero u,v in X, strictly whenever the target is e_i (Apéry minimality "
        "and minimality of W_i; converse gives Kunz inequalities and S=<m,W1,W2,W3>). "
        "The book B_r is the full model of S_r=<r^2,r^2+1,r^2+r,r^2+r+1> with "
        "Apéry w_{a+rb}=a+rb+r^2 max(a,b), giving an infinite equality family for "
        "(star) at e=4. Exhaustive scan size<=16: 7538 injective |X1|=3 shapes, "
        "7535 realizable, exactly 3 non-realizable at m=14 with mod-7 "
        "integrality obstructions; 374 e=4 semigroups/458 full models min margin 0."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_book_families'], refs=[],
      lean='research/etame-rit-n3/m2_e4/verify_all.py'),

 dict(id='thm_etame_RIT_n3_degree_le_4', kind='theorem', status='checked',
      name='Exact verification for all 3-variable downsets of maximal degree <=4; Lean native_decide degree<=3',
      statement=(
        "Exhaustive exact Python: all 161,421 3-variable downsets of maximal "
        "degree <=4 (161,413 D>0); 12,521 wild; 2,241 canonical S3 orbits "
        "(2,235 |X1|=3 + 6 |X1|=2); every canonical wild rep fails injection mod "
        "|X| and for m=|X|..|X|+ceil(-margin/vm)-1, hence RIT_m for all m>=|X|; "
        "d4_wild_canon.txt SHA-256 372f6f53ac98322a6c44ca87a81f70d09fedf47594d32514748e4b1d4fa98e91. "
        "Lean 4 RIT3.lean via native_decide proves RIT/RIT_m for all 2497 "
        "degree<=3 shapes, counts 1,8,95,2497, 182 wild all non-injective, and "
        "brute 2^19 subset enumeration completeness. Exact finite checks."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_size_le_20'], refs=[],
      lean='research/etame-rit-n3/m7_formal/verify_d4.py'),

 dict(id='thm_etame_RIT_n3_corner_le_3', kind='theorem', status='proved',
      name='RIT without injection for |X1|=3 and at most 3 maximal monomials (m3)',
      statement=(
        "For a 3-variable downset X with |X1|=3 and c<=3 maximal monomials, "
        "2 vm(G(X)) >= |V(G(X))|=m-1-c >= m-4=D(X), hence 4 vm >= 2D: RIT holds "
        "with no residue-injection hypothesis. Proof: non-vertices are exactly "
        "the maximal monomials; the c box-complement involutions u->w-u over "
        "maximal w give a graph H on V with max degree <=c in which every "
        "unlooped vertex has positive degree; a maximum matching in a graph of "
        "max degree Delta has size >= |V|/(Delta+1), and for c<=3 the weighted "
        "loops-plus-matching bound gives >=|V|/2. Corollary: c<=5 is RIT-tame "
        "in the degree<=4 and three scanned boxes (all wild there have c>=6)."),
      depends_on=['def_etame_RIT_n3'], refs=[],
      lean='research/etame-rit-n3/m3_slice/verify_package.py'),

 dict(id='thm_etame_RIT_n3_matching_formulas', kind='theorem', status='proved',
      name='Exact matching formulas for boxes and the full simplex; counterexamples to intermediate bounds (m4)',
      statement=(
        "Boxes [0,a]x[0,b]x[0,c] have |V|=m-2 and vm=m-2 (complement involution "
        "to the corner; fixed points loops), RIT margins 0,m,2m for k=1,2,3. "
        "For the full simplex Delta_D, with h=floor(D/2) and L=C(h+3,3)-1 looped "
        "vertices, vm=2L-C(h+2,2) for D=2h even and vm=2L for D=2h+1 odd: "
        "unlooped vertices (degree>D/2) are independent and all allowed looped "
        "vertices match to distinct unlooped vertices of degree D-s. Delta_D is "
        "wild for all D>=3 and vm/|V| -> 1/4. Explicit counterexamples: "
        "vm>=D/2 fails m13 and Delta_D; vm>=|V|/2 fails Delta_7 (V=83,vm=38); "
        "delta<=|L| fails m6; 2delta<=|U| fails m8; vm>=2|L| fails B_3; "
        "delta<=corners fails m12 and two-box X_R (t=2, delta 11..89 for R=3..9). "
        "Exact D<=4: 12494 k=3 wild all fail injection mod |X| and satisfy RIT_m "
        "with delta=m0-|X| in 1..24 (zero violations)."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_corner_le_3'], refs=[],
      lean='research/etame-rit-n3/m4_match/src/verify_families.py'),

 dict(id='conj_etame_RIT_n3_open', kind='conjecture', status='open',
      name='RIT/RIT_m for all 3-variable (and general n-variable) downsets remain open',
      statement=(
        "Open. RIT (and RIT_m) for general 3-variable residue-injective downsets "
        "is not proved and no counterexample is known. Proved for |X_1|<=2, books "
        "and rectangular books; exact checks: all 3-variable downsets of size <=20 "
        "(198,832 total; 320 wild all non-injective mod |X|), the 4x4x3 box "
        "(24,696 downsets, 52 wild all non-injective, m5 package), three-page unions "
        "and T-section book lifts (m8 package), the simplex obstruction, and RIT for "
        "c<=3 corners without injection. A proof or counterexample for n=3 settles "
        "(star) for embedding dimension 4. Exhaustive boxes now include size<=20, "
        "degree<=4 (161,421), 4x4x3, 4x4x4, 5x3x3, 5x4x3; general RIT and c=4,5 "
        "uncertified analytically remain open."),
      depends_on=['def_etame_RIT_n3','thm_etame_RIT_n3_partial_reduction',
                  'thm_etame_RIT_n3_book_families','thm_etame_RIT_n3_size_le_20',
                  'thm_etame_RIT_n3_cyclic_obstructions','thm_etame_RIT_n3_corner_le_3',
                  'thm_etame_RIT_n3_Yd_family','thm_etame_RIT_n3_degree_le_4','thm_etame_RIT_n3_matching_formulas'],
      refs=[], lean='research/etame-rit-n3/run_all.sh'),

 dict(id='check_etame_rit_n3_package', kind='example', status='checked',
      name='Single-command exact verifier package for etame-rit-n3',
      statement=(
        "bash research/etame-rit-n3/run_all.sh re-runs the existing RIT residue "
        "checks, the m8 two-corner/matching controls, verify_partial.py, "
        "verify_book.py, verify_rect_books.py, verify_walls.py, "
        "verify_corner_bound.py and verify_small_rit.py; exact integer arithmetic "
        "only in every certificate assertion; prints ALL ETAME-RIT-N3 CHECKS PASSED."),
      depends_on=['def_etame_RIT_n3'], refs=[],
      lean='research/etame-rit-n3/run_all.sh'),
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
        print(f'axiom-path nodes now {len(nodes)} (+{len(NODES)} etame-rit-n3 ids ensured)')

if __name__ == '__main__':
    main()
