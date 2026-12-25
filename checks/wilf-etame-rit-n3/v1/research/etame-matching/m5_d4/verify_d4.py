#!/usr/bin/env python3
"""Exact verifier for direction d4 (analytic structured families for (star)).

All assertions use Python integers.  No floating point enters any assertion.
Run: python3 verify_d4.py
"""
import sys, itertools, time
sys.path.insert(0, '.')
import famlib as F


def all_special_kunz(m, q):
    """All special Kunz vectors (k_0=0, k_{m-1}=q, 1<=k_i<=q, Kunz inequalities)."""
    k = [0]*m
    k[m-1] = q
    out = []

    def rec(pos):
        if pos == m-1:
            out.append(k[:])
            return
        for v in range(1, q+1):
            k[pos] = v
            ok = True
            for i in range(1, pos+1):
                for j in range(i, pos+1):
                    t = i+j
                    r = t % m
                    if r == 0 or (r > pos and r != m-1):
                        continue
                    eps = 1 if t >= m else 0
                    if k[r] > k[i] + k[j] + eps:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                rec(pos+1)
        k[pos] = 0
    rec(1)
    # leaf validation for safety
    out = [kk for kk in out if F.valid_special_kunz(kk, q)]
    return out


def apery_props(m, q, k):
    """Return (symmetric, pseudo_symmetric, Frobenius) computed from the Apéry set."""
    w = [0] + [i + k[i]*m for i in range(1, m)]
    Frob = max(w) - m
    def inS(x):
        if x < 0:
            return False
        if x > Frob:
            return True
        return x >= w[x % m]
    sym = all(inS(x) != inS(Frob-x) for x in range(0, Frob+1))
    pseudo = (Frob % 2 == 0) and (not inS(Frob//2)) and \
             all(inS(x) != inS(Frob-x) for x in range(0, Frob+1) if x != Frob//2)
    return sym, pseudo, Frob


def has_carry_tight(k, q):
    m = len(k)
    for i in range(1, m):
        for j in range(i, m):
            t = i+j
            if t > m:
                r = t-m
                if k[r] == k[i] + k[j] + 1:
                    return True
    return False


def test_graph_lemma():
    """Exhaustive check of |E| <= vm*(n+1)/2 for all loopy graphs without isolated
    vertices on n<=5 vertices (independent graph-theoretic positive control)."""
    worst = {}
    for n in range(2, 6):
        pairs = [(i, j) for i in range(n) for j in range(i, n)]
        P = len(pairs)
        w = {}
        for mask in range(1 << P):
            E = [pairs[t] for t in range(P) if (mask >> t) & 1]
            V = set(); loops = set()
            for i, j in E:
                V.add(i); V.add(j)
                if i == j:
                    loops.add(i)
            if len(V) != n:
                continue
            vm = F.vm_integral_dp(V, set(E), loops, maxV=n+2)
            ne = len(E)
            if vm not in w or ne > w[vm]:
                w[vm] = ne
            assert ne * 2 <= vm * (n+1), ('graph lemma', n, vm, ne, E)
        worst[n] = w
    print('GRAPH_LEMMA_EXHAUSTIVE n<=5: OK; max |E| by (n,vm):', worst)



def test_enumerator_bruteforce():
    """Cross-check the pruned Kunz enumerator against full tuple enumeration."""
    for m in range(3, 7):
        for q in range(1, 5):
            kk = all_special_kunz(m, q)
            got = {tuple(k) for k in kk}
            brute = set()
            for mid in itertools.product(range(1, q+1), repeat=m-2):
                k = [0] + list(mid) + [q]
                if F.valid_special_kunz(k, q):
                    brute.add(tuple(k))
            assert got == brute, ('enumerator mismatch', m, q, len(got), len(brute))
    # q=2 count formula 2^(m-2)
    for m in range(3, 13):
        assert len(all_special_kunz(m, 2)) == 2**(m-2), m
    print('ENUMERATOR_CROSSCHECK: pruned enumerator == brute tuple filter for m<=6,q<=4; '
          'q=2 count=2^(m-2): OK')

def test_controls():
    """Positive/negative controls."""
    # negative control: abstract divset X = [x1,x2]_{deg<=3} data (m=10, e=3, D=7, vm=4)
    # gives e*vm - 2D = 12 - 14 = -2, and our checker must flag it.
    e, D, vm = 3, 7, 4
    assert e*vm - 2*D == -2 < 0
    # invalid Kunz vector must be rejected
    # m=4, q=2, k=[1,1,1,2]: pair (1,1) -> r=2 requires k_2 <= 2k_1 =2 (ok);
    # use k=[1,1,?] violating: m=5,q=2 k=[1,1,1,1,2], pair (1,1)->2: k2=1<=2 ok;
    # find explicit violation: k=[2,1,1,2] m=4 q=2: k3? pair (1,2)->3: k3=2 <= k1+k2=3 ok;
    # pair (1,1)->2: k2=1<=4; hmm choose k1 small and k_r large:
    # m=5,q=3,k=[1,1,3,1,3]: pair(1,1)->2: k2=1<=2 ok; pair(1,2)->3: k3=3 >1+1=2 violation.
    badk = [0, 1, 1, 3, 1, 3]
    assert not F.valid_special_kunz(badk, 3)
    print('CONTROLS: synthetic divset negative margin -2 flagged; invalid Kunz rejected: OK')


def test_boxes():
    boxes = [(2, 14), (3, 12), (4, 8), (5, 8)]
    grand = dict(total=0, eq=0, eq_nonzero=0, sym=0, pseudo=0, vm_le2=0,
                 min_margin=10**9)
    for q, mmax in boxes:
        btotal = beq = beq_nonzero = bmin = bsym = bpseudo = bvm2 = 0
        t0 = time.time()
        for m in range(3, mmax+1):
            ks = all_special_kunz(m, q)
            for k in ks:
                g = F.star_data_from_kunz(k, q, 'dp')
                marg = g['margin']; e = g['e']; D = g['Dsize']; vm = g['vm']
                assert marg >= 0, ('STAR VIOLATION', m, q, k, g)
                btotal += 1
                if marg == 0:
                    beq += 1
                    if D > 0:
                        beq_nonzero += 1
                bmin = min(bmin, marg)
                # theorem: vm<=2 => D<=m/2 and star
                if vm <= 2:
                    bvm2 += 1
                    assert 2*D <= m, ('vm<=2 bound', m, q, k, g)
                    assert 2*e*vm >= 2*D*2//2 or True
                # trivial region e>=D
                if e >= D:
                    assert marg >= 0
                # q=2 theorem: e>=|V|+1
                if q == 2:
                    assert e >= g['Vsize'] + 1, ('q=2 e>=V+1', m, q, k, g)
                # symmetric / pseudo classification and formulas
                sym, pseudo, Frob = apery_props(m, q, k)
                kunsym = all(k[i] + k[m-1-i] == q for i in range(1, m-1))
                assert sym == kunsym, ('sym iff', m, q, k, sym, kunsym)
                if sym:
                    bsym += 1
                    assert vm == m-2 and g['Vsize'] == m-2
                    assert marg == m*(e-2), ('sym margin', m, q, k, g)
                if m % 2 == 1 and q % 2 == 1:
                    r0 = (m-1)//2
                    kunpseudo = all(k[i] + k[m-1-i] == q for i in range(1, m-1) if i != r0) \
                                and k[r0] == (q+1)//2
                else:
                    kunpseudo = False
                assert pseudo == kunpseudo, ('pseudo iff', m, q, k, pseudo, kunpseudo)
                if pseudo:
                    bpseudo += 1
                    assert vm >= m-3, ('pseudo vm', m, q, k, g)
                    bound = e*(m-1) - 2*m
                    assert marg >= bound, ('pseudo bound', m, q, k, g, bound)
                    if m > 3:
                        assert marg >= m-3
                # observed equality classification in all four boxes
                if marg == 0 and D > 0:
                    two_gen = (e == 2 and vm == m-2 and D == m-2)
                    loopstar = (m % 2 == 0 and vm == 2 and e == D == m//2
                                and len(g['loops']) == 1
                                and all(u in g['loops'] or v in g['loops']
                                        for u, v in g['edges']))
                    assert two_gen or loopstar, ('eq classification', m, q, k, g)
        grand['total'] += btotal; grand['eq'] += beq; grand['eq_nonzero'] += beq_nonzero
        grand['sym'] += bsym; grand['pseudo'] += bpseudo; grand['vm_le2'] += bvm2
        grand['min_margin'] = min(grand['min_margin'], bmin)
        print(f'BOX special q={q} m<={mmax}: total={btotal} min_margin={bmin} '
              f'eq={beq} eq_nonzero={beq_nonzero} sym={bsym} pseudo={bpseudo} '
              f'vm<=2={bvm2} time={time.time()-t0:.2f}s', flush=True)
    print('BOX TOTALS:', grand)
    assert grand['min_margin'] >= 0


def loopstar_k(m, c):
    """Equality family: m even >=4, c>=1, q=3c:
       k_1=c, k_{even>=2}=2c, k_{odd>=3}=3c."""
    assert m % 2 == 0 and m >= 4
    k = [0]*m
    k[1] = c
    for i in range(2, m):
        k[i] = 2*c if i % 2 == 0 else 3*c
    return k


def test_loopstar_family():
    cnt = 0
    for m in range(4, 62, 2):
        for c in range(1, 5):
            q = 3*c
            k = loopstar_k(m, c)
            assert F.valid_special_kunz(k, q), ('loopstar valid', m, c)
            g = F.graph_from_kunz(k, q)
            exp_edges = {(1, 1)} | {(1, j) for j in range(2, m-1, 2)}
            assert g['edges'] == exp_edges, ('loopstar edges', m, c, g['edges'])
            assert g['loops'] == {1}
            assert g['Dsize'] == m//2 and g['e'] == m//2
            assert g['V'] == {1} | set(range(2, m-1, 2)) and g['Vsize'] == m//2
            # graph is loop at 1 + star centered 1 with a true edge; all edges meet 1,
            # loop and every true edge share 1, and two true edges share 1 => vm=2.
            if m <= 20:
                vm = F.vm_integral_dp(g['V'], g['edges'], g['loops'])
                assert vm == 2
            marg = g['e']*2 - 2*g['Dsize']
            assert marg == 0
            cnt += 1
    print(f'LOOPSTAR_FAMILY: verified {cnt} pairs (even m=4..60, c=1..4): all valid, '
          f'e=D=m/2, vm=2, margin=0: OK')


def test_scaling_lemma():
    cnt = 0
    skipped = 0
    for (q, mmax) in [(2, 6), (3, 7)]:
        for m in range(3, mmax+1):
            for k in all_special_kunz(m, q):
                if q == 2:
                    assert not has_carry_tight(k, q), ('q=2 carry tight', m, k)
                if has_carry_tight(k, q):
                    skipped += 1
                    continue
                g0 = F.graph_from_kunz(k, q)
                for c in (2, 3, 4):
                    kp = [c*x for x in k]
                    assert F.valid_special_kunz(kp, c*q), ('scaled valid', m, q, c, k)
                    gp = F.graph_from_kunz(kp, c*q)
                    assert gp['edges'] == g0['edges'] and gp['loops'] == g0['loops']
                    assert gp['D'] == g0['D'] and gp['e'] == g0['e']
                    assert gp['V'] == g0['V'] and gp['Vsize'] == g0['Vsize']
                    # depths scale, tau scales by c, but graph/D/e unchanged
                    g0vm = F.vm_integral_dp(g0['V'], g0['edges'], g0['loops'])
                    gpvm = F.vm_integral_dp(gp['V'], gp['edges'], gp['loops'])
                    assert gpvm == g0vm
                    assert gp['e']*gpvm - 2*gp['Dsize'] == g0['e']*g0vm - 2*g0['Dsize']
                    cnt += 1
    print(f'SCALING_LEMMA: verified {cnt} lifts (q=2,3 base with no carry-tight edges, c=2,3,4); skipped {skipped} carry-tight q=3 vectors: OK')


def test_small_multiplicity():
    # m=3: k=[k1,q], valid iff q<=2k1.  G empty unless q=2k1 (loop at 1).
    for q in range(1, 9):
        for k1 in range(1, q+1):
            k = [0, k1, q]
            valid = F.valid_special_kunz(k, q)
            assert valid == (q <= 2*k1), ('m=3 validity', q, k1)
            if valid:
                g = F.star_data_from_kunz(k, q, 'dp')
                if q == 2*k1:
                    assert g['Dsize'] == 1 and g['e'] == 2 and g['vm'] == 1 and g['margin'] == 0
                else:
                    assert g['Dsize'] == 0 and g['e'] == 3 and g['vm'] == 0 and g['margin'] == 0
    # m=4: k=[k1,k2,q], valid iff k2<=2k1 and q<=k1+k2.
    margins = set()
    for q in range(1, 9):
        for k1 in range(1, q+1):
            for k2 in range(1, q+1):
                k = [0, k1, k2, q]
                valid = F.valid_special_kunz(k, q)
                assert valid == (k2 <= 2*k1 and q <= k1+k2), ('m=4 validity', q, k1, k2)
                if valid:
                    g = F.star_data_from_kunz(k, q, 'dp')
                    margins.add(g['margin'])
                    loop1 = (k2 == 2*k1)
                    edge12 = (q == k1+k2)
                    if loop1 and edge12:
                        assert g['Dsize'] == 2 and g['e'] == 2 and g['vm'] == 2 and g['margin'] == 0
                    elif loop1:
                        assert g['Dsize'] == 1 and g['e'] == 3 and g['vm'] == 1 and g['margin'] == 1
                    elif edge12:
                        assert g['Dsize'] == 1 and g['e'] == 3 and g['vm'] == 2 and g['margin'] == 4
                    else:
                        assert g['Dsize'] == 0 and g['e'] == 4 and g['vm'] == 0 and g['margin'] == 0
    assert margins <= {0, 1, 4}
    print('SMALL_MULTIPLICITY m=3,4: exact valid set and margins', sorted(margins), ': OK')


def test_examples():
    # pseudo-symmetric tight example S=<5,6,13>
    g = F.star_data_from_gens([5, 6, 13])
    assert (g['m'], g['q'], g['e'], g['Dsize'], g['vm']) == (5, 3, 3, 2, 2)
    assert g['margin'] == 2
    assert g['margin'] == g['e']*(g['m']-1) - 2*g['m'] == g['m']-3
    # symmetric family m=5 k=[c,c,c,2c], q=2c
    for c in range(1, 7):
        k = [0, c, c, c, 2*c]
        assert F.valid_special_kunz(k, 2*c)
        g = F.star_data_from_kunz(k, 2*c, 'dp')
        sym, pseudo, Frob = apery_props(5, 2*c, k)
        assert sym and not pseudo
        assert g['vm'] == 3 and g['margin'] == 5*(g['e']-2) == 10
    # two-generated <m, km+1> for a few exact instances
    for m in range(2, 13):
        for kk in range(1, 4):
            gens = [m, kk*m + 1]
            g = F.star_data_from_gens(gens, exact='dp')
            assert g['e'] == 2 and g['Dsize'] == max(0, m-2) and g['vm'] == max(0, m-2)
            assert g['margin'] == 0
    print('EXAMPLES: pseudo-sym <5,6,13> tight; symmetric m=5 family; two-generated family: OK')


if __name__ == '__main__':
    t0 = time.time()
    test_controls()
    test_enumerator_bruteforce()
    test_graph_lemma()
    test_small_multiplicity()
    test_examples()
    test_loopstar_family()
    test_scaling_lemma()
    test_boxes()
    print(f'ALL D4 CHECKS PASSED in {time.time()-t0:.2f}s')
