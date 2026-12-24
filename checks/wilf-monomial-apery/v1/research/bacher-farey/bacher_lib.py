"""Exact arithmetic library for Bacher 2026 (arXiv:2604.25051v11) and the
project Wilf/Eliahou invariants.  Python integers / fractions only.
"""
from fractions import Fraction
from math import comb, gcd

# ---------- numerical semigroups ----------

def semigroup_from_gens(gens, c):
    """S = <gens> union [c, inf).  Returns boolean membership list of length c+m."""
    gens = sorted(set(g for g in gens if g > 0))
    m = gens[0]
    limit = c + m
    inS = [False] * limit
    inS[0] = True
    # membership below c by DP over generators (a sum of generators has a last summand)
    for x in range(1, min(c, limit)):
        for g in gens:
            if g > x:
                break
            if inS[x - g]:
                inS[x] = True
                break
    # add tail [c, limit)
    for i in range(c, limit):
        inS[i] = True
    return inS, m

def primitive_set(gens, c):
    """Minimal generators of S = <gens> ∪ [c,∞)."""
    inS, m = semigroup_from_gens(gens, c)
    limit = len(inS)
    elems = [i for i in range(1, limit) if inS[i]]
    P = []
    for x in elems:
        # x primitive iff no a,b in S, a,b>0, a+b=x
        prim = True
        for a in elems:
            if a >= x:
                break
            if inS[x - a]:
                prim = False
                break
        if prim:
            P.append(x)
    # note: x >= c+m never primitive; limit = c+m covers all
    return P

def conductor_from_gens(gens, c):
    """True conductor of S = <gens> union [c, inf).  Returns None if c is not
    the true conductor (i.e. c-1 is in <gens>)."""
    inS, m = semigroup_from_gens(gens, c)
    # max gap below c (all >= c are in S)
    gaps = [i for i in range(c) if not inS[i]]
    if not gaps:
        # then S = N possibly; conductor 0? We only use c>=2
        return 0
    return max(gaps) + 1

def analyse(gens, c, check=True):
    """Compute all project invariants of S = <gens> union [c,inf).
    Requires c to be the true conductor when check=True."""
    gens = sorted(set(g for g in gens if g > 0))
    true_c = conductor_from_gens(gens, c)
    if check:
        assert c == true_c, f"given c={c} but true conductor {true_c}"
    P = primitive_set(gens, c)
    m = gens[0]
    assert m == P[0], (m, P[:5])
    inS, _ = semigroup_from_gens(gens, c)
    L = [i for i in range(c) if inS[i]]
    Pleft = [p for p in P if p < c]
    n = len(Pleft)
    e = len(P)
    q = (c + m - 1)//m
    rho = q*m - c
    def level(x):
        return (x + rho)//m
    Pj = {}
    for x in P:
        j = level(x)
        Pj.setdefault(j, []).append(x)
    p_prof = [len(Pj.get(j, [])) for j in range(1, q)]
    p_q = len(Pj.get(q, []))
    for x in P:
        j = level(x)
        assert 0 <= j <= q, (x, j, q, c, m, rho)
    # Apery set: minimal element of S in each residue mod m.
    # S cap [0, c+m) is exactly known from inS (length c+m).
    X = [None]*m
    for x in range(c + m):
        if inS[x]:
            r = x % m
            if X[r] is None:
                X[r] = x
    assert all(x is not None for x in X), "missing residue"
    assert len(set(X)) == m and all(x % m == i for i,x in enumerate(X))
    alpha = [0]*(q+1)
    for x in X:
        j = level(x)
        if j <= q-1:
            alpha[j] += 1
        elif j == q:
            pass
        else:
            raise AssertionError(f"Apery element {x} in level {j} > q")
    Pset = set(P)
    XqP = [x for x in X if level(x) == q and x not in Pset]
    alpha[q] = len(XqP)
    d_q = sum(alpha)
    assert d_q == m - p_q, (d_q, m, p_q, alpha)
    ell = len(L)
    ell_id = sum((q-i)*alpha[i] for i in range(q))
    assert ell == ell_id, (ell, ell_id, alpha, q)
    W0 = n*ell - q*d_q + rho
    W = e*ell - c
    assert W == W0 + p_q*(ell - q), (W, W0, p_q, ell, q)
    return {
        'm': m, 'c': c, 'q': q, 'rho': rho, 'n': n, 'e': e,
        'ell': ell, 'd_q': d_q, 'p_q': p_q, 'alpha': alpha,
        'profile': p_prof, 'Pleft': Pleft, 'P': P, 'L': L,
        'W0': W0, 'W': W, 'Apery': X,
    }

# ---------- Bacher Farey helpers ----------

def farey_predecessor(a, b, h):
    """Predecessor a'/b' of reduced a/b in the Farey sequence of order h.
    Returns (a', b') with a b' - a' b = 1, b' <= h maximal."""
    assert gcd(a, b) == 1 and b <= h
    if b == 1:
        return a*h - 1, h
    # b' ≡ a^{-1} (mod b), 1 <= b' <= h, largest
    inv = pow(a % b, -1, b)
    if inv == 0:
        inv = b
    # solutions inv + k b <= h, largest
    k = (h - inv)//b
    bp = inv + k*b
    ap = (a*bp - 1)//b
    assert a*bp - ap*b == 1 and bp <= h
    return ap, bp

def farey_interval_containing(x, h):
    """Return (a, b, ap, bp) with (ap/bp, a/b] the h-Farey interval containing x."""
    # find least fraction a/b with b <= h and a/b >= x: use Stern-Brocot / simple loop
    # x is a Fraction
    # brute force over b <= h (h modest): choose max a with a/b <= x is floor; need ceil
    best = None
    for b in range(1, h+1):
        # smallest a with a/b >= x
        a = (x.numerator*b + x.denominator - 1)//x.denominator
        # reduce
        g = gcd(a,b)
        aa, bb = a//g, b//g
        if bb > h: continue
        val = Fraction(aa,bb)
        if best is None or val < best[0] or (val == best[0] and bb < best[1]):
            best = (val, aa, bb)
    val, a, b = best
    ap, bp = farey_predecessor(a, b, h)
    return a, b, ap, bp

def bacher_phi(a, b, ap, bp, h):
    """phi_i' = frac(i ap/bp), phi_i = frac(-i a/b) for i=0..h."""
    phip = [Fraction((i*ap) % bp, bp) if bp > 1 else Fraction(0) for i in range(h+1)]
    # frac(i a / b)
    frac_ia = [Fraction((i*a) % b, b) if b > 1 else Fraction(0) for i in range(h+1)]
    phi = [Fraction(0) if frac_ia[i] == 0 else 1 - frac_ia[i] for i in range(h+1)]
    return phip, phi

def multichoose(l, h):
    """((l choose h)) = C(l+h-1, h), with ((–)) = 0 if l=0? Bacher: ((|Δ|/h)) = C(|Δ|+h-1,h)."""
    if l < 0: return 0
    if l == 0:
        return 1 if h == 0 else 0
    return comb(l + h - 1, h)

def E0_forms(h, a, b, l):
    """Compute Bacher's E_0(h,a/b,l) by all four forms (10)-(13)."""
    ap, bp = farey_predecessor(a, b, h)
    phip, phi = bacher_phi(a, b, ap, bp, h)
    s_i = [multichoose(l-1, i) for i in range(h+1)]
    s = multichoose(l, h)
    # (10)
    E10 = -l * sum(phip[h-i]*s_i[i] for i in range(h)) + phip[h]*s
    # (11)
    E11 = -(h-1)*s_i[h] + l*sum(phi[h-i]*s_i[i] for i in range(h)) - phi[h]*s
    # (12): sum_{j=1}^{floor(h phi'_1)} (( l / (h - ceil(j/phi'_1)) ))
    # careful when phi'_1 = 0
    E12 = None
    if phip[1] != 0:
        J = (h*phip[1]).numerator // (h*phip[1]).denominator
        tot = 0
        for j in range(1, J+1):
            val = Fraction(j) / phip[1]
            ce = -((-val.numerator)//val.denominator)  # ceil
            k = h - ce
            tot += multichoose(l, k) if k >= 0 else 0
        E12 = -J*s + l*tot
    else:
        E12 = 0
    # (13)
    E13 = None
    if phi[1] != 0:
        J = (h*phi[1]).numerator // (h*phi[1]).denominator
        tot = 0
        for j in range(1, J+1):
            val = Fraction(j) / phi[1]
            ce = -((-val.numerator)//val.denominator)
            k = h - ce
            tot += multichoose(l, k) if k >= 0 else 0
        E13 = -(h-1)*s_i[h] + J*s - l*tot
    else:
        # limit phi_1 -> 0: (11) with all phi_i = 0
        E13 = -(h-1)*s_i[h]
    return {'E10': E10, 'E11': E11, 'E12': E12, 'E13': E13,
            'phi': phi, 'phip': phip, 's': s, 's_i': s_i, 'ap': ap, 'bp': bp}

def maybe_E0_frac(h, a, b, l):
    """Return E0 as a Fraction (all forms should agree)."""
    r = E0_forms(h, a, b, l)
    vals = [v for v in [r['E10'], r['E11'], r['E12'], r['E13']] if v is not None]
    return vals[0], vals

# ---------- Bacher construction & excess ----------

def bacher_construct(h, a, b, Delta):
    """S_hat(h, a/b, Delta) from Bacher Definition 8.
    Delta: iterable of integers, finite B_h set containing 0. d=max Delta."""
    Delta = sorted(set(Delta))
    assert 0 in Delta and gcd(a,b) == 1 and b <= h
    a, b = a, b
    ap, bp = farey_predecessor(a, b, h)
    d = max(Delta)
    m = (b + bp)*(h*d + 1) - b*bp*d
    base = (a + ap)*(h*d + 1) - a*bp*d
    Gamma = [base + delta for delta in Delta]
    # max Gamma is base+d
    c = h*(base + d) + 1 - m
    gens = sorted(set([m] + Gamma))
    return {'m': m, 'c': c, 'Gamma': Gamma, 'gens': gens,
            'ap': ap, 'bp': bp, 'd': d, 'tau_hat': Fraction((h-b)*(h*d+1), b)}

def bacher_invariants(h, a, b, Delta):
    """Construct S_hat and compute excess x (Bacher's definition) and all invariants."""
    con = bacher_construct(h, a, b, Delta)
    S = analyse(con['gens'], con['c'])
    ap, bp = con['ap'], con['bp']
    # excess x by the formula for lambda in i Gamma, i=0..h-1
    Gamma = [g for g in S['Pleft'] if g != S['m']]
    # check Gamma equals construction Gamma (primitive left generators)
    assert sorted(Gamma) == sorted(con['Gamma']), (sorted(Gamma), sorted(con['Gamma']))
    # h-regular: h Gamma subset [c, c+m)
    from itertools import combinations_with_replacement
    def sumsets(Gamma, h):
        out = {0: {0}}
        for i in range(1, h+1):
            prev = out[i-1]
            cur = set()
            for s in prev:
                for g in Gamma:
                    cur.add(s+g)
            out[i] = cur
        return out
    sums = sumsets(sorted(Gamma), h)
    # check sizes and collisions
    collision_free = True
    sizes = {}
    for i in range(h+1):
        sizes[i] = len(sums[i])
        expected = comb(len(Gamma)+i-1, i)
        if sizes[i] != expected:
            collision_free = False
    # check h Gamma subset [c, c+m)
    hreg = all(S['c'] <= s < S['c'] + S['m'] for s in sums[h])
    # check iGamma for i<h disjoint mod m
    seen = {}
    disj = True
    for i in range(h):
        for s in sums[i]:
            r = s % S['m']
            if r in seen:
                disj = False
            seen[r] = s
    x = 0
    x_exact = 0
    m, c = S['m'], S['c']
    for i in range(h):
        for lam in sums[i]:
            # x(lambda) = ceil((c-lam)/m) - (ceil((h-i)(c+m)/(hm)) - 1)
            q1 = (c - lam + m - 1)//m if c > lam else -((lam - c)//m)
            # careful floor/ceil for negative: use Fraction
            from math import ceil
            q1 = ceil(Fraction(c - lam, m))
            q2 = ceil(Fraction((h-i)*(c+m), h*m)) - 1
            xlam = q1 - q2
            if xlam not in (0,1):
                print("bad xlam", lam, i, xlam)
            x += xlam
            # theta
            theta = lam + ((h-i)*ap)//bp * m - c
            x_th = 0 if theta >= 0 else 1
            if x_th != xlam:
                print("theta mismatch", lam, i, theta, xlam, x_th)
            x_exact += x_th
    # E0 from formula
    E0, vals = maybe_E0_frac(h, a, b, len(Gamma)+1)
    E_pred = E0 + (len(Gamma)+1)*x + S['rho']
    return {'S': S, 'x': x, 'x_exact': x_exact, 'E0': E0, 'E0_vals': vals,
            'E_pred': E_pred, 'collision_free': collision_free and disj,
            'h_regular': hreg, 'sizes': sizes, 'sums': sums,
            'construct': con}
