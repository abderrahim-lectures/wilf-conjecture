"""Exact checks for the minimal-|L| W0<0 top-strip surgery constraints.

The proof is in REPORT.md.  This script checks:
  (1) the integer feasibility system (I)-(II) from the theorem;
  (2) that q=4,5 have no feasible (s,t);
  (3) exact tables of the minimal n for each q;
  (4) all known W0<0 witnesses from the corpus and the constructed
      non-minimal p_{q-1}=1 witness.
Exact integer arithmetic only.
"""
from fractions import Fraction
from invariants import semigroup_data, semigroup_from_apery


def feasible(s, t, q):
    """System (I),(II) for s=p_{q-1}>=1, t=n-s>=1, q>=4."""
    if s < 1 or t < 1 or q < 4:
        return False
    return (q * (t - 1) >= 2 * s + 3 * t - 2 and
            s * s >= t * q + 2 * t * t - 2 * t + 1)


def search_feasible(tmax=3000, smax=20000):
    best_n = None
    best_q = None
    by_q = {}
    by_n = {}
    sols = []
    for t in range(1, tmax + 1):
        # (I) gives an upper bound on s given q; loop s up to smax
        for s in range(1, smax + 1):
            # from (I): q(t-1) >= 2s+3t-2
            if t == 1:
                continue
            qmin = (2 * s + 3 * t - 2 + (t - 2)) // (t - 1)
            qmin = max(qmin, 4)
            # from (II): tq <= s^2 - 2t^2 + 2t - 1
            qub = (s * s - 2 * t * t + 2 * t - 1) // t
            if qmin > qub:
                continue
            # all q in [qmin,qub] are feasible
            n = s + t
            sols.append((n, qmin, s, t))
            if best_n is None or (n, qmin) < (best_n[0], best_n[1]):
                best_n = (n, qmin, s, t)
            if best_q is None or (qmin, n) < (best_q[0], best_q[1]):
                best_q = (qmin, n, s, t)
            for q in range(qmin, min(qub, 40) + 1):
                if q not in by_q or n < by_q[q][0]:
                    by_q[q] = (n, s, t)
            if n not in by_n or qmin < by_n[n][0]:
                by_n[n] = (qmin, s, t)
            if n not in by_n or q < by_n[n][0]:
                by_n[n] = (q, s, t)
    return best_n, best_q, by_q, by_n, len(sols)


def check_known_witnesses():
    out = []
    # q=7 support {1,2} minimal witness
    S = semigroup_data([14, 36, 37] + list(range(98, 112)))
    out.append(('support12_q7', S))
    # q=4 Region-B compact witness m=572
    B = semigroup_data([572] + [572 + x for x in (286, 287, 290, 299, 318, 357, 429)] + list(range(4 * 572, 5 * 572)))
    out.append(('regionB_m572', B))
    # mixed B3 compact witness m=480
    M = semigroup_data([480, 728, 729, 732, 741, 760, 799, 1194] + list(range(1920, 1920 + 480)))
    out.append(('mixedB3_m480', M))
    # Delgado even depth p=4,6,8,10,12
    for p in (4, 6, 8, 10, 12):
        mu = p * p // 4 + 2 * p + 2
        gamma = 2 * mu - (p // 2 + 4)
        D = semigroup_data([mu, gamma, gamma + 1] + list(range(p * mu, p * mu + mu)))
        out.append(('delgado_q%d' % p, D))
    # even/odd family k=4,q=4 (m=8) and q=5 (m=8)
    for q in (4, 5, 6):
        k = 4
        m = 2 * k
        c = (q - 1) * m + 2
        gens = list(range(m, 2 * m, 2)) + list(range(c + 1, c + 1 + 2 * k, 2))
        out.append(('evenodd_q%d_k4' % q, semigroup_data(gens)))
    # Region-B K=9 child with p_3=1 and W0=-15 (from m=2620 family)
    A = [0, 1, 4, 13, 32, 71, 124, 218]
    w = 3 * max(A) + 1
    m = 4 * w
    Delta = [2 * w + x for x in A + [w]]
    R = semigroup_data([m] + [m + dd for dd in Delta] + list(range(4 * m, 5 * m)))
    xgap = 7942
    r = (xgap + m) % m
    # locate Apéry coordinate equal to xgap+m
    rr = [i for i in range(1, m) if R['X'][i] == xgap + m][0]
    Xp = list(R['X']); Xp[rr] = xgap
    Rc = semigroup_from_apery(Xp)
    out.append(('regionB_K9_base', R))
    out.append(('regionB_K9_child_p3=1', Rc))
    # depth-4 support-{1,2} witness from board finding f13
    D4 = semigroup_data([1310, 1966, 1969, 1978, 1997, 2036, 2089, 3493] + list(range(5240, 5240 + 1310)))
    assert (D4['q'], D4['rho'], D4['L'], D4['n'], D4['dq'], D4['W0'], D4['W']) == \
           (4, 0, 45, 8, 91, -4, 49975)
    assert D4['p'] == [0, 7, 1, 0, 1219]
    c0, m0, q0 = D4['c'], D4['m'], D4['q']
    small = [s for s in range(m0, 2 * m0) if s >= D4['X'][s % m0]]
    Pq = set(w for w in D4['P'] if c0 <= w < c0 + m0)
    maxdelta = 0
    for r in range(1, m0):
        w = D4['X'][r]
        if c0 <= w < c0 + m0 and w - m0 != c0 - 1:
            x = w - m0
            maxdelta = max(maxdelta, len(Pq.intersection({x + s for s in small})))
    assert maxdelta == 7
    assert D4['L'] + D4['n'] + 1 - D4['q'] * maxdelta == 26
    out.append(('d4_support12_q4', D4))
    return out


if __name__ == '__main__':
    print('=== exact feasibility checks of (I)-(II) ===')
    # prove no feasible q=4 or q=5 analytically and confirm by bounded search
    for q in (4, 5):
        found = False
        for t in range(1, 500):
            for s in range(1, 500):
                if feasible(s, t, q):
                    found = True
                    break
            if found:
                break
        assert not found, (q, s, t)
        print('q=%d: no feasible (s,t) (checked t,s<500; algebraic proof in report)' % q)
    best_n, best_q, by_q, by_n, nsol = search_feasible(tmax=200, smax=2000)
    print('feasible tuples (t<=200,s<=2000):', nsol)
    print('min n tuple (n,q,s,t):', best_n)
    print('min q tuple (q,n,s,t):', best_q)
    print('min n by q (q=6..20):')
    for q in range(6, 21):
        print('  q=%2d -> min n=%s' % (q, by_q.get(q)))
    print('min q by n (n=9..25):')
    for n in range(9, 26):
        print('  n=%2d -> min q=%s' % (n, by_n.get(n)))
    print()
    print('=== known W0<0 witnesses ===')
    for name, d in check_known_witnesses():
        q = d['q']
        n, L = d['n'], d['L']
        s = d['p'][q - 1]
        Llow = q + s + 2 * (n - s) - 2
        print('%-22s q=%2d n=%2d L=%3d p_{q-1}=%d W0=%d  L>=Llow:%s' % (
            name, q, n, L, s, d['W0'], L >= Llow))
        if d['W0'] < 0:
            assert s == 0 or not feasible(s, n - s, q), (name, 'minimality constraint failure?')
    print('ALL MINIMALITY-CONSTRAINT CHECKS PASSED')
