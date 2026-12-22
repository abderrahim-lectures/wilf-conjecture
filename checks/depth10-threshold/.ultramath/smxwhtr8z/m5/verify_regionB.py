"""Exact verifier for the Region-B near-miss family and witnesses (swarm smxwhtr8z, m5).

All arithmetic is exact Python integer arithmetic. Run:  python3 verify_regionB.py
"""
import json
from ns_tools import apery_ok, in_S, invariants, apery_of_truncated, concentrated_q4

CHECKS = [0]
def ok(cond, msg=""):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError("FAILED: " + str(msg))

def b3_greedy(n):
    """Lexicographically greedy B_3 multiset set of size n (all 3-multiset sums distinct)."""
    A = [0]
    x = 1
    while len(A) < n:
        cand = A + [x]
        sums = set()
        good = True
        for i in range(len(cand)):
            for j in range(i, len(cand)):
                for l in range(j, len(cand)):
                    s = cand[i] + cand[j] + cand[l]
                    if s in sums:
                        good = False
                        break
                    sums.add(s)
                if not good: break
            if not good: break
        if good:
            A.append(x)
        x += 1
    return A

def is_b3_multiset(A):
    sums = set()
    n = len(A)
    for i in range(n):
        for j in range(i, n):
            for l in range(j, n):
                s = A[i] + A[j] + A[l]
                if s in sums:
                    return False
                sums.add(s)
    return True

def regionB_invariants(m, rho, Delta):
    """Exact invariants of S = <m> U {m+d: d in Delta} U [4m-rho, inf)."""
    c = 4 * m - rho
    gens = [m] + [m + d for d in Delta]
    w = apery_of_truncated(gens, m, c)
    assert w is not None, "conductor not achieved"
    inv = invariants(w)
    ok(inv['q'] == 4, "depth 4")
    ok(inv['rho'] == rho)
    ok(inv['c'] == c)
    return inv

def formula_regionB(m, rho, Delta):
    """Exact Region-B formulas for 2*min(Delta)>=m, valid for concentrated depth4."""
    D = set(Delta)
    K = len(D)
    two = set(a + b for a in D for b in D)
    mset = {m} | {m + d for d in D}
    Sig = two - mset
    a3 = len(Sig)
    T = set()
    for d in D:
        for s in Sig:
            tau = d + s
            if m - rho <= tau < 2 * m - rho and tau not in two and tau not in mset:
                T.add(tau)
    a4 = len(T)
    W0 = rho + 3 * K * (K + 1) + (K - 3) * a3 - 4 * a4
    return a3, a4, W0

def verify_family(K, w, verbose=True):
    """Verify the B_3 family theorem for given K>=7 and w>3D."""
    A = b3_greedy(K - 1)
    ok(is_b3_multiset(A), "A B_3")
    Dmax = A[-1]
    ok(w > 3 * Dmax, f"w>3D (w={w},D={Dmax})")
    m = 4 * w
    rho = 0
    X = sorted(set(A + [w]))
    ok(len(X) == K)
    Delta = tuple(2 * w + x for x in X)
    alpha, beta = Delta[0], Delta[-1]
    ok(2 * alpha == m, "2alpha=m")
    ok(2 * beta == m + alpha, "2beta=m+alpha")
    ok(beta <= m - 2, "conductor condition")
    # concentrates/profile by direct construction from generators, checked from definitions
    inv = regionB_invariants(m, rho, Delta)
    a3f, a4f, W0f = formula_regionB(m, rho, Delta)
    ok(inv['alpha'][3] == a3f == K * (K + 1) // 2 - 2, "alpha3 formula")
    ok(inv['alpha'][4] == a4f == (K + 2) * (K + 1) * K // 6 - 2 * K, "alpha4 formula")
    ok(inv['alpha'][2] == 0, "alpha2=0")
    n = inv['n']
    ok(n == K + 1, "n=K+1")
    ok(inv['alpha'][1] == K, "alpha1=K")
    L = (K * K + 7 * K + 4) // 2
    d4 = (K + 1) * (K + 6) * (K - 1) // 6
    ok(inv['L'] == L, "L formula")
    ok(inv['dq'] == d4, "d4 formula")
    ok(inv['pq'] == 4 * w - d4, "pq formula")
    W0 = (K + 1) * (36 + K - K * K) // 6
    ok(inv['W0'] == W0f == W0, "W0 formula")
    ok(W0 < 0, f"W0<0 for K={K}")
    W = inv['W']
    ok(W == W0 + inv['pq'] * (L - 4), "W identity")
    ok(W > 0, "W>0")
    if verbose:
        print(f"  K={K}: D={Dmax}, w={w}, m={m}, Delta={Delta}")
        print(f"       alpha={inv['alpha']}, L={L}, d4={d4}, pq={inv['pq']}, W0={W0}, W={W}")
    return dict(K=K, D=Dmax, w=w, m=m, rho=rho, Delta=list(Delta), alpha=inv['alpha'],
                L=L, d4=d4, pq=inv['pq'], W0=W0, W=W)

# ---------------------------------------------------------------------------
if __name__ == '__main__':
    print("== 1. Explicit small Region-B witness (m=572) ==")
    m, rho, Delta = 572, 0, (286, 287, 290, 299, 318, 357, 429)
    inv = regionB_invariants(m, rho, Delta)
    a3f, a4f, W0f = formula_regionB(m, rho, Delta)
    print("   m=%d rho=%d Delta=%s" % (m, rho, Delta))
    print("   alpha=%s L=%d pq=%d W0=%d W=%d" % (inv['alpha'], inv['L'], inv['pq'], inv['W0'], inv['W']))
    ok(inv['alpha'] == [1, 7, 0, 26, 69], "witness alpha")
    ok(inv['alpha'][3] == a3f == 26 and inv['alpha'][4] == a4f == 69, "witness a3,a4")
    ok(inv['W0'] == W0f == -4 and inv['W'] == 22039, "witness W0,W")
    ok(2 * Delta[0] >= m and 2 * Delta[-1] >= m + Delta[0], "witness in Region B")
    ok(inv['n'] == 8, "witness n=8")
    Pbelow = [x for x in inv['P'] if x < inv['c']]
    ok(len(Pbelow) == 8, "concentrated profile")

    print("== 2. B_3 family theorem (K>=7, w>3D) ==")
    records = []
    for K in [7, 8, 9]:
        A = b3_greedy(K - 1)
        Dmax = A[-1]
        w = 3 * Dmax + 1
        records.append(verify_family(K, w))
    # one larger w for K=7 to show dependence
    records.append(verify_family(7, 500))

    print("== 3. Verify B_3 sets used ==")
    for K in [7, 8, 9]:
        A = b3_greedy(K - 1)
        ok(is_b3_multiset(A), "B3 check")
        print(f"   K={K}: A={A}, 3-sums distinct: {len(set(A[i]+A[j]+A[l] for i in range(len(A)) for j in range(i,len(A)) for l in range(j,len(A))))}")

    out = dict(witness_572=dict(m=m, rho=0, Delta=[286,287,290,299,318,357,429],
                               alpha=inv['alpha'], L=inv['L'], pq=inv['pq'], W0=inv['W0'], W=inv['W']),
               family=[dict(rec) for rec in records])
    with open('regionB_certificate.json', 'w') as f:
        json.dump(out, f, indent=1)
    print("saved regionB_certificate.json")
    print("ALL CHECKS PASSED (%d)" % CHECKS[0])
