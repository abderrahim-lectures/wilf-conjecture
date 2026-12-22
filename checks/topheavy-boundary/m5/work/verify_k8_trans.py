#!/usr/bin/env python3
"""Exact verification from definitions of the 189 K=8 translation-family witnesses."""
import re, os, hashlib
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "outputs")

def evaluate_from_definitions(m, rho, Delta):
    Delta = tuple(sorted(Delta))
    K = len(Delta)
    assert K == 8
    tau = m - rho
    assert 0 <= rho < m
    assert len(set(Delta)) == K
    assert all(1 <= d < tau for d in Delta)
    c = 4 * m - rho
    lim = c + m
    gens = [m] + [m + d for d in Delta]
    reach = bytearray(lim)
    reach[0] = 1
    for x in range(lim):
        if reach[x]:
            for g in gens:
                if x + g < lim:
                    reach[x + g] = 1
    assert reach[c - 1] == 0, "conductor smaller than c"
    def inS(x):
        if x < 0: return False
        if x >= c: return True
        return bool(reach[x])
    X = [None] * m
    for x in range(lim):
        if inS(x):
            r = x % m
            if X[r] is None:
                X[r] = x
    for r in range(m):
        assert X[r] is not None
    alpha = [0] * 5
    for x in X:
        j = (x + rho) // m
        assert 0 <= j <= 4, (m, rho, Delta, x, j)
        alpha[j] += 1
    assert alpha[0] == 1
    # primitives up to c+m-1
    P = []
    for x in range(1, lim):
        if not inS(x): continue
        prim = True
        for g in gens:
            if x > g and inS(x - g):
                prim = False; break
        if prim: P.append(x)
    P_L = [x for x in P if x < c]
    assert sorted(P_L) == sorted([m] + [m + d for d in Delta]), "not concentrated at Delta"
    def decomposable(x):
        for g in gens:
            if x > g and inS(x - g): return True
        return False
    p4 = 0
    for x in range(c, c + m):
        if inS(x) and not decomposable(x): p4 += 1
    alpha4D = 0
    for x in X:
        if (x + rho) // m == 4:
            assert inS(x)
            if decomposable(x): alpha4D += 1
    assert alpha[4] == alpha4D + p4
    Lcnt = sum(1 for x in range(c) if inS(x))
    n = len(P_L); e = len(P)
    d4 = sum(alpha[:4]) + alpha4D
    W0 = n * Lcnt - 4 * d4 + rho
    W = e * Lcnt - c
    assert d4 == m - p4
    assert Lcnt == 4 + 3 * K + 2 * alpha[2] + alpha[3]
    assert W == W0 + p4 * (Lcnt - 4)
    return dict(m=m, rho=rho, K=K, c=c, tau=tau, alpha2=alpha[2], alpha3=alpha[3],
                alpha4=alpha4D, p4=p4, d4=d4, L=Lcnt, n=n, e=e, W0=W0, W=W)

hits = []
for line in open(os.path.join(OUT, "k8_trans_valid_all.out")):
    m = re.match(r"HIT sig=\((\d+),(\d+),(\d+)\) defect=(\d+) zeta=(-?\d+) delta=(-?\d+) rho=(\d+) X=\(([^)]*)\)", line.strip())
    assert m, line
    a2, a3, a4, defect, zeta, delta, rho = map(int, m.groups()[:7])
    X0 = list(map(int, m.group(8).split(',')))
    assert len(X0) == 8 and X0[0] == 0
    assert delta == zeta + rho
    # Choose B large enough that Delta = B+X0 lies in [1,tau), tau=2B+zeta
    B = 4 * max(X0) + 4 * abs(zeta) + 4 * rho + 100
    tau = 2 * B + zeta
    assert all(1 <= B + x < tau for x in X0), (B, X0, zeta)
    mm = tau + rho
    assert mm > 0
    Delta = [B + x for x in X0]
    r = evaluate_from_definitions(mm, rho, Delta)
    assert (r['alpha2'], r['alpha3'], r['alpha4']) == (a2, a3, a4), (line, r)
    assert r['p4'] > 0, line
    assert r['W0'] < 0, (line, r['W0'])
    assert r['W'] > 0, (line, r['W'])
    hits.append((a2, a3, a4, B, mm, rho, tuple(Delta), r['W0'], r['W'], r['p4']))

assert len(hits) == 189 and len(set(h[:3] for h in hits)) == 189
nonforced = set(tuple(map(int, l.split()[:3])) for l in open(os.path.join(OUT, "k8_nonforced224.txt")) if l.strip())
assert set(h[:3] for h in hits).issubset(nonforced)
print("All 189 K=8 translation-family witnesses recomputed from definitions:")
print("  distinct signatures:", len(set(h[:3] for h in hits)), "(all in nonforced224)")
print("  all concentrated, conductor c=4m-rho, signature exact, p4>0, W0<0<W")
canon = "\n".join("WITNESS (%d,%d,%d) B=%d m=%d rho=%d Delta=(%s) W0=%d W=%d p4=%d" %
                  (h[0], h[1], h[2], h[3], h[4], h[5], ",".join(map(str, h[6])), h[7], h[8], h[9])
                  for h in sorted(hits)) + "\n"
open(os.path.join(OUT, "k8_witnesses_canonical.txt"), "w").write(canon)
print("  sha256(witness canonical):", hashlib.sha256(canon.encode()).hexdigest())
print("  sha256(k8_trans_valid_all.out):", hashlib.sha256(open(os.path.join(OUT, "k8_trans_valid_all.out"), "rb").read()).hexdigest())
print("ALL K8 TRANSLATION WITNESS CHECKS PASSED")
