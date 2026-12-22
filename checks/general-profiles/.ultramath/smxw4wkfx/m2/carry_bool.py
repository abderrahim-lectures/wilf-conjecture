"""Boolean activation sequences + carry inequality (C) of Lemma 3.3
(general-profiles.md), concentrated case.  Min of G_q = W_0-rho-Phi_q."""
from math import comb
from itertools import product

def activation_sequences(q):
    """nondecreasing a_2..a_q with a_r in {1..min(r,q+1-r)} union {inf}."""
    lim = {r: min(r, q + 1 - r) for r in range(2, q + 1)}
    out = []
    INF = q + 5
    def rec(r, prev, acc):
        if r > q:
            out.append(tuple(acc)); return
        for a in range(prev, lim[r] + 1):
            rec(r + 1, a, acc + [a])
        rec(r + 1, INF, acc + [INF])   # once infinite, stays infinite
    rec(2, 1, [])
    return [tuple(q+5 if x > q else x for x in a) for a in out]

def profile(q, n, a):
    B = {r: comb(n + r - 2, r) for r in range(2, q + 1)}
    beta = {}
    for i, r in enumerate(range(2, q + 1)):
        ar = a[i]
        if ar > q: continue
        sig = r + ar - 1
        if sig <= q:
            beta[(sig, r)] = B[r]
    return beta, B

def Gval(q, n, beta, B):
    A = (q - 1) * (n - 1) + sum((q - j) * v for (j, r), v in beta.items() if j <= q - 1)
    D = sum(v for (j, r), v in beta.items())
    return n * A - q * D + comb(n + q - 2, q - 1) - n * n

def carry_ok(q, n, beta, B):
    keys = list(beta.keys())
    for i in range(len(keys)):
        for j2 in range(i, len(keys)):
            (u, r), (v, s) = keys[i], keys[j2]
            t = r + s
            if t > q: continue
            tot = beta[(u, r)] + beta[(v, s)]
            for ell in range(t, min(q, u + v - 2) + 1):
                tot += beta.get((ell, t), 0)
            if tot > B[t] + 1:
                return False
    return True

if __name__ == "__main__":
    for q in range(5, 11):
        seqs = activation_sequences(q)
        for n in range(max(3, q - 2), q + 1):
            best = None; besta = None; cnt = 0
            for a in seqs:
                beta, B = profile(q, n, a)
                if not carry_ok(q, n, beta, B): continue
                cnt += 1
                g = Gval(q, n, beta, B)
                if best is None or g < best:
                    best = g; besta = a
            print(f"q={q} n={n}: #seq={len(seqs)} #carry-ok={cnt} minG={best} at a={besta}")
