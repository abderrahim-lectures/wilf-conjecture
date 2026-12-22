"""Test single-generator removal: S' = <P \ {a}> U [c,inf),  a in P cap L.

Check profile(S') = profile(S) with one p_j decreased, n' = n-1, same m,c,q,rho,
and W_0(S) - W_0(S') >= Phi_q(n) - Phi_q(n-1).
Report per level j and per q.
"""
import sys
sys.path.insert(0,'scripts')
from core import gen_kunz, inv, phi
from collections import defaultdict

def apery_of_gens(gens):
    import heapq
    m = min(gens)
    dist = {0: 0}
    pq = [(0,0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > dist.get(r, 10**18): continue
        for g in gens:
            nr = (r + g) % m; nd = d + g
            if nd < dist.get(nr, 10**18):
                dist[nr] = nd; heapq.heappush(pq, (nd, nr))
    return [dist[r] for r in range(m)]

def inv_from_gens(gens, m):
    Ap = apery_of_gens(sorted(set(gens)))
    return inv(m, tuple((Ap[i]-i)//m for i in range(1, m)))

def test(q0, mmax):
    stats = defaultdict(lambda: [0,0])   # level -> [ok, bad]
    bad_ex = []
    for m in range(3, mmax+1):
        for x in gen_kunz(m, q0, depth=q0):
            iv = inv(m, x)
            P = iv['P']; c = iv['c']; n = iv['n']; rho = iv['rho']
            if n < 2: continue
            lvl = lambda b: (b + rho)//m
            for a in P:
                if a >= c: continue           # only a in P cap L
                j = lvl(a)
                gens2 = [b for b in P if b != a] + list(range(c, c+m))
                iv2 = inv_from_gens(gens2, m)
                if iv2 is None: stats[(j,'invalid')][1] += 1; continue
                ok = (iv2['c'] == c and iv2['q'] == q0 and iv2['rho'] == rho
                      and iv2['n'] == n-1)
                prof1 = list(iv['p'][1:q0]); prof2 = list(iv2['p'][1:q0])
                prof2[j-1] += 1
                ok = ok and (prof2 == prof1)
                if ok:
                    need = phi(q0, n) - phi(q0, n-1)
                    ok = (iv['W0'] - iv2['W0'] >= need)
                if ok: stats[j][0] += 1
                else:
                    stats[j][1] += 1
                    if len(bad_ex) < 10:
                        bad_ex.append((m, x, j, tuple(prof1), n, iv["W0"], iv2["W0"] if iv2 else None))
    print(f"q={q0}, m<={mmax}: per-level [ok,bad]:")
    for j in sorted(stats, key=str):
        print("   level", j, stats[j])
    for e in bad_ex: print("   bad:", e)

if __name__ == "__main__":
    test(6, 10)
    test(7, 9)
