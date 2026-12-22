import sys
sys.path.insert(0,'scripts')
from core import gen_kunz, inv, phi
import heapq

def apery_of_gens(gens):
    m = min(gens)
    dist = {0: 0}; pq = [(0,0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > dist.get(r, 10**18): continue
        for g in gens:
            nr = (r + g) % m; nd = d + g
            if nd < dist.get(nr, 10**18):
                dist[nr] = nd; heapq.heappush(pq, (nd, nr))
    return [dist[r] for r in range(m)]

def inv_gens(gens, m):
    Ap = apery_of_gens(sorted(set(gens)))
    return inv(m, tuple((Ap[i]-i)//m for i in range(1, m)))

def run(q0, mmax, nmin):
    rows = []
    for m in range(3, mmax+1):
        for xx in gen_kunz(m, q0, depth=q0):
            iv = inv(m, xx)
            P = iv['P']; c = iv['c']; n = iv['n']; rho = iv['rho']; L = iv['Lsize']; dq = iv['d_q']
            if n < nmin: continue
            for a in P:
                if a >= c or a == m: continue
                iv2 = inv_gens([b for b in P if b != a] + list(range(c, c+m)), m)
                if iv2 is None: continue
                x = L - iv2['Lsize']; y = dq - iv2['d_q']
                Delta = phi(q0, n-1) - phi(q0, n)
                margin = (L + (n-1)*x + Delta) - q0*y
                rows.append((margin, n, x, y, L, Delta, tuple(iv['p'][1:q0]), (a+rho)//m, m))
    rows.sort()
    print(f"q={q0}, m<={mmax}, n>={nmin}: {len(rows)} cases, min margin {rows[0][0] if rows else None}")
    for t in rows[:15]:
        print("  margin %d n=%d x=%d y=%d L=%d Delta=%d prof=%s lvl=%d m=%d" % (t[0],t[1],t[2],t[3],t[4],t[5],t[6],t[7],t[8]))
run(6, 10, 3)
run(7, 10, 3)
