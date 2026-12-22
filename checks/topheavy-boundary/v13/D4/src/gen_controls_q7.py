#!/usr/bin/env python3
"""Exact positive-control generator for the q=7 level-freezing search.

Generates actual numerical semigroups (from Kunz/Apery vectors and from
random generating sets), computes their exact signature row in the m7 row
format, and keeps depth q=7 rows.  Used to cross-check the pruned search
against the unpruned indep_search on rows with valid>0 leaves.
All arithmetic exact Python integers.
"""
import itertools, math, random, sys, heapq

def apery_from_gens(m, gens):
    INF = 10**18
    dist = [INF]*m
    dist[0] = 0
    h = [(0,0)]
    gs = [g for g in gens if g % m != 0]
    # use shortest paths mod m with positive weights g
    while h:
        d,r = heapq.heappop(h)
        if d != dist[r]: continue
        for g in gs:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(h,(nd,nr))
    if any(x >= INF for x in dist): return None
    return dist

def apery_from_kunz(m, xs):
    # xs length m-1, 1-indexed x_i = xs[i-1]
    dist = [0]*m
    for i in range(1,m):
        dist[i] = i + m*xs[i-1]
    return dist

def kunz_valid(m, xs):
    x = [0]+list(xs)
    # w_i = i + m x_i for i=1..m-1, w_0=0
    for i in range(1,m):
        for j in range(1,m):
            k = (i+j) % m
            wi = i + m*x[i]
            wj = j + m*x[j]
            wk = 0 if k == 0 else k + m*x[k]
            if wk > wi + wj:
                return False
    return True

def row_from_apery(m, dist, qwant=7):
    mx = max(dist)
    c = mx - m + 1
    q = (c + m - 1)//m
    if q != qwant:
        return None
    rho = q*m - c
    # membership n in S iff dist[n%m] <= n; determine primitives <= c+m-1
    cm = c + m
    inS = [False]*(cm+1)
    for n in range(cm+1):
        inS[n] = (n >= dist[n % m])
    # minimal generators: primitive in S iff not sum of two nonzero S elems
    P = []
    for n in range(1, cm):
        if not inS[n]: continue
        prim = True
        for a in range(1, n//2 + 1):
            if inS[a] and inS[n-a]:
                prim = False
                break
        if prim:
            P.append(n)
    def level(v): return (v + rho)//m
    alpha = [0]*(q+1)
    for v in dist:
        j = level(v)
        if 0 <= j <= q:
            alpha[j] += 1
        else:
            # should not happen for Apery elements <= max(dist) < c+m
            raise RuntimeError('apery level out of range')
    pj = [0]*(q+1)
    for v in P:
        j = level(v)
        if 0 <= j <= q:
            pj[j] += 1
        else:
            raise RuntimeError('primitive level out of range')
    aq = alpha[q] - pj[q]
    a = alpha[1:q]
    p2 = pj[2:q]
    n = sum(pj[0:q])
    e = n + pj[q]
    L = sum((q-i)*alpha[i] for i in range(0,q))
    D = sum(alpha[i]-pj[i] for i in range(2,q))
    delta = sum((q-1-i)*alpha[i] for i in range(1,q-1))
    row = [L] + list(a) + list(p2) + [n,D,delta,aq,pj[q],m,e,rho,0,0]
    return row

def gen_kunz_exhaustive(mmin=2, mmax=8, K=6):
    rows = set()
    total = 0
    for m in range(mmin, mmax+1):
        # prune search using kunz constraints: build x_1..x_{m-1}; simple loops
        # for m<=8, K=6: at most 6^7 = 279936 for m=8
        for xs in itertools.product(range(1,K+1), repeat=m-1):
            if not kunz_valid(m, xs):
                continue
            total += 1
            dist = apery_from_kunz(m, xs)
            row = row_from_apery(m, dist, 7)
            if row is not None:
                rows.add(tuple(row))
    return rows, total

def gen_random_gens(seed=20261222, nrows=4000, mmax=80, max_attempts=400000):
    rnd = random.Random(seed)
    rows = set()
    attempts = 0
    while len(rows) < nrows and attempts < max_attempts:
        attempts += 1
        m = rnd.randint(7, mmax)
        k = rnd.randint(2, 6)
        # choose generators spread to sometimes reach depth 7
        gens = [m] + [rnd.randint(m+1, 9*m) for _ in range(k)]
        if math.gcd(*gens) != 1: continue
        dist = apery_from_gens(m, gens)
        if dist is None: continue
        row = row_from_apery(m, dist, 7)
        if row is not None:
            rows.add(tuple(row))
    return rows, attempts

def gen_random_kunz(seed=20261223, nrows=2000, mmax=80, max_attempts=300000):
    rnd = random.Random(seed)
    rows = set()
    attempts = 0
    while len(rows) < nrows and attempts < max_attempts:
        attempts += 1
        m = rnd.randint(7, mmax)
        # random Kunz vector near small coordinates; build w_i, check closure
        xs = [rnd.randint(1, 8) for _ in range(m-1)]
        if not kunz_valid(m, xs): continue
        dist = apery_from_kunz(m, xs)
        row = row_from_apery(m, dist, 7)
        if row is not None:
            rows.add(tuple(row))
    return rows, attempts

def main():
    out = sys.argv[1] if len(sys.argv) > 1 else 'work/controls_q7.txt'
    rows = set()
    rows_k, tot_k = gen_kunz_exhaustive(2, 8, 6)
    print('kunz exhaustive m=2..8 K=6: valid_semigroups', tot_k, 'q7 rows', len(rows_k))
    rows |= rows_k
    rows_r, att = gen_random_gens(20261222, 3000, 80)
    print('random gens: attempts', att, 'q7 rows', len(rows_r))
    rows |= rows_r
    rows_kr, att2 = gen_random_kunz(20261223, 2000, 80)
    print('random kunz: attempts', att2, 'q7 rows', len(rows_kr))
    rows |= rows_kr
    rows = sorted(rows)
    with open(out,'w') as f:
        for r in rows:
            f.write(' '.join(map(str,r))+'\n')
    print('TOTAL unique q7 control rows', len(rows), 'written to', out)

if __name__ == '__main__':
    main()
