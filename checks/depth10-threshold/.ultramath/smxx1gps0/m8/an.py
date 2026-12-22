import heapq

def analyze(gens, c0):
    m = gens[0]
    lim = c0 + m
    inS = [False]*(lim+1)
    inS[0] = True
    allgens = [g for g in gens if g < c0] + list(range(c0, c0+m))
    for x in range(1, lim+1):
        ok = False
        for g in allgens:
            if g <= x and inS[x-g]:
                ok = True; break
        inS[x] = ok
    dist = [None]*m
    for x in range(lim+1):
        if inS[x]:
            r = x % m
            if dist[r] is None:
                dist[r] = x
    assert all(d is not None for d in dist)
    c = max(dist) - m + 1
    q = (c + m - 1)//m
    rho = q*m - c
    P = [x for x in range(1, c) if inS[x] and not any(inS[a] and inS[x-a] for a in range(1,x))]
    p = [0]*(q)
    for x in P:
        j = (x+rho)//m
        assert 1 <= j <= q-1, (x,j,q)
        p[j] += 1
    n = sum(p)
    Lp = sum((j-1)*p[j] for j in range(1,q))
    d = {}
    for x in dist:
        j = (x+rho)//m
        d[j] = d.get(j,0) + 1
    b = {}
    for j in range(2,q):
        b[j] = d.get(j,0) - p[j]
    b[q] = d.get(q,0)
    W0rho = n*(n-1)*(q-1) - n*Lp + sum((n*(q-j)-q)*b.get(j,0) for j in range(2,q+1))
    Lsize = sum((q-i)*d.get(i,0) for i in range(q))
    dq = m - p[q-1]
    W0 = n*Lsize - q*dq + rho
    assert W0 == W0rho + rho
    print(f"gens={gens} c0={c0}: m={m} c={c} q={q} rho={rho} n={n} prof={p[1:q]} Lp={Lp} W0-rho={W0rho} W0={W0}")

if __name__ == '__main__':
    for gens, c0 in [((88,91,98),795),((106,112,117),1065),((126,133,138),1393),((21,23),233),
                     ((14,36,37),98),((59,62,67),419),((91,),837),((10,36,37),65)]:
        analyze(gens, c0)
