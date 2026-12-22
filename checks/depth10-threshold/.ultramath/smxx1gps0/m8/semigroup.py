from collections import Counter

def analyze(m, gens, c):
    """S = <m, gens> union [c, inf). Requires c >= 1; computes profile etc.
    gens: list of minimal generators (excluding m) all < c? or possibly >=c ignored."""
    gens = [g for g in gens if g < c]
    lim = c + m
    inS = [False]*(lim+1)
    inS[0] = True
    allg = [m] + gens
    for x in range(1, lim+1):
        if x >= c:
            inS[x] = True
            continue
        ok = False
        for g in allg:
            if g <= x and inS[x-g]:
                ok = True; break
        inS[x] = ok
    # Apéry w.r.t. m: minimal in S per residue
    dist = [None]*m
    for x in range(lim+1):
        if inS[x]:
            r = x % m
            if dist[r] is None:
                dist[r] = x
    assert all(d is not None for d in dist), "conductor too large for lim"
    ctrue = max(dist) - m + 1
    assert ctrue == c, (ctrue, c)
    q = (c + m - 1)//m
    rho = q*m - c
    # primitives P = minimal generators of S
    P = [x for x in range(1, c+m) if inS[x] and not any(inS[a] and inS[x-a] for a in range(1, x))]
    p = [0]*(q+1)
    for x in P:
        j = (x + rho)//m
        p[j] += 1
    n = sum(p[1:q])
    Lp = sum((j-1)*p[j] for j in range(1, q))
    # alpha levels
    al = Counter()
    for x in dist:
        j = (x + rho)//m
        al[j] += 1
    Lsize = sum((q-i)*al.get(i,0) for i in range(q))
    dq = m - p[q]
    W0 = n*Lsize - q*dq + rho
    # b_j
    b = {}
    for j in range(2, q):
        b[j] = al.get(j,0) - p[j]
    b[q] = al.get(q,0) - p[q]
    W0rho = n*(n-1)*(q-1) - n*Lp + sum((n*(q-j)-q)*b.get(j,0) for j in range(2,q+1))
    assert W0 == W0rho + rho
    return dict(m=m,c=c,q=q,rho=rho,n=n,Lp=Lp,p=p[1:q],p_q=p[q],W0=W0,W0rho=W0rho,b=b,al=dict(al),P=P)

if __name__ == '__main__':
    tests = [
        (1200, [1315,1323,1335], 10875),
        (88, [91,98], 795),
        (106, [112,117], 1065),
        (126, [133,138], 1393),
        (21, [23], 233),
        (31, [36,37], 160),
    ]
    for m,gens,c in tests:
        r = analyze(m,gens,c)
        print(r['m'],r['q'],r['rho'],r['n'],r['Lp'],'W0rho',r['W0rho'],'W0',r['W0'],'prof',r['p'])
