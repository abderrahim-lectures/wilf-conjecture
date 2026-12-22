def analyze_debug(gens, c0, q_override=None):
    m = gens[0]
    lim = c0 + m
    inS = [False]*(lim+1)
    inS[0] = True
    allgens = [g for g in gens if g < c0] + list(range(c0, c0+m))
    for x in range(1, lim+1):
        inS[x] = any(g <= x and inS[x-g] for g in allgens)
    dist = [None]*m
    for x in range(lim+1):
        if inS[x]:
            r = x % m
            if dist[r] is None:
                dist[r] = x
    c = max(dist) - m + 1
    q = (c + m - 1)//m
    rho = q*m - c
    P = [x for x in range(1, c+m) if inS[x] and not any(inS[a] and inS[x-a] for a in range(1,x))]
    print('m,c,q,rho',m,c,q,rho)
    print('P',P)
    p = [0]*(q+1)
    for x in P:
        j = (x+rho)//m
        p[j] += 1
    print('p levels 0..q',p)
    n = sum(p[1:q])
    Lp = sum((j-1)*p[j] for j in range(1,q))
    d = {}
    for x in dist:
        j = (x+rho)//m
        d[j] = d.get(j,0)+1
    print('alpha levels',sorted(d.items()))
    Lsize = sum((q-i)*d.get(i,0) for i in range(q))
    dq = m - p[q]
    W0 = n*Lsize - q*dq + rho
    print('n',n,'Lp',Lp,'|L|',Lsize,'dq',dq,'W0',W0,'W0-rho',W0-rho)
    b = {}
    for j in range(2,q):
        b[j] = d.get(j,0) - p[j]
    b[q] = d.get(q,0)
    W0rho = n*(n-1)*(q-1) - n*Lp + sum((n*(q-j)-q)*b.get(j,0) for j in range(2,q+1))
    print('b',b,'W0rho formula',W0rho)
analyze_debug((88,91,98),795)
