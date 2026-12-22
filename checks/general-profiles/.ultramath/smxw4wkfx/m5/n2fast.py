from math import gcd, comb

def N_count(T, m, x):
    """|<m,x> cap [0,T)|"""
    if T <= 0: return 0
    B = (T-1)//x
    tot = 0
    for b in range(B+1):
        tot += (T-1-b*x)//m + 1
    return tot

def wvec(m, x):
    d = gcd(x,m); e = m//d
    w = [None]*m
    for b in range(e):
        w[(b*x) % m] = b*x
    return w

def eval_case(m, x, c):
    """n=2 case; returns (G, q, rho, L, d_q)"""
    q = -(-c//m); rho = q*m - c
    w = wvec(m,x)
    t = c-1
    if w[t % m] is not None and t >= w[t % m]: return None  # c-1 in <m,x>
    L = N_count(c, m, x)
    dd = N_count(c+m, m, x) - L
    d_q = dd
    W0 = 2*L - c + q*(m - d_q)
    G = W0 - (4 - q)
    return G, q, rho, L, d_q, W0

if __name__ == '__main__':
    best = {}
    cnt = 0
    for m in range(3, 41):
        for x in range(m+1, 10*m):
            if x % m == 0: continue
            w = wvec(m,x)
            mx = max(v for v in w if v is not None)
            qs = range(4, 13)
            for q in qs:
                for c in range((q-1)*m+1, q*m+1):
                    if c <= x or c > mx: continue
                    r = eval_case(m,x,c)
                    if r is None: continue
                    G, qq, rho, L, dq, W0 = r
                    # check profile: P cap L = {m,x}; p_{q-1}=0
                    # p_{q-1} = #{z in [c-m,c): atom in S} = |L| of [c-m,c) not in L+L
                    # atoms in [c-m,c): z in <m,x> cap [c-m,c) minus (L+L)
                    # compute directly
                    # z in [c-m,c): z in S always; atom iff z not sum of two nonzero S-elements < c
                    # do small bitset
                    Ls = set()
                    Bb = (c-1)//x
                    for b in range(Bb+1):
                        z = b*x
                        while z < c:
                            Ls.add(z); z += m
                    mask0 = 0
                    for z in Ls:
                        if z>0: mask0 |= (1<<z)
                    Dmask = 0
                    for z in Ls:
                        if z>0: Dmask |= (mask0 << z)
                    patoms = [z for z in range(max(1,c-m), c) if z in Ls and not ((Dmask>>z)&1)]
                    if len(patoms) != 0: continue
                    # concentrated iff x < 2m - rho  (x in I_1)
                    conc = (x < 2*m - rho)
                    cnt += 1
                    key = (q, conc)
                    if key not in best or G < best[key][0]:
                        best[key] = (G, m, x, c, rho, L, dq, W0)
    print("cases:", cnt)
    for key in sorted(best):
        print(key, best[key])
