from math import gcd, comb

def eval_n2(m, x, c, want_details=False):
    """S = <m,x> u [c,inf), conductor c (c-1 not in <m,x>), n=2 with P cap L = {m,x}.
    Exact invariants via explicit Apéry/level structure. Returns dict or None if not valid."""
    if x <= m or x % m == 0 or x >= c: return None
    # c-1 not in <m,x>?  t in <m,x> iff exists b in [0,m/gcd-1] with t>=bx and t=bx mod m
    d = gcd(x, m); e = m // d
    # check c-1 not in <m,x>
    t = c - 1
    # t in <m,x> iff t >= w[t%m] where w[r] = minimal b*x with bx = r mod m
    # compute w
    w = [None]*m
    for b in range(e):
        r = (b*x) % m
        w[r] = b*x
    if w[t % m] is not None and t >= w[t % m]: return None
    q = -(-c//m); rho = q*m - c
    # Ap(S,m)
    Ap = [min(w[r] if w[r] is not None else 10**18, c + ((r - c) % m)) for r in range(m)]
    if max(Ap) != c + m - 1: return None
    lev = {z: (z + rho)//m for z in Ap}
    # |L| = sum_{z in Ap} (q - lev(z))
    L = sum(q - lev[z] for z in Ap)
    lv = sorted(lev[z] for z in Ap)
    # L as explicit set (for sumset)
    Ls = set()
    B = (c-1)//x
    for b in range(B+1):
        z = b*x
        a = 0
        while z + a*m < c:
            Ls.add(z + a*m); a += 1
    assert len(Ls) == L, (m,x,c,len(Ls),L)
    # primitives below c
    # atoms among L: z in L nonzero is atom iff z - m not in S and ... use sumset
    # compute sumset D cap [0, 2c) via bitmask
    maskL0 = 0
    for z in Ls:
        if z > 0: maskL0 |= (1 << z)
    Dmask = 0
    for z in sorted(Ls):
        if z > 0: Dmask |= (maskL0 << z)
    # top window [c, c+m)
    top = (Dmask >> c) & ((1 << m) - 1)
    d_q = bin(top).count('1')
    # primitives below c: atoms = z in L, z>0, not in D
    Pbelow = [z for z in sorted(Ls) if z > 0 and not ((Dmask >> z) & 1)]
    n = len(Pbelow)
    W0 = n*L - q*d_q + rho
    Phi = n*n - comb(n+q-2, q-1) if q >= 2 else 0
    G = W0 - Phi
    if want_details:
        return dict(m=m,x=x,c=c,q=q,rho=rho,L=L,n=n,d_q=d_q,W0=W0,Phi=Phi,G=G,Pbelow=Pbelow,
                    prof=[sum(1 for z in Pbelow if (z+rho)//m == j) for j in range(q+2)], lv=lv)
    return G, q, n, L, d_q, rho, W0, Phi

if __name__ == '__main__':
    # test on simple cases
    print(eval_n2(7, 12, 35, True))
