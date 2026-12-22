from itertools import combinations_with_replacement
from math import comb

def build_from_b(d, rho, q, offsets):
    m = d + rho
    c = q*m - rho
    assert c == (q-1)*m + d
    b = [d*2//3 + o for o in offsets]
    x = [m + bi for bi in b]
    assert all(bi > 0 and bi < d for bi in b)
    limit = c + m
    best = {0: 0}
    xs = sorted(x)
    def dfs(start, total):
        if total >= limit:
            return
        r = total % m
        if r not in best or total < best[r]:
            best[r] = total
        for i in range(start, len(xs)):
            nt = total + xs[i]
            if nt >= limit:
                break
            dfs(i, nt)
    dfs(0, 0)
    X = []
    for r in range(m):
        top = c + ((r - c) % m)
        val = best.get(r)
        if val is None or top < val:
            val = top
        X.append(val)
    X = sorted(X)
    assert X[0] == 0 and max(X) == c + m - 1
    def inS(v):
        if v < 0: return False
        return v >= X[v % m]
    P = [m]
    for v in X:
        if v == 0: continue
        dec = False
        for a in range(1, v//2 + 1):
            if inS(a) and inS(v-a):
                dec = True; break
        if not dec:
            P.append(v)
    P = sorted(set(P))
    Pset=set(P)
    def level(y):
        return (y + rho)//m
    prof = [sum(1 for p in P if p < c and level(p)==j) for j in range(1,q)]
    n = sum(prof)
    L = [v for v in range(c) if inS(v)]
    alpha = [0]*(q+1)
    for v in X:
        j = level(v)
        if 0 <= j <= q-1:
            alpha[j] += 1
    alpha[q] = sum(1 for v in X if level(v)==q and v not in Pset)
    Dq = [v for v in range(c,c+m) if inS(v) and any(inS(a) and inS(v-a) for a in range(1,v))]
    dq = len(Dq)
    W0 = n*len(L) - q*dq + rho
    F = W0 - rho
    def phi(q,n):
        tot=0
        if n>=3: tot+=comb(n,3)
        for r in range(4,q):
            if n+r-2>=r: tot+=comb(n+r-2,r)
        return -tot
    return dict(m=m,c=c,q=q,rho=rho,d=d,b=b,x=x,P=P,profile=prof,n=n,Llen=len(L),alpha=alpha,dq=dq,W0=W0,F=F,Phi=phi(q,n),G=F-phi(q,n),X=X)

if __name__=='__main__':
    for D in [2000]:
        d=3*D
        res=build_from_b(d, 2*d, 12, [0,1,11,121])
        print('d',d,'m',res['m'],'c',res['c'],'profile',res['profile'],'n',res['n'],'alpha',res['alpha'],'dq',res['dq'],'F',res['F'],'Phi',res['Phi'],'G',res['G'])
        print('P first',res['P'][:20],'#P',len(res['P']))
