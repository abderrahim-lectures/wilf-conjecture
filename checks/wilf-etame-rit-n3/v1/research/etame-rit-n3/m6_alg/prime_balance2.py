import collections, math, itertools
def factor_primes(n):
    ps=[]; d=2
    while d*d<=n:
        if n%d==0:
            ps.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1: ps.append(n)
    return ps
rows=[]
for line in open('../m3/wild_d4_canon.txt'):
    t=line.split()
    if not t: continue
    m,D,nc,nV,vm,mm=map(int,t[:6])
    X=[tuple(map(int,x.split(','))) for x in t[6:]]
    rows.append((m,D,nc,nV,vm,X))
def passes(X,m,p):
    need=m//p
    # precompute coefficients of X mod p
    Xp=[tuple(c%p for c in u) for u in X]
    for a in itertools.product(range(p),repeat=3):
        if a==(0,0,0): continue
        cnt=[0]*p
        for u in Xp:
            cnt[(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%p]+=1
        if all(c==need for c in cnt): return True
    return False
cnt=collections.Counter(); survivors=[]; failby=collections.Counter()
for m,D,nc,nV,vm,X in rows:
    ps=[p for p in factor_primes(m) if p<=7]
    ok=True; fails=[]
    for p in ps:
        if not passes(X,m,p): ok=False; fails.append(p)
    cnt[ok]+=1
    if fails: failby[tuple(fails)]+=1
    if ok: survivors.append((m,D,nc,nV,vm,X,ps))
print('wild total',len(rows),'pass small-prime balances',cnt[True],'fail',cnt[False])
print('fail reasons',failby.most_common(10))
print('survivors m dist',collections.Counter(s[0] for s in survivors).most_common(20))
print('survivors composite?',[(s[0],s[6]) for s in survivors if any(p in (2,3,5,7) for p in factor_primes(s[0]))][:20])
