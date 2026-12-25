import collections, math
def factor_primes(n):
    ps=[]; d=2
    while d*d<=n:
        if n%d==0: ps.append(d); n//=d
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
    Xp=[tuple(c%p for c in u) for u in X]
    need=m//p
    # enumerate nonzero a in F_p^3
    for a in __import__('itertools').product(range(p),repeat=3):
        if a==(0,0,0): continue
        cnt=[0]*p
        for u in Xp:
            cnt[(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%p]+=1
        if all(c==need for c in cnt): return True,a
    return False,None
cnt=collections.Counter(); survivors=[]
for m,D,nc,nV,vm,X in rows:
    ok=True; reasons=[]
    for p in factor_primes(m):
        good,a=passes(X,m,p)
        if not good: ok=False; reasons.append(p)
    cnt[ok]+=1
    if ok: survivors.append((m,D,nc,nV,vm,X))
print('wild total',len(rows),'pass all prime balance',cnt[True],'fail some',cnt[False])
print('survivors m dist',collections.Counter(s[0] for s in survivors))
# survivors list with m prime vs composite
print('survivor primes',collections.Counter((s[0],len(factor_primes(s[0]))) for s in survivors).most_common(20))
