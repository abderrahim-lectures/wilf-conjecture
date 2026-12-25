import json, itertools, math, time
from collections import Counter
from pathlib import Path
left=json.loads(Path('leftovers_phase1.json').read_text())
def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def divisors(n): return [d for d in range(2,n) if n%d==0]
def balanced(X,a,q,m):
    need=m//q; cnt=[0]*q
    for u in X: cnt[(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%q]+=1
    return all(c==need for c in cnt)
def b_alpha(Xs,al): return sum(1 for u in Xs if (u[0]+al[0],u[1]+al[1],u[2]+al[2]) not in Xs)

t0=time.time(); res=Counter(); hard=[]
for ii,r in enumerate(left):
    m=r['m']; Xs=set(map(tuple,r['X'])); X=frozenset(Xs)
    qs=divisors(m)
    cands=[a for a in itertools.product(range(m),repeat=3) if a!=(0,0,0) and all(balanced(X,(a[0]%q,a[1]%q,a[2]%q),q,m) for q in qs)]
    if not cands: res['empty']+=1; continue
    R=4
    alphas=[al for al in itertools.product(range(-R,R+1),repeat=3) if al!=(0,0,0)]
    bs={al:b_alpha(Xs,al) for al in alphas}
    # sort by tightness b (ascending)
    alive=list(cands); cuts=[]
    for al,b in sorted(bs.items(), key=lambda kv:kv[1]):
        if not alive: break
        new=[a for a in alive if math.gcd((a[0]*al[0]+a[1]*al[1]+a[2]*al[2])%m,m)<=b]
        if len(new)<len(alive):
            cuts.append((al,b,len(alive),len(new))); alive=new
    if not alive:
        res['cb4']+=1
    else:
        res['hard']+=1
        hard.append((m,r,cands,alive,Xs))
        print('HARD idx',ii,'m',m,'cands',len(cands),'alive',len(alive),'X',sorted(Xs))
print('elapsed',round(time.time()-t0,1),'res',dict(res))
# try moment mod m filters on hard
def powsum(X,a,mod,k):
    s=0
    for u in X:
        v=(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%mod
        s+=pow(v,k,mod)
    return s%mod
def targetsum(mod,k):
    return sum(pow(r,k,mod) for r in range(mod))%mod
res2=Counter()
for m,r,cands,alive,Xs in hard:
    X=frozenset(Xs)
    # check power sum congruences mod m for k=1..10 on alive
    alive2=list(alive); cuts=[]
    for k in range(1,11):
        tgt=targetsum(m,k)
        new=[a for a in alive2 if powsum(X,a,m,k)==tgt]
        if len(new)<len(alive2):
            cuts.append((k,len(alive2),len(new))); alive2=new
        if not alive2: break
    if not alive2: res2['moment_mod_m_elim']+=1
    else:
        res2['still']+=1
        print(' still alive after mod-m moments: m',m,'count',len(alive2),'cuts',cuts,'X',sorted(Xs))
        print('  alive sample',alive2[:10])
print('res2',dict(res2))
