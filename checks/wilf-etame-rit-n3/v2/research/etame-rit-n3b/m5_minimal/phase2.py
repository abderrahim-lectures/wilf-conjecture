import json, itertools, math, time
from collections import Counter, defaultdict
from pathlib import Path
left=json.loads(Path('leftovers_phase1.json').read_text())
print('leftovers',len(left), 'by m', dict(sorted(Counter(r['m'] for r in left).items())))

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
def b_alpha(Xs,al):
    return sum(1 for u in Xs if (u[0]+al[0],u[1]+al[1],u[2]+al[2]) not in Xs)

t0=time.time()
res=Counter(); survivors=[]
for ii,r in enumerate(left):
    m=r['m']; Xs=set(map(tuple,r['X'])); X=frozenset(Xs)
    qs=divisors(m)
    cands=[]
    for a in itertools.product(range(m),repeat=3):
        if a==(0,0,0): continue
        ok=True
        for q in qs:
            if q==1: continue
            if not balanced(X,(a[0]%q,a[1]%q,a[2]%q),q,m):
                ok=False; break
        if ok: cands.append(a)
    if not cands:
        res['cand_empty']+=1; continue
    alphas=[al for al in itertools.product(range(-2,3),repeat=3) if al!=(0,0,0)]
    bs={al:b_alpha(Xs,al) for al in alphas}
    alive=list(cands); cuts=[]
    for al,b in sorted(bs.items(), key=lambda kv:kv[1]):
        if not alive: break
        new=[a for a in alive if math.gcd((a[0]*al[0]+a[1]*al[1]+a[2]*al[2])%m,m)<=b]
        if len(new)<len(alive):
            cuts.append((al,b,len(alive),len(new))); alive=new
    if not alive:
        res['cand_cb']+=1
        continue
    # direct injectivity check on alive (and also check all cands for safety)
    inj=[]
    for a in cands:
        if len({(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%m for u in Xs})==m:
            inj.append(a)
    if inj:
        print('INJECTIVE FOUND', m, r['seq'] if 'seq' in r else r['X'], inj[:2]); break
    survivors.append((m,r['c'],r['vm'],r['marg'],len(cands),len(alive),cuts[:3],sorted(Xs)))
    res['alive_but_noninj']+=1
    if res['alive_but_noninj']<=20:
        print(' idx',ii,'m',m,'cands',len(cands),'alive after CB',len(alive),'cuts',cuts[:3],'X',sorted(Xs))
print('phase2 elapsed',round(time.time()-t0,1),'res',dict(res))
print('survivors',len(survivors))
# summarize candidate sizes per m
print('alive sizes by m:', dict(sorted(Counter((z[0],z[4],z[5]) for z in survivors).items())))
