import sys, json, itertools, math, time
from collections import Counter, defaultdict
from pathlib import Path
REPO = Path('../../..').resolve()
sys.path.insert(0, str(REPO/'research/etame-rit-n3'))
import ritlib as R

data = json.loads((REPO/'research/etame-rit-n3/data/wild_m20.json').read_text())
rows=[]
for r in data:
    X=frozenset(R.shape_from_slices([tuple(s) for s in r['seq']]))
    rows.append((r,X))

def divisors(n):
    return [d for d in range(1,n) if n%d==0]

def balanced(X,a,q,m):
    need=m//q
    cnt=[0]*q
    for u in X:
        cnt[(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%q]+=1
    return all(c==need for c in cnt)

def candidate_mod_m(X,m,verbose=False):
    # all a mod m that are balanced mod every proper divisor q|m
    qs=[q for q in divisors(m) if q>1]
    cands=[]
    for a in itertools.product(range(m),repeat=3):
        if a==(0,0,0): continue
        # quick check q from smallest
        ok=True
        for q in qs:
            if not balanced(X,(a[0]%q,a[1]%q,a[2]%q),q,m):
                ok=False; break
        if ok: cands.append(a)
    return cands, qs

def b_alpha(X,alpha):
    Xs=set(X); b=0
    for u in X:
        v=(u[0]+alpha[0],u[1]+alpha[1],u[2]+alpha[2])
        if v not in Xs: b+=1
    return b

alphas=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1),(2,0,0),(0,2,0),(0,0,2),
        (1,-1,0),(1,0,-1),(0,1,-1),(2,1,0),(1,2,0),(2,0,1),(1,0,2),(0,2,1),(0,1,2)]

for m in [18,20]:
    print('==== m',m)
    sh=[(r,X) for r,X in rows if r['m']==m]
    stats=Counter()
    for idx,(r,X) in enumerate(sh):
        cands,qs=candidate_mod_m(X,m)
        if not cands:
            stats['divisor_balance_zero']+=1
            continue
        # check cycle boundary constraints
        bs={al:b_alpha(X,al) for al in alphas}
        def cb_ok(a):
            for al,b in bs.items():
                val=(a[0]*al[0]+a[1]*al[1]+a[2]*al[2])%m
                if math.gcd(val,m)>b: return False
            return True
        cands_cb=[a for a in cands if cb_ok(a)]
        # test injectivity
        inj=[a for a in cands if len({(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%m for u in X})==m]
        inj_cb=[a for a in cands_cb if len({(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%m for u in X})==m]
        stats[(len(cands),len(cands_cb),len(inj))]+=1
        if idx<3 or len(cands)<=30:
            print(' idx',idx,'seq',r['seq'],'cands',len(cands),'after CB',len(cands_cb),'inj',len(inj))
            if idx<3:
                print('   b_alpha',bs)
                print('   cands',cands[:20])
                print('   cands_cb',cands_cb[:20])
    print('stats (cand,afterCB,inj):',dict(stats))
