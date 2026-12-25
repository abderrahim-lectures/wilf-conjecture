import sys, json, itertools, math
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

def divisors(n): return [d for d in range(1,n) if n%d==0]
def balanced(X,a,q,m):
    need=m//q; cnt=[0]*q
    for u in X: cnt[(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%q]+=1
    return all(c==need for c in cnt)
def candidate_mod_m(X,m):
    qs=[q for q in divisors(m) if q>1 and q<m]
    cands=[]
    for a in itertools.product(range(m),repeat=3):
        if a==(0,0,0): continue
        if all(balanced(X,(a[0]%q,a[1]%q,a[2]%q),q,m) for q in qs): cands.append(a)
    return cands
def b_alpha(X,alpha):
    Xs=set(X)
    return sum(1 for u in X if (u[0]+alpha[0],u[1]+alpha[1],u[2]+alpha[2]) not in Xs)

for m in [18]:
    sh=[(r,X) for r,X in rows if r['m']==m]
    # precompute alphas sorted by b_alpha? compute b for each shape over range -3..3
    for idx,(r,X) in enumerate(sh):
        cands=candidate_mod_m(X,m)
        if not cands: continue
        alphas=[al for al in itertools.product(range(-3,4),repeat=3) if al!=(0,0,0)]
        bs={al:b_alpha(X,al) for al in alphas}
        # filter iteratively, record which alphas actually cut
        alive=list(cands); cuts=[]
        for al,b in sorted(bs.items(), key=lambda kv: kv[1]):
            if not alive: break
            new=[a for a in alive if math.gcd((a[0]*al[0]+a[1]*al[1]+a[2]*al[2])%m,m)<=b]
            if len(new)<len(alive):
                cuts.append((al,b,len(alive),len(new)))
                alive=new
        print('idx',idx,'seq',r['seq'],'start',len(cands),'final',len(alive),'cuts',cuts[:10])
