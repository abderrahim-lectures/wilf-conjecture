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

def balance_solutions_nonzero(X,q,m):
    sols=[]
    need=m//q
    for a in itertools.product(range(q),repeat=3):
        if a==(0,0,0): continue
        cnt=[0]*q
        for u in X:
            cnt[(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%q]+=1
        if all(c==need for c in cnt):
            sols.append(a)
    return sols

for m in [18,20]:
    print('=== m',m)
    sh=[(r,X) for r,X in rows if r['m']==m]
    for idx,(r,X) in enumerate(sh):
        res={}
        for q in divisors(m):
            if q==1: continue
            sols=balance_solutions_nonzero(X,q,m)
            res[q]=len(sols)
        print(idx, 'seq',r['seq'],'divisor nonzero balance counts',res)
