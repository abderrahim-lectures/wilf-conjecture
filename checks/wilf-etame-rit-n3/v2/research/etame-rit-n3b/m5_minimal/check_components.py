import sys,json,itertools
from collections import Counter
from pathlib import Path
REPO=Path('../../..').resolve()
sys.path.insert(0,str(REPO/'research/etame-rit-n3'))
import ritlib as R
S3=list(itertools.permutations(range(3)))
def canon(X): return min(tuple(sorted((u[p[0]],u[p[1]],u[p[2]]) for u in X)) for p in S3)
def parse_m3(path):
    for line in open(path):
        t=line.split()
        if not t: continue
        m,D,c,nV,vm,ln=map(int,t[:6])
        X=frozenset(tuple(map(int,s.split(','))) for s in t[6:6+ln])
        yield X
def parse_m7(path):
    for line in open(path):
        t=line.split()
        if not t: continue
        m,vm,marg,n1,D=map(int,t[:5])
        X=frozenset(tuple(map(int,s.split(','))) for s in t[5:])
        yield X
shapes={}
data=json.loads((REPO/'research/etame-rit-n3/data/wild_m20.json').read_text())
for r in data:
    X=frozenset(R.shape_from_slices([tuple(s) for s in r['seq']])); shapes.setdefault(canon(X),X)
base=REPO/'research/etame-rit-n3/m3_slice'
for fn in ['wild_box444.txt','wild_box533.txt','wild_box543.txt']:
    for X in parse_m3(base/fn): shapes.setdefault(canon(X),X)
for X in parse_m7(REPO/'research/etame-rit-n3/m7_formal/d4_wild_canon.txt'): shapes.setdefault(canon(X),X)
print('shapes',len(shapes))
hist=Counter(); big=[]
for k,X in shapes.items():
    V,L,E=R.graph_data(X)
    V=list(V); idx={v:i for i,v in enumerate(V)}
    # weighted graph edges with wt>0
    adj=[set() for _ in V]
    for u,v in E:
        wt=(0 if u in L else 1)+(0 if v in L else 1)
        if wt>0:
            a,b=idx[u],idx[v]; adj[a].add(b); adj[b].add(a)
    seen=set(); comps=[]
    for i in range(len(V)):
        if i in seen: continue
        st=[i]; seen.add(i); sz=0
        while st:
            a=st.pop(); sz+=1
            for b in adj[a]:
                if b not in seen: seen.add(b); st.append(b)
        comps.append(sz)
    mc=max(comps) if comps else 0
    hist[mc]+=1
    if mc>18: big.append((len(X),len(V),len(L),sorted(comps,reverse=True)[:5],k))
print('max component size histogram:',dict(sorted(hist.items())))
print('shapes with component>18:',len(big))
for z in big[:10]: print(z[:4])
