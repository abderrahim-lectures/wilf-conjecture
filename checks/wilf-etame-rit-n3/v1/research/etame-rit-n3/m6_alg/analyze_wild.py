import collections
path='../m3/wild_d4_canon.txt'
rows=[]
with open(path) as f:
    for line in f:
        toks=line.split()
        if not toks: continue
        m,D,nc,nV,vm,mm=map(int,toks[:6])
        coords=[tuple(map(int,t.split(','))) for t in toks[6:]]
        assert len(coords)==m
        X=set(coords)
        H=tuple(sum(1 for u in X if sum(u)==d) for d in range(max(sum(u) for u in X)+1))
        e=H[1] if len(H)>1 else 0
        rows.append(dict(m=m,D=D,nc=nc,nV=nV,vm=vm,H=H,X=X))
print('rows',len(rows))
print('m dist',dict(sorted(collections.Counter(r['m'] for r in rows).items())))
print('e dist',collections.Counter(r['H'][1] if len(r['H'])>1 else 0 for r in rows))
print('H dist top',collections.Counter(r['H'] for r in rows).most_common(30))
print('vm dist',dict(sorted(collections.Counter(r['vm'] for r in rows).items())))
# margin range
for r in rows:
    H=r['H']; e=H[1] if len(H)>1 else 0; r['margin']=(e+1)*r['vm']-2*r['D']
print('margin dist',dict(sorted(collections.Counter(r['margin'] for r in rows).items())))
print('worst margins',sorted([(r['margin'],r['m'],r['H'],r['nc'],r['nV'],r['vm']) for r in rows])[:20])
# max m
print('m min/max',min(r['m'] for r in rows),max(r['m'] for r in rows))
