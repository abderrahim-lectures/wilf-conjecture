import sys, json, itertools, hashlib
from collections import Counter, defaultdict
from pathlib import Path
REPO = Path('../../..').resolve()
sys.path.insert(0, str(REPO/'research/etame-rit-n3'))
import ritlib as R

data = json.loads((REPO/'research/etame-rit-n3/data/wild_m20.json').read_text())
shapes = []
for r in data:
    X = R.shape_from_slices([tuple(s) for s in r['seq']])
    shapes.append((r, frozenset(X)))
print('wild shapes', len(shapes))

# minimal under inclusion among the 320 (all wild <=20)
minimal = []
contain_counts = Counter()
for i,(r,X) in enumerate(shapes):
    contained = []
    for j,(r2,Y) in enumerate(shapes):
        if len(Y) < len(X) and Y <= X:
            contained.append(j)
    if not contained:
        minimal.append(i)
    contain_counts[len(contained)] += 1
print('minimal wild count (size<=20):', len(minimal))
print('number of proper wild subsets distribution:', dict(sorted(contain_counts.items())))

def canon(X):
    reps=[]
    for p in itertools.permutations(range(3)):
        reps.append(tuple(sorted(tuple(u[p[i]] for i in range(3)) for u in X)))
    return min(reps)

minshapes = [shapes[i] for i in minimal]
orbs = defaultdict(list)
for r,X in minshapes:
    orbs[canon(X)].append(X)
print('minimal wild S3 orbits:', len(orbs))
for k,(c,Xs) in enumerate(sorted(orbs.items(), key=lambda kv:(len(kv[1][0]),kv[0]))):
    r = next(r for r,X in minshapes if X==Xs[0])
    X = Xs[0]
    print('orbit',k,'size',len(Xs),'m',r['m'],'vm',r['vm'],'margin',r['margin'],'corners',r['corners'],'seq',r['seq'])

# counts of minimal by size / margin
print('minimal by m:', dict(sorted(Counter(len(X) for r,X in minshapes).items())))
print('minimal by margin:', dict(sorted(Counter(r['margin'] for r,X in minshapes).items())))
print('minimal by corners:', dict(sorted(Counter(r['corners'] for r,X in minshapes).items())))

# For all wild shapes, check containment of minimal shapes
cnt_by_m = defaultdict(Counter)
for r,X in shapes:
    ms = [len(Y) for r2,Y in minshapes if Y <= X]
    cnt_by_m[r['m']][min(ms) if ms else None] += 1
print('per m, smallest minimal-wild subset size contained:', {m:dict(v) for m,v in sorted(cnt_by_m.items())})
