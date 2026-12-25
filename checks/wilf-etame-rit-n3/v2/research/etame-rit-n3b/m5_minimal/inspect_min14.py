import sys, json, itertools, math
from collections import Counter, defaultdict
from pathlib import Path
REPO=Path('../../..').resolve()
sys.path.insert(0,str(REPO/'research/etame-rit-n3'))
import ritlib as R
S3=list(itertools.permutations(range(3)))
def canon(X): return min(tuple(sorted((u[p[0]],u[p[1]],u[p[2]]) for u in X)) for p in S3)
def is_downset(X):
    X=set(X)
    for u in X:
        for i in range(3):
            if u[i]>0:
                v=list(u); v[i]-=1
                if tuple(v) not in X: return False
    return True

# load m7 all wild and small20; find minimal 14
small=json.loads((REPO/'research/etame-rit-n3/data/wild_m20.json').read_text())
smallshapes=[]
for r in small:
    X=frozenset(R.shape_from_slices([tuple(s) for s in r['seq']]))
    smallshapes.append((r,X))
# minimal among 320 previously 66 labeled -> but with T3 contained in m13 etc.
# Actually canonical minimal among all data: build union from analyze_minimal_all results quickly by parsing all files? We'll recompute minimal in small20 plus m7.
def parse_m7(path):
    rows=[]
    for line in open(path):
        t=line.split()
        if not t: continue
        m,vm,marg,n1,D=map(int,t[:5])
        X=frozenset(tuple(map(int,s.split(','))) for s in t[5:])
        rows.append((m,vm,marg,n1,D,X))
    return rows
m7=parse_m7(REPO/'research/etame-rit-n3/m7_formal/d4_wild_canon.txt')
cand={}
for r,X in smallshapes:
    cand.setdefault(canon(X),(len(X),r['vm'],r['margin'],3,X,'small'))
for m,vm,marg,n1,D,X in m7:
    cand.setdefault(canon(X),(m,vm,marg,n1,X,'m7'))
print('cand small20+m7 orbits',len(cand))
# include boxes? minimal all from earlier 14; let's compute minimal among cand
items=[(k,v) for k,v in cand.items()]
witness=[None]*len(items)
for i,(k,v) in enumerate(items):
    X=v[4]
    for j,(k2,v2) in enumerate(items):
        if v2[0]<v[0]:
            Z=v2[4]
            for p in S3:
                if frozenset((u[p[0]],u[p[1]],u[p[2]]) for u in Z)<=X:
                    witness[i]=j; break
            if witness[i] is not None: break
mins=[i for i in range(len(items)) if witness[i] is None]
print('minimal among small20+m7:',len(mins))
for i in mins:
    k,v=items[i]; X=v[4]; m=v[0]
    degs=Counter(sum(u) for u in X)
    print('\nMIN m',m,'vm',v[1],'marg',v[2],'n1',v[3],'corners',len(R.corners_of(X)))
    print(' X',sorted(X))
    print(' degdist',dict(sorted(degs.items())),'maxcoords',tuple(max(u[i] for u in X) for i in range(3)),'subset_S3?',max(sum(u) for u in X)<=3)
    print(' T3-subset?', any(frozenset({(0,0,0),(1,0,0),(2,0,0),(3,0,0),(0,1,0),(1,1,0),(2,1,0),(0,2,0),(1,2,0),(0,3,0)}) <= frozenset((u[p[0]],u[p[1]],u[p[2]]) for u in X) for p in S3))
    # moments required
    for p in [17]:
        for K in range(1,16):
            sols=[]
            for a in itertools.product(range(p),repeat=3):
                if a==(0,0,0): continue
                ok=True
                for k in range(1,K+1):
                    s=sum(pow((a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%p,k,p) for u in X)%p
                    if s: ok=False; break
                if ok: sols.append(a)
            if not sols:
                print(' moment zero at K=',K); break
print('\nT3 shape:', sorted({(0,0,0),(1,0,0),(2,0,0),(3,0,0),(0,1,0),(1,1,0),(2,1,0),(0,2,0),(1,2,0),(0,3,0)}))
print('T3 invariant:',len({(0,0,0),(1,0,0),(2,0,0),(3,0,0),(0,1,0),(1,1,0),(2,1,0),(0,2,0),(1,2,0),(0,3,0)}))
X_T= frozenset({(0,0,0),(1,0,0),(2,0,0),(3,0,0),(0,1,0),(1,1,0),(2,1,0),(0,2,0),(1,2,0),(0,3,0)})
print('T3 vm, margin', R.vm_net_certificate(X_T)[0], 3*R.vm_net_certificate(X_T)[0]-14)
# Y3 check
def B(r):
    return frozenset({(i,0,k) for i in range(r) for k in range(r) if i+k<=r-1} | {(0,j,k) for j in range(r) for k in range(r) if j+k<=r-1})
Y3=B(4)|{(1,1,0)}
print('Y3 size',len(Y3),'canon in mins?', canon(Y3) in {items[i][0] for i in mins})
for i in mins:
    if items[i][0]==canon(Y3): print('Y3 IS minimal orbit',i)
