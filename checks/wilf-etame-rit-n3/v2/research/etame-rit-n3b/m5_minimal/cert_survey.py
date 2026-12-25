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

def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0:
            f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f

def power_vec(X,p):
    # for a, compute histogram? just direct
    pass

def moment_nonzero_count(X,a,p,K):
    # return number of k in 1..K with sum !=0? Actually function
    for k in range(1,K+1):
        s=0
        for u in X:
            v=(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%p
            s=(s+pow(v,k,p))%p
        if s: return False
    return True

def moment_solutions_nonzero(X,p,K):
    sols=[]
    for a in itertools.product(range(p),repeat=3):
        if a==(0,0,0): continue
        if moment_nonzero_count(X,a,p,K):
            sols.append(a)
    return sols

def balance_ok(X,a,q,m):
    cnt=[0]*q
    for u in X:
        cnt[(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%q]+=1
    return all(c==m//q for c in cnt)

def balance_solutions_nonzero(X,q,m):
    sols=[]
    for a in itertools.product(range(q),repeat=3):
        if a==(0,0,0): continue
        if balance_ok(X,a,q,m):
            sols.append(a)
    return sols

summary=Counter(); examples={}
per_shape=[]
for r,X in rows:
    m=r['m']; fac=factor(m)
    cert=[]
    # moment K=min(3,p-2) for p>=5
    moment3_zero=[]
    for p in fac:
        if p>=5:
            K=min(3,p-2)
            sols=moment_solutions_nonzero(X,p,K)
            if not sols:
                moment3_zero.append(p)
    if moment3_zero:
        cert.append(('moment3',tuple(moment3_zero)))
    # prime balance (proper or any prime) nonzero
    bal_zero=[]
    for p in fac:
        sols=balance_solutions_nonzero(X,p,m)
        if not sols:
            bal_zero.append(p)
    if bal_zero:
        cert.append(('prime_balance',tuple(bal_zero)))
    # prime power balance for proper q=p^e < m
    pp_zero=[]
    for p,e in fac.items():
        for ee in range(1,e+1):
            q=p**ee
            if q>=m: continue
            sols=balance_solutions_nonzero(X,q,m)
            if not sols:
                pp_zero.append(q)
    if pp_zero:
        cert.append(('proper_pp_balance',tuple(pp_zero)))
    # mod 2 balance specifically
    if 2 in fac:
        sols=balance_solutions_nonzero(X,2,m)
        has2=bool(sols)
    else: has2=None
    # mod 4 etc
    key=(m, tuple(c[0] for c in cert))
    summary[key]+=1
    per_shape.append((r,X,cert,has2))
    if not cert:
        examples.setdefault(m,[]).append((r,X,has2))

print('Summary by (m, cert types):')
for k,v in sorted(summary.items()):
    print(k,v)
print('\nUncovered (no simple balance/moment3 cert):', sum(len(v) for v in examples.values()))
for m,v in sorted(examples.items()):
    print(' m',m,'count',len(v),'has mod2 balance sol?',Counter(x[2] for x in v))
    for r,X,has2 in v[:5]:
        print('   seq',r['seq'],'has2',has2)

# detail for m=18,21,25,27,29 etc: counts of nonzero balance/moment solutions
print('\nDetailed prime power balance solution counts for composite moduli:')
for m in [18,20,21,25,27,29,30]:
    print('m',m)
    sh=[(r,X) for r,X in rows if r['m']==m]
    for r,X in sh[:2]:
        print(' seq',r['seq'])
        for p,e in factor(m).items():
            for ee in range(1,e+1):
                q=p**ee
                sols=balance_solutions_nonzero(X,q,m)
                print('   q',q,'nonzero_bal',len(sols),'sample',sols[:3])
            K=min(3,p-2)
            if p>=5:
                print('   p',p,'moment K',K,'nonzero sols',len(moment_solutions_nonzero(X,p,K)))
