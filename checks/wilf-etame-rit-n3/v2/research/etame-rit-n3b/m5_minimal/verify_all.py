#!/usr/bin/env python3
"""Exact verifier for m5 (swarm smy29v7ul):
* minimal wild orbits and deletion lemma on all recorded wild data;
* uniform non-injectivity certificates (moment / divisor-balance / cycle-boundary)
  for all 2,348 wild S3-orbits in the union of exact source datasets;
* exact 2D checks: all n1=2 downsets of area<=25 have unique minimal wild T3,
  every wild one contains T3;
* T3-free 2D check up to area<=50.
All arithmetic is exact integer arithmetic.  No floating point enters any assertion.
"""
import sys, os, json, itertools, math, time, hashlib
from collections import Counter, defaultdict
from pathlib import Path
HERE=Path(__file__).resolve().parent
REPO=HERE/Path('../../..')
sys.path.insert(0, str(REPO/'research/etame-rit-n3'))
import ritlib as R
import networkx as nx

S3=list(itertools.permutations(range(3)))
def canon(X):
    return min(tuple(sorted((u[p[0]],u[p[1]],u[p[2]]) for u in X)) for p in S3)
def is_downset(X):
    X=set(X)
    if (0,0,0) not in X: return False
    for u in X:
        for i in range(3):
            if u[i]>0:
                v=list(u); v[i]-=1
                if tuple(v) not in X: return False
    return True
def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

# ---------- source data ----------
EXPECT_SHA={
 'research/etame-rit-n3/data/wild_m20.json':'82d93c703763584b73eecd3d1ac8e268acf68e94da2441d5ec1c7f709c24ff63',
 'research/etame-rit-n3/m3_slice/wild_box444.txt':'a569d4e077c93da8fd5bfda540756525cb092ec51bd6757f66710f679d8c42c0',
 'research/etame-rit-n3/m3_slice/wild_box533.txt':'86f817ab4c0e56c259878d1a30ef8133cfc3dda95f1e78aabd9debfef295c330',
 'research/etame-rit-n3/m3_slice/wild_box543.txt':'2f14ee33b86267b00b25e7d6c5904bdab7923adfb4eaf54d0906c7696576ccc4',
 'research/etame-rit-n3/m7_formal/d4_wild_canon.txt':'372f6f53ac98322a6c44ca87a81f70d09fedf47594d32514748e4b1d4fa98e91',
}
EXPECT_CERT_SHA='51a896e5cc36ef86a9621cd51ec2b9f25fb88e7c4c4759da166322a9b77ca9a2'

def parse_m3(path):
    rows=[]
    for line in open(path):
        t=line.split()
        if not t: continue
        m,D,c,nV,vm,ln=map(int,t[:6])
        X=frozenset(tuple(map(int,s.split(','))) for s in t[6:6+ln])
        assert len(X)==m and is_downset(X)
        rows.append(dict(m=m,n1=3,c=c,nV=nV,vm=vm,X=X,src=path.name))
    return rows
def parse_m7(path):
    rows=[]
    for line in open(path):
        t=line.split()
        if not t: continue
        m,vm,marg,n1,D=map(int,t[:5])
        X=frozenset(tuple(map(int,s.split(','))) for s in t[5:])
        assert len(X)==m and is_downset(X)
        rows.append(dict(m=m,n1=n1,c=None,nV=None,vm=vm,X=X,src=path.name))
    return rows

def load_wild_orbits():
    for rel,h in EXPECT_SHA.items():
        got=sha256(REPO/rel)
        assert got==h,(rel,got,h)
    raw=[]
    data=json.loads((REPO/'research/etame-rit-n3/data/wild_m20.json').read_text())
    for r in data:
        X=frozenset(R.shape_from_slices([tuple(s) for s in r['seq']]))
        raw.append(dict(m=r['m'],n1=3,c=r['corners'],nV=r['V'],vm=r['vm'],X=X,src='wild_m20'))
    base=REPO/'research/etame-rit-n3/m3_slice'
    raw+=parse_m3(base/'wild_box444.txt')
    raw+=parse_m3(base/'wild_box533.txt')
    raw+=parse_m3(base/'wild_box543.txt')
    raw+=parse_m7(REPO/'research/etame-rit-n3/m7_formal/d4_wild_canon.txt')
    seen={}
    for r in raw:
        k=canon(r['X'])
        if k not in seen: seen[k]=dict(r,canon=k,srcs=[r['src']])
        else:
            assert seen[k]['vm']==r['vm'] and seen[k]['m']==r['m']
            if r['src'] not in seen[k]['srcs']: seen[k]['srcs'].append(r['src'])
    rows=sorted(seen.values(), key=lambda r:(r['m'],r['canon']))
    return rows

# ---------- certificate predicates ----------
def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def divisors(n): return [d for d in range(2,n) if n%d==0]

def check_moment_cert(X,p,K):
    """Assert no nonzero a in F_p^3 has sum (a.u)^k =0 mod p for all k=1..K."""
    pts=list(X)
    S=[sum(u[i] for u in pts)%p for i in range(3)]
    # filter by k=1 exactly
    cur=[]
    if S==[0,0,0]:
        for a in itertools.product(range(p),repeat=3):
            if a!=(0,0,0): cur.append(a)
    else:
        for a in itertools.product(range(p),repeat=3):
            if a==(0,0,0): continue
            if (a[0]*S[0]+a[1]*S[1]+a[2]*S[2])%p==0: cur.append(a)
    assert len(cur)<p**3
    for k in range(2,K+1):
        nxt=[]
        for a in cur:
            s=0
            for u in pts:
                v=(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%p
                s+=pow(v,k,p)
            if s%p==0: nxt.append(a)
        cur=nxt
        if not cur: break
    assert not cur,('moment cert failed',p,K,sorted(X)[:3])

def balanced(X,a,q,m):
    need=m//q; cnt=[0]*q
    for u in X: cnt[(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%q]+=1
    return all(c==need for c in cnt)
def check_divbal_cert(X,q,m):
    for a in itertools.product(range(q),repeat=3):
        if a==(0,0,0): continue
        assert not balanced(X,a,q,m),('divbal cert failed',q)
def candidate_set(X,m):
    qs=divisors(m)
    return [a for a in itertools.product(range(m),repeat=3) if a!=(0,0,0)
            and all(balanced(X,(a[0]%q,a[1]%q,a[2]%q),q,m) for q in qs)]
def b_alpha(Xs,al):
    return sum(1 for u in Xs if (u[0]+al[0],u[1]+al[1],u[2]+al[2]) not in Xs)
CB_R=4
CB_ALPHAS=[al for al in itertools.product(range(-CB_R,CB_R+1),repeat=3) if al!=(0,0,0)]

def check_cand_cb_cert(X,m,expected_candidates=None):
    Xs=set(X)
    cands=candidate_set(X,m)
    if expected_candidates is not None:
        assert len(cands)==expected_candidates,(m,len(cands),expected_candidates)
    if not cands: return 0
    bs={al:b_alpha(Xs,al) for al in CB_ALPHAS}
    alive=list(cands)
    for al,b in sorted(bs.items(), key=lambda kv:(kv[1],kv[0])):
        if not alive: break
        alive=[a for a in alive if math.gcd((a[0]*al[0]+a[1]*al[1]+a[2]*al[2])%m,m)<=b]
    assert not alive,('cand+cb failed',m,len(alive))
    return len(cands)

# ---------- 2D helpers ----------
def shape2d(p): return frozenset((i,j,0) for i,h in enumerate(p) for j in range(h))
def contains_T3(p): return len(p)>=4 and p[0]>=4 and p[1]>=3 and p[2]>=2 and p[3]>=1
T3=frozenset({(0,0,0),(1,0,0),(2,0,0),(3,0,0),(0,1,0),(1,1,0),(2,1,0),(0,2,0),(1,2,0),(0,3,0)})
def greedy_lb(X):
    V,L,E=R.graph_data(X)
    base=len(L); e2=[]; e1=[]
    for u,v in E:
        wt=(0 if u in L else 1)+(0 if v in L else 1)
        if wt==2: e2.append((u,v))
        elif wt==1: e1.append((u,v))
    used=set(); tot=base
    for u,v in e2:
        if u not in used and v not in used:
            used.add(u); used.add(v); tot+=2
    for u,v in e1:
        if u not in used and v not in used:
            used.add(u); used.add(v); tot+=1
    return tot
def exact_vm_net(X):
    """Exact integer max-weight matching via networkx (no float arithmetic in its source)
    with the proposed matching directly verified as a matching certificate in G(X)."""
    return R.vm_net_certificate(X)[0]

def main():
    t0=time.time()
    print('[1] source hashes and wild-orbit load')
    rows=load_wild_orbits()
    assert len(rows)==2348, len(rows)
    print('    source hashes OK; 2,348 unique wild S3-orbits')

    print('[2] basic invariants of every orbit')
    for r in rows:
        X=r['X']; m=r['m']; V,L,E=R.graph_data(X); c=len(R.corners_of(X))
        assert len(V)==m-1-c, ('|V| identity',m,c,len(V))
        assert is_downset(X) and len(X)==m
        n1=R.n1_of(X); D=sum(1 for u in X if sum(u)>=2)
        marg=(n1+1)*r['vm']-2*D
        assert marg<0, ('not wild',m,marg)
        # exact max-weight matching cross-check + directly verified matching certificate
        assert exact_vm_net(X)==r['vm'],('vm mismatch',m)
        # exact subset DP check where V<=16
        if len(V)<=16:
            assert R.vm_subset_dp(X)==r['vm'],('DP mismatch',m,len(V))
        r.update(n1=n1,D=D,margin=marg,c=c,V=len(V),loops=len(L),edges=len(E))
    print('    all 2,348 orbits: |V|=m-1-c, margin<0, matching certificates, DP cross-check for |V|<=16')

    print('[3] verify all non-injectivity certificates')
    blob=(HERE/'wild_certificates.json').read_bytes()
    assert hashlib.sha256(blob).hexdigest()==EXPECT_CERT_SHA
    cert_rows=json.loads(blob)
    assert len(cert_rows)==2348
    bycanon={tuple(tuple(u) for u in r['canon']):r for r in cert_rows}
    assert set(bycanon)==set(r['canon'] for r in rows)
    typecnt=Counter(); mom_hist=Counter(); div_hist=Counter(); cb_hist=Counter()
    for r in rows:
        cr=bycanon[r['canon']]
        cert=cr['cert']; X=r['X']; m=r['m']
        typecnt[cert['type']]+=1
        if cert['type']=='moment':
            # coordinator hardening: the moment obstruction requires p prime,
            # p | m, and 1 <= K <= p-2 (so all RHS power sums vanish mod p).
            p0=cert['p']; K0=cert['K']
            assert p0>=2 and all(p0%d for d in range(2,int(p0**0.5)+1)), ('p not prime',p0)
            assert m % p0 == 0 and 1 <= K0 <= p0-2, ('moment hypotheses',m,p0,K0)
            check_moment_cert(X,p0,K0)
            mom_hist[(p0,K0)]+=1
        elif cert['type']=='divbal':
            q0=cert['q']
            assert 1 < q0 < m and m % q0 == 0, ('divbal divisor',m,q0)
            check_divbal_cert(X,q0,m)
            div_hist[q0]+=1
        elif cert['type']=='divbal_all':
            assert not candidate_set(X,m),('divbal_all failed',m)
        elif cert['type']=='cand_cb':
            n=check_cand_cb_cert(X,m,cert['candidates'])
            cb_hist[n]+=1
        else:
            raise AssertionError(('unknown cert type',cert))
    print('    certificates verified:',dict(typecnt))
    print('    moment (p,K) hist:',dict(sorted(mom_hist.items())))
    print('    divbal q hist:',dict(sorted(div_hist.items())))
    print('    cand_cb candidate-size hist:',dict(sorted(cb_hist.items())))
    assert typecnt==Counter({'moment':1720,'divbal':508,'cand_cb':116,'divbal_all':4})

    print('[4] inclusion-minimal wild orbits and deletion lemma')
    # containment with S3 perms
    by_size=defaultdict(list)
    for i,r in enumerate(rows): by_size[r['m']].append(i)
    sizes=sorted(by_size)
    pcache={}
    def perms_of(i):
        if i not in pcache:
            X=rows[i]['X']; pcache[i]=[frozenset((u[p[0]],u[p[1]],u[p[2]]) for u in X) for p in S3]
        return pcache[i]
    witness=[None]*len(rows)
    for i,r in enumerate(rows):
        X=r['X']
        for s in sizes:
            if s>=r['m']: break
            for j in by_size[s]:
                if any(Yp<=X for Yp in perms_of(j)):
                    witness[i]=j; break
            if witness[i] is not None: break
    minim=[i for i in range(len(rows)) if witness[i] is None]
    assert len(minim)==14, len(minim)
    minshapes=[rows[i] for i in minim]
    assert Counter((r['n1'],r['m']) for r in minshapes)==Counter({(2,10):1,(3,17):13})
    assert all(r['margin']==-2 for r in minshapes)
    assert all(max(sum(u) for u in r['X'])<=3 for r in minshapes)  # subsets of S_3
    for r in minshapes:
        X=r['X']; m=r['m']
        vm=R.vm_subset_dp(X)  # V<=9, exact
        assert vm==r['vm']
        corners=sorted(R.corners_of(X))
        assert all(sum(w)>=2 for w in corners), 'degree-1 maximal monomial'
        for w in corners:
            Y=frozenset(X-{w})
            assert is_downset(Y) and len(Y)==m-1
            assert R.n1_of(Y)==r['n1']
            assert R.vm_subset_dp(Y)==vm, ('vm drop on maximal deletion',m,w)
            Dy=sum(1 for u in Y if sum(u)>=2)
            assert Dy==r['D']-1
            My=(R.n1_of(Y)+1)*vm-2*Dy
            assert My==0, ('deletion margin',m,w,My)
    # all wild orbits contain a minimal one (by construction, but assert directly for the 14)
    for i in range(len(rows)):
        if witness[i] is None: continue
        assert any(any(Yp<=rows[i]['X'] for Yp in perms_of(j)) for j in minim)
    assert sha256(HERE/'minimal14.json')=='87a5e57191388d14a6bcab2db009349e5eab1363e1c51ce483dc77c10242d588'
    minjson=json.loads((HERE/'minimal14.json').read_text())
    assert {tuple(tuple(u) for u in z['canon']) for z in minjson}=={r['canon'] for r in minshapes}
    print('    exactly 14 minimal orbits: 1 n1=2 m=10; 13 n1=3 m=17; all margin -2, subsets of S_3')
    print('    minimal14.json SHA-256 verified')
    print('    every minimal orbit: no degree-1 maximal; every maximal deletion has margin 0 and unchanged vm')
    # T3 details
    XT=next(r['X'] for r in minshapes if r['n1']==2)
    assert XT==T3 or canon(XT)==canon(T3)
    assert R.vm_subset_dp(T3)==4 and 3*4-2*7==-2
    S=[sum(u[i] for u in T3) for i in range(3)]
    assert all(v%10==0 for v in S)
    print('    T3: m=10, D=7, vm=4 (DP), margin -2; sum-coordinate vector',S,'≡0 mod 10 kills mod-10 injection (sum residues ≡5)')
    # 13 m19? no: 13 m17 moment certs K<=3
    m17mins=[r for r in minshapes if r['m']==17]
    assert len(m17mins)==13
    for r in m17mins:
        cr=bycanon[r['canon']]; assert cr['cert']['type']=='moment' and cr['cert']['p']==17 and cr['cert']['K']<=3
    print('    all 13 m=17 minimal orbits have moment certificates mod 17 with K<=3 forcing a=0')

    print('[5] 2D n1=2 area<=25 exhaustive check')
    def inv2d(p):
        X=shape2d(p); m=len(X); D=m-3
        lb=greedy_lb(X)
        if 3*lb>=2*D: return lb,False
        vm=exact_vm_net(X); return vm,True
    total2=0; wild2=[]; min2=[]
    for s in range(1,26):
        for p in R.partitions(s):
            X=shape2d(p)
            if R.n1_of(X)!=2: continue
            total2+=1
            m,D=s,s-3
            vm,used=inv2d(p)
            marg=3*vm-2*D
            if marg<0:
                wild2.append((s,p,vm,marg))
    assert total2==9246,total2
    assert len(wild2)==635,len(wild2)
    assert all(contains_T3(p) for s,p,vm,marg in wild2),'T3-free wild 2D shape found'
    # determine inclusion-minimal wild partitions directly
    key=[z[1] for z in wild2]
    def part_contains(lam,mu): # does lam contain mu?
        return len(lam)>=len(mu) and all(lam[i]>=mu[i] for i in range(len(mu)))
    minwild=[z for z in wild2 if not any(part_contains(z[1],q) and q!=z[1] for q in key)]
    assert len(minwild)==1 and minwild[0][1]==(4,3,2,1) and minwild[0][3]==-2, minwild
    print('    all 9,246 n1=2 2D downsets area<=25: 635 wild, all contain T3; unique minimal wild is T3=(4,3,2,1), margin -2')

    print('[6] T3-free 2D check area<=50 (tameness)')
    tf_total=0; tf_bad=[]; tf_marg_hist=Counter()
    for s in range(1,51):
        for p in R.partitions(s):
            if len(p)<2 or p[0]<2 or contains_T3(p): continue
            tf_total+=1
            X=shape2d(p); D=s-3
            lb=greedy_lb(X)
            if 3*lb>=2*D:
                tf_marg_hist['cert']+=1
            else:
                vm=exact_vm_net(X); marg=3*vm-2*D
                tf_marg_hist[marg]+=1
                if marg<0: tf_bad.append((s,p,vm,marg))
    assert tf_total==24900,tf_total
    assert not tf_bad,tf_bad[:5]
    print('    all 24,900 T3-free n1=2 2D downsets of area<=50 are tame (margin>=0)')
    print('    fallback exact margins:',dict(sorted((k,v) for k,v in tf_marg_hist.items() if isinstance(k,int))))
    print('ALL M5 VERIFY CHECKS PASSED (elapsed %.1fs)'%(time.time()-t0))

if __name__=='__main__':
    main()
