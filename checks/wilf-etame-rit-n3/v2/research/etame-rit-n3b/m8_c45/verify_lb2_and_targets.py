#!/usr/bin/env python3
"""Exact checks for the LB2 matching lemma route and targeted large c=4,5 families.

No floating point is used in any assertion.
"""
import sys, time, random, itertools, json
from collections import Counter, defaultdict
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
import networkx as nx

# ---------- exact integer box volume / LB2 formula ----------
def int_box_vol(l,u):
    v=1
    for i in range(3):
        a=max(0,l[i]); b=u[i]
        if b<a: return 0
        v*=b-a+1
    return v

def box_inter(boxes):
    l=[max(b[0][i] for b in boxes) for i in range(3)]
    u=[min(b[1][i] for b in boxes) for i in range(3)]
    if any(l[i]>u[i] for i in range(3)): return None
    return (tuple(l),tuple(u))

def union_vol(boxes):
    bs=[(tuple(max(0,x) for x in l),u) for l,u in boxes]
    n=len(bs); tot=0
    for mask in range(1,1<<n):
        sub=[bs[i] for i in range(n) if mask>>i&1]
        it=box_inter(sub)
        if it is None: continue
        v=int_box_vol(*it)
        tot += v if len(sub)%2==1 else -v
    return tot

def B(w): return ((0,0,0),tuple(w))
def refl(v,w): return (tuple(v[i]-w[i] for i in range(3)),tuple(v))

def LB2_formula(cs):
    """Return (m, max_{ordered i!=j} LB2(i,j)). Exact integer."""
    cs=list(cs); c=len(cs)
    m=union_vol([B(w) for w in cs])
    halves=[tuple(x//2 for x in w) for w in cs]
    Yvol=union_vol([B(h) for h in halves])
    best=-10**18
    for i,w in enumerate(cs):
        Bi=B(w)
        ints=[it for h in halves if (it:=box_inter([B(h),Bi])) is not None]
        Ycap=union_vol(ints)
        base=(w[0]+1)*(w[1]+1)*(w[2]+1)-2+Yvol-Ycap
        for j,v in enumerate(cs):
            if i==j: continue
            Bv=B(v)
            obs=[Bi,refl(v,w)]+[B(h) for h in halves]
            ints2=[it for ob in obs if (it:=box_inter([Bv,ob])) is not None]
            E=int_box_vol(*Bv)-union_vol(ints2)
            best=max(best,base+E)
    return m,best

def downset_from_corners(cs):
    X=set()
    for a,b,c in cs:
        for i in range(a+1):
            for j in range(b+1):
                for k in range(c+1): X.add((i,j,k))
    return frozenset(X)

def LB2_explicit(X,cs):
    c=len(cs); V,L,E=R.graph_data(X); U=V-L; nV=len(V); m=len(X)
    def inB(u,w): return u[0]<=w[0] and u[1]<=w[1] and u[2]<=w[2]
    best=-1
    for i,w in enumerate(cs):
        base=len(L)+sum(1 for u in U if inB(u,w))
        for j,v in enumerate(cs):
            if i==j: continue
            extra=0
            for u in U:
                if not inB(u,w) and inB(u,v):
                    p=(v[0]-u[0],v[1]-u[1],v[2]-u[2])
                    if not inB(p,w): extra+=1
            best=max(best,base+extra)
    return m,best

def feasible(cs):
    if len(set(cs))<len(cs): return False
    for i in range(len(cs)):
        for j in range(i+1,len(cs)):
            if all(cs[i][k]<=cs[j][k] for k in range(3)) or all(cs[j][k]<=cs[i][k] for k in range(3)): return False
    return all(any(w[k]>=1 for w in cs) for k in range(3))

def main():
    t0=time.time()
    print('[1] Exhaustive LB2 criterion on all c=4,5 shapes |X|<=18')
    cnt=Counter(); mins=defaultdict(lambda:10**9); worst={}
    for seq in R.gen_3d_downsets_max_size(18):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=tuple(sorted(R.corners_of(X))); c=len(cs)
        if c not in (4,5): continue
        cnt[c]+=1
        V,L,E=R.graph_data(X); U=V-L
        def inB(u,w): return u[0]<=w[0] and u[1]<=w[1] and u[2]<=w[2]
        best=-1
        for i,w in enumerate(cs):
            base=len(L)+sum(1 for u in U if inB(u,w))
            for j,v in enumerate(cs):
                if i==j: continue
                extra=0
                for u in U:
                    if not inB(u,w) and inB(u,v):
                        p=(v[0]-u[0],v[1]-u[1],v[2]-u[2])
                        if not inB(p,w): extra+=1
                best=max(best,base+extra)
        need=(m-4+1)//2
        slack=best-need
        if slack<mins[c]: mins[c]=slack; worst[c]=(m,seq,best,need)
        assert best>=need, ('LB2 criterion fails', m, c, seq, best, need)
    print('    passed:',dict(cnt),'min LB2-need',dict(mins),'worst',worst)
    print('[2] Formula vs explicit evaluation controls (all c=4,5 shapes m<=11 and random small)')
    nctl=0; rng=random.Random(20261225)
    for seq in R.gen_3d_downsets_max_size(11):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=tuple(sorted(R.corners_of(X))); c=len(cs)
        if c not in (4,5): continue
        mf,bf=LB2_formula(cs); me,be=LB2_explicit(X,cs)
        assert mf==me and bf==be, (m,c,cs,mf,me,bf,be)
        nctl+=1
    print('    passed on',nctl,'controls')
    print('[3] Scaled staircase families c=4,5, t=1..30')
    base5=[(0,0,7),(0,1,4),(0,2,1),(0,3,0),(1,0,3)]
    base4=[(0,0,7),(0,1,4),(0,2,1),(1,0,3)]
    for name,base in [('c4',base4),('c5',base5)]:
        bestrec=None
        for t in range(1,31):
            cs=[tuple(t*x for x in w) for w in base]
            m,b=LB2_formula(cs)
            assert 2*b>=m-4, (name,t,m,b)
            if bestrec is None or 2*b-(m-4)<bestrec[0]: bestrec=(2*b-(m-4),t,m,b)
        print('   ',name,'passed t=1..30; min 2*LB2-(m-4)=',bestrec)
    print('[4] Five-permutation corner families (N,2,1), N=2..30')
    for N in range(2,31):
        cs=[(N,2,1),(N,1,2),(2,N,1),(1,N,2),(2,1,N)]
        m,b=LB2_formula(cs)
        assert 2*b>=m-4,(N,m,b)
    print('    passed N=2..30')
    print('[5] Deterministic random large antichains (c=4,5, coords<=15)')
    rng=random.Random(20261225); tested=Counter(); minrec=(10**9,None)
    for it in range(400):
        c=rng.choice([4,5]); N=rng.choice([5,8,12,15])
        cs=None
        for _ in range(2000):
            pts=set()
            for _ in range(200):
                if len(pts)>=c: break
                p=(rng.randrange(N+1),rng.randrange(N+1),rng.randrange(N+1))
                if p==(0,0,0): continue
                if any(all(p[k]<=q[k] for k in range(3)) or all(q[k]<=p[k] for k in range(3)) for q in pts): continue
                pts.add(p)
            if len(pts)==c and feasible(list(pts)): cs=sorted(pts); break
        if not cs: continue
        m,b=LB2_formula(cs)
        tested[c]+=1
        sl=2*b-(m-4)
        if sl<minrec[0]: minrec=(sl,(c,cs,m,b))
        assert sl>=0, ('LB2 fails random large',c,cs,m,b)
    print('    passed:',dict(tested),'min 2*LB2-(m-4)=',minrec)
    print('[6] Refutation of deterministic box-complement greedy shortcut')
    # c=4 m=27 witness: sorted box-complement greedy covers 11 < 12 needed; exact vm=14
    cs=[(1,1,3),(0,2,0),(1,0,5),(3,0,2)]
    X=downset_from_corners(cs); m=len(X); c=len(cs)
    assert m==27 and c==4 and R.n1_of(X)==3
    V,L,E=R.graph_data(X); assert len(V)==22 and len(L)==5
    # deterministic box-complement edges
    Hedges=set()
    for w in cs:
        a,b,d=w
        for i in range(a+1):
            for j in range(b+1):
                for k in range(d+1):
                    u=(i,j,k)
                    if u==(0,0,0) or u==w: continue
                    v=(a-i,b-j,d-k)
                    if u<v: Hedges.add((u,v))
                    elif v<u: Hedges.add((v,u))
    def box_greedy_sorted(edges):
        e2=sorted((u,v) for u,v in edges if (u not in L or v not in L) and (u not in L)+(v not in L)==2)
        e1=sorted((u,v) for u,v in edges if (u not in L)+(v not in L)==1)
        used=set(); cov=0; chosen=[]
        for u,v in e2:
            if u not in used and v not in used: used|={u,v}; cov+=2; chosen.append((u,v))
        for u,v in e1:
            if u not in used and v not in used: used|={u,v}; cov+=1; chosen.append((u,v))
        return len(L)+cov, chosen, L-used
    gcov,gch,glu=box_greedy_sorted(Hedges)
    assert gcov==11
    assert R.verify_matching_certificate(X,gch,glu)==11
    need=(m-4+1)//2; assert need==12 and gcov<need
    # exact vm=14 and certificate
    G=nx.Graph(); G.add_nodes_from(V)
    for u,v in E:
        wt=(0 if u in L else 1)+(0 if v in L else 1)
        if wt>0: G.add_edge(u,v,weight=wt)
    M=nx.max_weight_matching(G,maxcardinality=False)
    ex=len(L)+sum((0 if u in L else 1)+(0 if v in L else 1) for u,v in M)
    chosen=list(M); used=set()
    for u,v in chosen: used|={u,v}
    assert R.verify_matching_certificate(X,chosen,L-used)==ex
    assert ex==14 and 4*ex-2*(m-4)==10
    print('    witness c=4 m=27: sorted box-greedy certificate=%d < need=%d; exact vm=%d, RIT margin=%d'%(gcov,need,ex,4*ex-2*(m-4)))
    print('ALL LB2/TARGETED CHECKS PASSED in %.2fs'%(time.time()-t0))
if __name__=='__main__': main()
