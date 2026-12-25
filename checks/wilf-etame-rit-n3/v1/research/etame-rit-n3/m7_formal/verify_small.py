#!/usr/bin/env python3
"""Independent exact verification for all 3-variable divsets of max degree <= 3,
plus exact witness/control checks (standard library only, integer arithmetic)."""
import itertools, json, hashlib, time
from collections import Counter, defaultdict
import lib_audit as L


def naive_has_injection(X,m):
    Xl=list(X)
    for a in range(m):
        for b in range(m):
            for c in range(m):
                vals=[(u[0]*a+u[1]*b+u[2]*c)%m for u in Xl]
                if len(set(vals))==len(Xl):
                    return (a,b,c)
    return None

def vm_bruteforce(X):
    V,E,Lo=L.graph_from_divset(X)
    Vl=sorted(V); idx={v:i for i,v in enumerate(Vl)}
    loopy=set(Lo)
    edges=[]
    for u,v in E:
        if u==v: continue
        wt=(0 if u in loopy else 1)+(0 if v in loopy else 1)
        if wt: edges.append((idx[u],idx[v],wt))
    from functools import lru_cache
    @lru_cache(None)
    def rec(used):
        best=0
        for u,v,w in edges:
            if not ((used>>u)&1) and not ((used>>v)&1):
                val=w+rec(used | (1<<u) | (1<<v))
                if val>best: best=val
        return best
    return len(loopy)+rec(0)

def main():
    t0=time.time()
    rows={}
    for D in [0,1,2,3]:
        shapes=L.all_divsets(3,D)
        rows[D]=len(shapes)
        # verify each generated shape is divisor-closed and maxdeg <= D
        for X in shapes:
            assert L.is_divisor_closed(X,3)
            assert max((sum(u) for u in X), default=0) <= D
    assert rows=={0:1,1:8,2:95,3:2497}, rows
    print('counts',rows)
    # Brute-force completeness check for D<=3: scan all 2^19 subsets of the
    # 19 nonzero monomials of degree <=3 and count divisor-closed subsets.
    mons=[t for t in itertools.product(range(4),repeat=3) if 1<=sum(t)<=3]
    assert len(mons)==19
    idx={t:i for i,t in enumerate(mons)}
    predmask=[]
    for t in mons:
        pm=0
        for k in range(3):
            if t[k]>0:
                q=list(t); q[k]-=1; q=tuple(q)
                if q!=(0,0,0): pm |= 1<<idx[q]
        predmask.append(pm)
    bf=[]
    for mask in range(1<<19):
        ok=True
        mm=mask
        while mm:
            lb=mm & -mm; i=lb.bit_length()-1
            if predmask[i] & ~mask:
                ok=False; break
            mm ^= lb
        if ok:
            X=frozenset([(0,0,0)]+[mons[i] for i in range(19) if (mask>>i)&1])
            bf.append(X)
    assert len(bf)==2497, len(bf)
    gen_set=set(L.all_divsets(3,3))
    assert set(bf)==gen_set
    print('brute-force 2^19 subset scan: exactly 2497 downsets, identical to recursive generator')
    # Cross-validate the pruned injection tester against naive triple loops,
    # and vm DP against brute-force matching, on all D<=2 shapes.
    for X in L.all_divsets(3,2):
        assert L.vm_exact(X)==vm_bruteforce(X), ('vm mismatch',sorted(X))
        for m in [len(X), 10, 11, 12]:
            assert L.injection_witness(X,m)==naive_has_injection(X,m), ('inj mismatch',sorted(X),m)
    print('selftest: pruned injection tester == naive; vm DP == brute matching on all D<=2 shapes')

    shapes=L.all_divsets(3,3)
    Dpos=0; injective=0; wild=[]; injective_tame_margins=[]
    wild_by_n1=Counter()
    min_m0_delta=Counter()
    ritm_checked=0
    for X in shapes:
        inv=L.invariants(X)
        if inv['D']==0:
            continue
        Dpos+=1
        vm=L.vm_exact(X)
        marg=(inv['n1']+1)*vm-2*inv['D']
        w=L.injection_witness(X,len(X),3)
        if w is not None:
            injective+=1
            assert marg>=0, ('injective non-tame',inv,vm,marg,w)
            injective_tame_margins.append(marg)
        if marg<0:
            wild.append((X,vm,marg,inv))
            wild_by_n1[inv['n1']]+=1
            m=inv['size']
            # exact minimal injective modulus, and check RIT_m before it
            req=(-marg + vm -1)//vm
            found=None
            for mm in range(m, m+40):
                ww=L.injection_witness(X,mm,3)
                if ww is not None:
                    found=(mm,ww); break
            assert found is not None, ('no injection found up to m+39',inv,vm,marg)
            mm,ww=found
            delta=mm-m
            min_m0_delta[delta]+=1
            # RIT_m must hold at every injective modulus, in particular m0
            eff=(inv['n1']+1+delta)*vm-2*inv['D']
            assert eff>=0, ('RIT_m violation',inv,vm,marg,delta,ww,eff)
            # and no injection for all delta < req (this implies all larger m pass)
            for d in range(req):
                assert L.injection_witness(X,m+d,3) is None
            ritm_checked+=1
    print(f'D<=3: D>0={Dpos} injective_at_|X|={injective} wild={len(wild)}')
    print('wild_by_n1',dict(sorted(wild_by_n1.items())))
    print('wild_min_m0_delta_histogram',dict(sorted(min_m0_delta.items())))
    # exact expected values
    assert Dpos==2489, Dpos
    assert injective==787, injective
    assert len(wild)==182, len(wild)
    assert dict(wild_by_n1)=={2:3,3:179}
    assert ritm_checked==182

    # ---- explicit controls and witnesses ----
    # abstract 2-var deg<=3 triangle embedded in 3 variables
    X10=frozenset((i,j,0) for i in range(4) for j in range(4-i))
    inv=L.invariants(X10); vm=L.vm_exact(X10)
    assert (len(X10),inv['n1'],inv['D'],vm)==(10,2,7,4)
    assert (inv['n1']+1)*vm-2*inv['D']==-2
    assert L.injection_witness(X10,10) is None
    assert L.injection_witness(X10,11) is None
    assert L.injection_witness(X10,12) is None
    assert L.injection_witness(X10,13)==(1,4,0)
    print('control X10 (abstract n=2 deg<=3): m=10,n1=2,D=7,vm=4,margin=-2, m0=13')

    # degree<=2 simplex
    Xdeg2=frozenset(t for t in itertools.product(range(3),repeat=3) if sum(t)<=2)
    inv=L.invariants(Xdeg2); vm=L.vm_exact(Xdeg2)
    assert (len(Xdeg2),inv['n1'],inv['D'],vm)==(10,3,6,3)
    assert (inv['n1']+1)*vm-2*inv['D']==0
    assert L.injection_witness(Xdeg2,10) is None
    assert L.injection_witness(Xdeg2,13)==(1,3,9)
    print('control deg<=2 simplex: m=10,n1=3,D=6,vm=3,margin=0, no inj mod10, m0=13')

    # unit cube
    Xcube=frozenset(itertools.product([0,1],repeat=3))
    inv=L.invariants(Xcube); vm=L.vm_exact(Xcube)
    assert (len(Xcube),inv['n1'],inv['D'],vm)==(8,3,4,6)
    assert (inv['n1']+1)*vm-2*inv['D']==16
    assert L.injection_witness(Xcube,8)==(1,2,4)
    print('control cube {0,1}^3: m=8,n1=3,D=4,vm=6,margin=16, injection (1,2,4)')

    # smallest wild shape with n1=3 and 16-book equality witness
    X13=frozenset([(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),
      (0,2,0),(0,2,1),(0,3,0),(1,0,0),(1,0,1),(1,1,0)])
    inv=L.invariants(X13); vm=L.vm_exact(X13)
    assert (len(X13),inv['n1'],inv['D'],vm)==(13,3,9,4)
    assert (inv['n1']+1)*vm-2*inv['D']==-2
    assert L.injection_witness(X13,13) is None
    print('smallest wild n1=3 shape: m=13,n1=3,D=9,vm=4,margin=-2, no inj mod13')

    def book(r):
        X={(0,0,k) for k in range(r)}
        X|={(i+1,0,k) for i in range(r-1) for k in range(r-1-i)}
        X|={(0,j+1,k) for j in range(r-1) for k in range(r-1-j)}
        return frozenset(X)
    # Book family: exact invariants and injections; vm via DP for r<=5
    book_rows=[]
    for r in range(2,9):
        X=book(r)
        assert len(X)==r*r
        inv=L.invariants(X)
        inj=L.injection_witness(X,r*r)
        assert inj==(1,r,r+1), (r,inj)
        if r<=5:
            vm=L.vm_exact(X)
            marg=(inv['n1']+1)*vm-2*inv['D']
            pred=0 if r==2 else (r*r//2-2 if r%2==0 else (r*r-3)//2)
            assert vm==pred, (r,vm,pred)
            assert marg==(0 if r%2==0 else 2), (r,marg)
        book_rows.append((r,len(X),inv['n1'],inv['D'],inv['nV'],inv['nL']))
    print('book family r=2..8: all sizes r^2, injections (1,r,r+1); exact vm/margin verified r<=5')
    print('book rows',book_rows)

    summary=dict(counts={str(k):v for k,v in rows.items()},
                 d3_D_positive=Dpos, d3_injective_at_size=injective,
                 d3_wild=len(wild),
                 d3_wild_by_n1={str(k):v for k,v in sorted(wild_by_n1.items())},
                 d3_wild_min_m0_delta={str(k):v for k,v in sorted(min_m0_delta.items())},
                 d3_injective_min_margin=min(injective_tame_margins),
                 ritm_wild_checked=ritm_checked,
                 controls=dict(X10=dict(size=10,n1=2,D=7,vm=4,margin=-2,m0=13),
                               deg2Simplex=dict(size=10,n1=3,D=6,vm=3,margin=0,m0=13),
                               cube=dict(size=8,n1=3,D=4,vm=6,margin=16),
                               X13=dict(size=13,n1=3,D=9,vm=4,margin=-2),
                               book4=dict(size=16,n1=3,D=12,vm=6,margin=0,corners=7)))
    with open('small_summary.json','w') as f:
        json.dump(summary,f,indent=2,sort_keys=True)
    print('SUMMARY',json.dumps(summary,sort_keys=True))

if __name__=='__main__':
    main()
