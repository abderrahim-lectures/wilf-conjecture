#!/usr/bin/env python3
"""Small independent checks: degree<=3 counts, X14 border monomials, X16 example."""
from collections import Counter
import audit_core as A

def enum_deg3():
    # reuse slice generation from audit_degree4 by importing? avoid side effects
    def slices_for(D):
        maxes=[max(0,D-i+1) for i in range(5)]
        res=[]
        def rec(i,prev,cur):
            if i==5: res.append(tuple(cur)); return
            for v in range(min(prev,maxes[i]),-1,-1):
                cur.append(v); rec(i+1,v,cur); cur.pop()
        rec(0,99,[]); return res
    opts=[slices_for(3-k) for k in range(4)]
    def gen(k,prev,seq):
        yield seq
        if k==3: return
        for nxt in opts[k+1]:
            if any(nxt) and all(nxt[i]<=prev[i] for i in range(5)):
                yield from gen(k+1,nxt,seq+[nxt])
    for s0 in opts[0]:
        if any(s0): yield from gen(0,s0,[s0])

def shape(seq):
    X=set()
    for k,sl in enumerate(seq):
        for i,h in enumerate(sl):
            for j in range(h): X.add((i,j,k))
    return frozenset(X)

def main():
    total=0; Dpos=0; inj_by_m=Counter(); wild=Counter(); n1cnt=Counter()
    for seq in enum_deg3():
        total+=1
        X=shape(seq); m=len(X); n1=A.n_units(X); n1cnt[n1]+=1
        D=m-1-n1
        if D>0: Dpos+=1
        if A.inj_bitset(X,m) is not None:
            if D>0: inj_by_m[m]+=1
        # wild classification exact using DP small
        if D>0:
            vm=A.vm_dp_exact(X)
            if (n1+1)*vm-2*D<0:
                wild[n1]+=1
    assert total==2497 and Dpos==2489 and dict(n1cnt)=={0:1,1:9,2:102,3:2385}
    assert sum(inj_by_m.values())==787, sum(inj_by_m.values())
    assert dict(inj_by_m)=={3:3,4:12,5:21,6:36,7:55,8:82,9:102,10:126,11:108,12:87,13:68,14:33,15:51,16:3}
    assert wild==Counter({2:3,3:179}), wild
    print('DEGREE<=3 independent counts OK:',total,Dpos,dict(n1cnt),'injective D>0',sum(inj_by_m.values()),'wild',dict(wild))
    # X14 border monomials and residues
    X14=frozenset([(0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),
                   (2,0,0),(0,2,0),(0,0,2),(1,1,1),(1,2,0),(2,0,1),(0,1,2)])
    assert len(X14)==14 and A.is_downset(X14) and A.n_units(X14)==3
    border=[]
    for u in [(i,j,k) for i in range(4) for j in range(4) for k in range(4)]:
        if u in X14: continue
        if all((u[0]-(s==0),u[1]-(s==1),u[2]-(s==2)) in X14 for s in range(3) if u[s]>0):
            border.append(u)
    assert len(border)==6, border
    # residues of chosen three border monomials
    phi=(1,9,11)
    def res(u): return (phi[0]*u[0]+phi[1]*u[1]+phi[2]*u[2])%14
    b1,b2,b3=(0,3,0),(0,0,3),(3,0,0)
    assert all(b in border for b in (b1,b2,b3))
    x1,x2,x3=(2,0,1),(1,2,0),(0,1,2)
    assert all(res(b)==res(x) for b,x in zip((b1,b2,b3),(x1,x2,x3)))
    assert tuple(map(sum,zip(b1,b2,b3)))==tuple(map(sum,zip(x1,x2,x3)))==(3,3,3)
    assert len({res(u) for u in X14})==14
    print('X14: downset size14 injection (1,9,11); border monomials count',len(border),'chosen 3 cycle verified')
    # X16 example
    X16=frozenset([(0,0,k) for k in range(4)]+[(0,1,k) for k in range(4)]+[(0,2,k) for k in range(2)]+
                  [(0,3,k) for k in range(2)]+[(1,0,k) for k in range(2)]+[(1,1,k) for k in range(2)])
    assert len(X16)==16 and A.is_downset(X16) and A.n_units(X16)==3
    assert all(t in X16 for t in [(1,1,0),(1,0,1),(0,1,1)])
    vm=A.vm_dp_exact(X16)
    assert len(A.corners(X16))==3 and vm==6 and 4*vm-2*12==0
    assert len({(2*i+4*j+5*k)%16 for (i,j,k) in X16})==16
    V,loops,edges=A.graph(X16); assert len(V)==12
    print('X16 example verified: m16 corners3 V12 vm6 margin0 injection (2,4,5) mod16')
    print('ALL MISC AUDIT CHECKS PASSED')

if __name__=='__main__':
    main()
