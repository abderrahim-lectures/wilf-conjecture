#!/usr/bin/env python3
"""Independent audit of the 4x4x3 box and smaller boxes."""
import itertools, time, json, hashlib, os
from collections import Counter
import audit_core as A

def slices_box(max_i, max_j, D):
    # 2D downsets inside [0,max_i]x[0,max_j] as height tuples length max_i+1, each <=max_j+1, nonincreasing
    mx = max_j + 1
    res=[]
    def rec(i, prev, cur):
        if i == max_i+1:
            res.append(tuple(cur)); return
        for v in range(min(prev, mx), -1, -1):
            cur.append(v); rec(i+1, v, cur); cur.pop()
    rec(0, 99, [])
    return res

def enum_box(A1,A2,A3):
    # max exponents (A1-1,A2-1,A3-1); slices k=0..A3-1, 2D in [0,A1-1]x[0,A2-1]
    opts = slices_box(A1-1, A2-1, A3)
    # sequences s0..s_{K-1} nonempty? include empty downset separately
    def rec(k, prev, seq):
        yield seq
        if k == A3-1: return
        for nxt in opts:
            if all(nxt[i] <= prev[i] for i in range(A1)):
                # allow zero next slices? we represent maximal height slices; avoid duplicates by stopping at zero
                if any(nxt):
                    yield from rec(k+1, nxt, seq+[nxt])
    # empty downset
    yield ()
    for s0 in opts:
        if any(s0):
            yield from rec(0, s0, [s0])

def shape_of_slices(seq, A1, A2):
    X=set()
    for k,sl in enumerate(seq):
        for i,h in enumerate(sl):
            for j in range(h):
                X.add((i,j,k))
    return frozenset(X)

def classify_box(A1,A2,A3):
    total=0; full=0; wild=[]; injfull=0; full_shapes=[]
    for seq in enum_box(A1,A2,A3):
        total+=1
        X=shape_of_slices(seq,A1,A2)
        m=len(X)
        n1=A.n_units(X)
        if n1<3: continue
        full+=1
        D=m-4
        cov,mat,lu=A.vm_greedy_certificate(X)
        if 2*cov>=D:
            vm=cov
            margin=4*vm-2*D
            # still need exact margin? only wild matters; for controls maybe compute exact when small? skip
            if margin<0: raise AssertionError('certified tame with negative?')
            continue
        vm=A.vm_dp_exact(X)
        margin=4*vm-2*D
        if margin>=0: continue
        # wild
        abc=A.inj_bitset(X,m)
        assert abc is None, ('wild injective',A1,A2,A3,m,seq)
        # minimal injective modulus m0
        m0=None
        for mod in range(m,m+60):
            if A.inj_bitset(X,mod) is not None:
                m0=mod; break
        assert m0 is not None
        ritm=(4+(m0-m))*vm-2*D
        wild.append(dict(m=m,vm=vm,D=D,margin=margin,m0=m0,delta=m0-m,ritm=ritm,seq=seq))
        full_shapes.append(X)
    return total,full,wild

def main():
    t0=time.time()
    boxes=[(2,2,2),(3,3,1),(4,1,1),(2,6,2) ]  # skip last placeholder
    expected_small={
      (2,2,2):(20,9,0,9), (3,2,2):(50,32,0,32), (3,3,2):(175,144,0,123),
      (3,3,3):(980,930,1,487), (4,4,2):(1764,1675,1,752), (5,2,2):(196,158,0,147)
    }
    # note tuple in report (1,1,1) = max exponents => dimensions (2,2,2) in our A coordinates
    for key,exp in expected_small.items():
        total,full,wild=classify_box(*key)
        # injective full count for small boxes separately: count n1=3 shapes with inj mod m; do brute bitset
        # (we didn't count in classify_box; compute here only for tiny boxes? do quick enumeration)
        inj=0
        for seq in enum_box(*key):
            X=shape_of_slices(seq,key[0],key[1])
            if A.n_units(X)==3 and A.inj_bitset(X,len(X)) is not None: inj+=1
        got=(total,full,len(wild),inj)
        print('box',key,'got',got,'expected',exp)
        assert got==exp,(key,got,exp)
    total,full,wild=classify_box(4,4,3)
    print('BOX 4x4x3: total',total,'full3D',full,'wild',len(wild))
    assert total==24696 and full==24568 and len(wild)==52
    mh=Counter(w['m'] for w in wild)
    assert dict(mh)=={13:1,17:36,18:9,19:1,21:3,25:1,29:1}, dict(mh)
    margin_h=Counter(w['margin'] for w in wild)
    assert dict(margin_h)=={-2:42,-4:9,-6:1}, dict(margin_h)
    dh=Counter(w['delta'] for w in wild)
    assert dict(dh)=={2:7,3:17,4:10,5:8,6:6,7:3,9:1}, dict(dh)
    assert min(w['ritm'] for w in wild)==6
    print('margin hist',dict(margin_h),'delta hist',dict(dh),'min RIT_m margin',min(w['ritm'] for w in wild))
    print('ALL BOX AUDIT CHECKS PASSED elapsed %.2fs'%(time.time()-t0))

if __name__=='__main__':
    main()
