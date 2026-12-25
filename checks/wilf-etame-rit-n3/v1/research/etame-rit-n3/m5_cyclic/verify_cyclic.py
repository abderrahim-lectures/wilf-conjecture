#!/usr/bin/env python3
"""Exact verifier for member m5, direction d6 (cyclic/additive characterization).

Default run: fast exact checks (<~5 s), including all saved wild certificates.
Use --full to also re-enumerate the whole 4x4x3 box (24,696 downsets) and
recompute vm/injection counts (~2-3 min in Python).
All assertions use integer / Fraction arithmetic; no floating point.
"""
import sys, json, math, hashlib
from collections import Counter
from fractions import Fraction
from itertools import product, combinations

from lib3 import gen_pp, injective_triple, graph_vm, vm_dp, maximal_elements, diffs_of
from cyclic_tools import (factor_prime_powers, balanced_mod_q, residue_counts,
                          injective_by_crt_balanced, centroid_obstruction_cert,
                          moment_congruence_holds, is_downset, simplex, Xd, Yd,
                          xd_injection_triple)

SCAN_FILE='scan_3_3_2.json'
SCAN_SHA256='15eae2bbb8197f4cdbed4db7fc39751d1d35531760d641aa07e7af51c2323cdf'

def book_invariants(d):
    X=Xd(d); q=d+1; m=q*q
    assert len(X)==m and is_downset(X)
    assert sum(sum(u)==1 for u in X)==3
    D=sum(sum(u)>=2 for u in X)
    assert D==m-4
    maxs=maximal_elements(X)
    assert len(maxs)==2*d+1
    return X,m,D,maxs

def verify_books():
    print('[1] Infinite two-plane/book family X_d')
    # Residue injection formula for all d=1..20 (direct exact set cardinality).
    for d in range(1,21):
        X,m,D,maxs=book_invariants(d)
        a=xd_injection_triple(d)
        vals=[(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%m for u in X]
        assert len(set(vals))==m
        # Uniform marginals for every divisor q|m, and moments for odd primes.
        for q in range(2,m+1):
            if m%q: continue
            cnt=residue_counts(X,a,q)
            assert cnt==[m//q]*q
    print('    X_d injection (1,d+1,d+2) mod (d+1)^2 checked directly d=1..20')

    # Exact vm values by integer max-weight matching for d=1..8.
    for d in range(1,9):
        X,m,D,_=book_invariants(d)
        vm,nV,L,E=graph_vm(X)
        want=(m-3)//2
        assert vm==want, (d,m,vm,want)
        assert nV==d*d-1
        assert 4*vm-2*D==(2 if d%2==0 else 0)
    print('    vm=floor((m-3)/2), |V|=d^2-1, margins 2/0 checked exact d=1..8')

    # Negative controls: Y_d = X_d U {(1,1,0)} are wild for odd d.
    for d in [3,5,7]:
        Y=Yd(d); m=len(Y); vm,nV,L,E=graph_vm(Y); D=m-4
        assert 4*vm-2*D==-2
        assert injective_triple(Y,m) is None
    print('    Y_d wild margin -2 and non-injective mod m checked directly d=3,5,7')

def verify_cyclic_characterization():
    print('[2] Difference/marginal/CRT/centroid characterization')
    # CRT-balanced exact search agrees with direct bitmask search on all
    # active full-dimensional downsets in small boxes.
    checked=0
    for box in [(1,1,1),(2,1,1),(2,2,1)]:
        for X in gen_pp(box):
            if sum(sum(u)==1 for u in X)<3: continue
            m=len(X); checked+=1
            b1=injective_triple(X,m) is not None
            b2=injective_by_crt_balanced(X,m) is not None
            assert b1==b2
    print(f'    direct vs balanced-CRT exact search agree on {checked} full-3D shapes')

    # Mixed-radix positive/negative control on the full cube {0,1}^3, m=8.
    cube=set(product(range(2),repeat=3)); mc=len(cube)
    assert mc==8
    assert len({(u[0]+2*u[1]+4*u[2])%mc for u in cube})==mc
    assert len({(u[0]+u[1]+u[2])%mc for u in cube})<mc

    # Centroid obstruction: positive certificates in saved wild data, negative
    # on odd-modulus injective books.
    for d in [2,4,6]:
        X=Xd(d); m=len(X)
        assert m%2==1 and centroid_obstruction_cert(X,m) is None
    print('    centroid obstruction absent on odd-modulus injective books (control)')

    # Moment congruence positive check on injective books; negative on a
    # deliberately wrong linear form.
    X=Xd(4); m=25; a=xd_injection_triple(4)
    for q in [5,25]:
        for k in [1,2,3]:
            assert moment_congruence_holds(X,a,m,q,k)
    assert not moment_congruence_holds(X,(1,1,1),m,5,3)
    print('    moment congruences pass injective book and reject wrong control')

def verify_simplex_minkowski():
    print('[3] Full simplex S_d and Minkowski lattice obstruction')
    # Exact non-injectivity for small d (where Minkowski volume bound is not strict).
    for d in [2,3,4,5]:
        X=simplex(d); m=len(X)
        assert len(X)==(d+1)*(d+2)*(d+3)//6
        assert injective_triple(X,m) is None
    # Difference-set saturation: (S_d-S_d) = {z: pos_sum(z)<=d, neg_sum(z)<=d}.
    for d in range(1,7):
        X=set(simplex(d))
        diffs={ (u[0]-v[0],u[1]-v[1],u[2]-v[2]) for u in X for v in X }
        pred=set()
        for z in product(range(-d,d+1),repeat=3):
            pos=sum(t for t in z if t>0); neg=sum(-t for t in z if t<0)
            if pos<=d and neg<=d: pred.add(z)
        assert diffs==pred
    # Difference-body volume via exact Fraction sum over orthants.
    for d in range(1,8):
        vol=sum(Fraction(math.comb(3,k)*d**k*d**(3-k), math.factorial(k)*math.factorial(3-k))
                for k in range(4))
        assert vol==Fraction(10,3)*d**3
    # Strict Minkowski inequality vol > 8*m for all d>=6.
    for d in range(6,100):
        m=(d+1)*(d+2)*(d+3)//6
        assert Fraction(10,3)*d**3 > 8*m
    print('    S_d non-injective for d=2..5 exact; saturated difference body and')
    print('    vol=10d^3/3>8|S_d| for d=6..99 (proof covers all d>=6)')

def load_wild():
    raw=open(SCAN_FILE,'rb').read()
    h=hashlib.sha256(raw).hexdigest()
    assert h==SCAN_SHA256, (h,SCAN_SHA256)
    return json.loads(raw)['wild']

def verify_wild_data(full=False):
    print('[4] Exact 4x4x3 box wild certificates and RIT_m')
    W=load_wild()
    assert len(W)==52
    # Completeness counts can be independently regenerated cheaply for total/full3.
    total=full3=0
    for X in gen_pp((3,3,2)):
        total+=1
        if sum(sum(u)==1 for u in X)==3: full3+=1
    assert total==24696 and full3==24568
    print(f'    enumeration counts: total={total}, full 3-variable={full3}')

    mhist=Counter(); marghist=Counter(); cent=0; status=Counter()
    prime_counts=Counter()
    for rec in W:
        X=[tuple(u) for u in rec['X']]; m=len(X)
        assert is_downset(X) and m==rec['m']
        assert sum(sum(u)==1 for u in X)==3
        assert sum(sum(u)>=2 for u in X)==rec['D']==m-4
        assert sorted(maximal_elements(X))==sorted(tuple(u) for u in rec['max'])
        vm,nV,L,E=graph_vm(X)
        assert vm==rec['vm']==vm_dp(X)
        assert 4*vm-2*rec['D']==rec['marg']<0
        assert nV<=18  # hence vm_dp cross-check is exact and cheap
        assert injective_triple(X,m) is None
        mhist[m]+=1; marghist[rec['marg']]+=1
        # Centroid obstruction certificates (analytic non-injectivity)
        if centroid_obstruction_cert(X,m) is not None: cent+=1
        # Marginal filter status
        fac=factor_prime_powers(m)
        is_prime=(len(fac)==1 and fac[0][1]==1 and fac[0][2]==m)
        if is_prime:
            status['prime_modulus']+=1
        else:
            # Check the strongest proper prime-power divisor q|m (uniform
            # marginals mod q are necessary).  If m=p^e, q=p^e=m would be
            # the exact injection test, so use p^(e-1) instead.
            fails=False
            for p,e,q0 in fac:
                if q0 < m:
                    q=q0
                elif e>=2:
                    q=p**(e-1)
                else:
                    continue
                if not any(s!=(0,0,0) for s in balanced_mod_q(X,q,m)):
                    fails=True; break
            status['composite_fails_marginal' if fails else 'composite_passes_marginals']+=1
    assert mhist==Counter({13:1,17:36,18:9,19:1,21:3,25:1,29:1})
    assert marghist==Counter({-6:1,-4:9,-2:42})
    assert cent==3
    assert status['prime_modulus']==39
    assert status['composite_fails_marginal']==5
    assert status['composite_passes_marginals']==8
    print('    wild m histogram',dict(sorted(mhist.items())))
    print('    wild margin histogram',dict(sorted(marghist.items())))
    print('    centroid certificates',cent,'; marginal status',dict(status))

    # Minimal injective modulus m0 and RIT_m check
    dhist=Counter(); min_margin=10**9
    for rec in W:
        X=[tuple(u) for u in rec['X']]; m=rec['m']
        m0=None
        for q in range(m,m+50):
            if injective_triple(X,q) is not None:
                m0=q; break
        assert m0 is not None
        delta=m0-m; dhist[delta]+=1
        eff=(4+delta)*rec['vm']-2*rec['D']
        assert eff>=0
        assert delta>=2  # in particular mod |X| fails; first success at least +2
        min_margin=min(min_margin,eff)
    assert dhist==Counter({2:7,3:17,4:10,5:8,6:6,7:3,9:1})
    assert min_margin==6
    print('    m0-|X| histogram',dict(sorted(dhist.items())),'RIT_m min margin',min_margin)

    if full:
        print('    --full: re-enumerating vm over all 24,696 shapes ...')
        ttot=tfull=twild=0
        for X in gen_pp((3,3,2)):
            ttot+=1
            if sum(sum(u)==1 for u in X)<3: continue
            tfull+=1; m=len(X); D=m-4
            vm,_,_,_=graph_vm(X); marg=4*vm-2*D
            if marg<0:
                twild+=1
                assert injective_triple(X,m) is None
        assert (ttot,tfull,twild)==(24696,24568,52)
        print('    --full reproduced (total,full3,wild)=',ttot,tfull,twild)

def verify_small_boxes_optional():
    # Counts saved from exploratory runs; full exact recomputation is expensive.
    # We include the smaller boxes here (all complete, <1 s except injective loop).
    expected={
        (1,1,1):(20,9,0,9),
        (2,1,1):(50,32,0,32),
        (2,2,1):(175,144,0,123),
        (2,2,2):(980,930,1,487),
        (3,3,1):(1764,1675,1,752),
        (4,1,1):(196,158,0,147),
    }
    for box,(et,ef,ew,ei) in expected.items():
        t=f=w=i=0
        for X in gen_pp(box):
            t+=1
            if sum(sum(u)==1 for u in X)<3: continue
            f+=1; m=len(X); vm,_,_,_=graph_vm(X); marg=4*vm-2*(m-4)
            if marg<0:
                w+=1
                assert injective_triple(X,m) is None
            if injective_triple(X,m) is not None: i+=1
        assert (t,f,w,i)==(et,ef,ew,ei),(box,(t,f,w,i),(et,ef,ew,ei))
    print('[5] smaller box counts reproduced:',len(expected),'boxes')

if __name__=='__main__':
    full='--full' in sys.argv
    verify_books()
    verify_cyclic_characterization()
    verify_simplex_minkowski()
    verify_wild_data(full=full)
    if not full:
        # fast boxes are all small enough; keep in default
        verify_small_boxes_optional()
    print('ALL CYCLIC/RIT CHECKS PASSED' + (' (FULL)' if full else ''))
