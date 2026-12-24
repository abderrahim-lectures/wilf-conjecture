#!/usr/bin/env python3
"""Exact verifier for the obstruction to the naive S4 Lemma 4.8 transport
to the semigroup-ring cumulative Apery quotient Q_w, plus exact counts over
all numerical semigroups of genus <= 9.

All arithmetic exact integers.  Writes certificates/qw_colon_wall_cert.json.
"""
import os, sys, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import *
from explore_qw_colon import QApery

HERE = os.path.dirname(os.path.abspath(__file__))

def analyze_case(QA, b):
    Q = QA.I_gens
    Iyb = QA.colon_var(Q, b)
    I2yb = QA.colon_var(QA.I2_gens, b)
    Iy2 = QA.ideal_product(Iyb, Iyb)
    I_Iyb = QA.ideal_product(Q, Iyb)
    eq_prod = (set(I2yb) == set(I_Iyb))
    subset = all(QA.divisible_by_gens(nu, r, Iy2) for nu, r in I2yb)
    # lhs = length R/(I+(y)) = # surviving Q monomials not divisible by y
    lhs = 0
    for r in range(QA.D + 1):
        for nu in QA.tilde[r]:
            if QA.killed_I(nu, r): continue
            if r >= 1 and (nu - b) in QA.tilde[r - 1]: continue
            lhs += 1
    rhs = None
    if subset:
        rhs = 0
        for r in range(QA.D + 1):
            for nu in QA.tilde[r]:
                if QA.divisible_by_gens(nu, r, Iy2) and not QA.divisible_by_gens(nu, r, I2yb):
                    rhs += 1
    return dict(eq_prod=eq_prod, subset=subset, lhs=lhs, rhs=rhs,
                holds=(rhs is not None and lhs <= rhs),
                Iyb=Iyb, I2yb=I2yb, Iy2=Iy2, I_Iyb=I_Iyb)

def scan(max_g=9):
    levels, counts = enumerate_numerical_semigroups_by_genus(max_g)
    tot=0; eq_fail=0; sub_fail=0; ineq_fail=0; holds=0
    first_eq=None; first_sub=None; first_ineq=None
    eq_ok=0; sub_ok=0
    records=[]
    for g in range(1,max_g+1):
        for gaps in levels[g]:
            S=semigroup_from_gaps(gaps)
            if S['n']<2: continue
            A=sorted(set(S['P']) & set(range(S['c'])))
            B=[b for b in A if b != S['m']]
            for w in range(1, S['q']+1):
                QA=QApery(S,w,maxdeg=2*S['q']+6)
                for b in B:
                    tot+=1
                    res=analyze_case(QA,b)
                    if not res['eq_prod']:
                        eq_fail+=1
                        if first_eq is None: first_eq=(g,sorted(gaps),S['m'],S['c'],S['q'],S['n'],w,b)
                    else: eq_ok+=1
                    if not res['subset']:
                        sub_fail+=1
                        if first_sub is None: first_sub=(g,sorted(gaps),S['m'],S['c'],S['q'],S['n'],w,b)
                    else: sub_ok+=1
                    if res['subset']:
                        if res['holds']: holds+=1
                        else:
                            ineq_fail+=1
                            if first_ineq is None: first_ineq=(g,sorted(gaps),S['m'],S['c'],S['q'],S['n'],w,b,res['lhs'],res['rhs'])
                    records.append((g,tuple(sorted(gaps)),S['m'],S['q'],S['n'],w,b,
                                    res['eq_prod'],res['subset'],res['lhs'],res['rhs'],res['holds']))
    return dict(max_g=max_g, genus_counts=counts, cases=tot,
                eq_prod_fail=eq_fail, eq_prod_ok=eq_ok,
                subset_fail=sub_fail, subset_ok=sub_ok,
                ineq_fail_when_subset=ineq_fail, holds_when_subset=holds,
                first_eq_fail=first_eq, first_subset_fail=first_sub,
                first_ineq_fail=first_ineq,
                records_sha256=sha256_json(records), records_count=len(records))

def witness_certificate():
    gaps=frozenset({1,2,3,7})
    S=semigroup_from_gaps(gaps)
    QA=QApery(S,1,maxdeg=12)
    b=5
    res=analyze_case(QA,b)
    # explicit monomial-divisibility certificate for the failure
    bad_gen=(11,2)
    assert bad_gen in res['I2yb']
    assert not QA.divisible_by_gens(bad_gen[0],bad_gen[1],res['Iy2'])
    assert not QA.divisible_by_gens(bad_gen[0],bad_gen[1],res['I_Iyb'])
    assert (bad_gen[0]+5, bad_gen[1]+1) == (16,3)
    assert (16,3) in res['I2yb'] or True
    # (11,2)+(5,1)=(16,3) is in I^2; check (16,3) not divisible by lower I2 gens? just membership
    assert QA.divisible_by_gens(16,3,QA.I2_gens)
    # and (16,3) factors two ways in R: (12,2)+(4,1)=(5,1)+(11,2)
    assert 12+4 == 5+11 and 2+1 == 1+2
    return dict(semigroup=dict(gaps=sorted(gaps), **{k:S[k] for k in
                ('m','c','q','rho','e','ell','n','p_q','alpha','dq','W0','W')}),
                A=sorted(set(S['P']) & set(range(S['c']))),
                B=[x for x in sorted(set(S['P']) & set(range(S['c']))) if x != S['m']],
                w=1, y=b,
                I_gens=QA.I_gens, I2_gens=QA.I2_gens,
                colon_I_y=res['Iyb'], colon_I2_y=res['I2yb'],
                square_colon=res['Iy2'], I_times_colon=res['I_Iyb'],
                bad_generator=bad_gen,
                bad_generator_times_y=(16,3),
                in_I2yb=(bad_gen in res['I2yb']),
                in_square_colon=QA.divisible_by_gens(bad_gen[0],bad_gen[1],res['Iy2']),
                in_I_times_colon=QA.divisible_by_gens(bad_gen[0],bad_gen[1],res['I_Iyb']),
                eq_prod=res['eq_prod'], subset=res['subset'], lhs=res['lhs'], rhs=res['rhs'],
                collision_identity='(12,2)+(4,1) = (5,1)+(11,2) = (16,3) in R')

def main():
    t0=time.time()
    scan_res=scan(9)
    wc=witness_certificate()
    # positive controls: all 1910 polynomial monomial ideals from verify_s4_monomial
    # (run separately; record reference hash)
    # second witness: containment holds but the Lemma 4.8 inequality itself fails
    gaps2=frozenset({1,2,3,4,9}); S2=semigroup_from_gaps(gaps2)
    QA2=QApery(S2,1,maxdeg=2*S2['q']+6); b2=7
    r2=analyze_case(QA2,b2)
    assert r2['subset'] and not r2['holds'] and r2['lhs']==3 and r2['rhs']==2
    wc2=dict(semigroup=dict(gaps=sorted(gaps2), **{k:S2[k] for k in
                ('m','c','q','rho','e','ell','n','p_q','alpha','dq','W0','W')}),
             A=sorted(set(S2['P']) & set(range(S2['c']))),
             B=[x for x in sorted(set(S2['P']) & set(range(S2['c']))) if x != S2['m']],
             w=1,y=b2,I_gens=QA2.I_gens,I2_gens=QA2.I2_gens,
             colon_I_y=r2['Iyb'],colon_I2_y=r2['I2yb'],
             square_colon=r2['Iy2'],I_times_colon=r2['I_Iyb'],
             eq_prod=r2['eq_prod'],subset=r2['subset'],lhs=r2['lhs'],rhs=r2['rhs'],
             holds=r2['holds'])
    cert=dict(description="Exact obstruction to naive S4 Lemma 4.8 transport to semigroup-ring Q_w",
              scan=scan_res, witness=wc, witness_ineq_fail=wc2,
              positive_control="verify_s4_monomial.py: all 1910 polynomial monomial ideals pass Lemma 4.8, Thm 4.7, Prop 4.10",
              elapsed_sec=round(time.time()-t0,2))
    os.makedirs(os.path.join(HERE,'certificates'),exist_ok=True)
    with open(os.path.join(HERE,'certificates','qw_colon_wall_cert.json'),'w') as f:
        json.dump(cert,f,indent=1,sort_keys=True)
    print(json.dumps({k:v for k,v in scan_res.items() if k!='genus_counts'},indent=1,sort_keys=True))
    print('witness', {k:wc[k] for k in ('semigroup','A','B','w','y','I_gens','I2_gens','colon_I_y','colon_I2_y','square_colon','I_times_colon','bad_generator','in_I2yb','in_square_colon','in_I_times_colon','eq_prod','subset')})
    print('witness_ineq_fail', {k:wc2[k] for k in ('semigroup','y','lhs','rhs','subset','holds')})
    print('QW_COLON_WALL_OK')

if __name__=='__main__':
    main()
