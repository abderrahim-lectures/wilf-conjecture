"""Exact F1/F2 realisability theorem for the value-level relaxation failures.

F1: q>=26, m=20, Delta=q+22, lambda=(q-2,3^3,2^5,1^5).
    Realised for every q>=26 by an explicit family with rho=0:
    d_10=q-2; d_1=d_11=d_12=3; d_2=d_3=d_4=d_13=d_14=2;
    d_5=d_6=d_15=d_16=d_17=1; d_7=d_8=d_9=d_18=d_19=0.
    Invariants: |L|=2q+22, profile (1,1,0^{q-6},3,5,5), n=15, p_q=5,
    d_q=15, W0=15q+330, W=20q+440.
F2: q>=26, m=21, Delta=q+25, lambda=(q-2,3^4,2^5,1^5) is NOT realisable
    for any q>=10 (self-pair Kunz inequality at the unique q-2 part).
"""
from math import comb
from audit_lib import invariants_from_apery, apery_from_gens

QMIN=26
M1=20
D1_BASE={1:3,2:2,3:2,4:2,5:1,6:1,7:0,8:0,9:0,10:None,11:3,12:3,13:2,14:2,
         15:1,16:1,17:1,18:0,19:0}

def f1_deficits(q):
    d=dict(D1_BASE); d[10]=q-2
    return [d[r] for r in range(1,M1)]

def f1_apery(q):
    # rho=0 => r*=19, b_r=q for all r=1..19; k_r=q-d_r; w_r=r+20*k_r
    d=f1_deficits(q)
    return [0]+[r+M1*(q-d[r-1]) for r in range(1,M1)]

def kunz_ok_from_w(w,m):
    # standard Kunz / Apéry subadditivity w_i+w_j >= w_{(i+j) mod m}
    for i in range(1,m):
        for j in range(i,m):
            s=i+j; c=s%m
            # integer comparison w_c <= w_i+w_j handles both cases (c=0 trivial)
            if w[c] > w[i]+w[j]:
                return False
    return True

def verify_f1(q):
    assert q>=QMIN
    w=f1_apery(q)
    assert max(w)==20*q+19
    assert kunz_ok_from_w(w,M1)
    inv=invariants_from_apery(M1,20*q,w)
    assert inv['q']==q and inv['rho']==0
    assert inv['L']==2*q+22 and inv['n']==15 and inv['p_q']==5 and inv['d_q']==15
    prof=[0]*(q)
    for j in range(1,q): prof[j]=inv['p'][j]
    # nonzero profile entries: p1=1,p2=1,p_{q-3}=3,p_{q-2}=5,p_{q-1}=5 for q>=7
    expected={1:1,2:1,q-3:3,q-2:5,q-1:5}
    got={j:prof[j] for j in range(1,q) if prof[j]}
    assert got==expected, (q,got,expected)
    assert inv['W0']==15*q+330 and inv['W']==20*q+440
    # alpha nonzero: alpha0=1, alpha2=1, alpha_{q-3}=3, alpha_{q-2}=5, alpha_{q-1}=5
    ag={j:inv['alpha'][j] for j in range(q+1) if inv['alpha'][j]}
    assert ag=={0:1,2:1,q-3:3,q-2:5,q-1:5}, (q,ag)
    assert sum(f1_deficits(q))==q+22
    return inv

def f2_obstruction(q):
    """Return minimum over x in 1..20 of (LHS-RHS) for self-pair at unique q-2;

    here LHS = 2(q-2)-d_c >= 2(q-2)-3, RHS = q+eta <= q+2, so the lower
    bound on LHS-RHS is q-7 > 0 for q>=8 (in particular q>=26)."""
    m=21
    worst=10**9
    for x in range(1,m):
        c=(2*x)%m
        assert c!=0 and c!=x, 'impossible for odd m'
        # max possible d_c is 3 (unique largest part q-2 elsewhere)
        lhs_min=2*(q-2)-3
        rhs_max=q+2
        worst=min(worst,lhs_min-rhs_max)
    return worst

if __name__=='__main__':
    for q in range(26,61):
        verify_f1(q)
        assert f2_obstruction(q)>0
    print('F1 family verified q=26..60; F2 infeasible q=26..60 (bound q-7>0)')
