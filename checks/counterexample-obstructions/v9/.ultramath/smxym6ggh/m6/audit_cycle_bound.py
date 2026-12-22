#!/usr/bin/env python3
"""Independent audit of the uniform order-3 cycle bound applied to all
eventual k=2 dominance-failing shapes and all stabilized 3|m pairs for
t=27,28,29 (and cross-check old m7 t=18..26 rows).

Theorem checked: if m=3u, top deficits q-Au,q-Av (Au,Av>=1) sit at u=m/3,
v=2m/3, all other deficits <=M with 2M<q-1, and the closure inequalities
hold at q, then D <= 2m/3 - 1 and W >= m*t/3 + 3q + t + rho > 0.
The combinatorial cycle argument is checked over all 32 delta-bit patterns
and the wrap geometry over all u,x; the instantiation checks closure at
qmin=max(41,2M+2) for every classifier shape and m%3=0 for every stabilized
pair."""
import os, sys
from itertools import product
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import audit_d2 as AD

def eta(du, ds, dt, eps):
    return du + ds - dt - eps

def check_identities():
    cnt = 0
    for du, dv, d0, d1, d2 in product((0, 1), repeat=5):
        # forward u-cycle and backward v-cycle and mixed 2-cycles
        assert eta(du,d0,d1,0)+eta(du,d1,d2,0)+eta(du,d2,d0,1) == 3*du-1
        assert eta(dv,d0,d2,0)+eta(dv,d2,d1,1)+eta(dv,d1,d0,1) == 3*dv-2
        for x in (eta(du,d0,d1,0)+eta(dv,d1,d0,1),
                  eta(du,d1,d2,0)+eta(dv,d2,d1,1),
                  eta(du,d2,d0,1)+eta(dv,d0,d2,0)):
            assert x == du+dv-1
        assert eta(du,du,dv,0)+eta(dv,dv,du,1) == du+dv-1
        cnt += 1
    # positivity of Au,Av>=1 against max eta sums
    for du, dv in product((0,1), repeat=2):
        assert 3*1 > 3*du-1 and 3*1 > 3*dv-2 and 2*1 > du+dv-1
    return cnt

def check_wrap(maxm=300):
    nc = 0
    for m in range(3, maxm+1, 3):
        u = m//3
        for x in range(1, u):
            p = [x, x+u, x+2*u]
            assert all(1 <= r < m for r in p) and len(set(p)) == 3
            assert [1 if p[i]+u >= m else 0 for i in range(3)] == [0,0,1]
            for s,t in ((0,2),(2,1),(1,0)):
                assert (p[s]+2*u) % m == p[t]
            assert [1 if p[0]+2*u>=m else 0, 1 if p[2]+2*u>=m else 0,
                    1 if p[1]+2*u>=m else 0] == [0,1,1]
            nc += 1
    return nc

def check_W():
    n = 0
    for m in range(3, 200, 3):
        for t in range(0, 40):
            for q in range(41, 60):
                for rho in (0,1,m-2):
                    D = 2*m//3 - 1
                    lhs = m*(2*q+t) + rho - D*(3*q+t)
                    rhs = m*t//3 + 3*q + t + rho
                    assert lhs == rhs and lhs > 0
                    n += 1
    return n

def check_rows(t, ce_path):
    S = AD.parse_ce(ce_path, t)
    A1kill = AD.A1kill_of(t)
    nshapes = 0; nstab = 0
    for key in S:
        A1, A2, rest = key
        M = max(rest) if rest else 0
        qmin = max(41, 2*M + 2)
        # closure at qmin
        assert qmin - A1 - A2 - 1 > M, (t, key, M, qmin)
        assert qmin - 2*A1 - 1 > M, (t, key, M, qmin)
        # shape is a genuine k=2 DF shape at qmin: both large deficits > all rest
        assert qmin - A2 > M, (t, key, M, qmin)
        assert 2*M < qmin - 1
        nshapes += 1
    stab = AD.stabilized_pairs(S, t)
    for (key, m) in stab:
        assert m % 3 == 0 and m >= 3
        # m=3 case impossible (m>=20); u=m//3 >= 7, v=2u
        u = m // 3
        assert 1 <= u < m and 2*u < m and u != 2*u
        nstab += 1
    return nshapes, nstab

def main():
    print(f"eta identities: {check_identities()} patterns")
    print(f"wrap geometry: {check_wrap()} cycles (m<=300)")
    print(f"W positivity: {check_W()} cases")
    for t in (27, 28, 29):
        ns, np = check_rows(t, os.path.join(HERE, '..', 'm7', f'ce_t{t}.out'))
        print(f"t={t}: classifier shapes with closure at qmin: {ns}; stabilized 3|m pairs with theorem applicable: {np}")
    # optional old rows from prior m7 ce_t18..26
    olddir = os.path.join(HERE, '..', '..', 'smxy17dm3', 'm7')
    tot_old = 0
    for t in range(18, 27):
        path = os.path.join(olddir, f'ce_t{t}.out')
        if os.path.exists(path):
            ns, np = check_rows(t, path)
            tot_old += np
            print(f"old t={t}: closure shapes {ns}; stabilized pairs {np}")
    print(f"old total stabilized pairs: {tot_old}")
    print("ALL CYCLE-BOUND AUDIT CHECKS PASSED")

if __name__ == '__main__':
    main()
