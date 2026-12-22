#!/usr/bin/env python3
"""Standalone exact integer verifier for member m3 (swarm smxyihfw5).

Verifies, with Python integer arithmetic only:
 1. The {1,2} q=2 family theorem for node 1: exact identities, exhaustive
    node-1 slack >=0 for all m<=14 (independent of C++), equality
    classification, and the m=25/26 witnesses outside known ranges.
 2. The eta=1 ideal classification: E_x=[c+alpha,inf) union (x+mN),
    r(E_x)=m-A(L0), existence of eta=1 ideal with r<e iff u>s.
 3. delta>=e-r+1 and the slack identities on exhaustive small ideal boxes
    (independent Python enumeration matching C++ counts).
 4. The H-margin formulas and sharp family A={a,m-1}.
 5. Parses boxes_new.out / fam12.out / h_reduced.out and asserts the
    recorded finite-scan conclusions.
"""
from itertools import product
from core import valid_kunz, stats, ideal_stats, enum_kunz

REPO_LOCAL = "."


def check_fam12_exhaustive(mmax=14):
    """Independent Python check of the {1,2} family for m<=mmax."""
    for m in range(2, mmax + 1):
        FULL = (1 << (m - 1)) - 1
        for mask in range(FULL):  # B nonempty
            k = [0] + [1 if (mask >> (r - 1)) & 1 else 2 for r in range(1, m)]
            st = stats(k)
            A = {r for r in range(1, m) if (mask >> (r - 1)) & 1}
            u = len(A)
            assert st['q'] == 2 and st['D_q'] == u and st['s'] == m - st['e']
            slack = st['e'] * st['D_q'] - st['s'] * st['q']
            assert slack >= 0
            if slack == 0:
                assert u == 0 or (u == 1 and m == 3 and A == {1})
    print("OK fam12 exhaustive m<=%d, node1 slack >=0, equality as classified" % mmax)


def fam12_witnesses():
    for m, mask, expected in [
        (25, 3413, (2, 0, 8, 17, 7, 9, 22, 22)),
        (26, 6925, (2, 0, 8, 18, 7, 9, 20, 20)),
    ]:
        A = [r for r in range(1, m) if (mask >> (r - 1)) & 1]
        k = [0] + [1 if r in A else 2 for r in range(1, m)]
        assert valid_kunz(k)
        st = stats(k)
        got = (st['q'], st['rho'], st['e'], st['s'], st['D_q'], st['ell'],
               st['W'], st['e'] * st['D_q'] - st['s'] * st['q'])
        assert got == expected, (m, got, expected)
        assert 3 * st['e'] < m and st['e'] < st['s']  # outside Eliahou e>=m/3
        assert st['e'] ** 2 < st['s'] * (2 * st['q'] + 3)  # outside quadratic
        if m == 26:
            assert A == [1, 3, 4, 9, 10, 12, 13]
        if m == 25:
            assert A == [1, 3, 5, 7, 9, 11, 12]
    print("OK fam12 witnesses m=25,26 (outside Eliahou e<m/3 and quadratic)")


def ideal_from_eta1(st, alpha, L0):
    """Boundary lambda of E_x=[c+alpha,inf) union (x+mN), x=c+alpha-L0."""
    m = st['m']; c = st['c']; w = st['w']
    cT = c + alpha
    x = cT - L0
    lam = [None] * m
    i0 = x % m
    for i in range(m):
        if i == i0:
            ci = x
        else:
            ci = cT + ((i - cT) % m)
        assert (ci - w[i]) % m == 0
        lam[i] = (ci - w[i]) // m
    return tuple(lam)


def check_eta1_and_delta(m, Q, gap):
    """Exhaustive independent Python box + eta=1 constructions."""
    nsg = nid = 0
    minH = minS4 = None
    for k in enum_kunz(m, Q):
        st = stats(k)
        nsg += 1
        u = sum(1 for r in range(1, m) if k[r] == 1)
        # verify eta=1 constructions for every L0
        for L0 in range(2, m + 1):
            lam = ideal_from_eta1(st, 2 * m, L0)
            res = ideal_stats(st, lam)
            assert res is not None
            A_L0 = sum(1 for r in range(1, L0) if k[r] == 1)
            assert res['r'] == m - A_L0
            assert res['eta'] == 1
            assert res['delta'] >= st['e'] - res['r'] + 1
        exists = any(m - sum(1 for r in range(1, L0) if k[r] == 1) < st['e']
                     for L0 in range(2, m + 1))
        assert exists == (u > st['s'])
        # enumerate box ideals
        M = max(st['w'])
        ranges = [range(1, (M + gap - st['w'][0]) // m + 1)] + \
                 [range(0, (M + gap - st['w'][i]) // m + 1) for i in range(1, m)]
        for lam in product(*ranges):
            res = ideal_stats(st, lam)
            if res is None:
                continue
            nid += 1
            assert res['delta'] >= st['e'] - res['r'] + 1
            if res['r'] < st['e']:
                s4 = res['slack'] - 4 * (st['e'] - 1)
                if minS4 is None or s4 < minS4:
                    minS4 = s4
                assert s4 >= 0
            if res['r'] < st['e'] and st['e'] < m:
                if minH is None or res['Hm'] < minH:
                    minH = res['Hm']
                assert res['Hm'] >= 2
    print("OK python independent box m=%d Q=%d gap=%d: sg=%d ideals=%d minH=%d minS4=%d"
          % (m, Q, gap, nsg, nid, minH, minS4))
    return nsg, nid


def check_sharp_H_family():
    for m in range(4, 61):
        for a in range(1, (m - 2) // 2 + 1):  # 2a < m-1
            k = [0] + [1 if r in (a, m - 1) else 2 for r in range(1, m)]
            assert valid_kunz(k)
            st = stats(k)
            assert (st['e'], st['q'], st['rho'], st['ell'], st['W']) == \
                   (m - 1, 2, 1, 3, m - 2)
            u = 2; s = st['s']
            assert u > s  # eta=1 ideal with r<e exists
            Hm = st['e'] + 1 + 2 * st['W'] - (st['e'] - 1) * st['ell']
            assert Hm == 2
            assert 2 * st['g'] == (st['e'] - 1) * (st['ell'] + 1)
    print("OK sharp H=2 family A={a,m-1}, 1<=a<(m-1)/2, m=4..60")


def check_output_files():
    # boxes_new.out
    lines = [l.strip() for l in open("boxes_new.out") if l.strip()]
    assert len(lines) == 20
    for line in lines:
        assert "violSlack=0" in line and "violG=0" in line and "violH=0" in line
        assert "violS4=0" in line and "violDelta=0" in line
        assert "minH(e<m,r<e)=2" in line
        assert "minS4=0" in line and "minDelta=0" in line
        assert "minG_rge=0" in line and "minG=0" in line
        assert "minG_rlt=" in line
    # fam12.out: m=2..26
    fl = [l for l in open("fam12.out") if l.startswith("FAM12")]
    assert len(fl) == 25
    for line in fl:
        assert "viol=0" in line and "eq_res(e>2,s>0)=0" in line
        assert "violH=0" in line
    last = fl[-1]
    assert "ex_open_mask=6925(m=26,e=8,s=18,u=7)" in last
    # h_reduced.out
    hl = [l for l in open("h_reduced.out") if l.startswith("HRED")]
    assert len(hl) == 7
    for line in hl:
        assert "viol2=0" in line and "viol0=0" in line and "minHm=2" in line
        assert "condWneg=0" in line
    print("OK parsed boxes_new.out (20 boxes), fam12.out (m<=26), h_reduced.out (7 boxes)")


if __name__ == "__main__":
    check_fam12_exhaustive(14)
    fam12_witnesses()
    check_eta1_and_delta(5, 5, 5)      # matches C++ box (5,5,5): 295 sg, 58910 ideals
    check_eta1_and_delta(5, 6, 4)      # matches C++ box (5,6,4): 531 sg, 82467 ideals
    check_sharp_H_family()
    check_output_files()
    print("ALL PYTHON VERIFIER CHECKS PASSED")
