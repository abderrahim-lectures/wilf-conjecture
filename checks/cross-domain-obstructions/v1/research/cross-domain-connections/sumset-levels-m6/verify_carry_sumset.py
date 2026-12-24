#!/usr/bin/env python3
"""Exact verification of the carry-sumset calculus for Apery level sets.

All arithmetic is Python int.  No floating point occurs.

Checks, on every valid Kunz vector in a finite box plus named hard witnesses:
  (1) Kunz carry inequality: ell[(a+b)%m] <= ell[a]+ell[b]+kappa(a,b)
      for all residues a,b, where kappa=eps[c0]+delta-eps[a]-eps[b].
  (2) Shifted exact level sets A_j={w_i-j*m: ell_i=j}:
      for x in A_i, y in A_j, kappa=(x+y+rho)//m is in {-1,0,1},
      z=x+y-kappa*m in [-rho,m-rho), and z in A_{ell(z mod m)}
      with ell(z mod m) <= min(q, i+j+kappa).
  (3) Exact decomposable-level identity:
      Dec_k := {w_i-k*m : ell_i=k and w_i decomposable as nonzero Apery sum}
      equals
      {x⊕y : 1<=i,j<=q, x in A_i, y in A_j, i+j+kappa(x,y)=k} cap A_k
      for every k=1..q.
  (4) Cumulative level sumset inclusion:
      L_a + L_b subset L_{min(q,a+b+1)} in Z/mZ for 0<=a,b<=q-1,
      where L_r={r: ell_r<=r}.
  (5) Kneser divisor lower bound (sanity, not new):
      |L_a+L_b| >= mu_extremal(m,|L_a|,|L_b|) for a+b+1<=q-1.
"""
import json, hashlib, sys
from semigroup_exact import Semigroup, mu_extremal, sumset_size
from explore_small import enum_kunz

def check_semigroup(S):
    m, q, rho = S.m, S.q, S.rho
    assert q >= 2
    # (1) carry-Kunz for all residues
    for a in range(m):
        for b in range(m):
            c0 = (a + b) % m
            if c0 == 0:
                continue
            kappa = S.carry(a, b)
            if S.ell[c0] > S.ell[a] + S.ell[b] + kappa:
                return False, ('carry_kunz', a, b, S.ell[c0], S.ell[a], S.ell[b], kappa)
    # (2) shifted exact level sets
    Aset = [set(S.A[j]) for j in range(q + 1)]
    for i in range(0, q + 1):
        for j in range(0, q + 1):
            if not Aset[i] or not Aset[j]:
                continue
            for x in Aset[i]:
                for y in Aset[j]:
                    kappa = (x + y + rho) // m
                    if kappa not in (-1, 0, 1):
                        return False, ('kappa_range', i, j, x, y, kappa)
                    z = x + y - kappa * m
                    if not (-rho <= z < m - rho):
                        return False, ('box', i, j, x, y, z)
                    c = z % m
                    lev = S.ell[c]
                    if z not in Aset[lev]:
                        return False, ('membership', i, j, z, lev)
                    if lev > min(q, i + j + kappa):
                        return False, ('level_upper', i, j, x, y, lev, i + j + kappa)
    # (3) decomposable-level identity
    dec_sets = [set() for _ in range(q + 1)]
    for r in range(1, m):
        if S.decomp[r]:
            k = S.ell[r]
            dec_sets[k].add(S.w[r] - k * m)
    RHS = [set() for _ in range(q + 1)]
    for i in range(1, q + 1):
        if not Aset[i]:
            continue
        for j in range(i, q + 1):
            if not Aset[j]:
                continue
            for x in Aset[i]:
                for y in Aset[j]:
                    kappa = (x + y + rho) // m
                    k = i + j + kappa
                    if 1 <= k <= q:
                        z = x + y - kappa * m
                        if z in Aset[k]:
                            RHS[k].add(z)
    for k in range(1, q + 1):
        if RHS[k] != dec_sets[k]:
            return False, ('decomp_identity', k, len(RHS[k]), len(dec_sets[k]))
    # (4) cumulative inclusion
    for a in range(q):
        for b in range(q):
            if a + b + 1 <= q - 1:
                LHS = set(S.Lcum[a]); RHS2 = set(S.Lcum[b])
                ss = {(x + y) % m for x in LHS for y in RHS2}
                if not ss <= set(S.Lcum[a + b + 1]):
                    return False, ('cum_inclusion', a, b)
                if len(ss) < mu_extremal(m, len(LHS), len(RHS2)):
                    return False, ('kneser_bound', a, b, len(ss))
    # (5) all-pair sumset lower bound for cumulative sets where target <= q-1
    for a in range(q):
        for b in range(q):
            if a + b + 1 <= q - 1:
                pass  # already checked above
    return True, None

def main():
    test_count = 0
    fail = 0
    first_fail = None
    # Finite Kunz boxes.  m=3..6 with k_i in 1..6; m=7 with k_i in 1..5 (fast).
    boxes = [(3, 6), (4, 6), (5, 6), (6, 6), (7, 5)]
    for m, Q in boxes:
        for k in enum_kunz(m, Q):
            S = Semigroup(m, k)
            if S.q < 2:
                continue
            test_count += 1
            ok, info = check_semigroup(S)
            if not ok:
                fail += 1
                if first_fail is None:
                    first_fail = (m, list(k), info)
    # Named hard witnesses (from truncated generator sets)
    from semigroup_exact import semigroup_from_truncated_gens, semigroup_from_gens
    witnesses = [
        ('q9_n3_concentrated', semigroup_from_truncated_gens([61, 86, 87], 549)),
        ('q4_n4_concentrated', semigroup_from_truncated_gens([32, 49, 52, 53], 128)),
        ('shifted_q5_n5', semigroup_from_truncated_gens([405, 481, 482, 486, 506], 1772)),
        ('m26_q11_n4', semigroup_from_gens([26, 34, 47, 72])),
        ('q10_n3_witness', semigroup_from_truncated_gens([88, 91, 98], 795)),
    ]
    witness_summary = {}
    for name, S in witnesses:
        ok, info = check_semigroup(S)
        if not ok:
            fail += 1
            if first_fail is None:
                first_fail = (name, info)
        witness_summary[name] = {
            'm': S.m, 'c': S.c, 'q': S.q, 'rho': S.rho,
            'n': S.n, 'absL': S.absL, 'dq': S.dq, 'pq': S.pq,
            'alpha': list(S.alpha), 'p': list(S.p[1:]),
            'W0': S.W0, 'W': S.W, 'check_ok': ok,
        }
    out = {
        'boxes': boxes,
        'semigroups_checked': test_count,
        'witnesses': witness_summary,
        'failures': fail,
        'first_failure': first_fail,
        'status': 'CARRY_SUMSET_ALL_PASS' if fail == 0 else 'CARRY_SUMSET_FAIL',
    }
    text = json.dumps(out, indent=1, sort_keys=True)
    with open('carry_sumset_certificate.json', 'w') as f:
        f.write(text + '\n')
    print('semigroups_checked', test_count)
    print('witnesses', list(witness_summary))
    print('failures', fail)
    print(out['status'])
    if fail != 0:
        print('first_failure', first_fail)
        sys.exit(1)

if __name__ == '__main__':
    main()
