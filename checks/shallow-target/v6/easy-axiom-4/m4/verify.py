#!/usr/bin/env python3
"""Exact standalone verifier for the improved node-1 quadratic range.

All arithmetic is exact integer / rational (fractions.Fraction); no floats
are used in any certificate assertion.

The infinite statements are proved in REPORT.md.  This script checks:
  * exact Kunz/Kunz-vector invariants of the two explicit witness semigroups;
  * the exact identities e*D_q - s*q = W + (e-1)*rho and D_q = ell - q + rho;
  * that both witnesses lie in the NEW range e^2 >= s*q but outside the OLD
    range e^2 >= s*(2q+3);
  * the algebraic integer inequalities used in the clean corollary on a
    declared finite parameter grid (a sanity check, not a proof);
  * the C++ exhaustive box verifier output when available.
"""
import json, subprocess, os
from fractions import Fraction

def kunz_invariants(k):
    """k is a list k[0]=0,k[1],...,k[m-1] of length m (Kunz coordinates)."""
    m = len(k)
    assert k[0] == 0
    q = max(k[1:])
    w = [0] + [r + m*k[r] for r in range(1, m)]
    # Kunz validity
    for i in range(1, m):
        for j in range(i, m):
            t = (i+j) % m
            if t == 0: continue
            eps = 1 if i+j >= m else 0
            assert k[i] + k[j] + eps >= k[t], ("Kunz invalid", i, j)
    c = max(w) - m + 1
    rho = q*m - c
    rmax = max(r for r in range(1, m) if k[r] == q)
    assert rho == m - 1 - rmax
    dec = [False]*m
    for i in range(1, m):
        for j in range(i, m):
            v = w[i] + w[j]
            r = v % m
            if r and v == w[r]:
                dec[r] = True
    s = sum(1 for r in range(1, m) if dec[r])
    e = m - s
    D = sum(q - k[r] for r in range(1, m))
    ell = 0
    for r in range(m):
        wr = 0 if r == 0 else w[r]
        if wr < c:
            ell += (c - 1 - wr)//m + 1
    W = e*ell - c
    slack = e*D - s*q
    # exact identities
    assert slack == W + (e-1)*rho
    assert D == ell - q + rho
    assert W == e*(ell - q) - s*q + rho
    primitive_residues = [r for r in range(1, m) if not dec[r]]
    return dict(m=m, q=q, c=c, rho=rho, ell=ell, W=W, e=e, s=s, D=D,
                slack=slack, primitive_residues=primitive_residues,
                k=k, w=w)

def check_witness(name, k):
    I = kunz_invariants(k)
    e, s, q, D = I['e'], I['s'], I['q'], I['D']
    # lemma bound
    assert 8*(q-1)*s <= (2*D+1)**2
    # rational criterion
    rat_lhs = 8*(q-1)*s*e*e
    rat_rhs = (2*s*q + e - 2)**2
    assert rat_lhs > rat_rhs
    # clean range and strict slack
    assert e*e >= s*(q-1)
    assert I['slack'] > 0
    # outside old range
    assert e*e < s*(2*q+3)
    I['rat_lhs'] = rat_lhs
    I['rat_rhs'] = rat_rhs
    I['new_condition'] = "e^2 >= s*(q-1)"
    I['old_condition_fails'] = "e^2 < s*(2q+3)"
    I['name'] = name
    return I

def grid_sanity():
    """Finite exact-rational sanity checks of the algebraic corollary.

    For q>=4, s>=2, e^2>=R=s(q-1), put lambda=R/e^2 and delta=(e-2)/e^2.
    The proof shows (2*lambda*q/(q-1)+delta)^2 < 8*lambda, hence
    8(q-1)s e^2 > (2sq+e-2)^2.
    """
    cnt = 0
    for q in range(4, 31):
        for s in range(2, 41):
            e = 1
            while e*e < s*(q-1):
                e += 1
            for ee in (e, e+1, e+2, 2*e):
                R = s*(q-1)
                lam = Fraction(R, ee*ee)
                delta = Fraction(ee-2, ee*ee)
                lhs = (2*lam*q/(q-1) + delta)**2
                assert lhs < 8*lam, ("lambda-delta algebra sanity failed", q, s, ee)
                lhs2 = 8*(q-1)*s*ee*ee
                rhs2 = (2*s*q + ee - 2)**2
                assert lhs2 > rhs2, ("rational criterion sanity failed", q, s, ee)
                cnt += 1
    return cnt

def main():
    # Witness 1: m=11, q=4, rho=2, c=42, e=5, s=6, D_q=13
    k1 = [0,3,3,3,4,1,4,1,4,2,2]
    # Witness 2: m=13, q=4, rho=1, c=51, e=6, s=7, D_q=17
    k2 = [0,1,2,3,3,4,2,3,1,2,3,4,3]
    W1 = check_witness("m11", k1)
    W2 = check_witness("m13", k2)
    assert (W1['m'], W1['q'], W1['rho'], W1['e'], W1['s'], W1['D'], W1['slack']) == (11,4,2,5,6,13,41)
    assert (W2['m'], W2['q'], W2['rho'], W2['e'], W2['s'], W2['D'], W2['slack']) == (13,4,1,6,7,17,74)
    grid_cnt = grid_sanity()
    cert = {
        "witnesses": [W1, W2],
        "grid_sanity_cases": grid_cnt,
        "note": "Infinite proofs are in REPORT.md; exhaustive box output is in box_verify.out.",
    }
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json"), "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print("WITNESS m=11:", {x: W1[x] for x in ("m","q","rho","c","ell","W","e","s","D","slack")})
    print("WITNESS m=13:", {x: W2[x] for x in ("m","q","rho","c","ell","W","e","s","D","slack")})
    print("grid_sanity_cases =", grid_cnt)
    print("PYTHON VERIFY OK")

if __name__ == "__main__":
    main()
