#!/usr/bin/env python3
"""Independent audit of baseline examples, identities, truncation, and Kunz enumeration.

All arithmetic is exact Python integers. Run from the project root or from the
member directory (paths are relative to this file).
"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nsdefs import (Phi, Kfun, semigroup_from_gens_plus_tail, compute_invariants,
                    gen_kunz, semigroup_from_kunz)


def check_named():
    cases = [
        ("q4_W0_neg", (14, 22, 23), 56, dict(q=4, rho=0, n=3, L=13, dq=10, W0=-1)),
        ("q5_n3", (19, 26, 27), 90, dict(q=5, rho=5, n=3, L=23, dq=15, W0=-1)),
        ("q12_n5_strong_counterexample", (4677, 5681, 5682, 5737, 5747), 52794,
         dict(q=12, rho=3330, n=5, L=2133, dq=1001, W0=1983, F=-1347)),
        ("q4_shifted_example", (7, 12), 35, dict(q=5, n=2)),
    ]
    for name, gens, c, exp in cases:
        inS = semigroup_from_gens_plus_tail(gens, c)
        z = compute_invariants(inS, min(gens), c)
        for k, v in exp.items():
            assert z[k] == v, (name, k, z[k], v)
        if name == "q12_n5_strong_counterexample":
            assert z["Phi"] == -1340 and z["strong_gap"] == -7 and z["G"] == 3323
            assert z["alpha"] == [1, 4, 0, 10, 20, 35, 56, 0, 84, 120, 165, 220, 286]
            assert z["b"][3] == 10 and z["b"][4] == 20 and z["b"][5] == 35
            assert z["b"][6] == 56 and z["b"][8] == 84 and z["b"][9] == 120
            assert z["b"][10] == 165 and z["b"][11] == 220 and z["b"][12] == 286
            assert sum(z["b"]) == 996
            assert z["m"] == z["n"] + z["D"] + len(z["Pq"])
            # Meyer/Wilf number: W = e*|L| - c = (n+|Pq|)*L - c
            W = (z["n"] + len(z["Pq"])) * z["L"] - z["c"]
            assert W == 7798779, W
            # truncation T
            cT = z["c"] - z["m"]
            inT = bytearray(cT + z["m"])
            for x in range(cT + z["m"]):
                inT[x] = 1 if (x >= cT or z["inS"][x]) else 0
            zT = compute_invariants(inT, z["m"], cT)
            assert zT["q"] == 11 and zT["rho"] == z["rho"] and zT["n"] == z["n"]
            assert zT["L"] == 1418 and zT["dq"] == 715 and zT["W0"] == 2555, zT["W0"]
            assert zT["F"] == -775 and zT["Phi"] == -976 and zT["strong_gap"] == 201
            assert zT["G"] == 3531
            C = sum(z["alpha"][:12])
            R12 = (z["n"] - 1) * C - 12 * z["alpha"][12] + __import__('math').comb(z["n"] + 9, 11)
            assert C == 715 and R12 == -208, (C, R12)
            assert z["strong_gap"] == zT["strong_gap"] + R12 == -7
            assert z["G"] == z["strong_gap"] + z["rho"] == 3323
            print(f"{name}: witness OK (strong gap -7, unshifted gap {z['G']}, truncation strong_gap_11={zT['strong_gap']}, R_12={R12})")
        else:
            print(f"{name}: OK (q={z['q']}, rho={z['rho']}, n={z['n']}, W0={z['W0']}, G={z['G']})")


def check_kunz_enumeration(mmax=6, qmax=None):
    total = 0
    trunc = 0
    by_q = {}
    t0 = time.time()
    for m in range(2, mmax + 1):
        for x in gen_kunz(m, qmax if qmax is not None else m):
            inS, c = semigroup_from_kunz(x, m)
            q = (c + m - 1) // m
            if q < 4:
                continue
            z = compute_invariants(inS, m, c, exact_beta=True)
            total += 1
            by_q[q] = by_q.get(q, 0) + 1
            if z["pj"][q - 1] == 0:
                cT = z["c"] - m
                inT = bytearray(cT + m)
                for s in range(cT + m):
                    inT[s] = 1 if (s >= cT or z["inS"][s]) else 0
                zT = compute_invariants(inT, m, cT, exact_beta=False)
                assert zT["q"] == q - 1 and zT["rho"] == z["rho"] and zT["n"] == z["n"]
                assert zT["alpha"][:q] == z["alpha"][:q]
                C = sum(z["alpha"][:q])
                assert z["W0"] - zT["W0"] == (z["n"] - 1) * C - q * z["alpha"][q]
                if q >= 5:
                    Rq = (z["n"] - 1) * C - q * z["alpha"][q] + __import__('math').comb(z["n"] + q - 3, q - 1)
                    assert z["strong_gap"] == zT["strong_gap"] + Rq
                else:
                    # q=4 -> depth 3: Phi_4=Phi_3, so the binomial term is absent
                    assert z["strong_gap"] == zT["strong_gap"] + (z["n"] - 1) * C - q * z["alpha"][q]
                trunc += 1
    print(f"Kunz enumeration m<={mmax}, qmax={qmax}: {total} semigroups, {trunc} truncation checks, "
          f"by_q={dict(sorted(by_q.items()))}, time {time.time()-t0:.2f}s")


if __name__ == "__main__":
    check_named()
    check_kunz_enumeration(mmax=6)
