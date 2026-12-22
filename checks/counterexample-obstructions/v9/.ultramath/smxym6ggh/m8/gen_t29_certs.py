#!/usr/bin/env python3
"""Generate saved CNF certificates for the four residual t=29 survivor shapes
and solve each with cadical195 and kissat404."""
import os, sys, json, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sat_kunz_resid import build_cnf
from pysat.solvers import Cadical195, Kissat404

JOBS = [
    # (q, t, m, A, mu)
    (41, 29, 21, (2, 2, 20), (3, 2, 2, 1, 1, 1, 1, 1)),
    (41, 29, 24, (2, 2, 20), (2, 2, 2, 1, 1, 1, 1, 1, 1)),
    (42, 29, 21, (2, 2, 21), (3, 2, 2, 1, 1, 1, 1, 1)),
    (41, 29, 21, (2, 19, 20, 21), (2, 1, 1, 1, 1, 1, 1, 1)),
]

def save_cnf(path, nid, cl):
    with open(path, 'w') as f:
        f.write(f"p cnf {nid} {len(cl)}\n")
        for c in cl:
            f.write(' '.join(map(str, c)) + ' 0\n')

def main():
    os.makedirs(os.path.join(HERE, 'certs'), exist_ok=True)
    manifest = []
    for (q, t, m, A, mu) in JOBS:
        Delta = 2 * q + t
        for rho in range(0, m - 1):
            # need D >= K with K = floor((m*Delta+rho)/(q+Delta)) + 1
            maxD = (m * Delta + rho) // (q + Delta)
            K = maxD + 1
            cl, nid = build_cnf(q, t, m, rho, A, mu, K)
            name = f"t29_q{q}_m{m}_rho{rho}_A{'-'.join(map(str,A))}_mu{len(mu)}_K{K}.cnf"
            path = os.path.join(HERE, 'certs', name)
            save_cnf(path, nid, cl)
            sha = hashlib.sha256(open(path, 'rb').read()).hexdigest()
            with Cadical195(bootstrap_with=cl) as s:
                sat_c = s.solve()
            with Kissat404(bootstrap_with=cl) as s:
                sat_k = s.solve()
            assert not sat_c and not sat_k, (q, t, m, rho, sat_c, sat_k)
            manifest.append(dict(q=q, t=t, m=m, rho=rho, A=list(A), mu=list(mu),
                                 delta=Delta, maxD=maxD, K=K, nvars=nid,
                                 nclauses=len(cl), sha256=sha,
                                 cadical195="UNSAT", kissat404="UNSAT"))
            print(f"cert OK {name} clauses={len(cl)}")
    with open(os.path.join(HERE, 'certs', 'manifest_t29.json'), 'w') as f:
        json.dump(manifest, f, indent=1)
    print("TOTAL CERTS", len(manifest))

if __name__ == '__main__':
    main()
