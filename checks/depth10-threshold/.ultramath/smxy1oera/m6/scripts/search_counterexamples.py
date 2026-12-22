#!/usr/bin/env python3
"""Deterministic exact search for counterexamples to the non-concentrated
Farey-minimum conjecture W0-rho >= H(q,n), and for non-concentrated
equality W0 = B_q(n).  All invariants are computed from the generators with
exact integers (Dijkstra Apéry set + primitive check)."""
import sys, os, random
from math import comb
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'work'))
from gencheck import evaluate

def H_exact(q, n):
    # use stored tables when available
    import json
    for fn in ['H_ext_10_30.json', 'H_ext_31_60.json']:
        p = os.path.join(HERE, 'certs', fn)
        if os.path.exists(p):
            d = json.load(open(p))
            if str(q) in d and str(n) in d[str(q)]:
                return d[str(q)][str(n)]['H']
    # fallback Farey code
    sys.path.insert(0, os.path.join(HERE, 'scripts'))
    from h_farey import farey_sequence, H_cell
    return H_cell(q, n)[0]

def Bval(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def main():
    random.seed(20261222)
    tested = 0; violations = []; eq_hits = []
    minmargin = None; best = None
    for trial in range(4000):
        n = random.choice([2, 3, 4])
        b = n - 1
        m = random.randint(5, 35)
        q = random.randint(4, 12)
        rho = random.randint(0, m - 1)
        c = q * m - rho
        if c <= 2 * m + 2: continue
        pool = list(range(m + 1, c))
        # distinct residues mod m
        chosen = []
        for _ in range(b):
            cand = [x for x in pool if x % m not in [y % m for y in chosen] and x not in chosen]
            if not cand: break
            chosen.append(random.choice(cand))
        if len(chosen) != b: continue
        try:
            d = evaluate(m, chosen, c)
        except Exception:
            continue
        if d['n'] != n or d['q'] != q: continue
        H = H_exact(q, n)
        val = d['W0r']
        tested += 1
        margin = val - H
        if minmargin is None or margin < minmargin:
            minmargin = margin; best = (q, n, m, d['rho'], chosen, val, H)
        if margin < 0:
            violations.append((q, n, m, d['rho'], chosen, val, H))
        if d['Lp'] >= 1 and d['W0'] == Bval(q, n):
            eq_hits.append((q, n, m, d['rho'], chosen, d['W0']))
    print(f"tested {tested} random conductor-valid semigroups")
    print(f"violations of W0-rho >= H(q,n): {len(violations)}")
    print(f"closest margin {minmargin} at {best}")
    print(f"non-concentrated W0=B_q(n) hits: {len(eq_hits)} {eq_hits[:5]}")
    print("SEARCH PASSED: no counterexample" if not violations else "COUNTEREXAMPLES FOUND")

if __name__ == '__main__':
    main()
