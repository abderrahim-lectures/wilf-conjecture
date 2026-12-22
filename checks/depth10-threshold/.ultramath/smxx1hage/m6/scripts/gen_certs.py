#!/usr/bin/env python3
"""Generate exact CertData for support-{1,2} witnesses (Python ints only)."""
import sys, os, json, heapq
from math import comb
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '../../../../.ultramath/smxwy35aq/m2/src'))
from verify_witness import verify, apery_of_semigroup

def cert_data(m, gens, c):
    r = verify(m, gens, c)
    L = [x for x in range(c) if x >= r['w'][x % m]]
    # verify_witness Lset is similar; use returned w
    A = r['w'][:]  # indexed by residue; as set
    P = sorted(r['P_below'] + r['P_top'])
    q = r['q']; rho = r['rho']
    p = [r['p'][j] for j in range(1, q)]
    assert len(p) == q-1
    d = dict(c=c, m=m, q=q, rho=rho, L=sorted(L), A=sorted(A), P=P,
             p=p, pq=r['p_q'], dq=r['d_q'], Lcard=r['L'], W0=r['W0'], W=r['W'])
    # sanity: recompute pListComp from P (Finset filter)
    def pcount(j):
        return sum(1 for x in P if j*m - rho <= x < (j+1)*m - rho)
    assert [pcount(j) for j in range(1, q)] == p, ([pcount(j) for j in range(1,q)], p)
    assert pcount(q) == r['p_q']
    return d

def lean_finset(xs):
    if not xs: return "(∅ : Finset ℕ)"
    return "({" + ", ".join(str(x) for x in xs) + "} : Finset ℕ)"

def lean_data(name, d):
    lines = []
    lines.append(f"def {name} : CertData where")
    lines.append(f"  c := {d['c']}")
    lines.append(f"  m := {d['m']}")
    lines.append(f"  q := {d['q']}")
    lines.append(f"  rho := {d['rho']}")
    lines.append(f"  L := {lean_finset(d['L'])}")
    lines.append(f"  A := {lean_finset(d['A'])}")
    lines.append(f"  P := {lean_finset(d['P'])}")
    lines.append(f"  p := {d['p']}")
    lines.append(f"  pq := {d['pq']}")
    lines.append(f"  dq := {d['dq']}")
    lines.append(f"  Lcard := {d['Lcard']}")
    lines.append(f"  W0 := {d['W0']}")
    lines.append(f"  W := {d['W']}")
    return "\n".join(lines)

def main():
    witnesses = []
    witnesses.append(("d_min14", 14, [14,36,37], 98))
    for b in range(2, 6):
        m = 2*(3*4**(b-1)+1)
        gens = [m] + [2*m + m//2 + 4**(t-1) for t in range(1,b+1)]
        witnesses.append((f"d_family_b{b}", m, gens, 7*m))
    witnesses.append(("d_q10", 80, [80,215,216], 800))
    witnesses.append(("d_q11", 36, [36,85,86], 396))
    witnesses.append(("d_q12", 41, [41,103,106], 492))
    witnesses.append(("d_q14", 44, [44,106,107], 600))
    witnesses.append(("d_q4min", 1310, [1310,1966,1969,1978,1997,2036,2089,3493], 5240))
    witnesses.append(("d_q6", 19, [19,30,31], 106))
    witnesses.append(("d_conc_q4", 80, [80,121,124,133], 320))
    out = {}
    for name, m, gens, c in witnesses:
        d = cert_data(m, gens, c)
        out[name] = d
        print(name, {k:v for k,v in d.items() if k not in ('L','A','P')}, 'lenL',len(d['L']),'lenA',len(d['A']),'P',d['P'])
    json.dump(out, open(os.path.join(os.path.dirname(__file__), 'certs_data.json'), 'w'), indent=1)

if __name__ == '__main__':
    main()
