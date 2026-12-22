#!/usr/bin/env python3
"""Independent exact Python verification of all numbers asserted in the
Lean certificates of member m6 (exact integers only; no floats)."""
import os, sys, json
from math import comb
from itertools import combinations_with_replacement
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '../../../..'))
sys.path.insert(0, os.path.join(REPO, '.ultramath/smxwy35aq/m2/src'))
from verify_witness import verify

def family_m(b): return 2 * (3 * 4 ** (b - 1) + 1)

# ---- 1. concrete witnesses ----
witness_specs = [('d_min14', 14, [14,36,37], 98)]
for b in range(2, 6):
    m = family_m(b)
    gens = [m] + [2*m + m//2 + 4**(t-1) for t in range(1, b+1)]
    witness_specs.append((f'd_family_b{b}', m, gens, 7*m))
witness_specs += [('d_q10', 80, [80,215,216], 800),
                  ('d_q11', 36, [36,85,86], 396),
                  ('d_q12', 41, [41,103,106], 492),
                  ('d_q14', 44, [44,106,107], 600),
                  ('d_q4min', 1310, [1310,1966,1969,1978,1997,2036,2089,3493], 5240),
                  ('d_q6', 19, [19,30,31], 106),
                  ('d_conc_q4', 80, [80,121,124,133], 320)]

data = json.load(open(os.path.join(HERE, 'certs_data.json')))
for name, m, gens, c in witness_specs:
    r = verify(m, gens, c)
    d = data[name]
    assert (d['m'], d['c'], d['q'], d['rho']) == (m, c, r['q'], r['rho']), name
    assert d['p'] == [r['p'][j] for j in range(1, r['q'])], name
    assert d['pq'] == r['p_q'] and d['dq'] == r['d_q'] and d['Lcard'] == r['L'], name
    assert d['W0'] == r['W0'] and d['W'] == r['W'], name
    assert d['L'] == sorted(x for x in range(c) if x >= r['w'][x % m])
    assert d['A'] == sorted(r['w'])
    assert d['P'] == sorted(r['P_below'] + r['P_top'])
    print(f"witness {name}: m={m} c={c} q={r['q']} rho={r['rho']} "
          f"profile={tuple(d['p'])} pq={d['pq']} dq={d['dq']} |L|={d['Lcard']} "
          f"W0={d['W0']} W={d['W']}")

# family closed forms
for b in range(2, 6):
    r = verify(family_m(b), [family_m(b)] + [2*family_m(b)+family_m(b)//2+4**(t-1) for t in range(1,b+1)], 7*family_m(b))
    assert r['W0'] == -comb(b+1, 3), b
    assert r['p'][1] == 1 and r['p'][2] == b
    assert all(r['p'][j] == 0 for j in range(3, 7))

# ---- 2. Lemma 1.1 bit predicate equivalence ----
def bit_pred(a,b,c,q,sp):
    eta = a+b-c-q
    if eta not in (-1,0,1): return False
    def dl(v): return (0,) if v == q-1 else (0,1)
    for da in dl(a):
        dbs = (da,) if sp and da in dl(b) else (dl(b) if not sp else ())
        for db in dbs:
            for dc in dl(c):
                for eps in (0,1):
                    if eta != eps + dc - da - db: continue
                    if eps == 0 and da+db >= 1 and dc != 1: continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0: continue
                    return True
    return False

def simpl_pred(a,b,c,q):
    s0 = a+b-q
    return c >= 0 and c in (s0-1,s0,s0+1) and not (c == s0+1 and (a > q-2 or b > q-2))

bad = 0; cases = 0
for q in range(2, 31):
    for a in range(q):
        for b in range(a, q):
            for c in range(q):
                cases += 1
                if bit_pred(a,b,c,q,False) != simpl_pred(a,b,c,q): bad += 1
                if a == b and bit_pred(a,b,c,q,True) != simpl_pred(a,b,c,q): bad += 1
assert bad == 0
print(f"Lemma 1.1 equivalence: {cases} tuples q=2..30, 0 mismatches")

# ---- 3. R1 forced pairs / cross residue ----
sols = [(x,y) for x in range(1,20) for y in range(1,20) if x != y
        and (2*x % 20 in (0,y)) and (2*y % 20 in (0,x))]
assert sols == [(5,10),(10,5),(10,15),(15,10)], sols
for x,y in sols:
    r = (x+y) % 20
    assert r != 0 and r != x and r != y
print("R1 forced pairs:", sols, "cross residues distinct")

# ---- 4. F1/F2 floor bounds ----
for q in range(26, 5000):
    assert 20*(q+22) < 13*(2*q+22), q
    assert 21*(q+25) < 14*(2*q+25), q
print("F1/F2 floor bounds hold for 26 <= q < 5000 (and algebraically for all q>=26)")

# ---- 5. exceptional rows (2.7) ----
sys.path.insert(0, os.path.join(REPO, 'research/completion-pq-gapj'))
from fast_b3 import b3_counts, partitions
rows = [((11,10,2,2,1,1,1,1,1),12,20), ((6,6,6,6,6),13,20),
        ((6,6,6,6,6),13,21), ((7,6,6,6,6),13,21)]
expected = [(5,15,-30),(0,15,-2),(0,15,-15),(0,15,-9)]
for (lam,q,m),(ePpos,ePany,emarg) in zip(rows, expected):
    Ppos, Pany = b3_counts(lam, q)
    h = len(lam); Delta = sum(lam)
    B3 = min(Pany, Ppos + m - 1 - h)
    margin = m*Delta - B3*(q+Delta)
    assert (Ppos, Pany, margin) == (ePpos, ePany, emarg), (lam,q,m,Ppos,Pany,margin)
print("exceptional rows (2.7): Ppos,Pany,margins =", expected)

# verify the whole exceptional partition search q=12..18 C in [q,18] reproduces exactly 4 negative rows
def critical_margins(q, Delta, lam):
    h = len(lam); Ppos, Pany = b3_counts(lam, q)
    ms = {max(20,h+1), max(20,h+1,Pany-Ppos+h+1)}
    out=[]
    for m in sorted(ms):
        B3 = min(Pany, Ppos+m-1-h)
        out.append((m, m*Delta-B3*(q+Delta), B3, Ppos, Pany, h))
    return out
neg=[]
for q in range(12,19):
    for C in range(q,19):
        Delta=q+C
        for lam in partitions(Delta,q-1):
            for m,margin,B3,Ppos,Pany,h in critical_margins(q,Delta,lam):
                if margin<0: neg.append((q,C,m,lam,margin))
assert [(x[0],x[1],x[2],x[3]) for x in sorted(neg)] == [
    (12,18,20,(11,10,2,2,1,1,1,1,1)),
    (13,17,20,(6,6,6,6,6)),
    (13,17,21,(6,6,6,6,6)),
    (13,18,21,(7,6,6,6,6))]
print("partition enumeration q=12..18, C=q..18: exactly 4 negative rows (2.7)")

# ---- 6. B_7 values and margins ----
def B(q,n): return min((q-k)*(n*n - comb(n+k-1,k)) for k in range(1,q+1))
b7 = [B(7,n) for n in range(1,9)]
assert b7 == [0,-4,-24,-80,-202,-432,-875,-1652], b7
assert -1 >= b7[2] and -4 >= b7[3] and -10 >= b7[4] and -20 >= b7[5]
print("B_7(1..8) =", b7, "; support12 W0 margins nonnegative")

print("ALL PYTHON EXACT CHECKS PASSED")
