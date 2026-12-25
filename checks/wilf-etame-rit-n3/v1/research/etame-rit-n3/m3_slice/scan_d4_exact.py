#!/usr/bin/env python3
"""Exact scan of all 3-variable downsets of max degree <=4 (s=3).

Computes exact RIT margin for s=3 shapes:
 * greedy matching gives a certified lower bound on vm;
 * whenever greedy does not certify margin >=0, exact maximum-weight matching
   (networkx, integer weights) is computed;
 * all negative-margin (wild) canonical shapes are written to wild_d4_canon.txt.
All arithmetic is integer; networkx matching uses integer weights.
"""
import itertools, sys, time
from collections import Counter
import networkx as nx
from boxgen import all_divsets_degree
from ritlib import vm_exact, greedy_vm

MONS = [t for t in itertools.product(range(5), repeat=3) if sum(t) <= 4 and any(t)]
def decomps_of(w):
    dw = sum(w); out = []
    for u in MONS:
        if sum(u) > dw: continue
        v = (w[0]-u[0], w[1]-u[1], w[2]-u[2])
        if min(v) < 0 or not any(v): continue
        if u > v: continue
        out.append((u, v))
    return out
DEC = {w: decomps_of(w) for w in MONS if sum(w) >= 2}

def invariants_fast(X):
    Xs = set(X)
    s = sum(1 for i in range(3) if tuple(1 if j==i else 0 for j in range(3)) in Xs)
    m = len(Xs); D = m-1-s
    loops=set(); E=set(); V=set()
    for w in Xs:
        if sum(w) < 2: continue
        for u, v in DEC[w]:
            V.add(u); V.add(v)
            if u == v: loops.add(u)
            else: E.add((u, v))
    Xl = sorted(Xs)
    corners = [u for u in Xl if any(u) and not any(u != v and all(u[i] <= v[i] for i in range(3)) for v in Xl)]
    assert len(V) == m-1-len(corners)
    return m, s, D, V, E, loops, corners

def canon(X):
    X = tuple(sorted(X)); best = None
    for p in itertools.permutations(range(3)):
        Y = tuple(sorted(tuple(u[p[i]] for i in range(3)) for u in X))
        if best is None or Y < best: best = Y
    return best

def main(outfile='wild_d4_canon.txt'):
    t0 = time.time()
    L = all_divsets_degree(3, 4)
    assert len(L) == 161421
    ct = Counter(); seen = {}; wild_labeled = 0; exact_calls = 0
    for X in L:
        m, s, D, V, E, loops, corners = invariants_fast(X)
        ct[('s', s)] += 1
        if s != 3: continue
        g = greedy_vm(V, E, loops)
        if 2*g >= D:
            vm = g
        else:
            exact_calls += 1
            vm = vm_exact(V, E, loops)
        if 2*vm < D:
            wild_labeled += 1
            c = canon(X)
            if c not in seen:
                seen[c] = (m, D, len(corners), len(V), vm)
    print('total', len(L), 's counts', {k[1]:v for k,v in ct.items() if k[0]=='s'})
    print('s=3 labeled wild', wild_labeled, 'canonical wild', len(seen), 'exact calls', exact_calls,
          'time %.1f' % (time.time()-t0))
    with open(outfile, 'w') as f:
        for X in sorted(seen, key=lambda z: (seen[z][0], z)):
            m, D, nc, nV, vm = seen[X]
            f.write(f"{m} {D} {nc} {nV} {vm} {len(X)} " +
                    ' '.join(f"{u[0]},{u[1]},{u[2]}" for u in X) + '\n')
    return wild_labeled, len(seen)

if __name__ == '__main__':
    out = sys.argv[1] if len(sys.argv) > 1 else 'wild_d4_canon.txt'
    main(out)
