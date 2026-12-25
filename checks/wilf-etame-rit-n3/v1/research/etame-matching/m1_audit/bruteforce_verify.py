#!/usr/bin/env python3
"""From-scratch exhaustive verification on small (m,q) boxes, no pruning in the
Kunz-vector enumeration, direct numerical-semigroup definitions for all
invariants (Apéry set, conductor/depth, X cap D via S*+S*, minimal generators P,
direct loopy-graph maximum covered vertices).  Compares against both the original
C++ enumerator and the independent audit C++ enumerator.  Integer arithmetic only.
"""
import itertools, subprocess, os, re, json, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ORIG = os.path.join(HERE, 'tame_orig')
AUD  = os.path.join(HERE, 'audit_kunz')

def vm_bruteforce(V, edges, loops):
    """Direct recursion over all matchings (edges are unordered pairs u<=v on local ids)."""
    from functools import lru_cache
    # adjacency of true edges, loop flags
    adj = [0] * V
    loopmask = 0
    lset = set(loops)
    for u in range(V):
        if u in lset:
            loopmask |= 1 << u
    for u, v in edges:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    full = (1 << V) - 1
    @lru_cache(None)
    def go(mask):
        if mask == 0:
            return 0
        i = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << i)
        best = go(rest)  # i unmatched
        if loopmask >> i & 1:
            best = max(best, 1 + go(rest))
        cand = adj[i] & rest
        while cand:
            b = cand & -cand
            j = b.bit_length() - 1
            cand ^= b
            best = max(best, 2 + go(rest & ~(1 << j)))
        return best
    return go(full)

def analyze_kunz(m, k):
    """k is tuple/list k_1..k_{m-1}; returns None if not a valid Kunz vector.
    Otherwise returns dict with w, depth, rho, c, e, D, vm, margin, plus direct checks."""
    w = [0] + [i + m * k[i - 1] for i in range(1, m)]
    # direct Apéry closure on values
    for i in range(1, m):
        for j in range(1, m):
            if w[i] + w[j] < w[(i + j) % m]:
                return None
    # nonzero Apéry elements are distinct residues, >=m
    assert all(w[i] >= m and w[i] % m == i for i in range(1, m))
    maxW = max(w)
    c = maxW - m + 1
    qd = (c + m - 1) // m
    mx = max(k)
    assert qd == mx, (m, k, w, c, qd, mx)
    rho = qd * m - c
    assert (k[m - 2] == mx) == (rho == 0)
    # membership x in S for 0 <= x <= maxW (and beyond via formula)
    def inS(x):
        return x >= 0 and x >= w[x % m]
    # conductor check: c-1 not in S, all >=c <= maxW+m in S
    assert not inS(c - 1)
    for x in range(c, maxW + m + 1):
        assert inS(x)
    X = w[1:]
    # direct definition X cap D: w_r = a+b with a,b in S* positive
    Dd = 0
    dec_vals = set()
    for r in range(1, m):
        wr = w[r]
        found = False
        for a in range(1, wr):
            if inS(a) and inS(wr - a):
                found = True
                break
        if found:
            Dd += 1
            dec_vals.add(wr)
    # Apéry-sum computation of D and graph
    dec = [False] * m
    edges_idx = set()
    V_idx = set()
    loops_idx = set()
    for i in range(1, m):
        for j in range(i, m):
            s = w[i] + w[j]
            if s <= maxW:
                r = s % m
                if r != 0 and w[r] == s:
                    dec[r] = True
                    edges_idx.add((i, j))
                    V_idx.add(i); V_idx.add(j)
                    if i == j:
                        loops_idx.add(i)
    D = sum(dec[1:])
    assert D == Dd, (m, k, D, Dd)
    assert {w[r] for r in range(1, m) if dec[r]} == dec_vals
    # direct minimal generators from S*
    # P = {s in 1..maxW : s in S and not sum of two positive S elements}
    P = []
    for s in range(1, maxW + 1):
        if not inS(s):
            continue
        is_sum = False
        for a in range(1, s):
            if inS(a) and inS(s - a):
                is_sum = True
                break
        if not is_sum:
            P.append(s)
    assert m == min(P)
    e = len(P)
    P_pred = [m] + [w[i] for i in range(1, m) if not dec[i]]
    assert sorted(P) == sorted(P_pred), (m, k, P, P_pred)
    assert e == m - D
    # graph with local vertex numbering
    Vlist = sorted(V_idx)
    vid = {v: idx for idx, v in enumerate(Vlist)}
    elocal = [(vid[i], vid[j]) for (i, j) in edges_idx if i != j]
    llocal = {vid[i] for i in loops_idx}
    vm = vm_bruteforce(len(Vlist), elocal, llocal)
    margin = e * vm - 2 * D
    return dict(m=m, k=list(k), w=w, depth=qd, rho=rho, c=c, e=e, D=D, vm=vm,
                margin=margin, P=P, V=len(Vlist), E=len(edges_idx), loops=len(loops_idx))

def parse_cpp(line, prefix):
    d = {}
    for key in ['total', 'bad', 'eq']:
        d[key] = int(re.search(r'\b' + key + r' (\d+)', line).group(1))
    if prefix == 'DONE':
        d['margin'] = int(re.search(r'best_marg (-?\d+)', line).group(1))
    else:
        d['margin'] = int(re.search(r'min_marg (-?\d+)', line).group(1))
    return d

def run_cell(m, q, mode):
    # enumerate ALL Kunz vectors in [1,q]^{m-1}, no pruning
    total = bad = eq = 0
    min_marg = None
    eqtypes = {}
    bad_examples = []
    # cache analysis per vector
    for k in itertools.product(range(1, q + 1), repeat=m - 1):
        if max(k) != q:
            continue
        a = analyze_kunz(m, k)
        if a is None:
            continue
        qd = a['depth']; rho = a['rho']
        if mode == 1 and rho != 0:
            continue
        # mode 0: all valid with max k == q (already)
        total += 1
        marg = a['margin']
        if marg < 0:
            bad += 1
            if len(bad_examples) < 3:
                bad_examples.append(a)
        if marg == 0:
            eq += 1
            key = (a['e'], a['D'], a['vm'])
            eqtypes[key] = eqtypes.get(key, 0) + 1
        if min_marg is None or marg < min_marg:
            min_marg = marg
    return dict(total=total, bad=bad, eq=eq, min_marg=min_marg, eqtypes=eqtypes,
                bad_examples=bad_examples)

def main():
    # Small boxes: exhaustive no-pruning controls.
    grid = []
    for m in range(3, 8):
        for q in range(2, 5):
            grid.append((m, q))
    for m in range(3, 6):
        grid.append((m, 5))
    for m in range(3, 5):
        grid.append((m, 6))
    # boundary checks m=2 and q=1
    for q in range(1, 7):
        grid.append((2, q))
    for m in range(3, 9):
        grid.append((m, 1))
    results = []
    for (m, q) in sorted(set(grid)):
        # q=1 semantics: general depth 1 / special rho=0 coincide (all k_i=1)
        modes = [0, 1] if q >= 1 else [0]
        for mode in modes:
            # For q=1, k=(1,...,1) is valid for all m; both modes count it.
            b = run_cell(m, q, mode)
            o = parse_cpp([l for l in subprocess.check_output([ORIG, str(m), str(q), str(mode)], text=True).splitlines() if l.startswith('DONE')][-1], 'DONE')
            a = parse_cpp([l for l in subprocess.check_output([AUD, str(m), str(q), str(mode)], text=True).splitlines() if l.startswith('AUDIT')][-1], 'AUDIT')
            assert (b['total'], b['bad'], b['eq'], b['min_marg']) == (o['total'], o['bad'], o['eq'], o['margin']), (m, q, mode, b, o)
            assert (b['total'], b['bad'], b['eq'], b['min_marg']) == (a['total'], a['bad'], a['eq'], a['margin']), (m, q, mode, b, a)
            results.append(dict(m=m, q=q, mode=mode, total=b['total'], bad=b['bad'], eq=b['eq'],
                                min_marg=b['min_marg'], eqtypes={f'{e},{D},{vm}': c for (e,D,vm), c in b['eqtypes'].items()}))
    print(f'BRUTEFORCE_CELLS {len(results)} all matched original and audit')
    # summarize total vectors checked
    print('TOTAL_VECTORS_CHECKED', sum(r['total'] for r in results))
    print('BAD_TOTAL', sum(r['bad'] for r in results))
    print('MIN_MARGIN_GLOBAL', min(r['min_marg'] for r in results))
    # nontrivial eq examples (D>0) in small grid
    ex = [(r['m'], r['q'], r['mode'], k, c) for r in results for k, c in r['eqtypes'].items() if not k.startswith(tuple(str(m)+',0,0' for m in range(1,20)))]
    # Actually filter D=0 properly
    ex = []
    for r in results:
        for k, c in r['eqtypes'].items():
            e, D, vm = map(int, k.split(','))
            if D > 0:
                ex.append((r['m'], r['q'], r['mode'], k, c))
    print('NONTRIVIAL_EQ_TYPES_SMALL', ex)
    json.dump(results, open(os.path.join(HERE, 'bruteforce_results.json'), 'w'), indent=1)
    print('BRUTEFORCE_OK')

if __name__ == '__main__':
    main()
