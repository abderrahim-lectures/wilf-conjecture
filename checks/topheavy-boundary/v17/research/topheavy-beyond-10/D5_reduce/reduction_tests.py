#!/usr/bin/env python3
"""Exact negative/structural reduction tests for cell (5,38) (direction D5-reduce).

Checks with Python integers / SHA-256 only:
  * all 30,425 width-feasible rows have distinct search_v7 keys (no hidden
    duplicate row that a dedupe could remove);
  * rho-monotonicity of per-row search node counts within equal base
    parameters (alpha,p,aq,pq,m) FAILS: exact counterexamples are printed
    (so no monotone-in-rho dominance rule can discard residual rho-runs);
  * prints the exact group statistics.
Reads the canonical row file and the completed canonical per-row output.
Exit 0 prints D5_REDUCTION_TESTS_PASSED.
"""
import hashlib, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
CELL = os.path.join(REPO, 'research', 'topheavy-beyond-9', 'D5_q5_L38', 'cells', 'q5_L38')
ROWS = os.path.join(CELL, 'width_feasible_q5_L38.txt')
CANON = os.path.join(CELL, 'search_v7_canonical.txt')


def main():
    rows = [tuple(map(int, l.split())) for l in open(ROWS) if l.strip()]
    assert len(rows) == 30425
    keys = set()
    for t in rows:
        k = (t[13], t[15], t[1], t[2], t[3], t[4], t[5], t[6], t[7], t[11], t[12])
        assert k not in keys
        keys.add(k)
    assert len(keys) == 30425
    nodes = {}
    for l in open(CANON):
        a = l.split()
        assert len(a) == 5
        idx, n, leaves, valid, found = map(int, a)
        assert leaves == 0 and valid == 0 and found == 0
        nodes[idx] = n
    assert len(nodes) == 30425 and sorted(nodes) == list(range(30425))

    from collections import defaultdict
    groups = defaultdict(list)
    for i, t in enumerate(rows):
        base = (tuple(t[1:5]), tuple(t[5:8]), t[11], t[12], t[13])
        groups[base].append((t[15], i, nodes[i]))
    total_groups = len(groups)
    nonmono = []
    monotone_inc = monotone_dec = 0
    for base in sorted(groups):
        v = sorted(groups[base])
        seq = [x[2] for x in v]
        if all(seq[j] <= seq[j + 1] for j in range(len(seq) - 1)):
            monotone_inc += 1
        elif all(seq[j] >= seq[j + 1] for j in range(len(seq) - 1)):
            monotone_dec += 1
        else:
            if len(nonmono) < 5:
                nonmono.append((base, v, seq))
    n_nonmono = total_groups - monotone_inc - monotone_dec
    print(f'TESTS distinct_search_keys=30425/30425 dup_drops=0')
    print(f'TESTS rho_groups={total_groups} increasing={monotone_inc} decreasing={monotone_dec} nonmonotone={n_nonmono}')
    assert n_nonmono > 0
    for gi, (base, v, seq) in enumerate(nonmono):
        print(f'TESTS nonmonotone_group_{gi} nrows={len(v)} alpha={base[0]} p={base[1]} aq={base[2]} pq={base[3]} m={base[4]}')
        print('TESTS   rho=' + ','.join(str(x[0]) for x in v))
        print('TESTS   nodes=' + ','.join(str(x) for x in seq))
    # Explicit first local descent certificate.
    base, v, seq = nonmono[0]
    desc = [(v[j][0], v[j][2], v[j + 1][0], v[j + 1][2]) for j in range(len(seq) - 1)
            if seq[j] > seq[j + 1]]
    assert desc
    r1, n1, r2, n2 = desc[0]
    print(f'TESTS local_descent rho={r1}->{r2} nodes={n1}->{n2} (decrease {n1 - n2})')
    assert r1 < r2 and n1 > n2
    print('D5_REDUCTION_TESTS_PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())
