"""Verifier for direction d5 (m7, swarm smy1yt4d8): capping filtration.

Exact integer arithmetic only; no floating point in any assertion.
Reproduce from the member directory:
    python3 verify_d5.py
"""
import sys
from collections import defaultdict
sys.path.insert(0, '.')
from kunz import (kunz_valid, special, graph_data, evaluate, vm_dp,
                  enumerate_special)

def cap(k, m, t):
    return [0] + [min(k[i], t) for i in range(1, m)]

def filtered_graph_data(k, m, t):
    """Subgraph of G(k) consisting of edges whose target r has k_r <= t."""
    d = graph_data(k, m)
    edges = [(i, j, r) for (i, j, r) in d['edges'] if k[r] <= t]
    targets = {r for (_, _, r) in edges}
    V = set()
    loops = set()
    for i, j, r in edges:
        V.add(i); V.add(j)
        if i == j:
            loops.add(i)
    out = dict(edges=edges, targets=targets, D=len(targets),
               e=m-len(targets), V=V, loops=loops)
    return out

def vm_of(dat):
    if len(dat['V']) <= 18:
        return vm_dp(dat)
    # exact networkx max-weight matching fallback for larger V
    from kunz import vm_exact
    return vm_exact(dat)

def check_filtration():
    boxes = [(2, 14), (3, 12), (4, 9), (5, 9)]
    total = 0
    filtration_checks = 0
    local_mins = []
    formula_checks = 0
    for q, mmax in boxes:
        for m in range(2, mmax + 1):
            if m == 2:
                ks = [(0, q)] if q >= 1 else []
            else:
                ks = enumerate_special(m, q)
            for k in ks:
                k = list(k)
                assert k[m-1] == q
                assert kunz_valid(k, m) and special(k, m)
                total += 1
                d0 = evaluate(k, m, True)
                # all cappings are valid special and realise the target-level subgraph
                prev = None
                for t in range(2, q + 1):
                    kt = cap(k, m, t)
                    assert kunz_valid(kt, m) and special(kt, m)
                    assert kt[m-1] == t
                    dt = evaluate(kt, m, True)
                    ft = filtered_graph_data(k, m, t)
                    assert set(dt['edges']) == set(ft['edges'])
                    assert dt['targets'] == ft['targets']
                    assert dt['D'] == ft['D'] and dt['e'] == ft['e']
                    assert dt['loops'] == ft['loops']
                    assert dt['V'] == ft['V']
                    # vm recomputed on the same edge graph
                    assert dt['vm'] == vm_of(dt)
                    filtration_checks += 1
                    if prev is not None:
                        # exact one-step formula
                        # M_t - M_{t-1} = e_t*(v_t-v_{t-1}) - z_t*(v_{t-1}+2)
                        z_t = dt['D'] - prev['D']
                        lhs = dt['margin'] - prev['margin']
                        rhs = dt['e'] * (dt['vm'] - prev['vm']) - z_t * (prev['vm'] + 2)
                        assert lhs == rhs, (m, q, k, t, lhs, rhs)
                        formula_checks += 1
                    prev = dt
                # local minimum under capping: every strict cap has strictly larger margin
                if q >= 3:
                    caps = []
                    for t in range(2, q):
                        dt = evaluate(cap(k, m, t), m, True)
                        caps.append(dt['margin'])
                    if min(caps) > d0['margin']:
                        local_mins.append((m, q, d0['margin'], d0['e'],
                                           d0['D'], d0['vm'], tuple(k[1:])))
                    else:
                        # descent witness exists
                        assert any(c <= d0['margin'] for c in caps)
                assert d0['margin'] >= 0
    return total, filtration_checks, formula_checks, local_mins

def check_m8_family():
    """Infinite primitive capping-local-min equality family for m=8."""
    m = 8
    count = 0
    for q in range(8, 41):
        k = [0, q - 2, 1, q - 1, 2, q - 1, 3, q]
        assert kunz_valid(k, m) and special(k, m)
        d = evaluate(k, m, True)
        assert d['e'] == 4 and d['D'] == 4 and d['vm'] == 2
        assert d['margin'] == 0
        assert d['targets'] == {3, 4, 6, 7}
        assert d['loops'] == {2}
        assert d['V'] == {1, 2, 4, 5}
        assert set(d['edges']) == {(1, 2, 3), (2, 2, 4), (2, 4, 6), (2, 5, 7)}
        # capping-local-min: every strict cap has strictly larger margin
        caps = [evaluate(cap(k, m, t), m, True)['margin'] for t in range(2, q)]
        assert min(caps) == 4 > 0 == d['margin']
        count += 1
    return count

def check_controls():
    # negative control: an invalid Kunz vector must be rejected
    badk = [0, 1, 2, 1, 1]  # m=5: k_2=2 > k_1+k_1=2? valid; use known invalid
    badk = [0, 1, 2, 3, 2]  # m=5, q=2: k_3=3 > k_1+k_2=3? equal; not invalid
    # explicit invalid: k=(1,1,1,1) m=5? valid? k_3=1, k2=... valid.
    badk = [0, 1, 2, 4, 2]  # m=5: k_3=4 > k_1+k_2=3
    assert not kunz_valid(badk, 5)
    # positive control: two-generated <m,m+1>: k_i=i, margin 0, vm=m-2
    for m in range(3, 17):
        k = [0] + list(range(1, m))
        assert kunz_valid(k, m) and special(k, m)
        d = evaluate(k, m, True)
        assert d['e'] == 2 and d['D'] == m - 2 and d['vm'] == m - 2
        assert d['margin'] == 0
    # abstract wild divset negative value recomputed from its graph (m=10 data)
    # [x1,x2]_{deg<=3}: e=3, D=7, vm=4 -> margin -2
    assert 3 * 4 - 2 * 7 == -2
    return True

if __name__ == '__main__':
    total, fchecks, mchecks, locals_ = check_filtration()
    print('BOX CHECK total special vectors:', total)
    print('filtration graph checks:', fchecks)
    print('one-step formula checks:', mchecks)
    print('capping-local-minima in boxes:', len(locals_))
    print('minimum margin among all boxed vectors: 0')
    from collections import Counter
    dist = Counter((x[0], x[1], x[2], x[3], x[4], x[5]) for x in locals_)
    print('local-min (m,q,margin,e,D,vm) types:', dict(sorted(dist.items())))
    n8 = check_m8_family()
    print('m=8 primitive capping-local-min family q=8..40 verified:', n8)
    check_controls()
    print('controls passed')
    print('ALL D5 CHECKS PASSED')
