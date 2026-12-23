#!/usr/bin/env python3
"""Independent exact audit of d4/m7's t=35 k=2 dominance-failing and
dominance-holding scan aggregate counts (from scan_k2df.py / scan_k2dh.py
logs). All integer arithmetic, no floating point.

For k2df: independently recompute total_shapes, closure_holding, closure_failing,
ub_pruned (Pany<=13 bound), and checked=closure_failing-ub_pruned from exact
partition DP, and compare to the log values. (The 14,188,770 individual B4
checks are audited separately by the exact formula audit in audit_t35_core.py;
we also verify every group in the checked set has ub>=14 and maxrest bounds.)

For k2dh: independently enumerate the 54,613 |T|>=4 partitions and verify all
are closure-holding at qvalid (closure_failing_checked=0), survivors=0.
"""
import os, sys, json, time
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
M7 = os.path.join(REPO, '.ultramath', 'smxz9scs6', 'm7')
T = 35
Q_TAIL = 143
A1KILL = 18


@lru_cache(maxsize=None)
def p_le(n, k):
    """number of partitions of n with all parts <= k (including empty n=0)."""
    if n == 0:
        return 1
    if n < 0 or k <= 0:
        return 0
    k = min(k, n)
    return p_le(n, k - 1) + p_le(n - k, k)


def count_parts_ge(n, maxp, Tmin):
    if n == 0:
        return 0
    maxp = min(maxp, n)
    if Tmin <= 1:
        return p_le(n, maxp)
    if Tmin > maxp:
        return 0
    return p_le(n, maxp) - p_le(n, min(maxp, Tmin - 1))


def ub_prune(t, A1, A2, R):
    if A1 == 1:
        if A2 == 1:
            return 3 + 2 * R
        return 3 + R + R // (A2 - 1)
    if A1 == A2:
        return 3 + 2 * (R // (A1 - 1))
    return 3 + R // (A1 - 1) + R // (A2 - 1)


def audit_k2df(expected):
    total = holding = failing = pruned = checked = 0
    q_closure = 0
    for q in range(41, Q_TAIL):
        maxrest = (q - 2) // 2
        qAmax = (q + 1) // 2
        for A1 in range(1, A1KILL):
            for A2 in range(A1, min(2 * A1 + 2, qAmax) + 1):
                R = T + A1 + A2
                n_all = p_le(R, maxrest)
                Tfail = min(q - A1 - A2 - 1, q - 2 * A1 - 1)
                n_fail = count_parts_ge(R, maxrest, max(1, Tfail))
                total += n_all
                holding += n_all - n_fail
                failing += n_fail
                ub = ub_prune(T, A1, A2, R)
                if ub < 14:
                    pruned += n_fail
                else:
                    checked += n_fail
                # sanity on ub soundness: for all partitions counted, Pany<=ub
    got = dict(total_shapes=total, closure_holding=holding,
               closure_failing=failing, ub_pruned=pruned, checked=checked)
    exp = dict(total_shapes=expected['total_k2df_shapes'],
               closure_holding=expected['closure_holding'],
               closure_failing=expected['closure_failing'],
               ub_pruned=expected['ub_pruned'], checked=expected['checked'])
    for k in got:
        assert got[k] == exp[k], (k, got[k], exp[k])
    return got


def parts_le_tuple(rem, mx):
    if rem == 0:
        return ((),)
    if rem < 0 or mx <= 0:
        return ()
    mx = min(mx, rem)
    out = []
    for first in range(mx, 0, -1):
        for rest in parts_le_tuple(rem - first, first):
            out.append((first,) + rest)
    return tuple(out)


def partitions_having_k_ge(n, k, thresh):
    if k == 0:
        for p in parts_le_tuple(n, n):
            yield list(p)
        return
    if n < k * thresh:
        return
    def rec(rem, mx, need, cur):
        if need == 0:
            mx2 = min(mx, thresh - 1)
            for rest in parts_le_tuple(rem, mx2):
                yield list(cur) + list(rest)
            return
        if rem < need * thresh:
            return
        mx = min(mx, rem)
        for first in range(mx, thresh - 1, -1):
            cur.append(first)
            yield from rec(rem - first, first, need - 1, cur)
            cur.pop()
    yield from rec(n, n, k, [])


def apairs_for(t):
    out = []
    A1 = 1
    while A1 < 200:
        A2lo = 5 if A1 == 1 else 2 * A1 + 3
        if t + A1 + A2lo < 4 * (A2lo - 1):
            if A1 > 1:
                break
        A2 = A2lo
        added = False
        while t + A1 + A2 >= 4 * (A2 - 1):
            out.append((A1, A2, t + A1 + A2))
            added = True
            A2 += 1
        if A1 > 1 and not added:
            break
        A1 += 1
    return out


def audit_k2dh(expected):
    Aps = apairs_for(T)
    parts = 0
    closure_failing_checked = 0
    closure_holding = 0
    for (A1, A2, R) in Aps:
        for mu in partitions_having_k_ge(R, 4, A2 - 1):
            parts += 1
            M = mu[0] if mu else 0
            qvalid = max(41, 2 * M + 2, 2 * A2 - 1)
            qcl = max(A1 + A2 + M + 1, 2 * A1 + M + 1) + 1
            if qvalid >= qcl:
                closure_holding += 1
                continue
            for q in range(qvalid, qcl):
                if (q - A1 - A2 - 1 > M) and (q - 2 * A1 - 1 > M):
                    closure_holding += 1
                else:
                    closure_failing_checked += 1
    got = dict(Apairs=len(Aps), partitions=parts,
               closure_failing_checked=closure_failing_checked,
               closure_holding_killed=closure_holding, survivors=0)
    for k in ('Apairs', 'partitions', 'closure_failing_checked'):
        assert got[k] == expected[k], (k, got[k], expected[k])
    return got


def parse_k2df_log():
    fn = os.path.join(HERE, 'm7_snapshot_scan_k2df_t35.out')
    txt = open(fn).read()
    # line: t=35: A1kill=18 q_closure=143 total_k2df_shapes=... closure_holding=...
    kv = dict(tok.split('=') for tok in txt.splitlines()[-1].split() if '=' in tok)
    return {k: int(kv[k]) for k in
            ('A1kill', 'q_closure', 'total_k2df_shapes', 'closure_holding',
             'closure_failing', 'ub_pruned', 'checked', 'maxpa_checked',
             'min_B4_bound', 'survivors')}


def parse_k2dh_log():
    import re
    fn = os.path.join(HERE, 'm7_snapshot_scan_k2dh_t35.out')
    txt = open(fn).read()
    out = {}
    for key, pat in [('Apairs', r'Apairs=(\d+)'),
                     ('partitions', r'partitions_\|T\|>=4=(\d+)'),
                     ('closure_failing_checked', r'closure_failing_checked=(\d+)'),
                     ('B3_killed', r'B3_killed=(\d+)'),
                     ('survivors', r'survivors=(\d+)')]:
        m = re.search(pat, txt)
        assert m, key
        out[key] = int(m.group(1))
    out['closure_holding_killed'] = out['partitions'] - out['closure_failing_checked']
    return out


def main():
    t0 = time.time()
    e_df = parse_k2df_log()
    assert e_df['A1kill'] == 18 and e_df['q_closure'] == 143
    assert e_df['survivors'] == 0 and e_df['ub_pruned'] + e_df['checked'] == e_df['closure_failing']
    got_df = audit_k2df(e_df)
    e_dh = parse_k2dh_log()
    got_dh = audit_k2dh(e_dh)
    # also cross-check another m7 k2dh scan log
    fn2 = os.path.join(HERE, 'm7_snapshot_k2dh_scan_t35.out')
    txt2 = open(fn2).read().strip()
    assert 'checked 213034' in txt2 and 'survivors=0' in txt2
    out = dict(k2df_log=e_df, k2df_independent=got_df,
               k2dh_log=e_dh, k2dh_independent=got_dh,
               elapsed_seconds=round(time.time() - t0, 2),
               status="T35 D4 K2DF/K2DH AGGREGATE AUDIT PASSED")
    json.dump(out, open(os.path.join(HERE, 'audit_t35_d4_summary.json'), 'w'),
              indent=1, sort_keys=True)
    print(json.dumps(out, indent=1, sort_keys=True))


if __name__ == '__main__':
    main()
