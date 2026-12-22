#!/usr/bin/env python3
"""
Independent audit (member m6, swarm smxym6ggh) of d2/m7 sparse-layer classifier,
transient scan, DP input/output for a given t (27,28,29).

Fresh code: uses m6/audit_t27_shapes.py value-level analysis and its own
stabilized_pairs implementation. Exact Python integers only.
Usage: python3 audit_d2.py [D2_DIR] [t...]
"""
import os, sys, re, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import audit_t27_shapes as A

D2 = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.join(HERE, '..', 'm7')
TS = [int(x) for x in sys.argv[2:]] if len(sys.argv) > 2 else [27]

def A1kill_of(t):
    for A1 in range(2, 10000):
        # floor(9 + 2(t+5)/(A1-1)) <= 13
        num = 2 * (t + 5)
        den = A1 - 1
        if (9 * den + num) // den <= 13:
            return A1
    raise AssertionError

def parse_ce(path, t):
    S = {}
    for lineno, line in enumerate(open(path), 1):
        line = line.strip()
        if not line:
            continue
        kv = dict(x.split('=') for x in line.split())
        A1 = int(kv['A1']); A2 = int(kv['A2'])
        rest = tuple(int(x) for x in kv['rest'].split(',')) if kv['rest'] else ()
        h = int(kv['h']); pa = int(kv['Pany']); pp = int(kv['Ppos'])
        msat = int(kv['msat']); coef = int(kv['coef']); const = int(kv['const'])
        q0 = int(kv['q0'])
        key = (A1, A2, rest)
        assert key not in S, ('duplicate', key)
        S[key] = (h, pa, pp, msat, coef, const, q0)
    return S

def check_ce(t, S):
    A1kill = A1kill_of(t)
    A1max = A1kill - 1
    # Check every row independently from scratch
    for key, (h, pa, pp, msat, coef, const, q0) in S.items():
        A1, A2, rest = key
        assert 1 <= A1 <= A1max, (key,)
        assert A1 <= A2 <= 2 * A1 + 2, (key,)
        # rest must be a non-increasing positive partition of R=t+A1+A2
        R = t + A1 + A2
        assert sum(rest) == R and all(x > 0 for x in rest), (key, R)
        assert list(rest) == sorted(rest, reverse=True), (key,)
        qref = 1000
        info = A.analyse_partition(qref, (A1, A2), rest)
        hh = info['h']; paa = info['Pany']; ppp = info['Ppos']
        assert (hh, paa, ppp) == (h, pa, pp), (key, (hh, paa, ppp), (h, pa, pp))
        msat0 = h + 1 + pa - pp
        assert msat0 == msat, (key, msat0, msat)
        M = max(rest) if rest else 0
        q00 = max(41, 2 * M + 2)
        assert q00 == q0, (key, q00, q0)
        if msat <= 20:
            c0 = 40 - 3 * pa
            d0 = (20 - pa) * t
        else:
            c0 = 2 * (h + 1 - pp) - pa
            d0 = (h + 1 - pp) * t
        assert (c0, d0) == (coef, const), (key, (c0, d0), (coef, const))
        if coef < 0:
            surv = True
        elif coef == 0:
            surv = (const < 0)
        else:
            surv = (coef * q0 + const < 0)
        assert surv, ('non-survivor row', key)
        # pair counts stabilize at q_stab and qref
        Rmax = t + 3 * A1kill - 1
        Amax = 2 * A1kill
        q_stab = 2 * Amax + Rmax + 2
        assert q_stab == t + 7 * A1kill + 1
        pc_stab = A.analyse_partition(q_stab, (A1, A2), rest)
        assert (pc_stab['h'], pc_stab['Pany'], pc_stab['Ppos']) == (h, pa, pp), \
            ('unstable pair counts', key, q_stab, (pc_stab['h'], pc_stab['Pany'], pc_stab['Ppos']), (h, pa, pp))
    return A1kill

def stabilized_pairs(S, t, mmax=200):
    out = set()
    for key, (h, pa, pp, *_rest) in S.items():
        for m in range(max(20, h + 1), mmax):
            if m % 3:
                continue
            B3 = min(pa, pp + m - 1 - h)
            if B3 <= 0:
                continue
            lhs = 3 * B3 - 2 * m
            rhs = t * (m - B3)
            if lhs > 0:
                ok = True
            elif lhs == 0:
                ok = (rhs < 0)
            else:
                ok = (-rhs >= 1) and ((-rhs - 1) // (-lhs) >= 41)
            if ok:
                out.add((key, m))
    return out

def check_dp_input(t, S, stab):
    path = os.path.join(D2, f'dp_input_t{t}.txt')
    lines = []
    for line in open(path):
        line = line.strip()
        if not line:
            continue
        toks = line.split()
        m = int(toks[0]); A1 = int(toks[1]); A2 = int(toks[2])
        rest = tuple(int(x) for x in toks[3].split(',')) if toks[3] != '-' else ()
        lines.append((m, (A1, A2, rest)))
    expected = sorted(stab, key=lambda x: (x[0][0], x[0][1], x[0][2], x[1]))
    expected_mk = [(m, key) for (key, m) in expected]
    assert len(lines) == len(expected_mk), (len(lines), len(expected_mk))
    assert lines == expected_mk, 'dp_input mismatch'
    return len(lines)

def check_scan(t, S, stab, max_rows=None):
    path = os.path.join(D2, f'fast_scan_t{t}.out')
    A1kill = A1kill_of(t)
    A1max = A1kill - 1
    Rmax = t + 3 * A1kill - 1
    Amax = 2 * A1kill
    q_stab = 2 * Amax + Rmax + 2
    shapes = set()
    pairs = set()
    badpc = 0
    badallowed = 0
    nrows = 0
    qset = set()
    with open(path) as fh:
        for line in fh:
            if max_rows and nrows >= max_rows:
                break
            nrows += 1
            kv = dict(x.split('=') for x in line.split())
            q = int(kv['q'])
            qset.add(q)
            A1 = int(kv['A1']); A2 = int(kv['A2'])
            rest = tuple(int(x) for x in kv['rest'].split(',')) if kv['rest'] else ()
            key = (A1, A2, rest)
            h = int(kv['h']); pa = int(kv['Pany']); pp = int(kv['Ppos'])
            a3 = tuple(int(x) for x in kv['allowed3'].split(',')) if kv['allowed3'] else ()
            shapes.add(key)
            if key not in S:
                badpc += 1
                continue
            if (h, pa, pp) != S[key][:3]:
                badpc += 1
            for m in a3:
                pairs.add((key, m))
                if (key, m) not in stab:
                    badallowed += 1
    return dict(rows=nrows, active_shapes=len(shapes), extra_shapes=len(shapes - set(S)),
                badpc=badpc, pairs=len(pairs), pair_extra=len(pairs - stab),
                badallowed=badallowed, qmin=min(qset), qmax=max(qset),
                q_stab=q_stab)

def check_dp_out(t, S, stab):
    path = os.path.join(D2, f'dp_t{t}.out')
    if not os.path.exists(path):
        return None
    rows = []
    for line in open(path):
        line = line.strip()
        if not line:
            continue
        kv = dict(x.split('=') for x in line.split() if '=' in x)
        m = int(kv['m']); A1 = int(kv['A1']); A2 = int(kv['A2'])
        rest = tuple(int(x) for x in kv['rest'].split(',')) if kv['rest'] else ()
        d = int(kv['maxD']); Dcrit = int(kv['Dcrit'])
        rows.append((m, (A1, A2, rest), d, Dcrit))
    expected = sorted(stab, key=lambda x: (x[0][0], x[0][1], x[0][2], x[1]))
    assert len(rows) == len(expected), (len(rows), len(expected))
    bad = 0
    worst = None
    for row, exp in zip(rows, expected):
        m = row[0]; key = row[1]
        assert (m, key) == (exp[1], exp[0]), (row, exp)
        Dcrit = 2 * m // 3 + 1
        assert row[3] == Dcrit, (row, Dcrit)
        if row[2] > 2 * m // 3:
            bad += 1
        gap = row[2] - Dcrit
        if worst is None or gap > worst[0]:
            worst = (gap, m, key, row[2], Dcrit)
    return dict(rows=len(rows), bad=bad, worst=worst)


def check_dh(t, S):
    jp = os.path.join(D2, f'dh_jobs_t{t}.txt')
    if not os.path.exists(jp):
        return None
    jobs = []
    for line in open(jp):
        line = line.strip()
        if not line:
            continue
        toks = line.split()
        m = int(toks[0]); A1 = int(toks[1]); A2 = int(toks[2])
        mu = tuple(int(x) for x in toks[3].split(',')) if toks[3] != '-' else ()
        jobs.append((m, A1, A2, mu))
    op = os.path.join(D2, f'dh_dp_t{t}.out')
    assert os.path.exists(op), op
    rows = []
    for line in open(op):
        line = line.strip()
        if not line:
            continue
        kv = dict(x.split('=') for x in line.split() if '=' in x)
        rows.append((int(kv['m']), int(kv['A1']), int(kv['A2']),
                     tuple(int(x) for x in kv['mu'].split(',')) if kv['mu'] else (),
                     int(kv['maxD']), int(kv['Dcrit'])))
    assert len(rows) == len(jobs), (len(rows), len(jobs))
    bad = 0; worst = None; struct_ok = True
    for (m, A1, A2, mu, d, Dcrit), (mj, A1j, A2j, muj) in zip(rows, jobs):
        assert (m, A1, A2, mu) == (mj, A1j, A2j, muj), ((m,A1,A2,mu),(mj,A1j,A2j,muj))
        h = len(mu) + 2
        assert m % 3 == 0 and m >= max(20, h + 1), (m, h)
        assert sum(mu) == t + A1 + A2 and A2 >= 2 * A1 + 3, (m, A1, A2, mu)
        M = max(mu) if mu else 0
        q0 = max(41, 2 * M + 2)
        assert q0 - A1 - A2 - 1 > M and q0 - 2 * A1 - 1 > M and q0 - A2 > M, (m,A1,A2,mu)
        assert Dcrit == 2 * m // 3 + 1, (m, Dcrit)
        if d > 2 * m // 3:
            bad += 1
        gap = d - Dcrit
        if worst is None or gap > worst[0]:
            worst = (gap, m, A1, A2, mu, d, Dcrit)
    return dict(jobs=len(jobs), bad=bad, worst=worst)

def main():
    for t in TS:
        t0 = time.time()
        S = parse_ce(os.path.join(D2, f'ce_t{t}.out'), t)
        A1kill = check_ce(t, S)
        stab = stabilized_pairs(S, t)
        print(f"t={t}: classifier rows={len(S)} all independently verified; A1kill={A1kill}; "
              f"stabilized_pairs={len(stab)} ({time.time()-t0:.1f}s)")
        n = check_dp_input(t, S, stab)
        print(f"  dp_input_t{t}.txt: {n} pairs match independent stabilized set")
        # scan check optional: env AUDIT_SCAN=1
        if os.environ.get('AUDIT_SCAN'):
            ts = time.time()
            res = check_scan(t, S, stab)
            print(f"  fast_scan_t{t}: {res} ({time.time()-ts:.1f}s)")
            assert res['extra_shapes'] == 0 and res['badpc'] == 0 and res['pair_extra'] == 0 and res['badallowed'] == 0
            assert res['qmin'] == 41 and res['qmax'] == res['q_stab'] - 1
        do = check_dp_out(t, S, stab)
        if do is not None:
            print(f"  dp_t{t}.out: {do}")
            assert do['bad'] == 0
        dh = check_dh(t, S)
        if dh is not None:
            print(f"  dh_jobs/dh_dp_t{t}: {dh}")
            assert dh['bad'] == 0

if __name__ == '__main__':
    main()
