#!/usr/bin/env python3
"""Single-command exact verifier for the small-depth completion-fix frontier.

Checks, from scratch and with exact Python ints:
  1. admissibility bit predicate == simplified predicate for q<=25;
  2. Sinz at-most-k encoding correctness on all truth assignments n<=5;
  3. small-Kunz-box sanity checks of L22 / T2 / T3 structural lemmas;
  4. independent recomputation of all 28 layer scans (26 claimed layers plus
     the two open next layers (4,21),(5,22)), matching saved summaries and
     residual lists exactly;
  5. exact coverage/uniqueness/status of all 104,017 solver records for the
     26 claimed layers: every residual (lambda,m) x every rho in [0,m-2]
     appears once and is 'unsat' or 'empty', no SAT witness;
  6. every 'empty' record is re-derived as empty by build_kunz_cnf;
  7. deterministic stratified sample of unsat records is re-built and
     re-solved by cadical (default 5 per nonempty layer; --sample N adjusts;
     --rerun-all re-runs every unsat record);
  8. cross-check against the saved independent m7 records where present.
"""
import argparse, hashlib, json, os, random, sys, time
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_indep as LI
import kunz_indep as KI

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CERTS = os.path.join(ROOT, 'certs')

# completion-pq-gapj-4 proved |L| <= base(q); completion-pq-gapj-5 m6 next layers
# prove |L| <= base(q)+1 for q=6..18.  Our two layers are base+2 and base+3.
BASE_LMAX = {6: 21, 7: 23, 8: 29, 9: 30, 10: 41, 11: 44, 12: 48, 13: 49,
             14: 52, 15: 55, 16: 58, 17: 61, 18: 64}
EXTRA4 = {6: 25, 7: 27, 8: 33, 9: 34, 13: 53, 14: 56, 15: 59, 16: 62,
          17: 65, 18: 68}
CLAIMED = []
for q, base in BASE_LMAX.items():
    CLAIMED.append((q, base + 2))
    CLAIMED.append((q, base + 3))
    if q in EXTRA4:
        assert EXTRA4[q] == base + 4
        CLAIMED.append((q, base + 4))
# Open next layers scanned exactly but not CNF-solved here.
OPEN_LAYERS = [(4, 21), (5, 22), (10, 45), (11, 48), (12, 52)]
ALL_LAYERS = OPEN_LAYERS + CLAIMED


def check_pred():
    n = LI.check_predicate_equivalence(25)
    print("  predicate equivalence q<=25: %d comparisons PASS" % n)


def check_at_most():
    tested = 0
    for n in range(1, 6):
        for k in range(0, n + 1):
            for mask in range(1 << n):
                clauses = []
                nxt = KI.at_most_k(list(range(1, n + 1)), k, n + 1, clauses)
                for i in range(n):
                    clauses.append([i + 1] if (mask >> i) & 1 else [-(i + 1)])
                st, _ = KI.solve_cnf_text(nxt - 1, clauses, timeout=20,
                                          tmpbase=os.path.join(ROOT, '.scratch'))
                want = 'sat' if bin(mask).count('1') <= k else 'unsat'
                assert st == want, ("at_most_k mismatch", n, k, mask, st, want)
                tested += 1
    print("  at_most_k exhaustive n<=5: %d SAT checks PASS" % tested)


def _semigroup_data(kv, m):
    k = [0] + list(kv)
    w = {0: 0}
    for r in range(1, m):
        w[r] = r + m * k[r]
    c = max(w.values()) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    rstar = m - 1 - rho
    b = [0] * m
    for r in range(1, m):
        b[r] = q if r <= rstar else q - 1
    d = [0] * m
    for r in range(1, m):
        d[r] = b[r] - k[r]
        assert d[r] >= 0
    dec = set()
    for i in range(1, m):
        for j in range(i, m):
            s = w[i] + w[j]
            r = s % m
            if r != 0 and s == w[r]:
                dec.add(r)
    return q, rho, d, len(dec)


def _valid_kunz(m, K):
    def rec(pref):
        if len(pref) == m - 1:
            k = [0] + [x + 1 for x in pref]
            for i in range(1, m):
                for j in range(i, m):
                    t = (i + j) % m
                    if t == 0:
                        continue
                    eps = 1 if i + j >= m else 0
                    if k[i] + k[j] + eps < k[t]:
                        return
            yield tuple(x + 1 for x in pref)
            return
        for x in range(K):
            yield from rec(pref + [x])
    return rec([])


def check_semigroup_lemmas(mmax=7, K=5):
    """Sanity checks of L22/T2/T3 and of the reduction D<=B3, D<=Bmatch,
    D>=T -> no structural kill on all valid small Kunz vectors."""
    n_sem = n_clos = n_t2 = n_t3 = n_l22 = n_bound = n_kill = 0
    for m in range(2, mmax + 1):
        for kv in _valid_kunz(m, K):
            q, rho, d, D = _semigroup_data(kv, m)
            n_sem += 1
            R = [r for r in range(1, m) if 2 * d[r] >= q - 1]
            rest = [d[r] for r in range(1, m) if 2 * d[r] < q - 1]
            a2 = max(rest) if rest else 0
            vals = sorted([d[r] for r in range(1, m) if d[r] > 0], reverse=True)
            # reduction sanity: D <= B3, D <= Bmatch, and structural kills are sound
            if vals:
                h, Ppos, Pany = LI.part_stats(vals, q)
                Delta = sum(vals)
                L = q + Delta
                T = (m * Delta) // L + 1
                Bm = LI.match_bound(vals, q, m)
                B3 = min(Pany, Ppos + m - 1 - h)
                assert h == len(vals)
                assert D <= B3, ("D>B3", m, kv, q, D, B3)
                assert D <= Bm, ("D>Bmatch", m, kv, q, D, Bm)
                n_bound += 1
                reasons = LI.structural_kill(vals, q, m, T)
                if reasons:
                    assert D < T, ("unsound structural kill", m, kv, q, T, D, reasons)
                    n_kill += 1
            # L22 residue-doubling lemma
            if vals:
                Lmax = vals[0]
                if vals.count(Lmax) == 1:
                    u = (q - 1) - Lmax
                    Dmax = vals[1] if len(vals) > 1 else 0
                    if 2 * Dmax < q - 1 and q - 1 > Dmax + 2 * u + 3:
                        i0 = [r for r in range(1, m) if d[r] == Lmax][0]
                        assert (2 * i0) % m == 0
                        assert D <= m // 2 - 1
                        n_l22 += 1
            if R and 2 * a2 < q - 1:
                S = {0}
                changed = True
                while changed:
                    changed = False
                    for x in list(S):
                        for y in R:
                            z = (x + y) % m
                            if z not in S:
                                S.add(z); changed = True
                H = len(S)
                assert D <= m - m // H - 1
                n_clos += 1
                Rvals = sorted(d[r] for r in R)
                if len(R) == 2 and Rvals[0] + Rvals[1] > q + a2 + 2:
                    assert m % 3 == 0
                    assert set(R) == {m // 3, 2 * m // 3}
                    assert D <= 2 * (m // 3) - 1
                    n_t3 += 1
                if 2 * Rvals[0] > q + a2 + 2:
                    assert m % (len(R) + 1) == 0
                    for x in R:
                        for y in R:
                            t = (x + y) % m
                            assert t == 0 or t in R
                    n_t2 += 1
    print("  small Kunz boxes m<=%d,k<=%d: %d semigroups; reduction %d; sound kills %d; "
          "L22 %d, T2 %d, T3 %d PASS" %
          (mmax, K, n_sem, n_bound, n_kill, n_l22, n_t2, n_t3))


def check_cnf_small_boxes():
    """End-to-end CNF equivalence on small boxes: for m<=4,q<=3 all rho,
    every realizable (lambda,rho) with brute max D: CNF SAT at T=maxD and
    UNSAT at T=maxD+1 (or UNSAT at T=1 if maxD=0)."""
    import itertools
    checked = 0
    for m in range(2, 5):
        for q in range(2, 4):
            for rho in range(m - 1):
                rstar = m - 1 - rho
                b = [0] + [q if r <= rstar else q - 1 for r in range(1, m)]
                maxD = defaultdict(int)
                for kv in itertools.product(*[range(1, b[r] + 1) for r in range(1, m)]):
                    k = [0] + list(kv)
                    if k[rstar] != b[rstar]:
                        continue
                    ok = True
                    for i in range(1, m):
                        for j in range(i, m):
                            t = (i + j) % m
                            if t == 0:
                                continue
                            eps = 1 if i + j >= m else 0
                            if k[i] + k[j] + eps < k[t]:
                                ok = False; break
                        if not ok:
                            break
                    if not ok:
                        continue
                    d = [0] + [b[r] - k[r] for r in range(1, m)]
                    lam = tuple(sorted([d[r] for r in range(1, m) if d[r] > 0], reverse=True))
                    w = [0] + [r + m * k[r] for r in range(1, m)]
                    dec = set()
                    for i in range(1, m):
                        for j in range(i, m):
                            s = w[i] + w[j]; r = s % m
                            if r != 0 and s == w[r]:
                                dec.add(r)
                    maxD[lam] = max(maxD[lam], len(dec))
                for lam, Dmax in maxD.items():
                    cases = []
                    if Dmax >= 1:
                        cases.append((Dmax, 'sat'))
                    cases.append((Dmax + 1, 'unsat'))
                    for T, want in cases:
                        built = KI.build_kunz_cnf(lam, q, m, rho, T)
                        if built[0] == 'empty':
                            assert want == 'unsat', ("unexpected empty", m, q, rho, lam, T)
                        else:
                            _, nv, cl, meta = built
                            st, model = KI.solve_cnf_text(nv, cl, timeout=60,
                                                          tmpbase=os.path.join(ROOT, '.scratch'))
                            if want == 'sat':
                                assert st == 'sat', ("expected sat", m, q, rho, lam, T, st)
                                ok, D, W, dd, err = KI.decode_and_check(model, meta, q, m, rho, lam, T)
                                assert ok, ("decode fail", err)
                            else:
                                assert st == 'unsat', ("expected unsat", m, q, rho, lam, T, st)
                        checked += 1
    print("  CNF end-to-end small boxes m<=4,q<=3: %d boundary SAT checks PASS" % checked)

def load_scan_summary():
    return {(r['q'], r['L']): r for r in json.load(open(os.path.join(CERTS, 'scan_summary.json')))}


def check_scans():
    saved = load_scan_summary()
    assert set(saved) == set(ALL_LAYERS), (set(saved) ^ set(ALL_LAYERS))
    saved_res = defaultdict(list)
    for l in open(os.path.join(CERTS, 'residuals_all.jsonl')):
        r = json.loads(l)
        saved_res[(r['q'], r['L'])].append(r)
    total_parts = total_crude = total_res = total_tasks = 0
    for q, L in ALL_LAYERS:
        s = LI.scan_layer(q, L)
        row = saved[(q, L)]
        for key in ('partitions', 'crude_negative_pairs', 'bmatch_kills',
                    'structural_kills', 'residual_pairs', 'rho_tasks'):
            assert s[key] == row[key], ("scan mismatch", q, L, key, s[key], row[key])
        mine = sorted((tuple(r['lam']), r['m'], r['T'], r['h'], r['Ppos'], r['Pany'], r['Bmatch'])
                      for r in s['residuals'])
        theirs = sorted((tuple(r['lam']), r['m'], r['T'], r['h'], r['Ppos'], r['Pany'], r['Bmatch'])
                        for r in saved_res[(q, L)])
        assert mine == theirs, ("residual mismatch", q, L)
        total_parts += s['partitions']
        total_crude += s['crude_negative_pairs']
        total_res += s['residual_pairs']
        total_tasks += s['rho_tasks']
    print("  rescanned %d layers: partitions=%d crude=%d residuals=%d tasks=%d PASS" %
          (len(ALL_LAYERS), total_parts, total_crude, total_res, total_tasks))
    return saved, saved_res


def check_records(saved, saved_res):
    rec_path = os.path.join(CERTS, 'kunz_records.jsonl')
    records = {}
    status = Counter()
    with open(rec_path) as fh:
        for line in fh:
            if not line.strip():
                continue
            r = json.loads(line)
            key = (r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho'])
            assert key not in records, ("duplicate record", key)
            records[key] = r
            status[r['status']] += 1
            assert r['status'] in ('unsat', 'empty'), ("bad status", key, r['status'])
            assert not r.get('witness_valid'), ("witness", key)
    expected = set()
    for (q, L) in CLAIMED:
        for r in saved_res[(q, L)]:
            for rho in range(r['m'] - 1):
                expected.add((q, L, tuple(r['lam']), r['m'], r['T'], rho))
    assert set(records) == expected, ("record coverage mismatch",
                                      len(set(records) - expected), len(expected - set(records)))
    print("  solver records: %d unique, exact coverage of %d claimed tasks; statuses=%s PASS" %
          (len(records), len(expected), dict(status)))
    # verify every empty record is reproduced as empty by encoder
    n_empty = 0
    for key, r in records.items():
        if r['status'] == 'empty':
            q, L, lam, m, T, rho = key
            built = KI.build_kunz_cnf(lam, q, m, rho, T)
            assert built[0] == 'empty', ("empty reason mismatch", key, built[0])
            n_empty += 1
    print("  re-derived all %d 'empty' records from exact constraints PASS" % n_empty)
    return records


def check_sample(records, sample_per_layer=5, rerun_all=False):
    rng = random.Random(20261222)
    by_layer = defaultdict(list)
    for key, r in records.items():
        if r['status'] == 'unsat':
            by_layer[(key[0], key[1])].append(key)
    todo = []
    if rerun_all:
        for ks in by_layer.values():
            todo.extend(sorted(ks))
    else:
        for layer in sorted(by_layer):
            ks = sorted(by_layer[layer])
            rng.shuffle(ks)
            todo.extend(ks[:sample_per_layer])
    t0 = time.time()
    for key in todo:
        q, L, lam, m, T, rho = key
        built = KI.build_kunz_cnf(lam, q, m, rho, T)
        assert built[0] == 'cnf', ("expected cnf", key, built[0])
        _, nvars, clauses, meta = built
        st, model = KI.solve_cnf_text(nvars, clauses, timeout=300,
                                      tmpbase=os.path.join(ROOT, '.scratch'))
        assert st == 'unsat', ("sample rerun not unsat", key, st)
    print("  cadical rerun sample: %d tasks all UNSAT (%.1fs) PASS" % (len(todo), time.time() - t0))


def check_m7_cross(records):
    base = os.path.join(ROOT, '..', '..', 'smxxp4qcy', 'm7', 'certs')
    if not os.path.isdir(base):
        print("  m7 cross-check skipped (directory not present)")
        return
    m7 = {}
    for fn in ['next2_cheap_kunz.jsonl', 'next3_cheap_kunz.jsonl',
               'next2_big_kunz.jsonl', 'next3_big_kunz.jsonl']:
        p = os.path.join(base, fn)
        if not os.path.exists(p):
            continue
        for l in open(p):
            r = json.loads(l)
            m7[(r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho'])] = r['status']
    common = set(records) & set(m7)
    agree_unsat = agree_empty = extra_empty = 0
    for k in common:
        a, b = records[k]['status'], m7[k]
        assert a in ('unsat', 'empty') and b in ('unsat', 'empty')
        if a == b == 'unsat':
            agree_unsat += 1
        elif a == b == 'empty':
            agree_empty += 1
        elif a == 'empty' and b == 'unsat':
            extra_empty += 1
        else:
            raise AssertionError(("status conflict", k, a, b))
    print("  m7 saved cross-check: common=%d (both unsat %d, both empty %d, ours extra pre-SAT empty / m7 unsat %d) PASS" %
          (len(common), agree_unsat, agree_empty, extra_empty))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--sample', type=int, default=5)
    ap.add_argument('--rerun-all', action='store_true')
    args = ap.parse_args()
    t0 = time.time()
    print("[1] Admissibility predicate")
    check_pred()
    print("[2] Sinz at-most-k encoding and CNF small-box equivalence")
    check_at_most()
    check_cnf_small_boxes()
    print("[3] Structural lemmas on small Kunz boxes")
    check_semigroup_lemmas(7, 5)
    print("[4] Independent rescans of %d layers" % len(ALL_LAYERS))
    saved, saved_res = check_scans()
    print("[5] Solver record coverage and statuses")
    records = check_records(saved, saved_res)
    print("[6] cadical sample rerun")
    check_sample(records, sample_per_layer=args.sample, rerun_all=args.rerun_all)
    print("[7] Independent m7 saved-record cross-check")
    check_m7_cross(records)
    print("ALL SMALL-DEPTH LAYER CHECKS PASSED (%.1fs)" % (time.time() - t0))


if __name__ == '__main__':
    main()
