#!/usr/bin/env python3
"""Exact involution / 3-cycle killing bound for all OPEN residuals of
completion-pq-gapj-3 (C=44..50, dominance-holding r=11..17, q=41 r=18,
and the six earlier C=42,43 OPEN lines).

All arithmetic is exact Python integer arithmetic (no floats).

For a residual (q,m,lambda,T), lambda is the multiset of positive Kunz
deficits d_r=b_r-k_r, h=len(lambda), z=m-1-h zero-deficit residues, and
D=#{r: w_r in S*+S*}.  The verifier proves D<T purely combinatorially:

  Case INV (K2 forces the unique maximum deficit to p=m/2):
    Every p-involving decomposable target lies in one of the m/2-1
    opposite pairs {x,p+x}; at most one target per pair (adm_exact(L,a,b)
    forces b<a), so at most max_good_pairs compatible opposite pairs.
    Every other decomposition uses a source pair not involving p; the
    number of admissible source-pair occurrences is Pany_nonp.  Hence
    D <= max_good_pairs + Pany_nonp < T.

  Case COS3: K2 on the top one/two deficits says each top residue r
    either has 2r=0 mod m or 2r is the other top residue.  The verifier
    enumerates EVERY K2-allowed top placement and splits them exactly:
      H3: top positions {m/3,2m/3} (3|m).  Cosets are the top coset
          {0,m/3,2m/3} and triples C={r,r+a,r+b}; per-triple targets are
          bounded by max_perm W4 (3 slots), plus Pany_non_top.
      H4: top positions {m/4,m/2} or {m/2,3m/4} (4|m).  Cosets of
          H4={0,m/4,m/2,3m/4}; top coset has two fixed top offsets and
          one free value c; non-top quadruples are bounded by max_perm
          W4 (4 slots), plus Pany_non_top.
    The bound is the maximum over all allowed placements; all are < T.
    (For m=21,27,30 no H4 solution exists; m=24 has both H3 and H4.)

The only analytic inputs are the elementary Kunz consequences
d_r=b_r-k_r, k_i+k_j+eps>=k_t, and (K2) d_{2i}>=q-2A-2 when d_i=q-A
(restated and proved in the report).  Exact source-pair admissibility
predicate: a source pair (a,b) can target deficit c iff
  s0=a+b-q, c in {s0-1,s0,s0+1}, c>=0,
  and if c=s0+1 then a,b<=q-2,
where c=0 denotes a zero-deficit target.  This is a necessary condition
for w_i+w_j=w_t (bit-offset identity eta=eps+delta_t-delta_i-delta_j).
"""
import json, os, re, sys
from collections import Counter
from functools import lru_cache
from itertools import permutations

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
LOG_RELS = [
    'research/completion-pq-gapj-3/logs/completion2_44_50.out',
    'research/completion-pq-gapj-3/logs/dominance_hold_q42_50_r11_17.out',
    'research/completion-pq-gapj-3/logs/completion_40_43_fresh.out',
    'research/completion-pq-gapj-3/audit_m5/logs/completion_42_45.out',
]
DOM_EXT = 'research/completion-pq-gapj-3/dominance_ext_certificate.json'

def adm_exact(a, b, c, q):
    """Exact necessary value-admissibility predicate for a decomposition
    (source deficits a,b -> target deficit c).  c=0 means a zero-deficit
    target.  Integers only."""
    if a < 0 or b < 0 or c < 0 or q < 2:
        return False
    s0 = a + b - q
    if c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a > q - 2 or b > q - 2):
        return False
    return True

def parse_sources():
    items = []
    rx = re.compile(r'^OPEN\S*\s+C=(\d+)\s+q=(\d+)\s+m=(\d+)'
                    r'(?:\s+T=(\d+))?.*?\blam=([0-9,]+),?\s*$')
    for rel in LOG_RELS:
        p = os.path.join(ROOT, rel)
        for lineno, line in enumerate(open(p), 1):
            if not line.startswith('OPEN'):
                continue
            mm = rx.match(line.rstrip('\n'))
            if not mm:
                raise RuntimeError('unparsed OPEN line %s:%d: %r' %
                                   (rel, lineno, line))
            C, q, m, Ts, lams = mm.groups()
            C, q, m = int(C), int(q), int(m)
            lam = tuple(int(x) for x in lams.split(',') if x != '')
            if Ts is None:
                T = (m * sum(lam)) // (q + sum(lam)) + 1
            else:
                T = int(Ts)
                if T != (m * sum(lam)) // (q + sum(lam)) + 1:
                    raise RuntimeError('T mismatch at %s:%d' % (rel, lineno))
            items.append({'source': rel, 'line': lineno, 'C': C,
                          'q': q, 'm': m, 'T': T, 'lam': lam})
    d = json.load(open(os.path.join(ROOT, DOM_EXT)))
    for i, rec in enumerate(d['r18_residuals']):
        items.append({'source': DOM_EXT, 'line': i, 'C': None,
                      'q': rec['q'], 'm': rec['m'], 'T': rec['T'],
                      'lam': tuple(rec['lam'])})
    # deduplicate by mathematical content (q,m,T,lam), keep first source
    seen = set(); uniq = []
    for it in items:
        key = (it['q'], it['m'], it['T'], it['lam'])
        if key in seen:
            continue
        seen.add(key); uniq.append(it)
    return uniq, len(items)

def pany_occurrences(values, q, targets, zero_available):
    """Number of unordered source-pair occurrences (with repetition of a
    source residue allowed) whose value pair is admissible to at least one
    positive target value in `targets` or to zero (if zero_available)."""
    cnt = Counter(values)
    vals = sorted(cnt)
    total = 0
    for ai, a in enumerate(vals):
        na = cnt[a]
        ok = any(adm_exact(a, a, c, q) for c in targets)
        if zero_available:
            ok = ok or adm_exact(a, a, 0, q)
        if ok:
            total += na * (na + 1) // 2
        for b in vals[ai + 1:]:
            ok = any(adm_exact(a, b, c, q) for c in targets)
            if zero_available:
                ok = ok or adm_exact(a, b, 0, q)
            if ok:
                total += na * cnt[b]
    return total

def max_good_opposite_pairs(L, items, q):
    """Maximum number of disjoint compatible opposite pairs from the
    multiset `items` (the m-2 non-max, non-zero residue deficits,
    including z zeros).  A pair with values (a,b) is compatible iff
    adm_exact(L,a,b,q) or adm_exact(L,b,a,q)."""
    cnt = Counter(items)
    vals = sorted(cnt)
    @lru_cache(maxsize=None)
    def rec(counts):
        counts = list(counts)
        idx = None
        for i, c in enumerate(counts):
            if c > 0:
                idx = i; break
        if idx is None:
            return 0
        v = vals[idx]
        counts[idx] -= 1
        best = rec(tuple(counts))          # leave v unmatched
        for bi, b in enumerate(vals):
            if counts[bi] <= 0:
                continue
            if not (adm_exact(L, v, b, q) or adm_exact(L, b, v, q)):
                continue
            counts[bi] -= 1
            cand = 1 + rec(tuple(counts))
            counts[bi] += 1
            if cand > best:
                best = cand
        counts[idx] += 1
        return best
    return rec(tuple(cnt[v] for v in vals))

def cycle_weight(triple, La, Lb, q):
    """Maximum number of target residues in a 3-cycle with deficit triple
    `triple` that can be reached by a pair involving one of the two top
    residues (values La at position a=m/3, Lb at position b=2m/3)."""
    best = 0
    for perm in set(permutations(triple)):
        d = list(perm); w = 0
        for i in range(3):
            # target i from source i-1 via top a (value La),
            # or source i+1 via top b (value Lb)
            if adm_exact(La, d[(i - 1) % 3], d[i], q) or \
               adm_exact(Lb, d[(i + 1) % 3], d[i], q):
                w += 1
        if w > best:
            best = w
    return best

def max_cycle_sum(remaining, La, Lb, q):
    """Max sum of cycle_weight over all partitions of the multiset
    `remaining` (length divisible by 3) into unordered triples."""
    state0 = tuple(sorted(remaining))
    @lru_cache(maxsize=None)
    def rec(state):
        if not state:
            return 0
        a = state[0]; rest = state[1:]
        best = -1
        seen = set()
        n = len(rest)
        for i in range(n):
            b = rest[i]
            for j in range(i + 1, n):
                c = rest[j]
                if (b, c) in seen:
                    continue
                seen.add((b, c))
                new = list(rest)
                new.pop(j); new.pop(i)
                w = cycle_weight(tuple(sorted((a, b, c))), La, Lb, q)
                cand = w + rec(tuple(new))
                if cand > best:
                    best = cand
        assert best >= 0
        return best
    assert len(state0) % 3 == 0
    return rec(state0)


# ---------- H4 (quarter/half) branch for m divisible by 4 ----------

@lru_cache(maxsize=None)
def _w4_cached(tup, a_idx, b_idx, La, Lb, q):
    best = 0
    for perm in set(permutations(tup)):
        d = perm
        cnt = 0
        for i in range(4):
            if adm_exact(La, d[(i - a_idx) % 4], d[i], q) or \
               adm_exact(Lb, d[(i - b_idx) % 4], d[i], q):
                cnt += 1
        if cnt > best:
            best = cnt
    return best

@lru_cache(maxsize=None)
def _max_quad_sum_cached(state, a_idx, b_idx, La, Lb, q):
    state = tuple(state)
    if not state:
        return 0
    a = state[0]; rest = state[1:]; n = len(rest)
    best = -1
    seen = set()
    for i in range(n):
        b = rest[i]
        for j in range(i + 1, n):
            c = rest[j]
            for k in range(j + 1, n):
                d = rest[k]
                key = (b, c, d)
                if key in seen:
                    continue
                seen.add(key)
                new = list(rest)
                new.pop(k); new.pop(j); new.pop(i)
                w = _w4_cached(tuple(sorted((a, b, c, d))),
                               a_idx, b_idx, La, Lb, q)
                cand = w + _max_quad_sum_cached(tuple(sorted(new)),
                                                a_idx, b_idx, La, Lb, q)
                if cand > best:
                    best = cand
    return best

def topc4(a_idx, b_idx, La, Lb, c, q):
    """Top-involving targets inside the top H4 coset {0,h,2h,3h}:
    offsets 1,2,3 are the nonzero residues; offsets a_idx,b_idx carry
    fixed deficits La,Lb, the third nonzero offset carries c."""
    d = {a_idx: La, b_idx: Lb}
    for idx in (1, 2, 3):
        if idx not in d:
            d[idx] = c
    targets = set()
    for u in (1, 2, 3):
        for v in range(u, 4):
            if u not in (a_idx, b_idx) and v not in (a_idx, b_idx):
                continue
            w = (u + v) % 4
            if w == 0:
                continue
            if adm_exact(d[u], d[v], d[w], q):
                targets.add(w)
    return len(targets)

def bound_H4(q, m, lam, rem_pos, z, a_idx, b_idx, La, Lb, T):
    assert m % 4 == 0
    items = rem_pos + [0] * z
    assert len(items) == m - 3
    pany = pany_occurrences(rem_pos, q, set(lam), z > 0)
    best = -1; best_info = None
    for c in sorted(set(items)):
        rest = list(items)
        rest.remove(c)
        assert len(rest) == m - 4 and len(rest) % 4 == 0
        tc = topc4(a_idx, b_idx, La, Lb, c, q)
        qs = _max_quad_sum_cached(tuple(sorted(rest)),
                                  a_idx, b_idx, La, Lb, q)
        val = tc + qs + pany
        if val > best:
            best = val
            best_info = {'c_top': c, 'topc': tc, 'max_quad_sum': qs,
                         'Pany_non_top': pany, 'quad_count': len(rest) // 4}
    return best, best_info

def bound_H3(q, m, lam, rem_pos, z, La, Lb, T):
    assert m % 3 == 0
    topc = int(adm_exact(La, La, Lb, q)) + int(adm_exact(Lb, Lb, La, q))
    rem_slots = rem_pos + [0] * z
    assert len(rem_slots) == m - 3
    cyc = max_cycle_sum(rem_slots, La, Lb, q)
    pany = pany_occurrences(rem_pos, q, set(lam), z > 0)
    return topc + cyc + pany, {'topc': topc, 'max_cycle_sum': cyc,
                               'Pany_non_top': pany}

def cert_inv(q, m, lam, T):
    sl = sorted(lam, reverse=True)
    L = sl[0]; assert lam.count(L) == 1
    sec = sl[1]
    A = q - L
    assert L <= q - 1 and 1 <= A
    thr = q - 2 * A - 2
    assert sec < thr, ('INV condition failed', q, m, lam)
    assert m % 2 == 0, ('K2 forces even m', q, m, lam)
    p = m // 2
    h = len(lam); z = m - 1 - h
    assert z >= 0
    rem = list(lam); rem.remove(L)
    # A non-p source pair cannot target the max residue p (value L).
    for a in set(rem):
        for b in set(rem):
            assert not adm_exact(a, b, L, q)
    pnp = pany_occurrences(rem, q, set(rem), z > 0)
    items2 = rem + [0] * z
    assert len(items2) == m - 2
    mg = max_good_opposite_pairs(L, items2, q)
    assert 0 <= mg <= m // 2 - 1
    B = mg + pnp
    return {'case': 'INV', 'forced_position': p, 'L': L, 'sec': sec,
            'thr': thr, 'h': h, 'z': z, 'max_good_pairs': mg,
            'Pany_nonp': pnp, 'D_bound': B, 'T': T, 'margin': T - B}

def cert_cos3(q, m, lam, T):
    sl = sorted(lam, reverse=True)
    L = sl[0]; h = len(lam); z = m - 1 - h
    assert z >= 0 and L <= q - 1
    cntL = lam.count(L)
    if cntL == 1:
        sec = sl[1]
        A = q - L
        t1 = q - 2 * A - 2
        assert t1 > 0, ('K2 threshold must exceed zero deficit', q, m, lam)
        rem = list(lam); rem.remove(L); rem.remove(sec)
        assert all(v < t1 for v in rem), ('max K2 extra', q, m, lam)
        A2 = q - sec
        t2 = q - 2 * A2 - 2
        assert t2 > 0, ('second K2 threshold must exceed zero deficit', q, m, lam)
        assert all(v < t2 for v in rem), ('second K2 extra', q, m, lam)
        assert L >= t2
        # enumerate all ordered top placements (i=max L, j=sec) allowed by K2
        cands = []
        for i in range(1, m):
            for j in range(1, m):
                if i == j:
                    continue
                high1 = {i} | ({j} if sec >= t1 else set())
                high2 = ({i} if L >= t2 else set()) | \
                        ({j} if sec >= t2 else set())
                if (2 * i) % m != 0 and (2 * i) % m not in high1:
                    continue
                if (2 * j) % m != 0 and (2 * j) % m not in high2:
                    continue
                cands.append((i, j))
        rem_pos = rem
        top_pairs = None
    elif cntL == 2:
        assert sl[1] == L
        sec = L
        A = q - L
        t1 = q - 2 * A - 2
        assert t1 > 0, ('double-max K2 threshold must exceed zero deficit',
                        q, m, lam)
        rem = list(lam); rem.remove(L); rem.remove(L)
        assert all(v < t1 for v in rem), ('double max K2 extra', q, m, lam)
        assert L >= t1
        cands = []
        for i in range(1, m):
            for j in range(i + 1, m):
                ok = True
                for r in (i, j):
                    target = (2 * r) % m
                    if target != 0 and target not in (i, j):
                        ok = False
                if ok:
                    cands.append((i, j))
        rem_pos = rem
        top_pairs = None
    else:
        raise AssertionError(('unsupported top multiplicity', q, m, lam))
    assert cands, ('no K2-allowed top placement', q, m, lam)
    # Evaluate every allowed placement; D_bound is the maximum.
    best = -1; best_info = None; placements = []
    for (i, j) in cands:
        # Classify placement: H3 thirds or H4 quarter/half.
        if m % 3 == 0 and {i, j} == {m // 3, 2 * m // 3}:
            a3, b3 = m // 3, 2 * m // 3
            if cntL == 1:
                La = L if i == a3 else sec
                Lb = sec if i == a3 else L
            else:
                La = Lb = L
            B, info = bound_H3(q, m, lam, rem_pos, z, La, Lb, T)
            info.update({'branch': 'H3', 'i_top': i, 'j_top': j,
                         'a': a3, 'b': b3, 'La': La, 'Lb': Lb})
        elif m % 4 == 0 and i in (m // 4, m // 2, 3 * m // 4) and \
                j in (m // 4, m // 2, 3 * m // 4):
            offsets = {m // 4: 1, m // 2: 2, 3 * m // 4: 3}
            a_idx, b_idx = offsets[i], offsets[j]
            if cntL == 1:
                La, Lb = L, sec
            else:
                La = Lb = L
            B, info = bound_H4(q, m, lam, rem_pos, z, a_idx, b_idx,
                               La, Lb, T)
            info.update({'branch': 'H4', 'i_top': i, 'j_top': j,
                         'a_idx': a_idx, 'b_idx': b_idx,
                         'La': La, 'Lb': Lb})
        else:
            raise AssertionError(('unclassified K2 placement', q, m, lam,
                                  i, j))
        placements.append({'i': i, 'j': j, 'D_bound': B,
                           'details': info})
        if B > best:
            best = B; best_info = info
    assert 0 <= best <= m - 1
    branchesset = sorted(set(p['details']['branch'] for p in placements))
    out = {'case': 'COS3', 'top_mode': ('unique' if cntL == 1 else 'double'),
           'L': L, 'sec': sec, 'h': h, 'z': z,
           'n_placements': len(cands), 'placement_branches': branchesset,
           'placements': placements}
    out.update(best_info)
    out.update({'D_bound': best, 'T': T, 'margin': T - best})
    return out

def main():
    items, raw_count = parse_sources()
    results = []; case_stats = Counter(); margins = Counter()
    br_item = Counter(); br_placements = Counter(); h4_margins = Counter()
    for it in items:
        q, m, lam, T = it['q'], it['m'], it['lam'], it['T']
        assert len(lam) <= m - 1 and all(v >= 1 for v in lam)
        sl = sorted(lam, reverse=True)
        L = sl[0]; sec = sl[1]
        forced_half = (m % 2 == 0 and lam.count(L) == 1 and
                       sec < q - 2 * (q - L) - 2)
        try:
            if forced_half:
                info = cert_inv(q, m, lam, T)
            else:
                info = cert_cos3(q, m, lam, T)
        except AssertionError as e:
            print('FAIL', it, e)
            raise
        assert info['D_bound'] < T, ('bound not killing', it, info)
        rec = dict(it)
        rec['lam'] = list(lam)
        rec['proof'] = info
        results.append(rec)
        case_stats[info['case']] += 1
        margins[(info['case'], T - info['D_bound'])] += 1
        if info['case'] == 'COS3':
            for b in info['placement_branches']:
                br_item[b] += 1
            for p in info['placements']:
                br_placements[p['details']['branch']] += 1
            if 'H4' in info['placement_branches']:
                h4b = max(p['D_bound'] for p in info['placements']
                          if p['details']['branch'] == 'H4')
                h4_margins[T - h4b] += 1
    out = {
        'source_logs': LOG_RELS,
        'dominance_ext': DOM_EXT,
        'raw_open_lines': raw_count,
        'unique_items': len(results),
        'all_killed': all(r['proof']['D_bound'] < r['T'] for r in results),
        'case_counts': dict(case_stats),
        'margin_histogram': {f'{k[0]}:{k[1]}': v for k, v in sorted(margins.items())},
        'results': results,
    }
    certpath = os.path.join(HERE, 'inv_coset_certificate.json')
    json.dump(out, open(certpath, 'w'), indent=1)
    # compact exact-output summary
    print('OPEN source lines parsed:', raw_count)
    print('unique residual items:', len(results))
    print('case counts:', dict(case_stats))
    print('COS3 K2 placements:', dict(br_placements),
          'items with branch:', dict(br_item))
    print('COS3 H4-branch max-margin histogram:', dict(sorted(h4_margins.items())))
    print('margin histogram (case: T-D_bound -> count):')
    for k, v in sorted(margins.items()):
        print('  %s:%d -> %d' % (k[0], k[1], v))
    print('min margin:', min(r['T'] - r['proof']['D_bound'] for r in results))
    print('max D_bound/T ratio check: all D_bound < T:', out['all_killed'])
    print('certificate:', certpath)
    print('ALL INVOLUTION/COS3 RESIDUAL KILLS VERIFIED')
    sys.exit(0)

if __name__ == '__main__':
    main()
