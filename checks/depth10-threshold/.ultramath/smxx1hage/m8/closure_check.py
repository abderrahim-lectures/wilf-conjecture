#!/usr/bin/env python3
"""Exact necessary-condition checker (closure / large-part placement) for
deficit partitions.  Kills non-realisable residual shapes."""
from collections import Counter
from itertools import combinations

def placements(values_with_mult, residues):
    """Generate distinct assignments of multiset values (list, duplicates
    allowed) to distinct residues from list residues.  Yields dict r->val."""
    cnt = Counter(values_with_mult)
    groups = sorted(cnt.items(), reverse=True)
    avail0 = list(residues)
    def rec(idx, avail, cur):
        if idx == len(groups):
            yield cur
            return
        val, c = groups[idx]
        for comb in combinations(avail, c):
            nxt = [x for x in avail if x not in comb]
            cur2 = dict(cur)
            for r in comb:
                cur2[r] = val
            yield from rec(idx + 1, nxt, cur2)
    yield from rec(0, avail0, {})

def killed_by_closure(lam, q, m, topk=5, want_survivor=False):
    """Return (killed_bool, survivors).  killed_bool True means no
    completion can exist (exact necessary condition)."""
    lam_sorted = sorted(lam, reverse=True)
    h = len(lam_sorted)
    if h > m - 1:
        return True, []
    kbig = min(topk, h)
    big = lam_sorted[:kbig]
    small = lam_sorted[kbig:]
    Dsmall = small[0] if small else 0
    residues = list(range(1, m))
    survivors = []
    for place in placements(big, residues):
        # rstar runs 1..m-1 (rho=m-1-rstar in [0,m-2])
        for rstar in range(1, m):
            if rstar in place:
                continue  # d_{r*}=0 required
            # build k for assigned residues
            b = [0] * m
            for r in range(1, m):
                b[r] = q if r <= rstar else q - 1
            kk = {}
            ok = True
            for r, d in place.items():
                kv = b[r] - d
                if kv < 1:
                    ok = False
                    break
                kk[r] = kv
            if not ok:
                continue
            # pairwise constraints among assigned residues
            assigned = list(place.keys())
            for idx, i in enumerate(assigned):
                ki = kk[i]
                # self and pairs
                for j in assigned[idx:]:
                    kj = kk[j]
                    t = (i + j) % m
                    if t == 0:
                        continue
                    eps = 1 if i + j >= m else 0
                    lhs = ki + kj + eps
                    if t in place:
                        if lhs < b[t] - place[t]:
                            ok = False
                            break
                    else:
                        # k_t >= b_t - d_t >= b_t - Dsmall
                        if lhs < b[t] - Dsmall:
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                survivors.append((dict(place), rstar))
                if not want_survivor:
                    return False, survivors
    return (len(survivors) == 0), survivors

if __name__ == '__main__':
    bads = [
        (31, 26, (24,24,2,2,1,1,1,1,1)),
        (32, 26, (24,24,3,2,1,1,1,1,1)),
        (32, 26, (24,24,2,2,2,1,1,1,1)),
        (32, 26, (24,24,2,2,1,1,1,1,1,1)),
        (32, 26, (25,24,2,2,1,1,1,1,1)),
        (32, 27, (25,25,2,2,1,1,1,1,1)),
        (33, 26, (24,13,2,2,2,2,2,2,2,2,2,1,1,1,1)),
        (33, 26, (24,24,4,2,1,1,1,1,1)),
        (33, 26, (24,24,3,3,1,1,1,1,1)),
        (33, 26, (24,24,3,2,2,1,1,1,1)),
        (33, 26, (24,24,3,2,1,1,1,1,1,1)),
        (33, 26, (24,24,2,2,2,2,1,1,1)),
        (33, 26, (24,24,2,2,2,1,1,1,1,1)),
        (33, 26, (25,24,3,2,1,1,1,1,1)),
        (33, 26, (25,24,2,2,2,1,1,1,1)),
        (33, 26, (25,24,2,2,1,1,1,1,1,1)),
        (33, 26, (25,25,2,2,1,1,1,1,1)),
        (33, 27, (25,25,3,2,1,1,1,1,1)),
        (33, 27, (25,25,2,2,2,1,1,1,1)),
        (33, 27, (25,25,2,2,1,1,1,1,1,1)),
        (33, 27, (26,25,2,2,1,1,1,1,1)),
        (33, 28, (26,26,2,2,1,1,1,1,1)),
        (34, 26, (24,13,3,2,2,2,2,2,2,2,2,1,1,1,1)),
        (34, 26, (24,13,2,2,2,2,2,2,2,2,2,2,1,1,1)),
        (34, 26, (25,13,2,2,2,2,2,2,2,2,2,1,1,1,1)),
        (34, 26, (24,14,2,2,2,2,2,2,2,2,2,1,1,1,1)),
        (34, 26, (24,23,2,2,2,2,2,2,1)),
        (34, 26, (24,23,2,2,2,2,2,1,1,1)),
        (40, 26, (13,13,13,13,13,1)),
    ]
    for q, m, lam in bads:
        k, surv = killed_by_closure(lam, q, m, topk=5)
        print("q=%d m=%d len=%d killed=%s survivors=%d" % (q, m, len(lam), k, len(surv)), lam[:4])
