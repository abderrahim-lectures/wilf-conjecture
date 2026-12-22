#!/usr/bin/env python3
"""Exact row-list statistics and repTab overflow bound for the q=7, L=41 list.

All arithmetic is exact Python integer arithmetic.
"""
import collections, math, sys

def main():
    path = sys.argv[1]
    rows = 0
    mins = [10**9]*22
    maxs = [-10**9]*22
    cntm = collections.Counter(); cnte = collections.Counter()
    cnta1 = collections.Counter(); cntpq = collections.Counter()
    max_rep_bound = 0; arg_rep = None
    max_slots = 0; max_occ = 0
    with open(path) as f:
        for line in f:
            v = list(map(int, line.split()))
            rows += 1
            if v[0] != 41:
                raise SystemExit("bad L field")
            for i, x in enumerate(v):
                if x < mins[i]: mins[i] = x
                if x > maxs[i]: maxs[i] = x
            m = v[17]; e = v[18]; rho = v[19]
            cntm[m] += 1; cnte[e] += 1; cnta1[v[1]] += 1; cntpq[v[16]] += 1
            # pn[1] = alpha_1, pn[j] = p_j for j=2..6; slots at levels 1..6
            slots = v[1] + sum(v[7:12])
            if slots > max_slots: max_slots = slots
            # every future primitive is >= m+1; maxv = c+m-1 = 8m-rho-1
            maxv = 8*m - rho - 1
            maxocc = maxv // (m + 1)
            if maxocc > max_occ: max_occ = maxocc
            bound = math.comb(slots + maxocc, maxocc)
            if bound > max_rep_bound:
                max_rep_bound = bound; arg_rep = (m, rho, e, slots, maxocc)
    print("ROWS", rows)
    print("FIELD_RANGES")
    for i in range(22):
        print(i, mins[i], maxs[i])
    print("M_RANGE", min(cntm), max(cntm), "distinct", len(cntm))
    print("E_RANGE", min(cnte), max(cnte), "distinct", len(cnte))
    print("ALPHA1_COUNTS", sorted(cnta1.items()))
    print("PQ_COUNTS", sorted(cntpq.items()))
    print("MAX_SLOTS", max_slots)
    print("MAX_FUTURE_OCCURRENCES", max_occ)
    print("MAX_REPTAB_MULTISET_BOUND", max_rep_bound, "ARG", arg_rep)
    # Make the exact int64 overflow certificate explicit.
    if max_rep_bound >= (1 << 63):
        raise SystemExit("repTab int64 overflow bound exceeded")
    if max_slots > 10 or max_occ > 7 or max_rep_bound > 19448:
        raise SystemExit("unexpected bound constants")
    print("REPTAB_INT64_BOUND_OK max_entry_bound", max_rep_bound, "< 19448 < 2^63")

if __name__ == "__main__":
    main()
