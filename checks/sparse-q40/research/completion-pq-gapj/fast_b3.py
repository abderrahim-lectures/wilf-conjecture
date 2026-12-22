#!/usr/bin/env python3
"""Independent fast exact B3 counts using the simplified feasibility predicate
(Lemma 2.1): for a,b in [0,q-1], a target c in {0,...,q-1} is admissible iff
  s0=a+b-q,  c in {s0-1,s0,s0+1}, c>=0,
  and if c==s0+1 then a<=q-2 and b<=q-2.
Source pair occurrences: self-pair multiplicity n_a, distinct-pair multiplicity
n_a(n_a-1)/2 for a=b, and n_a n_b for a<b.
Arithmetic: Python integers only.
"""
from collections import Counter

def partitions(n, mx=None):
    if n == 0:
        yield ()
        return
    if mx is None or mx > n:
        mx = n
    for x in range(mx, 0, -1):
        for rest in partitions(n - x, min(x, n - x)):
            yield (x,) + rest

def pair_counts_from_vals(vals, mult, q):
    vset = set(vals)
    Ppos = 0
    Pany = 0
    def adm_zero(a, b):
        s0 = a + b - q
        return (s0 in (-1, 0, 1)) and (s0 != -1 or (a <= q-2 and b <= q-2))
    def adm_pos(a, b):
        s0 = a + b - q
        for c in (s0-1, s0, s0+1):
            if c >= 1 and c in vset:
                if c == s0+1 and (a > q-2 or b > q-2):
                    continue
                return True
        return False
    for i, a in enumerate(vals):
        na = mult[a]
        if adm_pos(a, a):
            Ppos += na; Pany += na
        elif adm_zero(a, a):
            Pany += na
        if na >= 2:
            mlt = na*(na-1)//2
            if adm_pos(a, a):
                Ppos += mlt; Pany += mlt
            elif adm_zero(a, a):
                Pany += mlt
        for b in vals[i+1:]:
            mlt = na*mult[b]
            if adm_pos(a, b):
                Ppos += mlt; Pany += mlt
            elif adm_zero(a, b):
                Pany += mlt
    return Ppos, Pany

def b3_counts(lam, q):
    mult = Counter(lam)
    return pair_counts_from_vals(sorted(mult), mult, q)
