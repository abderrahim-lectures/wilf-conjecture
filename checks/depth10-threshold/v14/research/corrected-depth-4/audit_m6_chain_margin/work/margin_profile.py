#!/usr/bin/env python3
"""Profile-level margin propagation: at depth i>=Jmax+2 the same profile p is
present, and its OWN cumulative P_w gives sharper caps
   lambda_{r,w} <= C(P_w + r - 2, r)/B_r .
The chain bound applies verbatim with these caps (CH with arbitrary caps).
"""
import sys
from fractions import Fraction as F
from math import comb
sys.path.insert(0, '../scripts')
from chain_cap import Slack, Br, const_term

def gamma(i, n, r, kind):
    return i * Br(n, r) if kind == 'b' else -(i + n - 1) * Br(n, r)

def CH_caps(i, n, caps):
    cells = []
    for r in range(2, i + 1):
        W = i + 1 - r
        cells.append((gamma(i, n, r, 'b'), caps[(r, W)]))
        if r <= i - 1:
            cells.append((gamma(i, n, r, 'a'), caps[(r, W - 1)]))
    L = len(cells)
    S = [0] * (L + 1); m = []; cur = None
    for idx, (g, c) in enumerate(cells):
        S[idx + 1] = S[idx] + g
        cur = c if cur is None else min(cur, c)
        m.append(cur)
    bps = sorted(set(m), reverse=True) + [F(0)]
    tot = F(0)
    for idx in range(len(bps) - 1):
        hi, lo = bps[idx], bps[idx + 1]
        K = max(k for k in range(1, L + 1) if m[k - 1] >= hi)
        best = max([0] + S[1:K + 1])
        tot += best * (hi - lo)
    return F(const_term(i, n)) + tot

def caps_of_profile(i, n, P):
    caps = {}
    for r in range(2, i + 1):
        for w in (i + 1 - r, i - r):
            if w < 1: continue
            Pw = P[w] if w < len(P) else n
            caps[(r, w)] = F(comb(Pw + r - 2, r), Br(n, r))
    return caps

def CH_profile(i, p):
    n = sum(p)
    P = [0] * (i + 2)
    for j in range(1, i + 1):
        P[j] = P[j - 1] + (p[j - 1] if j - 1 < len(p) else 0)
    return CH_caps(i, n, caps_of_profile(i, n, P))

def margin_profile(q, p):
    n = sum(p)
    Jp = max(j for j in range(1, len(p) + 1) if p[j - 1] > 0)
    tot = F(0)
    for i in range(Jp + 2, q + 1):
        tot += F(Slack(i, n)) - CH_profile(i, p)
    return tot, Jp, n

if __name__ == '__main__':
    import time
    from marginprop import margin
    sys.path.insert(0, '../scripts')
    from chain_cap import Jmin
    q = int(sys.argv[1])
    t0 = time.time()
    tot_old = 0; tot_new = 0; tot_prof = 0
    def comps(total, length):
        if length == 1:
            yield (total,); return
        for v in range(total + 1):
            for tail in comps(total - v, length - 1):
                yield (v,) + tail
    for n in range(3, q - 1):
        Jm = Jmin(q, n)
        if Jm <= 2: continue
        L = Jm - 1
        for c in comps(n - 1, L):
            p = (1 + c[0],) + tuple(c[1:]) + (0,) * (q - 2 - L)
            if p[0] == n: continue
            tot_old += 1
            Jp = max(j for j in range(1, len(p) + 1) if p[j - 1] > 0)
            if margin(q, n, Jp) >= 0: continue
            tot_new += 1
            mp, _, _ = margin_profile(q, p)
            if mp >= 0: continue
            tot_prof += 1
    print('q=%d   old residual=%d   after (q,n,Jmax) margin=%d   after profile-level margin=%d   [%.1fs]'
          % (q, tot_old, tot_new, tot_prof, time.time() - t0), flush=True)
