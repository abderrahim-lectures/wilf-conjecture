#!/usr/bin/env python3
"""Margin propagation along the conductor-truncation chain (proof: MARGIN.md).

Exact identity (Lemma 1.3 of results/general-profiles.md + the band identity):
if S_i has depth i, p_{i-1}(S_i)=0 and T is its conductor truncation then
   W_0(S_i) - B_i(n) = [W_0(T) - B_{i-1}(n)] + Slack_i(n) - F_i(n; lambda(S_i)).

Consequently, for a profile p with Jmax(p)=J' <= q-2 and any depth-q semigroup
S with profile p (p_{q-1}=0), putting S_i for its iterated truncations down to
depth J'+1 (valid since p_j = 0 for j >= J'+1):
   W_0(S) - B_q(n) = [W_0(S_{J'+1}) - B_{J'+1}(n)]
                     + sum_{i=J'+2}^{q} [ Slack_i(n) - F_i(n; lambda(S_i)) ]
   >= sum_{i=J'+2}^{q} [ Slack_i(n) - CH(i,n,J') ]        (chain bound)
   >= sum_{i=J'+2}^{q} [ Slack_i(n) - CH_p(i) ]           (profile caps)
where CH_p(i) is the diagonal-chain bound for depth i with the caps of the
actual profile p (cumulative P_w(p)).
Hence: if the last sum is >= 0 then W_0(S) >= B_q(n).
The base term is >= 0 by the depth-(J'+1) theorem when J'+1 <= 22, and by the
all-q top-layer theorem (p_{J'} > 0 at depth J'+1, valid q >= 10) otherwise.
"""
import sys
from fractions import Fraction as F
from math import comb
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from chain_cap import CH_closed, CH_layer, Slack, Br, const_term

def margin_J(q, n, Jp):
    """sum_{i=Jp+2}^{q} (Slack_i(n) - CH(i,n,Jp))  (exact Fraction)."""
    tot = F(0)
    for i in range(Jp + 2, q + 1):
        tot += F(Slack(i, n)) - CH_layer(i, n, Jp)
    return tot

def CH_profile_caps(i, n, P):
    """Diagonal chain of depth i with caps from the profile cumulative sums P."""
    cells = []
    for r in range(2, i + 1):
        W = i + 1 - r
        for w, kind in ((W, 'b'), (W - 1, 'a')):
            if kind == 'a' and r == i:
                continue
            Pw = P[w] if w < len(P) else n
            cap = F(comb(Pw + r - 2, r), Br(n, r))
            gam = i * Br(n, r) if kind == 'b' else -(i + n - 1) * Br(n, r)
            cells.append((gam, cap))
    return cells

def CH_profile(i, p):
    """Exact chain bound at depth i with the caps of profile p (p padded by zeros)."""
    n = sum(p)
    P = [0] * (i + 2)
    for j in range(1, i + 1):
        P[j] = P[j - 1] + (p[j - 1] if j - 1 < len(p) else 0)
    cells = CH_profile_caps(i, n, P)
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
        tot += max([0] + S[1:K + 1]) * (hi - lo)
    return F(const_term(i, n)) + tot

def margin_profile(q, p):
    """sharpened margin: sum_{i=Jp+2}^{q} (Slack_i(n) - CH_profile(i,p))."""
    n = sum(p)
    Jp = max(j for j in range(1, len(p) + 1) if p[j - 1] > 0)
    tot = F(0)
    for i in range(Jp + 2, q + 1):
        tot += F(Slack(i, n)) - CH_profile(i, p)
    return tot

def count_Jmax(n, Jp):
    """# compositions of n into Jp parts with p_1>=1 and p_{Jp}>=1 (Jp>=2)."""
    if Jp < 2 or n < 2:
        return 0
    return comb(n + Jp - 3, Jp - 1)

def compositions(total, length):
    if length == 1:
        yield (total,); return
    for v in range(total + 1):
        for tail in compositions(total - v, length - 1):
            yield (v,) + tail

def residual_profiles(q, n, Jmin_):
    """all compositions of n into Jmin_-1 parts with p_1>=1 (minus concentrated),
    padded to length q-2."""
    L = Jmin_ - 1
    for c in compositions(n - 1, L):
        p = (1 + c[0],) + tuple(c[1:]) + (0,) * (q - 2 - L)
        if p[0] == n:
            continue
        yield p
