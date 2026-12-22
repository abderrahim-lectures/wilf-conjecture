#!/usr/bin/env python3
"""Chain-margin propagation along the conductor-truncation chain.

Exact identity (Lemma 1.3 + band identity, see CHAIN_LEMMA.md / REPORT_MARGIN.md):
for a depth-i semigroup S_i with p_{i-1}=0, T = truncation, n=|P cap L|,
  W_0(S_i) - B_i(n) = [W_0(T) - B_{i-1}(n)] + Slack_i(n) - F_i(n; lambda).
Hence for a fixed profile p with Jmax(p)=J' and any q >= J'+2:
  W_0(S_q) - B_q(n) >= sum_{i=J'+2}^{q} ( Slack_i(n) - CH(i,n,J') ).
"""
import sys
from fractions import Fraction as F
from math import comb
sys.path.insert(0, '../scripts')
from chain_cap import CH_closed, Slack

def margin(q, n, Jp):
    """Lower bound for W_0(S_q) - B_q(n) for profiles with Jmax = J' = Jp (Jp>=2, Jp<=q-2)."""
    tot = F(0)
    for i in range(Jp + 2, q + 1):
        tot += F(Slack(i, n)) - CH_closed(i, n, Jp)
    return tot

def count_Jmax(n, Jp):
    """# compositions of n into Jp parts with p_1>=1 and p_{Jp}>=1."""
    if Jp == 1:
        return 1 if n >= 1 else 0
    if n < 2:
        return 0
    return comb(n + Jp - 3, Jp - 1)

if __name__ == '__main__':
    qlo, qhi = int(sys.argv[1]), int(sys.argv[2])
    from chain_cap import Jmin
    for q in range(qlo, qhi + 1):
        old_resid = 0; new_resid = 0; covered_Jp = []
        for n in range(3, q - 1):
            Jm = Jmin(q, n)
            for Jp in range(2, q - 1):
                cnt = count_Jmax(n, Jp)
                if cnt == 0: continue
                old = (Jp >= Jm)
                m = margin(q, n, Jp)
                new = old or (m >= 0)
                if not old: old_resid += cnt
                if not new: new_resid += cnt
                if new and not old and cnt: covered_Jp.append((n, Jp))
        print('q=%2d old_resid=%6d new_resid=%6d  newly covered (n,J): %s' % (
            q, old_resid, new_resid, covered_Jp[:18]), flush=True)
