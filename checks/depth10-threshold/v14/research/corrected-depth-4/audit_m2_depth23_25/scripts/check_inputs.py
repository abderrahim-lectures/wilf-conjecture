#!/usr/bin/env python3
"""Re-verify the q=17..26 cap certificates with the coordinator's exact checker
and recheck the exact Boolean truncation-defect table input (int arithmetic).

Adapted from .ultramath/smxy1oera/m5/check_inputs_and_truncation.py; exact
int/Fraction only.  REPO is four levels above scripts/.
"""
import sys, os, json
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-q1112-2'))
import audit_m6_q17 as A

caps = [json.loads(l) for l in open(os.path.join(
    REPO, '.ultramath/smxxp7k8a/m6/certs/cap_certs.jsonl'))]
res = []
for rec in caps:
    q, n, J, val = A.check_cap(rec)
    res.append((q, n, J, val, A.Slack(q, n)))
print('CAP CERTS EXACTLY VERIFIED:', len(caps))
byq = {}
for q, n, J, val, sl in res:
    e = byq.setdefault(q, {'cnt': 0, 'min': None})
    e['cnt'] += 1
    if e['min'] is None or (sl - val) < e['min']:
        e['min'] = sl - val
for q in sorted(byq):
    print(' q=%d cap_certs=%d min(Slack-bound)=%s' % (q, byq[q]['cnt'], byq[q]['min']))


def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))


def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


def Slack(q, n):
    return (Phi(q, n) - Bfun(q, n)) - (Phi(q - 1, n) - Bfun(q - 1, n))


def Fk(q, n, k):
    return q * comb(n + k - 2, k) - (n - 1) * comb(n + k - 2, k - 1) - comb(n + q - 3, q - 1)


# exact inputs used by the depth-23..26 assembly:
#  (a) B_q(n) = Phi_q(n) for n >= q   (used for n >= q+1 via Corollary 4.4)
for q in range(23, 27):
    for n in range(q, q + 40):
        assert Bfun(q, n) == Phi(q, n), (q, n)
    print('B_q(n)=Phi_q(n) for q=%d, n=%d..%d: OK' % (q, q, q + 39))
#  (b) truncation-defect table q<=60 (same as m5) on the interval check
for q in range(4, 61):
    hold = []
    for n in range(2, q + 6):
        mx = max(Fk(q, n, k) for k in range(2, q + 1))
        noB = -(n - 1) * n - comb(n + q - 3, q - 1)
        if max(mx, noB) <= Slack(q, n):
            hold.append(n)
    if q >= 17:
        lo = (q + 3) // 2
        interval = list(range(lo, q - 1))
        inint = [n for n in hold if lo <= n <= q - 2]
        assert inint == interval, (q, inint, interval)
print('truncation-defect interval ceil((q+2)/2)..q-2 holds for 17<=q<=60: OK')
print('INPUT CHECKS PASSED')
