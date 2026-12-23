#!/usr/bin/env python3
"""Independent audit of m5/new analytic t=35 lemmas L1,L2,L3 on m7/d4
small-q survivor outputs and A1=1 branch cases.

Verifies with exact integer arithmetic:
  L1: k=3, order-3 top-2 closure + A3-1 > max rest => D <= 2m/3 => W>0.
  L2: k=3 dominance-holding with unique top + Trest=1 => D<=m/2+4 => W>=0
      at smallest even m>=max(20,h+1) (monotone increasing in m).
  L3: k=4 dominance-holding unique top + q-A1-Ai-1 > Mmu => odd +u set
      obstruction => impossible (D<=m/2? sufficiently killed).
Also tests L1 applicability to the A1=1,k=3 df branch enumeration.
All exact Python integers; no floating point.
"""
import os, sys, json, time
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
M7 = os.path.join(REPO, '.ultramath', 'smxz9scs6', 'm7')
sys.path.insert(0, HERE)
import audit_t35_smallq as SQ
import audit_t35_core as CORE

T = 35


def parse(name):
    fn = os.path.join(M7, 'work', f'sq35_{name.lower()}.out')
    summaries, rows = SQ.parse_rows(fn)
    return [r for r in rows if '_SURV' in r['kind']]


def audit_L1_L2_L3():
    res = {}
    # K3: L1
    rows = parse('K3')
    k3_ok = 0; k3_c1_fail = []
    for r in rows:
        q = r['q']; As = sorted(r['A']); A1, A2, A3 = As[:3]
        Mmu = max(list(r['mu']) + [0])
        M0 = max(q - A3, Mmu)
        closure = (q - A1 - A2 - 1 > M0) and (q - 2 * A1 - 1 > M0)
        c1 = A3 - 1 > Mmu
        if closure and c1:
            k3_ok += 1
        else:
            k3_c1_fail.append((q, As, r['mu'], closure, c1))
    res['K3_L1'] = dict(total=len(rows), killed=k3_ok, residual=len(k3_c1_fail),
                        residual_sample=k3_c1_fail[:5])
    # K3DH: L2
    rows = parse('K3DH')
    k3dh_ok = 0; k3dh_fail = []
    for r in rows:
        q = r['q']; As = sorted(r['A']); A1, A2, A3 = As[:3]
        mu = r['mu']; h = r['h']
        Mmu = max(list(mu) + [0])
        Mother = max(q - A2, q - A3, Mmu)
        inv = q - 2 * A1 - 1 > Mother
        Trest = sum(1 for x in mu if x >= A2 - 1)
        m0 = max(20, h + 1)
        if m0 % 2:
            m0 += 1
        Delta = 2 * q + T
        Dbound = m0 // 2 + 4
        boundpos = m0 * Delta - Dbound * (q + Delta) >= 0
        if inv and Trest == 1 and boundpos:
            k3dh_ok += 1
        else:
            k3dh_fail.append((q, As, mu, inv, Trest, boundpos))
    res['K3DH_L2'] = dict(total=len(rows), killed=k3dh_ok, residual=len(k3dh_fail),
                          residual_sample=k3dh_fail[:5])
    # K4DH: L3
    rows = parse('K4DH')
    k4_ok = 0; k4_fail = []
    for r in rows:
        q = r['q']; As = sorted(r['A']); A1 = As[0]; mu = r['mu']
        Mmu = max(list(mu) + [0])
        Mother = max([q - As[1], q - As[2], q - As[3], Mmu])
        inv = q - 2 * A1 - 1 > Mother
        targ = all(q - A1 - As[i] - 1 > Mmu for i in (1, 2, 3))
        if inv and targ:
            k4_ok += 1
        else:
            k4_fail.append((q, As, mu, inv, targ))
    res['K4DH_L3'] = dict(total=len(rows), killed=k4_ok, residual=len(k4_fail),
                          residual_sample=k4_fail[:5])
    return res


def parts_le_tuple(rem, mx):
    if rem == 0:
        return ((),)
    if rem < 0 or mx <= 0:
        return ()
    mx = min(mx, rem)
    out = []
    for first in range(mx, 0, -1):
        for rest in parts_le_tuple(rem - first, first):
            out.append((first,) + rest)
    return tuple(out)


def audit_A1_L1():
    """Enumerate A1=1,k=3 df branch and test L1 closure+c1 applicability."""
    total = bm_nonzero = l1_killed = bm_closure = 0
    m7_remaining = Counter()
    for q in range(41, 2 * T + 12):
        maxrest = (q - 2) // 2
        for A2 in range(1, 5):
            for A3 in range(A2, (q + 1) // 2 + 1):
                R = T + 1 + A2 + A3 - q
                if R < 0:
                    continue
                for mu in parts_le_tuple(R, maxrest):
                    lam = [q - 1, q - A2, q - A3] + list(mu)
                    h, pa, pp, pm, zp = CORE.pair_counts_ind(lam, q)
                    bm = CORE.bad_m_ind(q, T, h, pa, pp, pm, zp)
                    total += 1
                    if not bm:
                        continue
                    bm_nonzero += 1
                    Mmu = mu[0] if mu else 0
                    A1 = 1
                    # closure assumed by m8/settle; check
                    M0 = max(q - A3, Mmu)
                    closure = (q - A1 - A2 - 1 > M0) and (q - 2 * A1 - 1 > M0)
                    c1 = A3 - 1 > Mmu
                    if closure:
                        bm_closure += 1
                    if closure and c1:
                        l1_killed += 1
                    else:
                        # classify remainder using m7 settle rules
                        m7_remaining['no_l1'] += 1
    return dict(cases=total, bm_nonzero=bm_nonzero, closure_bm=bm_closure,
                L1_killed=l1_killed, remaining=bm_nonzero - l1_killed)


def main():
    t0 = time.time()
    res = audit_L1_L2_L3()
    res['A1_branch'] = audit_A1_L1()
    out = dict(result=res, elapsed_seconds=round(time.time() - t0, 1),
               status="M5 ANALYTIC LEMMAS AUDIT DONE")
    json.dump(out, open(os.path.join(HERE, 'audit_m5_lemmas_summary.json'), 'w'),
              indent=1, sort_keys=True)
    print(json.dumps(out, indent=1, sort_keys=True))


if __name__ == '__main__':
    main()
