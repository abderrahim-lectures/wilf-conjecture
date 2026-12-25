#!/usr/bin/env python3
"""Independent exact integer row-level verifier for the (q=6, |L|=42)
necessary-condition list.

Written from the definitions of TB3 section 1 (results/topheavy-beyond-3.md)
and the row format:
  L, alpha_1..alpha_{q-1}, p_2..p_{q-1}, n, D, delta, alpha_q, p_q, m, e, rho, 0, 0
Exact Python integers only; no floating point.

Checks, independently of m7's C++ verifier:
  * row arity, L, tail zeros;
  * p_1 = alpha_1 + 1 and exact identities for n, D (=H-n), delta, L, m, e;
  * (N1), (N2);
  * exact p_q interval criterion (including aq(q+delta) > (n-1)H);
  * rho interval, W(S) < 0 <= W(T), and exact W/W0 identities;
  * depth bounds W0(S) >= Phi_q(n) and W0(T) >= Phi_{q-1}(nT);
  * (N5) level-pair carry caps for eta_i (2<=i<=q-1) and alpha_q;
  * alpha_1 <= r* = m-1-rho and all narrowed rho lower bounds.
Usage: python3 scripts/verify_rows_indep.py <rows.txt> [q] [expected_L]
"""
import sys, time

def comb_small(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    r = 1
    for i in range(1, k + 1):
        r = r * (n - k + i) // i
    return r

def Phi(q, n):
    return n * n - comb_small(n + q - 2, q - 1)

def ceil_div(a, b):
    # b > 0, exact integer ceiling
    return -((-a) // b)

def main():
    fn = sys.argv[1]
    q = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    expected_L = int(sys.argv[3]) if len(sys.argv) > 3 else 42
    arity = 2 * q + 8
    rows = 0
    bad = 0
    bad_msgs = []
    t0 = time.time()
    with open(fn) as f:
        for lineno, line in enumerate(f, 1):
            if not line.strip():
                continue
            rows += 1
            v = list(map(int, line.split()))
            if len(v) != arity:
                bad += 1
                if len(bad_msgs) < 10:
                    bad_msgs.append((lineno, 'arity', len(v)))
                continue
            L = v[0]
            a = [0] + v[1:q]             # a[1..q-1] = alpha_1..alpha_{q-1}
            ps = list(v[q:2 * q - 2])    # p_2..p_{q-1}
            idx = 2 * q - 2
            n, D, delta, aq, pq, m, e, rho = v[idx:idx + 8]
            p = [0] * q
            p[1] = a[1] + 1
            for i in range(2, q):
                p[i] = ps[i - 2]
            ok = True
            why = ''
            # basic action/identity checks
            if v[idx + 8] != 0 or v[idx + 9] != 0:
                ok = False; why = 'tail'
            if L != expected_L:
                ok = False; why = 'L'
            if ok:
                if a[1] < 0:
                    ok = False; why = 'a1neg'
                for i in range(2, q):
                    if a[i] < 0 or p[i] < 0 or p[i] > a[i]:
                        ok = False; why = 'prange'; break
                if aq < 1 or pq < 0:
                    ok = False; why = 'aqpq'
            if ok:
                n2 = p[1] + sum(p[2:q])
                D2 = sum(a[i] - p[i] for i in range(2, q))
                delta2 = sum((q - 1 - i) * a[i] for i in range(1, q - 1))
                L2 = q + sum((q - i) * a[i] for i in range(1, q))
                H = 1 + sum(a[1:q])
                if n != n2: ok = False; why = 'n'
                elif D != D2: ok = False; why = 'D'
                elif delta != delta2: ok = False; why = 'delta'
                elif L != L2: ok = False; why = 'Lid'
                elif m != H + aq + pq: ok = False; why = 'm'
                elif e != n + pq: ok = False; why = 'e'
            if ok:
                # (N1)
                if n < 5 or m < 20 or 3 * e >= m or rho < 0 or rho > m - 2:
                    ok = False; why = 'N1'
            if ok:
                nT = n - p[q - 1]
                # (N2)
                if aq < 1 or nT < 2 or delta < q // 2 - 1:
                    ok = False; why = 'N2'
            if ok:
                A0 = (q - n) * D + q * aq - n * (n - 1 + delta)
                B0 = (q - 1) * D - (n + aq) * delta
                # exact p_q criterion
                if not (aq * (q + delta) > (n - 1) * H):
                    ok = False; why = 'crit0'
                else:
                    pmax1 = (A0 - 1) // (H + delta - 1)
                    pmax2 = (A0 - B0 - 1) // (H - 1)
                    num = B0 - H - aq + 1
                    pmin = max(0, -((-num) // (delta + 1)))
                    pmax3 = (H + aq - 3 * n - 1) // 2
                    pmax = min(pmax1, pmax2, pmax3)
                    if not (pmin <= pq <= pmax):
                        ok = False; why = 'pinterval'
            if ok:
                A = A0 - pq * (H + delta - 1)
                B = B0 - pq * delta
                lo = max(0, B)
                hi = min(A - 1, m - 1, m - 2)
                if rho < lo or rho > hi:
                    ok = False; why = 'rho_AB'
                elif not (rho - A < 0):
                    ok = False; why = 'WS'
                elif not (rho - B >= 0):
                    ok = False; why = 'WT'
            if ok:
                c = q * m - rho
                # exact W identities
                if e * L - c != rho - A:
                    ok = False; why = 'W_identity'
                W0 = n * L - q * (m - pq) + rho
                if W0 != rho - A0:
                    ok = False; why = 'W0_identity'
                if W0 < Phi(q, n):
                    ok = False; why = 'N3_S'
                LT = (q - 1) + delta
                pT = p[q - 1] + pq + aq
                W0T = nT * LT - (q - 1) * (m - pT) + rho
                if W0T != rho - (B + pT * delta):
                    ok = False; why = 'W0T_identity'
                if W0T < Phi(q - 1, nT):
                    ok = False; why = 'N3_T'
            if ok:
                # (N5) caps
                for i in range(2, q + 1):
                    tot = 0
                    for kappa in (-1, 0, 1):
                        s = 0
                        for j in range(1, q):
                            k = i - kappa - j
                            if k < j or k > q - 1 or k < 1:
                                continue
                            if kappa == -1 and (j == 1 or k == 1):
                                continue
                            if j == k:
                                s += a[j] * (a[j] + 1) // 2
                            else:
                                s += a[j] * a[k]
                        if s == 0:
                            continue
                        if kappa == -1:
                            ln = rho
                        elif kappa == 0:
                            ln = m
                        else:
                            ln = m - rho - 1
                            if ln < 0: ln = 0
                        tot += ln if ln < s else s
                    if i < q:
                        if a[i] - p[i] > tot:
                            ok = False; why = 'N5_eta'; break
                    else:
                        if aq > tot:
                            ok = False; why = 'N5_aq'; break
            if ok:
                rstar = m - 1 - rho
                if a[1] > rstar:
                    ok = False; why = 'a1_rstar'
                else:
                    lo2 = max(lo, A0 + Phi(q, n))
                    if rho < lo2:
                        ok = False; why = 'rho_lo2'
                    elif rho < B + pT * delta + Phi(q - 1, nT):
                        ok = False; why = 'rho_lo3'
            if not ok:
                bad += 1
                if len(bad_msgs) < 10:
                    bad_msgs.append((lineno, why))
    dt = time.time() - t0
    for msgs in bad_msgs:
        print('BAD', *msgs)
    print(f'verify_rows_indep q={q} L={expected_L} rows={rows} bad={bad} time={dt:.1f}s')
    return 0 if bad == 0 else 1

if __name__ == '__main__':
    sys.exit(main())
