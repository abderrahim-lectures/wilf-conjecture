#!/usr/bin/env python3
"""Audit of the m8 finite enumeration (support-{1,2}, n=3):
  * parse and check the four saved logs (q=8 M=120, q=9 M=182; unfiltered
    and coprime-filtered);
  * independent brute-force enumeration over all pairs (b0,b1) for small
    (Q,M), compared with the two C++ binaries (unfiltered and gcd-filtered);
  * verify the coordinator erratum example and all log witness tuples from
    definitions.
Exact Python integers only.
"""
import os, sys, subprocess, heapq, math
from math import comb, gcd

HERE = os.path.dirname(os.path.abspath(__file__))
_root=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
ROOT = _root if os.path.isdir(os.path.join(_root,'.ultramath')) else os.path.abspath(os.path.join(HERE,'..','..','..'))
PKG = os.path.join(_root,'v14','research','corrected-depth-4')
if not os.path.isdir(PKG):
    PKG = os.path.join(ROOT,'research','corrected-depth-4')

def brute(Q, M, gcd_filter=False):
    counts = [0, 0, 0]
    best = [None, None, None]
    wit = [None, None, None]
    for m in range(2, M + 1):
        for rho in range(m):
            c = Q * m - rho
            cand = [b for b in range(m + 1, c) if b % m != 0]
            for i, b0 in enumerate(cand):
                for b1 in cand[i + 1:]:
                    if gcd_filter and gcd(m, gcd(b0, b1)) != 1:
                        continue
                    # b1 primitive wrt <m,b0>
                    reach1 = [False] * (b1 + 1)
                    reach1[0] = True
                    for x in range(1, b1 + 1):
                        reach1[x] = ((x >= m and reach1[x - m]) or
                                     (x >= b0 and reach1[x - b0]))
                    if reach1[b1]:
                        continue
                    # exact conductor c: c-1 not in <m,b0,b1>
                    reach = [False] * c
                    reach[0] = True
                    for x in range(1, c):
                        reach[x] = ((x >= m and reach[x - m]) or
                                    (x >= b0 and reach[x - b0]) or
                                    (x >= b1 and reach[x - b1]))
                    if reach[c - 1]:
                        continue
                    l0 = (b0 + rho) // m
                    l1 = (b1 + rho) // m
                    if l0 not in (1, 2) or l1 not in (1, 2):
                        continue
                    p1 = 1 + (l0 == 1) + (l1 == 1)
                    p2 = (l0 == 2) + (l1 == 2)
                    pid = {(3, 0): 0, (2, 1): 1, (1, 2): 2}[(p1, p2)]
                    atoms = [m, b0, b1]
                    p_q = 0
                    for x in range(c, c + m):
                        dec = False
                        for p in atoms:
                            if p < x:
                                y = x - p
                                if y >= c or reach[y]:
                                    dec = True
                                    break
                        if not dec:
                            atoms.append(x)
                            p_q += 1
                    L = sum(reach)
                    W0 = 3 * L - Q * (m - p_q) + rho
                    counts[pid] += 1
                    if best[pid] is None or W0 < best[pid] or (
                            W0 == best[pid] and m < wit[pid][0]):
                        best[pid] = W0
                        wit[pid] = (m, rho, b0, b1, W0)
    return counts, best, wit

def parse_bin_output(txt):
    counts = [None] * 3; best = [None] * 3; wit = [None] * 3
    for line in txt.splitlines():
        for pid in range(3):
            pre = f'prof{pid} count='
            if line.startswith(pre):
                parts = line.split()
                counts[pid] = int(parts[1].split('=')[1])
                best[pid] = int(parts[2].split('=')[1])
                m = int(parts[3].split('=')[1]); rho = int(parts[4].split('=')[1])
                u = int(parts[5].split('=')[1]); v = int(parts[6].split('=')[1])
                wit[pid] = (m, rho, u, v)
    return counts, best, wit

def main():
    # ---------- saved logs ----------
    logs = {
        'finite_q8_n3_M120.log': dict(Q=8, M=120, counts=[6342410, 20688842, 21901143],
                                     best=[-6, 1, -3], box='all valid support-{1,2} semigroups'),
        'finite_q8_n3_M120_coprime.log': dict(Q=8, M=120, counts=[5251502, 17249197, 18266319],
                                              best=[-6, 1, -3], box='coprime-generator gcd(m,b0,b1)=1 support-{1,2} configurations'),
        'finite_q9_n3_M182.log': dict(Q=9, M=182, counts=[35778893, 115053605, 120292030],
                                      best=[-9, 0, -1], box='all valid support-{1,2} semigroups'),
        'finite_q9_n3_M182_coprime.log': dict(Q=9, M=182, counts=[29738026, 96053473, 100446533],
                                              best=[-9, 0, -1], box='coprime-generator gcd(m,b0,b1)=1 support-{1,2} configurations'),
    }
    def lpath(fn):
        p = os.path.join(PKG, 'logs', fn)
        if not os.path.exists(p):
            p = os.path.join(PKG, 'audit_m8_support_farey', 'logs', fn)
        return p
    for fn, exp in logs.items():
        txt = open(lpath(fn)).read()
        head = f"q={exp['Q']} n=3 exhaustive over {exp['box']} with m <= {exp['M']}"
        assert head in txt, (fn, 'header', head)
        c, b, w = parse_bin_output(txt)
        assert c == exp['counts'], (fn, c, exp['counts'])
        assert b == exp['best'], (fn, b, exp['best'])
        assert f"global_min_W0={min(exp['best'])}" in txt
        assert 'FINITE SUPPORT CHECK PASSED' in txt
        # verify each witness tuple from the printed log w.r.t. profile/W0
        for pid in range(3):
            m, rho, u, v = w[pid]
            if pid == 0:
                b0, b1 = m + u, m + v
            elif pid == 1:
                b0, b1 = m + u, 2 * m + v
            else:
                b0, b1 = 2 * m + u, 2 * m + v
            r = eval_small(m, exp['Q'], rho, b0, b1)
            assert r is not None and r['pid'] == pid and r['W0'] == exp['best'][pid], (fn, pid, r)
            # in the coprime-filtered log the witness must be coprime
            iscop = (gcd(m, gcd(b0, b1)) == 1)
            if 'coprime' in fn:
                assert iscop, (fn, pid, m, b0, b1)
        print(f'LOG PASS {fn}: counts/best/witnesses verified exactly')

    # ---------- independent brute force vs the two binaries, small (Q,M) ----------
    bins = {
        False: os.path.join(PKG, 'work', 'finite_support'),
        True: os.path.join(PKG, 'work', 'finite_support_coprime'),
    }
    for Q, M in [(8, 12), (8, 15), (9, 10), (9, 12)]:
        for gf in (False, True):
            if not os.path.exists(bins[gf]):
                print(f'BRUTE-FORCE SKIP (no binary {bins[gf]}): compile the C++ source from the corrected-depth-4 audit_m8_support_farey package')
                continue
            txt = subprocess.run([bins[gf], str(Q), str(M)], capture_output=True,
                                 text=True, check=True).stdout
            bc, bb, bw = parse_bin_output(txt)
            cc, cb, cw = brute(Q, M, gcd_filter=gf)
            assert bc == cc, (Q, M, gf, 'counts', bc, cc)
            bb2 = [None if (bc[i] == 0 and bb[i] == 4 * 10 ** 18) else bb[i]
                   for i in range(3)]
            assert bb2 == cb, (Q, M, gf, 'mins', bb, cb)
            # binary witness valid and attains min
            for pid in range(3):
                if bw[pid][0]:
                    m, rho, u, v = bw[pid]
                    if pid == 0:
                        b0, b1 = m + u, m + v
                    elif pid == 1:
                        b0, b1 = m + u, 2 * m + v
                    else:
                        b0, b1 = 2 * m + u, 2 * m + v
                    r = eval_small(m, Q, rho, b0, b1)
                    assert r is not None and r['pid'] == pid and r['W0'] == bb2[pid]
            print(f'BRUTE-FORCE PASS Q={Q} M={M} gcd_filter={gf}: counts={cc} mins={cb}')

    # ---------- erratum example ----------
    r = eval_small(26, 8, 0, 70, 72)
    assert r is not None and r['pid'] == 2 and r['pf'] == [1, 2, 0, 0, 0, 0, 0]
    assert gcd(26, gcd(70, 72)) == 2
    print(f'ERRATUM EXAMPLE PASS: m=26 rho=0 b=(70,72) gcd=2 valid, profile=(1,2,0^5), W0={r["W0"]}')
    print('AUDIT_ENUMERATE PASSED')

def eval_small(m, Q, rho, b0, b1):
    """From-definitions evaluation of one triple (m,b0,b1), return dict or None."""
    c = Q * m - rho
    if not (0 < m < b0 < b1 < c) or b0 % m == 0 or b1 % m == 0:
        return None
    reach1 = [False] * (b1 + 1)
    reach1[0] = True
    for x in range(1, b1 + 1):
        reach1[x] = ((x >= m and reach1[x - m]) or (x >= b0 and reach1[x - b0]))
    if reach1[b1]:
        return None
    reach = [False] * c
    reach[0] = True
    for x in range(1, c):
        reach[x] = ((x >= m and reach[x - m]) or
                    (x >= b0 and reach[x - b0]) or
                    (x >= b1 and reach[x - b1]))
    if reach[c - 1]:
        return None
    lv0 = (b0 + rho) // m
    lv1 = (b1 + rho) // m
    if lv0 not in (1, 2) or lv1 not in (1, 2):
        return None
    p1 = 1 + (lv0 == 1) + (lv1 == 1)
    p2 = (lv0 == 2) + (lv1 == 2)
    pid = {(3, 0): 0, (2, 1): 1, (1, 2): 2}[(p1, p2)]
    atoms = [m, b0, b1]
    p_q = 0
    for x in range(c, c + m):
        dec = False
        for p in atoms:
            if p < x:
                y = x - p
                if y >= c or reach[y]:
                    dec = True
                    break
        if not dec:
            atoms.append(x)
            p_q += 1
    L = sum(reach)
    W0 = 3 * L - Q * (m - p_q) + rho
    pf = [0] * (Q - 1)
    pf[0] = p1; pf[1] = p2
    return dict(W0=W0, p_q=p_q, pid=pid, pf=pf, L=L)

if __name__ == '__main__':
    main()
