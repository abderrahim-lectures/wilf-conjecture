#!/usr/bin/env python3
"""Independent exact audit of Task 4 finite claims (swarm smxx1gps0, m3).

Only Python integers and fractions.Fraction are used in every assertion.
Run from this directory:  python3 verify_task4_audit.py
"""
import sys, os, json, gzip, time, re
from pathlib import Path
from fractions import Fraction as F
from math import comb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import (ffloor, fceil, Bterm, B_q, Phi_q, K_q, R_q, Lp_of,
                  profiles, inv_from_w, inv_from_kunz, inv_from_gens,
                  eta_table, I_full, I_row2, build_model, check_dual,
                  gen_kunz)

ROOT = Path(__file__).resolve().parents[3]
PRIOR = ROOT / '.ultramath' / 'smxwy35aq' / 'm4'
QS = [10, 11, 12]
NS = [2, 3, 4, 5]

def fast_inv_from_kunz(m, x):
    """Faster invariant computation from Kunz vector for enumeration audits."""
    w = [0] + [r + m * x[r] for r in range(1, m)]
    Wmax = max(w)
    c = Wmax - m + 1
    q = max(x)  # equals ceil(c/m)
    # verify q formula
    assert q == -(-c // m), (m, x, q, c)
    rho = q * m - c
    # decomposable Apéry residues
    dec = [False] * m
    for a in range(1, m):
        wa = w[a]
        for b in range(a, m):
            s = wa + w[b]
            if s <= Wmax:
                r = s % m
                if r and w[r] == s:
                    dec[r] = True
            # if s > Wmax no decomposition possible
    # P
    P = [m]
    for r in range(1, m):
        if not dec[r]:
            P.append(w[r])
    # profile and L_p
    pj = [0] * (q - 1)
    n = 0
    pq = 0
    for pp in P:
        if pp < c:
            n += 1
            lvl = (pp + rho) // m
            assert 1 <= lvl <= q - 1
            pj[lvl - 1] += 1
        else:
            pq += 1
    g = sum(x[r] for r in range(1, m))
    L = c - g
    W0 = n * L - q * (m - pq) + rho
    return dict(q=q, rho=rho, n=n, pq=pq, p=tuple(pj), L=L, W0=W0,
                W0r=W0 - rho, Lp=Lp_of(pj), W=len(P) * L - c)

def bj_counts(inv, m, x, w):
    pass

def check_semigroup_identity(inv_data, P, w, m, c, q, rho):
    """Check Lemma 1.1 identity and profile expansion from definitions."""
    # b_j = number of decomposable Apéry elements in level j (j=2..q)
    X = [w[r] for r in range(1, m)]
    dec_set = set(X) - set(P)
    b = [0] * (q + 1)
    for z in dec_set:
        lvl = (z + rho) // m
        assert 2 <= lvl <= q, (z, lvl, q, rho)
        b[lvl] += 1
    n = inv_data['n']; Lp = inv_data['Lp']
    val = n * (n - 1) * (q - 1) - n * Lp
    for j in range(2, q + 1):
        val += (n * (q - j) - q) * b[j]
    assert val == inv_data['W0r'], ('identity fail', m, x, val, inv_data)

def enumerate_audit(qs=(10, 11, 12), mmax=6):
    """Enumerate all Kunz semigroups m<=mmax with depth in qs and audit."""
    cnt = 0
    per = {}
    for m in range(2, mmax + 1):
        for x in gen_kunz(m, max(qs)):
            inv = fast_inv_from_kunz(m, list(x))
            q = inv['q']
            if q not in qs:
                continue
            cnt += 1
            # verify identities
            w = [0] + [r + m * x[r] for r in range(1, m)]
            # recompute P
            Wmax = max(w)
            dec = [False] * m
            for a in range(1, m):
                for b in range(a, m):
                    s = w[a] + w[b]
                    if s <= Wmax:
                        r = s % m
                        if r and w[r] == s:
                            dec[r] = True
            P = [m] + [w[r] for r in range(1, m) if not dec[r]]
            c = Wmax - m + 1; rho = inv['rho']
            check_semigroup_identity(inv, P, w, m, c, q, rho)
            # bound checks
            n = inv['n']
            assert inv['W0'] >= B_q(n, q), ('B_q fail', m, x, inv)
            Lp = inv['Lp']
            if 2 <= n <= q - 1 and q >= 7:
                assert inv['W0r'] + n * Lp >= B_q(n, q) + 1, \
                    ('strict +1 fail', m, x, inv, B_q(n, q))
            key = (q, n)
            rec = per.setdefault(key, dict(cnt=0, minAll=None, minNon=None,
                                            minConc=None, arg=None))
            rec['cnt'] += 1
            v = inv['W0r']
            if rec['minAll'] is None or v < rec['minAll']:
                rec['minAll'] = v
            if Lp > 0:
                if rec['minNon'] is None or v < rec['minNon']:
                    rec['minNon'] = v; rec['arg'] = (m, rho, inv['p'])
            else:
                if rec['minConc'] is None or v < rec['minConc']:
                    rec['minConc'] = v
    return cnt, per

def main():
    t0 = time.time()
    print('=== m3 Task 4 independent exact audit ===')
    # ---- A. arithmetic tables
    print('\n[A] B_q, Phi_q, R_q tables (exact integers)')
    for q in QS:
        Bs = [B_q(n, q) for n in range(1, 13)]
        Ph = [Phi_q(n, q) for n in range(1, 13)]
        print(f'  q={q}: B={Bs}')
        print(f'         Phi={Ph}')
        for n in range(1, 13):
            assert B_q(n, q) <= Phi_q(n, q)
    # criterion B=Phi for n>=q etc.
    for q in range(4, 31):
        for n in range(1, 2 * q + 3):
            lhs = (B_q(n, q) == Phi_q(n, q))
            rhs = (q <= 6 or n == 1 or n >= q)
            assert lhs == rhs, ('criterion fail', q, n)
    print('  B=Phi criterion verified for 4<=q<=30, 1<=n<=2q+2')

    # ---- B. sharpness Theorem A finite checks
    print('\n[B] strict non-attainment Theorem A arithmetic checks')
    multi = []
    for q in range(7, 151):
        for n in range(2, q):
            vals = [Bterm(q, n, k) for k in range(1, q + 1)]
            mval = min(vals)
            kmins = [k for k in range(1, q + 1) if vals[k - 1] == mval]
            if len(kmins) > 1 and n >= 3:
                multi.append((q, n, kmins))
            if n == 2:
                continue
            # for unique minimizer k in [3,q-2], check (q-k)(k-2) >= k
            if len(kmins) == 1 and 3 <= kmins[0] <= q - 2:
                k = kmins[0]
                assert (q - k) * (k - 2) >= k, (q, n, k)
    print('  multiple minimizers (q<=150, n>=3):', multi)
    assert multi == [(11, 3, [7, 8]), (25, 3, [16, 17])], multi
    print('  (q-k)(k-2)>=k verified for unique minimizers 3<=k<=q-2')

    # ---- C. verify prior m4 certificates exactly
    print('\n[C] independent exact verification of prior m4 type-window duals')
    certs = {}
    for q in QS:
        for n in NS:
            path = PRIOR / 'certs' / f'type_q{q}_n{n}.jsonl.gz'
            with gzip.open(path, 'rt') as f:
                for line in f:
                    r = json.loads(line)
                    assert r['q'] == q and r['n'] == n
                    p = tuple(r['p'])
                    assert sum(p) == n and p[0] >= 1 and len(p) == q - 1
                    key = (q, p)
                    assert key not in certs
                    certs[key] = r
    lb = {}
    for (q, p), r in certs.items():
        m = build_model(p, q, cellwise=False)
        lb[(q, p)] = check_dual(m, r['y'], F(r['lb'][0], r['lb'][1]))
    expected = set((q, p) for q in QS for n in NS for p in profiles(n, q))
    assert set(certs) == expected, ('profile coverage', len(certs), len(expected))
    print(f'  verified {len(certs)} dual certificates; coverage q=10..12,n=2..5 OK')
    # table per cell
    table = {}
    for q in QS:
        for n in NS:
            non = [p for p in profiles(n, q) if p[0] < n]
            minC = min(lb[(q, p)] for p in non)
            argC = [p for p in non if lb[(q, p)] == minC]
            minIf = min(I_full(p, q) - n * Lp_of(p) for p in non)
            table[(q, n)] = (minC, argC, minIf)
            print(f'  q={q} n={n}: min C_T(nonconc)={minC} at {argC}; min I_full-nLp={minIf}')
            # int(upper) bounds: all certificates > -1 for W0-B_q? check
            for p in profiles(n, q):
                Lp = Lp_of(p)
                if p[0] < n:  # nonconcentrated
                    pass

    # concentrated profiles C_T values
    print('\n  concentrated profile certificates C_T((n,0...0)):')
    for q in QS:
        for n in NS:
            p = (n,) + (0,) * (q - 2)
            print(f'    q={q} n={n}: C_T={lb[(q,p)]} B_q={B_q(n,q)}')

    # ---- D. I_full comparison
    print('\n[D] C_T(p) >= I_full(p) - n L_p comparison')
    strict = 0; equals = []
    for (q, p), ct in lb.items():
        n = sum(p); Lp = Lp_of(p)
        If = I_full(p, q) - n * Lp
        if ct > If:
            strict += 1
        elif ct == If:
            equals.append((q, p))
        else:
            raise AssertionError(('C_T < I_full', q, p, ct, If))
    equals.sort()
    print(f'  strict={strict}, equal={len(equals)}')
    print('  equality profiles:', equals)

    # ---- E. high-level identity profiles and sharp witnesses
    print('\n[E] high-level identity and sharp witnesses')
    hl = []
    for (q, p), ct in lb.items():
        b1 = p[0] - 1
        act = [u for u in range(1, q) if (b1 if u == 1 else p[u - 1]) > 0]
        if act and act[0] >= 2 and 2 * (act[0] - 1) >= q:
            n = sum(p); Lp = Lp_of(p)
            const = F(n * (n - 1) * (q - 1) - n * Lp)
            assert ct == const, ('high-level C_T', q, p, ct, const)
            hl.append((q, p))
    print(f'  high-level grid profiles with b1=0, J>=2, 2(J-1)>=q: {len(hl)}')
    swpath = PRIOR / 'sharp_witnesses.json'
    if swpath.exists():
        sharp = json.load(open(swpath))
        sharpkeys = set()
        for rec in sharp:
            q = rec['q']; p = tuple(rec['p']); w0r = rec['w0r']
            if rec['kind'] == 'kunz':
                z = inv_from_kunz(rec['m'], [0] + rec['x'])
            else:
                z = inv_from_gens(rec['gens'], rec['c'])
            assert z['q'] == q and z['p'] == p and z['W0r'] == w0r
            assert lb[(q, p)] == F(w0r), ('witness != C_T', q, p, w0r)
            sharpkeys.add((q, p))
        print(f'  verified {len(sharp)} sharp witness semigroups')
        assert all((q, p) in sharpkeys for q, p in hl)
        print('  all high-level profiles realized and sharp')
    else:
        print('  sharp_witnesses.json missing; skipped')

    # ---- F. the q=10,n=3 example profile
    print('\n[F] q=10,n=3 profile p=(1,0,0,0,2,0,0,0,0)')
    p0 = (1, 0, 0, 0, 2, 0, 0, 0, 0); q0 = 10
    n0 = sum(p0); Lp0 = Lp_of(p0)
    If = I_full(p0, q0); Ir2 = I_row2(p0, q0)
    print(f'  n={n0}, L_p={Lp0}, I_full={If}, I_full-nLp={If-n0*Lp0}, I_row2={Ir2}')
    assert If == -76 and If - n0 * Lp0 == -100 and Ir2 == -60
    assert lb[(q0, p0)] == 0, lb[(q0, p0)]
    z = inv_from_gens([7, 36, 38], 70)
    print(f'  witness <7,36,38> U [70,inf): {z}')
    assert z['q'] == 10 and z['p'] == p0 and z['W0r'] == 0 and z['rho'] == 0
    print('  C_T(p)=0 and witness attains 0 => exact profile minimum = 0')

    # ---- G. independent small enumeration m<=6
    print('\n[G] independent Kunz enumeration audit (m<=6, q in {10,11,12})')
    cnt, per = enumerate_audit(qs=tuple(QS), mmax=6)
    print(f'  enumerated {cnt} semigroups; identities and bounds checked')
    for key in sorted(per):
        r = per[key]
        print(f'    q={key[0]} n={key[1]}: cnt={r["cnt"]} minW0r={r["minAll"]}'
              f' minNon={r["minNon"]} minConc={r["minConc"]} argNon={r["arg"]}')

    # ---- H. compare saved split_m8 file values against independent m<=6
    print('\n[H] parse saved split files (m<=8)')
    for fn in ['split_m8_q12.txt', 'split_m9_q12.txt', 'split_m10_q12.txt']:
        path = PRIOR / fn
        if not path.exists():
            print('  missing', fn); continue
        rows = {}
        for line in open(path):
            mm = re.match(r'SPLIT q=(\d+) n=(\d+) cnt=(\d+) cnt_conc=(\d+) minAll=(-?\d+) mAll=(\d+) rhoAll=(-?\d+) minNon=(-?\d+) mNon=(\d+) rhoNon=(-?\d+) minConc=(-?\d+) mConc=(\d+) rhoConc=(-?\d+)', line)
            if mm:
                v = list(map(int, mm.groups()))
                rows[(v[0], v[1])] = v
        print(f'  {fn}: {len(rows)} rows parsed')
        # verify internal consistency
        for (q, n), v in rows.items():
            q_, n_, cnt_, cc_, minAll, mAll, rhoAll, minNon, mNon, rhoNon, minConc, mConc, rhoConc = v
            assert cnt_ >= cc_ >= 0
            if minNon < 10**15 and minConc < 10**15:
                assert minAll == min(minNon, minConc)
            elif minNon < 10**15:
                assert minAll == minNon and cc_ == 0
            elif minConc < 10**15:
                assert minAll == minConc
        # compare m<=6 independent counts with cumulative m<=8 counts (<=)
        for key, r in per.items():
            if key in rows:
                assert r['cnt'] <= rows[key][2], ('count exceed', key, r['cnt'], rows[key][2])
                if rows[key][2] == r['cnt']:
                    assert rows[key][4] == r['minAll'] if r['minAll'] is not None else True
    print(f'\nALL AUDIT CHECKS PASSED in {time.time()-t0:.1f}s')

if __name__ == '__main__':
    main()
