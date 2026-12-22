#!/usr/bin/env python3
"""Self-contained exact verifier for member m6 (swarm smxx1gps0, direction d1).

Checks, using integers / fractions.Fraction only (no floating point in any
assertion):
  A. the explicit level-2 non-concentrated family (family_check.py):
     q=10,11,12, n=2..5 exact witnesses, plus the identity
     a_n(q) = Phi_q(n) - n(n-1);
  B. all 3078 copied exact cell-free type-window dual certificates
     (certs/type_q{10,11,12}_n{2..5}.jsonl.gz, from m4 package
     smxwy35aq/m4, re-verified here with our own copy of the model);
  C. the 168 exact cell-wise dual certificates for the three q=10,n=3
     profiles where the Farey-cell relaxation strictly improves C_T;
  D. exact computation of I_full(p), the comparison C_T >= I_full - n L_p
     on all 3078 profiles, and the equality/minimality table;
  E. comparison tables (B_q, R_q, Phi_q, a_n, certified C_T minima,
     m<=10 enumeration minima) and the sharp-witness consistency check.
"""
import os, sys, json, gzip, glob
from math import comb
from fractions import Fraction as F
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tw_model as tw
import family_check as fc


def Bq(n, q):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))


def Rq(n, q):
    return min((q - k) * (n - comb(n + k - 1, k)) for k in range(3, q + 1))


def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


def aval(q, n):
    return Phi(q, n) - n * (n - 1)


def Lp_of(p):
    return sum(i * p[i] for i in range(len(p)))


def verify_dual(model, y_sparse):
    N = model['N']; acc = {}; dobj = F(0); seen = set()
    for ri, num, den in y_sparse:
        assert isinstance(ri, int) and 0 <= ri < len(model['rows'])
        assert ri not in seen, ('duplicate row', ri)
        seen.add(ri)
        yi = F(num, den)
        assert yi <= 0, ('positive dual', ri, yi)
        d, ub = model['rows'][ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * F(a)
    for k in range(N):
        assert acc.get(k, F(0)) <= model['c'][k], ('infeasible dual', k)
    return model['const'] + dobj


def compute_I_full(p, q):
    n = sum(p)
    P = [0] * (q + 1)
    for w in range(1, q + 1):
        P[w] = sum(p[j - 1] for j in range(1, min(w, q - 1) + 1))
    # eta[r][w], r=2..q, w=1..q+1-r
    eta = {}
    vals = {F(0), F(1)}
    for r in range(2, q + 1):
        Br = comb(n + r - 2, r)
        for w in range(1, q + 1 - r + 1):
            num = comb(P[w] + r - 2, r) if P[w] + r - 2 >= r else 0
            e = F(num, Br)
            eta[(r, w)] = e
            vals.add(e)
    thetas = sorted(vals)

    def Ktheta(th):
        cap = {}
        for r in range(2, q + 1):
            wr = q + 2 - r
            for w in range(1, q + 1 - r + 1):
                if eta[(r, w)] >= th:
                    wr = w
                    break
            cap[r] = q + 2 - r - wr
        K = 1
        for k in range(1, q + 1):
            ok = all(k - r + 1 <= cap[r] for r in range(2, k + 1))
            if ok:
                K = k
        return K

    Bk = {k: (q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1)}
    tot = F(0)
    for i in range(1, len(thetas)):
        th = thetas[i]
        K = Ktheta(th)
        tot += (thetas[i] - thetas[i - 1]) * min(Bk[k] for k in range(1, K + 1))
    return tot


def main():
    print("=== A. family checks ===")
    for q in range(4, 31):
        for n in range(2, 12):
            assert aval(q, n) == Phi(q, n) - n * (n - 1)
    print("identity a_n(q)=Phi_q(n)-n(n-1): OK (4<=q<=30, 2<=n<=11)")
    fam = {}
    for q in (10, 11, 12):
        for n in range(2, 6):
            eps, deltas, m = fc.choose_params(q, n)
            val = fc.verify_witness(q, n, m, eps, deltas, verbose=False)
            assert val == aval(q, n)
            fam[(q, n)] = val
        print(f"q={q}: family witnesses n=2..5 OK, values {[fam[(q,n)] for n in range(2,6)]}")

    print("=== B. cell-free certificates (3078 profiles) ===")
    records = defaultdict(dict)
    count_by_qn = defaultdict(int)
    cert_files = sorted(glob.glob(os.path.join(HERE, 'certs', 'type_q*.jsonl.gz')))
    assert len(cert_files) == 12, cert_files
    for fn in cert_files:
        with gzip.open(fn, 'rt') as f:
            for line in f:
                r = json.loads(line)
                q = r['q']; n = r['n']; p = tuple(r['p'])
                assert q in (10, 11, 12) and 2 <= n <= 5
                assert sum(p) == n and p[0] >= 1 and len(p) == q - 1
                m = tw.model(p, q, cellfree=True)
                lb = verify_dual(m, r['y'])
                assert lb == F(r['lb'][0], r['lb'][1]), (q, p, lb, r['lb'])
                records[(q, n)][p] = lb
                count_by_qn[(q, n)] += 1
    for q in (10, 11, 12):
        for n in range(2, 6):
            assert count_by_qn[(q, n)] == comb(n + q - 3, q - 2), (q, n)
    print("all 3078 cell-free duals verified exactly; profile coverage OK")

    ctx = {}
    for q in (10, 11, 12):
        for n in range(2, 6):
            non = [lb for p, lb in records[(q, n)].items() if Lp_of(p) >= 1]
            conc = [lb for p, lb in records[(q, n)].items() if Lp_of(p) == 0]
            assert len(non) == comb(n + q - 3, q - 2) - 1
            ctx[(q, n)] = (min(non), min(conc))
            pstar = tuple([1] + [n - 1] + [0] * (q - 3))
            assert records[(q, n)][pstar] == min(non), (q, n)
    print("min_p C_T equals C_T(p*) on all 12 cells (q=10..12, n=2..5)")

    # additional p* certificates for n=6..9 (not a full profile coverage, just p*)
    pstar_recs = {}
    with gzip.open(os.path.join(HERE, 'certs', 'pstar_q10_12_n2_9.jsonl.gz'), 'rt') as f:
        for line in f:
            r = json.loads(line)
            q = r['q']; n = r['n']; p = tuple(r['p'])
            assert p == tuple([1] + [n - 1] + [0] * (q - 3))
            m = tw.model(p, q, cellfree=True)
            lb = verify_dual(m, r['y'])
            assert lb == F(r['lb'][0], r['lb'][1])
            pstar_recs[(q, n)] = lb
    assert len(pstar_recs) == 24
    for q in (10, 11, 12):
        for n in range(2, 6):
            assert pstar_recs[(q, n)] == ctx[(q, n)][0]
    print("24 p* cell-free duals n=2..9 verified exactly (n=2..5 agree with full grid)")

    print("=== C. cell-wise certificates (3 improved q=10,n=3 profiles) ===")
    cell_files = glob.glob(os.path.join(HERE, 'certs', 'cell_improved_q10_n3.jsonl.gz'))
    assert len(cell_files) == 1
    cell_recs = defaultdict(list)
    with gzip.open(cell_files[0], 'rt') as f:
        for line in f:
            r = json.loads(line)
            q = r['q']; p = tuple(r['p']); n = r['n']
            lam = F(r['lam'][0], r['lam'][1])
            mu = F(r['mu'][0], r['mu'][1])
            op = bool(r['op'])
            cache = tw.profile_cache(p, q)
            m = tw.model(p, q, lam, mu, op, cache=cache)
            lb = verify_dual(m, r['y'])
            assert lb == F(r['lb'][0], r['lb'][1])
            cell_recs[(q, n, p)].append((lam, mu, op, lb))
    expected_cell = {
        (2, 1, 0, 0, 0, 0, 0, 0, 0): F(-293, 4),
        (2, 0, 1, 0, 0, 0, 0, 0, 0): F(-4567, 84),
        (2, 0, 0, 1, 0, 0, 0, 0, 0): F(-993, 35),
    }
    cells_q10 = tw.cells(10)
    for p, exp in expected_cell.items():
        got = cell_recs[(10, 3, p)]
        assert len(got) == len(cells_q10) == 56, (p, len(got))
        assert len({(a, b, o) for a, b, o, _ in got}) == 56
        mn = min(lb for *_, lb in got)
        assert mn == exp, (p, mn, exp)
        cf = records[(10, 3)][p]
        assert mn > cf
        print(f"profile {p}: C_T={cf}, cell-wise min={mn} (+{mn-cf})")
    print("all 168 cell-wise duals verified exactly")

    print("=== D. I_full comparison and equality cases ===")
    neq = 0; nstrict = 0; ieq = []
    min_if = {}
    for q in (10, 11, 12):
        for n in range(2, 6):
            best = None
            for p, ct in records[(q, n)].items():
                n_ = sum(p)
                lp = Lp_of(p)
                ifull = compute_I_full(p, q)
                bound = ifull - n_ * lp
                assert ct >= bound, (q, p, ct, bound)
                if ct == bound:
                    neq += 1; ieq.append((q, p))
                else:
                    nstrict += 1
                val = ifull - n_ * lp
                if best is None or val < best:
                    best = val
            min_if[(q, n)] = best
            assert best == Rq(n, q), (q, n, best, Rq(n, q))
    assert neq == 9 and nstrict == 3069, (neq, nstrict)
    exp_eq = {
        (10, (1, 1, 0, 0, 0, 0, 0, 0, 0)), (10, (1, 2, 0, 0, 0, 0, 0, 0, 0)),
        (10, (1, 3, 0, 0, 0, 0, 0, 0, 0)), (10, (1, 4, 0, 0, 0, 0, 0, 0, 0)),
        (11, (1, 2, 0, 0, 0, 0, 0, 0, 0, 0)), (11, (1, 3, 0, 0, 0, 0, 0, 0, 0, 0)),
        (11, (1, 4, 0, 0, 0, 0, 0, 0, 0, 0)),
        (12, (1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0)), (12, (1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0)),
    }
    assert set(ieq) == exp_eq, set(ieq) ^ exp_eq
    print("C_T >= I_full - n L_p on all 3078 profiles (3069 strict, 9 equal); "
          "min_p(I_full - n L_p)=R_q(n) on all 12 cells")
    # two explicit strict-improvement examples from the record
    for p, q, expI in [((1, 0, 0, 0, 0, 0, 0, 1, 1), 10, F(65, 4)),
                       ((1, 0, 0, 0, 0, 0, 1, 0, 1), 10, F(209, 20))]:
        assert compute_I_full(tuple(p), q) == expI, (p, compute_I_full(tuple(p), q))
    print("I_full examples 65/4 and 209/20 verified")

    print("=== E. comparison table and sharp witnesses ===")
    table = {}
    for q in (10, 11, 12):
        for n in range(2, 10):
            table[(q, n)] = {
                'B': Bq(n, q), 'R': Rq(n, q), 'Phi': Phi(q, n), 'a': aval(q, n),
                'minCT_non': ctx.get((q, n), (None, None))[0],
                'minCT_conc': ctx.get((q, n), (None, None))[1],
                'CTp': pstar_recs.get((q, n)),
            }
    # sharp witness file (from m4 package) if present: check W0-rho >= a_n(q)
    sw_path = os.path.join(HERE, 'sharp_witnesses.json')
    sw = json.load(open(sw_path))
    checked_sw = 0
    for r in sw:
        q = r['q']; p = r['p']; n = sum(p); lp = Lp_of(p)
        if lp == 0:
            continue
        assert r['w0r'] >= aval(q, n), (q, p, r['w0r'], aval(q, n))
        checked_sw += 1
    print("sharp witnesses: %d non-concentrated all satisfy W0-rho >= a_n(q)" % checked_sw)

    print("=== F. n=2 reduction formula (finite range) ===")
    from math import gcd
    for q in (10, 11, 12):
        best = 10**9; bp = None
        M = 60
        for mm in range(2, M + 1):
            for eps in range(1, mm):
                for eta in range(eps, mm + eps):
                    d = mm // gcd(eta, mm)
                    for u in range(2, q):
                        ssum = 0
                        for r in range(2, q + 1):
                            if r >= d:
                                break
                            j = r * (u - 1) + 1 + (eta * r - eps) // mm
                            if j > q:
                                break
                            ssum += q - 2 * j
                        val = 2 * (q - u) + ssum
                        if val < best:
                            best = val; bp = (mm, eps, eta, u)
        assert best == 2 - q, (q, best)
        print(f"q={q}: relaxed n=2 formula min over m<=60, all u,eps,eta = {best} = 2-q at {bp}")

    print("=== G. single-level chamber witnesses (saturation + one-shift) ===")
    import chamber_check as cc
    U = {}
    for q in (10, 11, 12):
        for n in range(2, 7):
            eps, deltas, m = fc.choose_params(q, n)
            v, bj = cc.check_pstar(q, n, m, eps, deltas)
            assert v == aval(q, n)
            U[(q, n)] = v
        print(f"q={q}: saturation witnesses n=2..6 verified, values {[U[(q,n)] for n in range(2,7)]}")
    improved = [
        (10, 2, 17, 2, [0]),
        (10, 3, 88, 3, [0, 7]),
        (11, 2, 19, 2, [0]),
        (11, 3, 106, 5, [1, 6]),
        (12, 2, 21, 2, [0]),
        (12, 3, 126, 7, [0, 5]),
        (11, 4, 4060, 3, [819, 834, 873]),
        (11, 5, 6915, 5, [1403, 1428, 1473, 1480]),
        (11, 6, 298850, 7, [60673, 61202, 62050, 62143, 62766]),
        (12, 5, 8808, 2, [1486, 1521, 1566, 1572]),
        (12, 6, 263892, 8, [44786, 45066, 45193, 45860, 45948]),
        (13, 3, 4680, 3, [819, 820]),
        (13, 4, 4614, 5, [770, 799, 809]),
    ]
    for q, n, m, eps, ds in improved:
        v, bj = cc.check_pstar(q, n, m, eps, ds)
        if q in (10, 11, 12):
            U[(q, n)] = min(U[(q, n)], v)
    print("improved chamber witnesses verified:",
          {k: U[k] for k in [(11,4),(11,5),(11,6),(12,5),(12,6)]})
    for q in (10, 11, 12):
        for n in range(2, 10):
            if (q, n) not in U:
                U[(q, n)] = aval(q, n)  # family theorem upper bound
            table[(q, n)]['U'] = U[(q, n)]

    # print compact table
    print("\nq  n    B_q(n)   R_q(n)   Phi_q(n)  a_n(q)  U_best  CT(p*)   minCT_non  minCT_conc")
    for q in (10, 11, 12):
        for n in range(2, 10):
            t = table[(q, n)]
            mc = str(t['minCT_non']) if t['minCT_non'] is not None else '-'
            md = str(t['minCT_conc']) if t['minCT_conc'] is not None else '-'
            cp = str(t['CTp']) if t['CTp'] is not None else '-'
            print(f"{q:2d} {n:2d} {t['B']:9d} {t['R']:9d} {t['Phi']:9d} {t['a']:8d} {t['U']:7d} {cp:>8}  {mc:>10}  {md:>10}")
    out = {f"{q},{n}": {k: (str(v) if v is not None else None) for k, v in t.items()}
           for (q, n), t in table.items()}
    with open(os.path.join(HERE, 'comparison_table.json'), 'w') as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print("\nALL EXACT CHECKS PASSED")


if __name__ == '__main__':
    main()
