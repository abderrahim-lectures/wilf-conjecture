#!/usr/bin/env python3
"""Exact dual-certificate generator for depth-q residual profile lists.

Extends the q=17 pipeline (research/homology-resolutions-3/m1_gen_certs.py)
with an exact rational free-dual fallback: when the float LP marginals do not
round to a feasible dual, the simplex basis is solved exactly over Q
(exact_basis.exact_basis_cert) and converted to the common-denominator free
record format.  Float LP is used only as an oracle; every accepted record is
verified in exact integer/Fraction arithmetic before writing.

Residual profiles follow the cap table out/cap_table.json (Jmin per (q,n)):
non-concentrated compositions of n into Jmin-1 parts with p1>=1, padded to
length q-2.  Boundary profiles are the support-{1,2}, p2>=1 profiles at
n in {q-1,q}.

Usage: python3 gen.py --q 18 --out certs/new_q18.jsonl.gz [--log ...]
"""
import os, sys, json, gzip, time, argparse
from math import comb, gcd
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'research/homology-resolutions-3'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-q1112'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-general-q10/q11_q12'))
sys.dont_write_bytecode = True
import m1_gen_certs as G
import model_free as MF
import models_Q as MQ
from exact_basis import exact_basis_cert


def comps_fixed(total, length, p1min=True):
    if length == 1:
        yield (total,)
        return
    if not p1min:
        for v in range(total + 1):
            for tail in comps_fixed(total - v, length - 1, False):
                yield (v,) + tail
        return
    for p1 in range(1, total + 1):
        for rest in comps_fixed(total - p1, length - 1, False):
            yield (p1,) + rest


def residual_profiles(q, n, J):
    L = J - 1
    for comp in comps_fixed(n, L, True):
        if comp[0] == n:
            continue
        yield tuple(comp) + (0,) * (q - 2 - L)


def boundary12_profiles(q, n):
    for p2 in range(1, n):
        yield (n - p2, p2) + (0,) * (q - 4)


def exact_free_dual(model, target, q, n):
    """Try to certify the free relaxation via exact basis dual; returns record dict or None."""
    def vd(mo, y, tg):
        L = 1
        for ri, num, den in y:
            L = L * den // gcd(L, den)
        yy = []
        for ri, num, den in y:
            v = num * (L // den)
            if v != 0:
                yy.append([ri, v])
        lb0 = G.verify_free_dual(mo, yy, L)
        if lb0 <= tg:
            raise AssertionError(('bound', lb0, tg))
        return lb0, L, yy
    try:
        y, lb0 = exact_basis_cert(model, lambda mo, yy, tg: vd(mo, yy, tg)[0], target)
    except Exception:
        return None
    # recompute common denom form (exact_basis_cert already verified feasibility)
    L = 1
    for ri, num, den in y:
        L = L * den // gcd(L, den)
    yy = []
    g = L
    for ri, num, den in y:
        v = num * (L // den)
        if v != 0:
            yy.append([ri, v])
            g = gcd(g, abs(v))
    L //= g
    yy = [[ri, v // g] for ri, v in yy]
    lb0 = G.verify_free_dual(model, yy, L)
    LB = lb0 + MF.Phi(q, n) - MF.Bfun(q, n)
    if LB <= -1:
        return None
    return dict(q=q, n=n, p=list(model['p']), mode='free', D=int(L), y=yy,
                lb=[int(LB.numerator), int(LB.denominator)])


def dual_repair_cell(cm, target):
    """Robust fallback when HiGHS basis/marginals fail numerically.

    Solves the dual LP  min ub.z  s.t. A^T z >= -c, z>=0  with HiGHS-IPM,
    rationalizes z, then greedily repairs the tiny remaining exact
    violations using rows with positive coefficient.  All arithmetic in the
    repair and final check is exact Fraction/integer.
    """
    import numpy as np
    from scipy.sparse import csr_matrix
    import scipy.optimize as opt
    rows = cm['rows']; N = cm['N']; M = len(rows); c = cm['c']; const = F(cm['const'])
    ubf = [F(u) for d, u in rows]
    data = []; ri = []; ci = []; ub = np.zeros(M)
    for i, (d, u) in enumerate(rows):
        for k, a in d.items():
            ri.append(i); ci.append(k); data.append(float(a))
        ub[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(M, N))
    cvec = np.array([float(x) for x in c])
    try:
        r = opt.linprog(ub, A_ub=-A.T.tocsr(), b_ub=cvec, bounds=[(0, None)] * M,
                        method='highs-ipm')
    except Exception:
        return None
    if not r.success or r.x is None:
        return None
    zf = r.x
    posrows = [[] for _ in range(N)]
    for i, (d, u) in enumerate(rows):
        for k, a in d.items():
            if a > 0:
                posrows[k].append((i, a))
    for D in (10**6, 10**8, 10**10, 10**12):
        zrat = [F(0)] * M
        for i, vv in enumerate(zf):
            if vv > 1e-12:
                fv = F(float(vv)).limit_denominator(D)
                if fv > 0:
                    zrat[i] = fv
        slack = [F(x) for x in c]
        obj = F(0)
        for i, zi in enumerate(zrat):
            if zi == 0:
                continue
            obj += zi * ubf[i]
            for k, a in rows[i][0].items():
                slack[k] += zi * F(a)
        for it in range(5000):
            bad = [k for k in range(N) if slack[k] < 0]
            if not bad:
                break
            k = min(bad, key=lambda kk: slack[kk])
            if not posrows[k]:
                break
            best = None
            for i, a in posrows[k]:
                delta = (-slack[k]) / F(a)
                cost = delta * ubf[i]
                if best is None or cost < best[0]:
                    best = (cost, i, delta)
            _, i, delta = best
            zrat[i] += delta
            for kk, aa in rows[i][0].items():
                slack[kk] += delta * F(aa)
            obj += delta * ubf[i]
        if any(s < 0 for s in slack):
            continue
        if const - obj <= target:
            continue
        y = []
        for i, zi in enumerate(zrat):
            if zi != 0:
                f = -zi
                y.append([i, int(f.numerator), int(f.denominator)])
        try:
            lb = G.verify_cell_dual(cm, y)
        except AssertionError:
            continue
        if lb > target:
            return y, lb
    return None


def dual_repair_free(model, target):
    """Free-model analogue of dual_repair_cell; returns free record dict or None."""
    import numpy as np
    from scipy.sparse import csr_matrix
    import scipy.optimize as opt
    rows = model['rows']; N = model['N']; M = len(rows)
    c = model['c']; const = F(model['const'])
    ubf = [F(u) for d, u in rows]
    data = []; ri = []; ci = []; ub = np.zeros(M)
    for i, (d, u) in enumerate(rows):
        for k, a in d.items():
            ri.append(i); ci.append(k); data.append(float(a))
        ub[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(M, N))
    cvec = np.array([float(x) for x in c])
    try:
        r = opt.linprog(ub, A_ub=-A.T.tocsr(), b_ub=cvec, bounds=[(0, None)] * M,
                        method='highs-ipm')
    except Exception:
        return None
    if not r.success or r.x is None:
        return None
    zf = r.x
    posrows = [[] for _ in range(N)]
    for i, (d, u) in enumerate(rows):
        for k, a in d.items():
            if a > 0:
                posrows[k].append((i, a))
    for D0 in (10**6, 10**8, 10**10, 10**12):
        zrat = [F(0)] * M
        for i, vv in enumerate(zf):
            if vv > 1e-12:
                fv = F(float(vv)).limit_denominator(D0)
                if fv > 0:
                    zrat[i] = fv
        slack = [F(x) for x in c]
        obj = F(0)
        for i, zi in enumerate(zrat):
            if zi == 0:
                continue
            obj += zi * ubf[i]
            for k, a in rows[i][0].items():
                slack[k] += zi * F(a)
        for it in range(5000):
            bad = [k for k in range(N) if slack[k] < 0]
            if not bad:
                break
            k = min(bad, key=lambda kk: slack[kk])
            if not posrows[k]:
                break
            best = None
            for i, a in posrows[k]:
                delta = (-slack[k]) / F(a)
                cost = delta * ubf[i]
                if best is None or cost < best[0]:
                    best = (cost, i, delta)
            _, i, delta = best
            zrat[i] += delta
            for kk, aa in rows[i][0].items():
                slack[kk] += delta * F(aa)
            obj += delta * ubf[i]
        if any(s < 0 for s in slack):
            continue
        if const - obj <= target:
            continue
        L = 1
        for zi in zrat:
            if zi != 0:
                L = L * zi.denominator // gcd(L, zi.denominator)
        yy = []; g = L
        for i, zi in enumerate(zrat):
            if zi != 0:
                v = -int(zi * L)
                if v != 0:
                    yy.append([i, v])
                    g = gcd(g, abs(v))
        L //= g
        yy = [[i, v // g] for i, v in yy]
        try:
            lb0 = G.verify_free_dual(model, yy, L)
        except AssertionError:
            continue
        LB = lb0 + MF.Phi(model['q'], sum(model['p'])) - MF.Bfun(model['q'], sum(model['p']))
        if LB > -1:
            return dict(q=model['q'], n=sum(model['p']), p=list(model['p']), mode='free',
                        D=int(L), y=yy, lb=[int(LB.numerator), int(LB.denominator)])
    return None


def work_profile(args):
    q, n, p = args
    shift = MF.Phi(q, n) - MF.Bfun(q, n)
    target = F(-1) - shift
    cache = MF.profile_cache(p, q)
    model = MF.build_free(p, q, cache=cache)
    out = []
    # 0) trivial empty dual (no constraints needed), only valid if all c>=0
    if all(x >= 0 for x in model['c']):
        LB = F(model['const']) + shift
        if LB > -1:
            out.append(dict(q=q, n=n, p=list(p), mode='free', D=1, y=[],
                            lb=[int(LB.numerator), int(LB.denominator)]))
            return out, []
    # 1) float oracle + rounding
    val, marg = G.solve_float_rows(model['rows'], model['c'], model['const'])
    if val is not None:
        res = G.try_free_dual(model, marg, target, q, n)
        if res is not None:
            D, y, lb = res
            out.append(dict(q=q, n=n, p=list(p), mode='free', D=int(D), y=y,
                            lb=[int(lb.numerator), int(lb.denominator)]))
            return out, []
    # 2) exact basis fallback on the free model
    rec = exact_free_dual(model, target, q, n)
    if rec is not None:
        out.append(rec)
        return out, []
    # 2b) robust dual-LP repair fallback on the free model
    rec = dual_repair_free(model, target)
    if rec is not None:
        out.append(rec)
        return out, []
    # 3) cell-wise
    qcache = MQ.profile_cache(p, q)
    bad = []
    cells = MQ.cell_list(q)
    for (lam, mu, op) in cells:
        cm = MQ.base_model(p, lam, mu, op, q, cache=qcache)
        if all(x >= 0 for x in cm['c']) and F(cm['const']) + shift > -1:
            LBC = F(cm['const']) + shift
            out.append(dict(q=q, n=n, p=list(p), mode='cell', lam=str(lam), mu=str(mu),
                            op=int(op), y=[], lb=[int(LBC.numerator), int(LBC.denominator)]))
            continue
        v, mg = MQ.solve_float(cm)
        y = None
        lb = None
        if mg is not None:
            res = G.try_cell_dual(cm, mg, target)
            if res is not None:
                y, lb = res
        if y is None:
            try:
                def _vdual(mo, yy, tg):
                    lbv = G.verify_cell_dual(mo, yy)
                    if lbv <= tg:
                        raise AssertionError(('bound', lbv, tg))
                    return lbv
                y, lb = exact_basis_cert(cm, _vdual, target)
            except Exception:
                y = None
        if y is None:
            res = dual_repair_cell(cm, target)
            if res is not None:
                y, lb = res
        if y is None:
            bad.append(dict(q=q, n=n, p=list(p), lam=str(lam), mu=str(mu),
                            op=int(op), err='no exact dual found'))
            continue
        lbB = lb + shift
        out.append(dict(q=q, n=n, p=list(p), mode='cell', lam=str(lam), mu=str(mu),
                        op=int(op), y=y, lb=[int(lbB.numerator), int(lbB.denominator)]))
    return out, bad


def tasks_for_q(q, table_path, skip_residual=None):
    T = json.load(open(table_path))
    tasks = []
    meta = []
    for n in range(3, q - 1):
        ent = T.get(str(q), {}).get(str(n))
        if not ent or not ent.get('Jmin'):
            continue
        J = ent['Jmin']
        if J <= 2:
            continue
        if skip_residual and n in skip_residual:
            continue
        cnt = 0
        for p in residual_profiles(q, n, J):
            tasks.append((q, n, p)); cnt += 1
        meta.append(('residual', n, J, cnt))
    for n in (q - 1, q):
        cnt = 0
        for p in boundary12_profiles(q, n):
            tasks.append((q, n, p)); cnt += 1
        meta.append(('boundary12', n, None, cnt))
    return tasks, meta


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--q', type=int, required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--table', default=None)
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--start', type=int, default=0)
    ap.add_argument('--end', type=int, default=0)
    a = ap.parse_args()
    q = a.q
    table = a.table or os.path.join(REPO, '.ultramath/smxxp7k8a/m6/out/cap_table.json')
    tasks, meta = tasks_for_q(q, table)
    if a.start or a.end:
        tasks = tasks[a.start:(a.end if a.end else len(tasks))]
    if a.limit:
        tasks = tasks[:a.limit]
    for kind, n, J, cnt in meta:
        print('q=%d %s n=%d J=%s profiles=%d' % (q, kind, n, J, cnt), flush=True)
    print('q=%d TOTAL tasks=%d' % (q, len(tasks)), flush=True)
    out = a.out
    os.makedirs(os.path.dirname(out), exist_ok=True)
    t0 = time.time(); nrec = 0; badall = []; done = 0
    modes = {'free': 0, 'cell': 0}
    pern = {}
    with gzip.open(out, 'wt') as fout:
        for task in tasks:
            qq, n, p = task
            recs, bad = work_profile(task)
            done += 1; badall.extend(bad)
            for r in recs:
                fout.write(json.dumps(r, separators=(',', ':')) + '\n'); nrec += 1
                modes[r['mode']] += 1
            st = pern.setdefault(n, {'prof': 0, 'free': 0, 'cell': 0, 'minlb': None})
            st['prof'] += 1
            for r in recs:
                st[r['mode']] += 1
                lb = F(r['lb'][0], r['lb'][1])
                if st['minlb'] is None or lb < st['minlb']:
                    st['minlb'] = lb
            if done % 50 == 0 or done == len(tasks):
                print('  q=%d done %d/%d recs %d modes %s bad %d elapsed %.1f' % (
                    q, done, len(tasks), nrec, modes, len(badall), time.time() - t0), flush=True)
    print('DONE q=%d tasks=%d records=%d modes=%s bad=%d elapsed=%.1f' % (
        q, done, nrec, modes, len(badall), time.time() - t0), flush=True)
    for n in sorted(pern):
        st = pern[n]
        print('  n=%d prof=%d free=%d cell=%d minlb=%s' % (
            n, st['prof'], st['free'], st['cell'], st['minlb']), flush=True)
    if badall:
        json.dump(badall, open(os.path.join(HERE, 'bad_q%d.json' % q), 'w'))
        print('WARNING bad profiles:', len(badall), flush=True)


if __name__ == '__main__':
    main()
