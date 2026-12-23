#!/usr/bin/env python3
"""Exact branch-and-bound certificates on integer y variables for auglp/comb models.

Leaf certificates:
  - dual leaf: exact rational dual for node LP proving lb > target
  - farkas leaf: exact Farkas ray proving node LP infeasible
Branch nodes split an integer variable y_k at an integer floor: y_k<=k / y_k>=k+1.
"""
from fractions import Fraction as F
import sys, time, json
sys.path.insert(0, '.')
import auglp as au
import exact_certs2 as ec
import exact_indz as ei
import dual_recover2 as dr2
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def make_nm(base_model, model_kind='aug'):
    if model_kind == 'aug':
        return ec.to_nonneg_model(base_model)
    elif model_kind == 'indz':
        return ei.to_nonneg_indz(base_model)
    elif model_kind == 'comb':
        # comb model has same variable style as indz but build function separate;
        # reuse exact_indz transform expects model['lev'] and vars z/y/x/alpha
        return ei.to_nonneg_indz(base_model)
    raise ValueError(model_kind)


def y_positions(nm, int_names=('y',)):
    return [i for i, v in enumerate(nm['vars']) if v[0] in int_names]


def node_nm(base_nm, yindex_map, bounds):
    """Return nm copy with extra bound rows on y variables.
    bounds: list of (orig_y_var_index_in_oldmodel? we use nm index k, sign, val)
    Actually k is index in nm['vars'] directly (y variables are indices from base).
    """
    extra = []
    for k, typ, val in bounds:
        if typ == 'le':
            extra.append(({k: F(1)}, F(val)))
        elif typ == 'ge':
            extra.append(({k: F(-1)}, F(-val)))
        else:
            raise ValueError(typ)
    nm = dict(base_nm)
    nm['rows'] = base_nm['rows'] + extra
    return nm


def solve_nm_float(nm):
    N = nm['N']; rows = nm['rows']; eqs = nm['eqs']
    nr = len(rows); ne = len(eqs)
    data = []; ri = []; ci = []; ub = np.zeros(nr)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            ri.append(i); ci.append(k); data.append(float(v))
        ub[i] = float(u)
    A_ub = csr_matrix((data, (ri, ci)), shape=(nr, N)).tocsc()
    datae = []; rie = []; cie = []; beq = np.zeros(ne)
    for i, (d, u) in enumerate(eqs):
        for k, v in d.items():
            rie.append(i); cie.append(k); datae.append(float(v))
        beq[i] = float(u)
    A_eq = csr_matrix((datae, (rie, cie)), shape=(ne, N)).tocsc() if ne else None
    c = np.array([float(x) for x in nm['c']])
    res = linprog(c, A_ub=A_ub, b_ub=ub, A_eq=A_eq, b_eq=(beq if ne else None),
                  bounds=[(0, None)] * N, method='highs')
    if not res.success:
        return None, None, None, None
    return (float(nm['const']) + res.fun, list(res.x),
            list(res.ineqlin.marginals),
            list(res.eqlin.marginals) if ne else [])


def exact_dual_for_nm(nm, mi, me, xsol, H):
    m1, n1, lb = ec.try_dual_nonneg(nm, mi, me)
    if m1 is not None and lb > H - 1:
        return m1, n1, lb
    # robust recovery
    aff = ei._build_affine_general(nm, mi, me, xsol)
    t = dr2.find_feasible(aff)
    if t is not None:
        m2, n2 = ei._make_dual_general(aff, t)
        try:
            lb2 = ei.verify_dual_nm(nm, m2, n2)
            if lb2 > H - 1:
                return m2, n2, lb2
            if m1 is None or lb2 > lb:
                m1, n1, lb = m2, n2, lb2
        except AssertionError:
            pass
    return m1, n1, lb


def find_farkas(nm):
    """Find exact Farkas ray: mu<=0, nu free, A^T mu + E^T nu <=0,
    b^T mu + beq^T nu > 0."""
    nr = len(nm['rows']); ne = len(nm['eqs']); N = nm['N']
    # variables y = [mu (nr), nu (ne)] with mu in [-1,0], nu in [-1,1]
    # constraints for each primal var k: sum_i a_ik mu_i + sum_j e_jk nu_j <=0
    rows = []
    for k in range(N):
        d = {}
        for i, (dd, ub) in enumerate(nm['rows']):
            if k in dd: d[i] = float(dd[k])
        for j, (dd, ub) in enumerate(nm['eqs']):
            if k in dd: d[nr + j] = float(dd[k])
        if d: rows.append((d, 0.0))
    nr2 = len(rows)
    data = []; ri = []; ci = []; ub = np.zeros(nr2)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            ri.append(i); ci.append(k); data.append(v)
        ub[i] = float(u)
    from scipy.sparse import csr_matrix
    A = csr_matrix((data, (ri, ci)), shape=(nr2, nr + ne)).tocsc()
    # objective maximize b^T mu + beq^T nu -> minimize negative
    c = np.zeros(nr + ne)
    for i, (dd, ubv) in enumerate(nm['rows']):
        c[i] = -float(ubv)
    for j, (dd, ubv) in enumerate(nm['eqs']):
        c[nr + j] = -float(ubv)
    bnds = [(-1.0, 0.0)] * nr + [(-1.0, 1.0)] * ne
    res = linprog(c, A_ub=A, b_ub=ub, bounds=bnds, method='highs')
    if not res.success or -res.fun <= 1e-9:
        return None
    val = -res.fun
    # rationalize; try several tolerances/dens and verify
    for tol in (1e-12, 1e-10, 1e-8, 1e-6):
        for den in ec.DENS:
            mu = ec.rationalize_sparse(res.x[:nr], den, tol)
            nu = ec.rationalize_sparse(res.x[nr:], den, tol)
            # verify
            try:
                acc = {}
                dobj = F(0)
                for ri2, num, d2 in mu:
                    yi = F(num, d2)
                    if yi > 0: raise AssertionError
                    dd, ubv = nm['rows'][ri2]
                    dobj += yi * F(ubv)
                    for k, a in dd.items(): acc[k] = acc.get(k, F(0)) + yi * F(a)
                for ri2, num, d2 in nu:
                    yi = F(num, d2)
                    dd, ubv = nm['eqs'][ri2]
                    dobj += yi * F(ubv)
                    for k, a in dd.items(): acc[k] = acc.get(k, F(0)) + yi * F(a)
                if dobj <= 0: raise AssertionError
                for k in range(N):
                    if acc.get(k, F(0)) > 0: raise AssertionError
                return mu, nu, dobj
            except AssertionError:
                continue
    return None


def bnb_cert(base_nm, H, maxnodes=2000, verbose=False, int_names=('y',)):
    """Return (tree, stats) or (None, stats) if node limit/integral below."""
    stats = dict(nodes=0, leaves=0, infeas=0, maxdepth=0)
    stop = [False, None]

    def rec(bounds, depth):
        if stats['nodes'] >= maxnodes:
            stop[0] = True; stop[1] = 'maxnodes'
            return None
        stats['nodes'] += 1
        stats['maxdepth'] = max(stats['maxdepth'], depth)
        nm = node_nm(base_nm, None, bounds)
        val, x, mi, me = solve_nm_float(nm)
        if val is None:
            fk = find_farkas(nm)
            if fk is None:
                stop[0] = True; stop[1] = 'no_farkas'
                return None
            mu, nu, dobj = fk
            stats['infeas'] += 1
            return dict(kind='farkas', bounds=[list(b) for b in bounds],
                        dual_ineq=mu, dual_eq=nu, farkas=[dobj.numerator, dobj.denominator])
        if val > H - 1 + 1e-7:
            m, n, lb = exact_dual_for_nm(nm, mi, me, x, H)
            if m is None or lb <= H - 1:
                # float said pass but exact failed; try branch if fractional else fail
                pass
            else:
                stats['leaves'] += 1
                return dict(kind='leaf', bounds=[list(b) for b in bounds],
                            lb=[lb.numerator, lb.denominator],
                            dual_ineq=m, dual_eq=n, float_val=val)
        # need branch
        ypos = y_positions(nm, int_names)
        best = None
        for k in ypos:
            fv = x[k]
            if fv > 1e-7:
                fr = abs(fv - round(fv))
                if fr > 1e-6:
                    if best is None or fr > best[1]:
                        best = (k, fr, fv)
        if best is None:
            # integral relaxation point with objective <= target -> cannot certify by integrality
            stop[0] = True; stop[1] = ('integral_below', val)
            return None
        k, fr, fv = best
        lo = int(np.floor(fv))
        left = rec(bounds + [(k, 'le', lo)], depth + 1)
        if stop[0]: return None
        if left is None: return None
        right = rec(bounds + [(k, 'ge', lo + 1)], depth + 1)
        if stop[0]: return None
        if right is None: return None
        return dict(kind='node', var=k, floor=lo, left=left, right=right)
    tree = rec([], 0)
    if stop[0]:
        return None, dict(stats=stats, reason=stop[1])
    return tree, stats


def verify_tree(base_nm, tree, H, int_names=('y',)):
    cnt = dict(nodes=0, leaves=0, farkas=0)

    def rec(node, bounds):
        cnt['nodes'] += 1
        if node['kind'] == 'leaf':
            nm = node_nm(base_nm, None, bounds)
            lb = ei.verify_dual_nm(nm, node['dual_ineq'], node['dual_eq'])
            assert lb == F(*node['lb']), ('lb mismatch', lb, node['lb'])
            assert lb > H - 1, ('leaf not > H-1', lb, H)
            # check stored bounds match path
            assert node['bounds'] == [list(b) for b in bounds]
            cnt['leaves'] += 1
            return
        if node['kind'] == 'farkas':
            nm = node_nm(base_nm, None, bounds)
            mu, nu = node['dual_ineq'], node['dual_eq']
            acc = {}; dobj = F(0)
            for ri2, num, den in mu:
                yi = F(num, den)
                assert yi <= 0
                dd, ubv = nm['rows'][ri2]; dobj += yi * F(ubv)
                for k, a in dd.items(): acc[k] = acc.get(k, F(0)) + yi * F(a)
            for ri2, num, den in nu:
                yi = F(num, den)
                dd, ubv = nm['eqs'][ri2]; dobj += yi * F(ubv)
                for k, a in dd.items(): acc[k] = acc.get(k, F(0)) + yi * F(a)
            assert dobj == F(*node['farkas']) and dobj > 0
            for k in range(nm['N']):
                assert acc.get(k, F(0)) <= 0
            assert node['bounds'] == [list(b) for b in bounds]
            cnt['farkas'] += 1
            return
        if node['kind'] == 'node':
            k = node['var']; lo = node['floor']
            # verifier checks var is a y variable (integer)
            assert base_nm['vars'][k][0] in int_names
            rec(node['left'], bounds + [(k, 'le', lo)])
            rec(node['right'], bounds + [(k, 'ge', lo + 1)])
            return
        raise ValueError(node['kind'])
    rec(tree, [])
    return cnt


if __name__ == '__main__':
    q = 7; p = [1, 3, 0, 0, 0, 0]; H = -80
    from fractions import Fraction as F
    base = au.build_aug(p, q, lam=F(1, 2), mu=F(3, 5), is_open=True,
                        cellfree=False, moment=True, shadow='coarse')
    nm = ec.to_nonneg_model(base)
    t0 = time.time()
    tree, stats = bnb_cert(nm, H, maxnodes=500)
    print('tree?', tree is not None, 'stats', stats, 't', round(time.time()-t0, 2))
    if tree is not None:
        t0 = time.time()
        print('verify', verify_tree(nm, tree, H), 't', round(time.time()-t0, 2))
        print('json size', len(json.dumps(tree)))
