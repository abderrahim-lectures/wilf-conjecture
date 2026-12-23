#!/usr/bin/env python3
"""Combined individual-z downward-closure + type-y moment LP."""
from fractions import Fraction as F
from math import comb
import sys
sys.path.insert(0, '/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/scripts')
import typewindow as tw
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def build_comb(p, q, lam=None, mu=None, cellfree=True, moment=True, shadow=True):
    lev = []
    for u in range(1, q):
        cnt = (p[u-1] - 1) if u == 1 else p[u-1]
        lev += [u] * cnt
    N = len(lev); n = sum(p)
    Lp = sum((j-1)*p[j-1] for j in range(1, q))
    nu = {}
    for u in lev:
        nu[u] = nu.get(u, 0) + 1
    multis = []
    def rec(i, counts, r, S, k1):
        if i == N:
            if r < 2: return
            c1 = k1 + 1 - r
            if cellfree:
                tmin = S + min(0, c1); tmax = S + r - 1
            else:
                if c1 >= 0: tmin = S + tw.ffloor(F(c1)*lam)
                else: tmin = S + tw.ffloor(F(c1)*mu)
                tmax = S + tw.fceil(F(r) - F(r-1)*lam) - 1
            lo = max(r, tmin, 2); hi = min(q, tmax)
            if lo <= hi:
                multis.append(dict(c=tuple(counts), r=r, S=S, k1=k1,
                                   lo=lo, hi=hi, tmax=tmax))
            return
        for k in range(0, q - r + 1):
            counts.append(k)
            rec(i+1, counts, r+k, S+lev[i]*k, k1 + (k if lev[i]==1 else 0))
            counts.pop()
    rec(0, [], 0, 0, 0)
    multidx = {M['c']: mi for mi, M in enumerate(multis)}
    # signatures: tuple sorted (level,count)
    def sig_of(c):
        d = {}
        for i, k in enumerate(c):
            if k:
                d[lev[i]] = d.get(lev[i], 0) + k
        return tuple(sorted(d.items()))
    sigset = {}
    for mi, M in enumerate(multis):
        sig = sig_of(M['c'])
        M['sig'] = sig
        if sig not in sigset:
            kd = dict(sig); r = M['r']; S = M['S']; k1 = M['k1']
            cap = 1
            for u, k in sig:
                cap *= comb(nu[u] + k - 1, k)
            sigset[sig] = dict(r=r, S=S, lo=M['lo'], hi=M['hi'],
                               tmax=M['tmax'], cap=cap, kd=kd)
    sigs = sorted(sigset)
    sigidx = {s: i for i, s in enumerate(sigs)}
    vars_ = []
    for mi, M in enumerate(multis):
        for j in range(M['lo'], M['hi'] + 1):
            vars_.append(('z', mi, j))
    zidx = {(v[1], v[2]): idx for idx, v in enumerate(vars_) if v[0] == 'z'}
    for si, s in enumerate(sigs):
        T = sigset[s]
        for j in range(T['lo'], T['hi'] + 1):
            vars_.append(('y', si, j))
    yidx = {(v[1], v[2]): idx for idx, v in enumerate(vars_) if v[0] == 'y'}
    offX = len(vars_)
    for i in range(N): vars_.append(('x', i))
    offA = len(vars_)
    vars_.append(('alpha',))
    Nv = len(vars_)
    const = F(n*(n-1)*(q-1) - n*Lp)
    coeff = [F(0)] * Nv
    for idx, v in enumerate(vars_):
        if v[0] == 'y':
            coeff[idx] = F(n*(q - v[2]) - q)
    rows = []
    def add(d, ub):
        dd = {i: F(x) for i, x in d.items() if x != 0}
        if dd: rows.append((dd, F(ub)))
    bym = {}
    for idx, v in enumerate(vars_):
        if v[0] == 'z': bym.setdefault(v[1], []).append(idx)
    # z constraints
    for mi, M in enumerate(multis):
        if mi not in bym: continue
        add({i: 1 for i in bym[mi]}, 1)
        lo = M['lo']; tmax = M['tmax']; S = M['S']
        d = {i: F(vars_[i][2] - lo) for i in bym[mi]}
        for gi in range(N):
            if M['c'][gi]: d[offX + gi] = d.get(offX + gi, F(0)) - F(M['c'][gi])
        d[offA] = d.get(offA, F(0)) - 1
        add(d, S - lo)
        d = {i: F(tmax - vars_[i][2]) for i in bym[mi]}
        for gi in range(N):
            if M['c'][gi]: d[offX + gi] = d.get(offX + gi, F(0)) + F(M['c'][gi])
        d[offA] = d.get(offA, F(0)) + 1
        add(d, tmax - S + 1)
    # downward closure of z
    for mi, M in enumerate(multis):
        c = M['c']; r = M['r']
        for gi in range(N):
            if c[gi] == 0: continue
            cp = list(c); cp[gi] -= 1; cp = tuple(cp)
            u_rem = lev[gi]
            if r - 1 == 1:
                k = next(i for i, v in enumerate(cp) if v == 1)
                u_rem2 = lev[k]
                for j in range(M['lo'], M['hi'] + 1):
                    allowed = ([j-1, j-2] if u_rem == 1
                               else [j-u_rem-1, j-u_rem, j-u_rem+1])
                    if u_rem2 not in allowed:
                        add({zidx[(mi, j)]: 1}, 0)
            else:
                mi2 = multidx.get(cp)
                for j in range(M['lo'], M['hi'] + 1):
                    allowed = ([j-1, j-2] if u_rem == 1
                               else [j-u_rem-1, j-u_rem, j-u_rem+1])
                    d = {zidx[(mi, j)]: F(1)}
                    if mi2 is not None:
                        for jp in allowed:
                            if (mi2, jp) in zidx:
                                d[zidx[(mi2, jp)]] = d.get(zidx[(mi2, jp)], F(0)) - F(1)
                    add(d, 0)
    # y <= sum z of same signature,j
    zsum = {}
    for mi, M in enumerate(multis):
        si = sigidx[M['sig']]
        for j in range(M['lo'], M['hi'] + 1):
            zsum.setdefault((si, j), []).append(zidx[(mi, j)])
    for (si, j), idx in yidx.items():
        d = {idx: F(1)}
        for zi in zsum.get((si, j), []):
            d[zi] = d.get(zi, F(0)) - F(1)
        add(d, 0)
    # type caps (may be redundant), degree caps, Macaulay bands on y
    bytype = {}
    for idx, v in enumerate(vars_):
        if v[0] == 'y': bytype.setdefault(v[1], []).append(idx)
    for si in range(len(sigs)):
        if si in bytype:
            add({i: 1 for i in bytype[si]}, sigset[sigs[si]]['cap'])
    bysize = {}
    for idx, v in enumerate(vars_):
        if v[0] == 'y':
            bysize.setdefault(sigset[sigs[v[1]]]['r'], []).append(idx)
    for r in range(2, q + 1):
        if r in bysize: add({i: 1 for i in bysize[r]}, comb(n + r - 2, r))
    pfull = {j: p[j-1] for j in range(1, q)}
    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q-1) + 1)) - 1
    Hcache = {}
    for idx, v in enumerate(vars_):
        if v[0] != 'y': continue
        r = sigset[sigs[v[1]]]['r']; j = v[2]
        for w in range(max(1, j - r + 1), q + 1):
            Hcache.setdefault((r, w), {})[idx] = 1
    for w in range(1, q + 1):
        H1 = h1(w)
        for r in range(2, q + 1):
            cur = Hcache.get((r, w), {})
            if r == 2:
                if cur: add({i: 2*v for i, v in cur.items()}, (H1+1)*H1)
            else:
                prev = Hcache.get((r-1, w), {})
                e = {}
                for i, v in cur.items(): e[i] = e.get(i, 0) + r*v
                for i, v in prev.items(): e[i] = e.get(i, 0) - (H1 + r - 1)*v
                add(e, 0)
    # moment C1/C2 per signature using individual x_i
    if moment:
        for si, s in enumerate(sigs):
            if si not in bytype: continue
            T = sigset[s]; cap = F(T['cap']); S = T['S']
            lo = T['lo']; tmax = T['tmax']; kd = T['kd']
            # avg = alpha + sum_i (k_{lev_i}/n_{lev_i}) x_i
            d = {i: F(vars_[i][2] - lo) for i in bytype[si]}
            for gi in range(N):
                cu = F(kd.get(lev[gi], 0), nu[lev[gi]])
                if cu:
                    d[offX + gi] = d.get(offX + gi, F(0)) - cap*cu
            d[offA] = d.get(offA, F(0)) - cap
            add(d, cap*(S - lo))
            d = {i: F(tmax - vars_[i][2]) for i in bytype[si]}
            for gi in range(N):
                cu = F(kd.get(lev[gi], 0), nu[lev[gi]])
                if cu:
                    d[offX + gi] = d.get(offX + gi, F(0)) + cap*cu
            d[offA] = d.get(offA, F(0)) + cap
            add(d, cap*(tmax - S + 1))
    # coarse shadow on y
    if shadow:
        typeidx = {s: si for si, s in enumerate(sigs)}
        bysizer = {}
        for si, s in enumerate(sigs):
            bysizer.setdefault(sigset[s]['r'], []).append(si)
        for si, s in enumerate(sigs):
            T = sigset[s]
            if T['r'] < 3 or si not in bytype: continue
            for u, ku in sorted(T['kd'].items()):
                if ku <= 0: continue
                sig2 = dict(T['kd'])
                if ku == 1: del sig2[u]
                else: sig2[u] = ku - 1
                ti2 = typeidx.get(tuple(sorted(sig2.items())))
                tis = [ti2] if ti2 is not None else []
                n_u = nu[u]
                for idx in bytype[si]:
                    j = vars_[idx][2]
                    jps = [j-1, j-2] if u == 1 else [j-u-1, j-u, j-u+1]
                    d = {idx: F(1)}
                    for ti2b in tis:
                        for jp in jps:
                            key = (ti2b, jp)
                            if key in yidx:
                                d[yidx[key]] = d.get(yidx[key], F(0)) - F(n_u)
                    add(d, 0)
    # x bounds, alpha
    ia = offA
    lamA = lam if not cellfree else F(0)
    muA = mu if not cellfree else F(1)
    add({ia: 1}, muA); add({ia: -1}, -lamA)
    for gi, u in enumerate(lev):
        ix = offX + gi
        add({ix: 1, ia: 1}, 1)
        if u == 1: add({ix: -1}, 0)
        else: add({ix: -1, ia: -1}, 0)
    return dict(const=const, c=coeff, rows=rows, N=Nv, vars=vars_,
                multis=multis, sigs=sigs, sigset=sigset, lev=lev, nu=nu,
                n=n, q=q, p=tuple(p), offX=offX, offA=offA)


def solve_float(model):
    N = model['N']; rows = model['rows']; nr = len(rows)
    if N == 0: return None, None, None
    data = []; ri = []; ci = []; ub = np.zeros(nr)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            ri.append(i); ci.append(k); data.append(float(v))
        ub[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(nr, N)).tocsc()
    c = np.array([float(x) for x in model['c']])
    bnds = []
    for v in model['vars']:
        if v[0] in ('z', 'y', 'alpha'): bnds.append((0, None))
        else: bnds.append((None, None))
    res = linprog(c, A_ub=A, b_ub=ub, bounds=bnds, method='highs')
    if not res.success: return None, None, None
    return float(model['const']) + res.fun, list(res.ineqlin.marginals), list(res.x)


if __name__ == '__main__':
    tests = [
        (7, [2,2,0,0,0,0], F(4,5), F(5,6), -80),
        (9, [3,1,0,0,0,0,0,0], F(5,8), F(2,3), -161),
    ]
    import time
    for q,p,lam,mu,H in tests:
        t0=time.time()
        m=build_comb(p,q,lam=lam,mu=mu,cellfree=False)
        v,_,_=solve_float(m)
        print(q,p[:4],'N',m['N'],'rows',len(m['rows']),'val',round(v,3) if v else None,
              'target',H-1,'OK' if v and v>H-1 else '','t',round(time.time()-t0,2))
