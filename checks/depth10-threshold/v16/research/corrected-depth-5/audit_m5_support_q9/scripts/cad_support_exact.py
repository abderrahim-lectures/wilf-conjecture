#!/usr/bin/env python3
"""Exact cylindrical algebraic decomposition for support-{1,2}, n=3, profile 0
(3,0^{Q-2}), on 0 <= alpha <= tmax, with EXACT query semantics.

Derived from the audited `cad_support.py` (research/corrected-depth-4/
audit_m8_support_farey/scripts/cad_support.py, sha256 0968c9fc...).
Two differences:
  * the alpha upper facet is an arbitrary rational tmax > 0 (not 1/amax_den);
  * the query `min{C : alpha <= t}` is evaluated with the exact infimum of the
    lower boundary affine function over the closure of each (x,y) cell
    (vertex minimum), instead of its value at the cell centroid.  All
    arithmetic is exact Python int / fractions.Fraction.
"""
from fractions import Fraction as F
from math import gcd
import itertools, sys, time, functools, math


def make_cad(Q, tmax):
    tmax = F(tmax)
    assert tmax > 0

    def normalize3(h):
        A, B, C, D = h
        g = 0
        for v in (A, B, C, D):
            g = gcd(g, abs(v))
        if g:
            A //= g; B //= g; C //= g; D //= g
        for v in (A, B, C):
            if v:
                if v < 0:
                    A, B, C, D = -A, -B, -C, -D
                break
        return (A, B, C, D)

    def normalize_line2(a, b, c):
        g = 0
        for v in (a, b, c):
            g = gcd(g, abs(v))
        if g:
            a //= g; b //= g; c //= g
        for v in (a, b):
            if v:
                if v < 0:
                    a, b, c = -a, -b, -c
                break
        return (a, b, c)

    def setup(prof):
        assert prof in (0, 1, 2)
        if prof == 0:
            l1, l2 = 1, 1
            facets = [(-1, 0, 0, 0), (tmax.denominator, 0, 0, tmax.numerator),
                      (0, -1, 0, 0), (0, 1, -1, 0), (1, 0, 1, 1)]
            poly = [(F(0), F(0)), (F(0), F(1)), (F(1), F(1))]
        elif prof == 1:
            l1, l2 = 1, 2
            facets = [(-1, 0, 0, 0), (tmax.denominator, 0, 0, tmax.numerator),
                      (0, -1, 0, 0), (1, 1, 0, 1), (-1, 0, -1, 0),
                      (1, 0, 1, 1)]
            poly = [(F(0), -tmax), (F(1), -tmax), (F(1), F(1)), (F(0), F(1))]
        else:
            l1, l2 = 2, 2
            facets = [(-1, 0, 0, 0), (tmax.denominator, 0, 0, tmax.numerator),
                      (-1, -1, 0, 0), (1, 1, 0, 1), (-1, 0, -1, 0),
                      (1, 0, 1, 1)]
            poly = [(-tmax, -tmax), (F(1), -tmax), (F(1), F(1)), (-tmax, F(1))]
        import sympy as sp
        verts = set()
        for comb in itertools.combinations(range(len(facets)), 3):
            M = [facets[i][:3] for i in comb]
            d = [facets[i][3] for i in comb]
            Ms = sp.Matrix(M)
            if Ms.det() == 0:
                continue
            sol = Ms.LUsolve(sp.Matrix(d))
            pt = tuple(F(int(sol[i].p), int(sol[i].q)) for i in range(3))
            if all(A*pt[0] + B*pt[1] + C*pt[2] <= D for (A, B, C, D) in facets):
                verts.add(pt)
        verts = list(verts)

        def ext(coeff):
            vals = [sum(coeff[i]*v[i] for i in range(3)) for v in verts]
            return min(vals), max(vals)

        multis = [(c1, r-c1) for r in range(0, Q+1) for c1 in range(r+1)]
        cand = []
        for (c1, c2) in multis:
            S = c1*l1 + c2*l2
            lo, hi = ext((1, c1, c2))
            if S + math.floor(lo) <= Q:
                cand.append((c1, c2))
        H = set()
        for f in facets:
            H.add(normalize3(f))
        for (c1, c2) in cand:
            r = c1 + c2
            if r < 2:
                continue
            S = c1*l1 + c2*l2
            lo, hi = ext((1, c1, c2))
            kmin = max(2-S, math.floor(lo))
            kmax = min(Q+1-S, math.ceil(hi)+1)
            for k in range(kmin, kmax+1):
                H.add(normalize3((1, c1, c2, k)))
        diffs = set()
        for a in cand:
            for b in cand:
                d = (a[0]-b[0], a[1]-b[1])
                if d != (0, 0):
                    diffs.add(d)
        for (d1, d2) in diffs:
            lo, hi = ext((0, d1, d2))
            for k in range(math.floor(lo), math.ceil(hi)+1):
                H.add(normalize3((0, d1, d2, k)))
        H = sorted(H)
        lines = set()
        alpha_h = []
        for h in H:
            A, B, C, D = h
            if A == 0:
                lines.add(normalize_line2(B, C, D))
            else:
                alpha_h.append(h)
        for i in range(len(alpha_h)):
            A1, B1, C1, D1 = alpha_h[i]
            for j in range(i+1, len(alpha_h)):
                A2, B2, C2, D2 = alpha_h[j]
                a = -A2*B1 + A1*B2
                b = -A2*C1 + A1*C2
                c = A1*D2 - A2*D1
                if a == 0 and b == 0:
                    continue
                lines.add(normalize_line2(a, b, c))
        n = len(poly)
        for i in range(n):
            x1, y1 = poly[i]
            x2, y2 = poly[(i+1) % n]
            a = y2 - y1
            b = x1 - x2
            c = a*x1 + b*y1
            den = 1
            for z in (a, b, c):
                den = den*z.denominator // gcd(den, z.denominator)
            lines.add(normalize_line2(int(a*den), int(b*den), int(c*den)))
        keep = []
        for (a, b, c) in lines:
            vals = [a*x + b*y - c for (x, y) in poly]
            if min(vals) <= 0 <= max(vals):
                keep.append((a, b, c))
        return dict(prof=prof, l1=l1, l2=l2, facets=facets, poly=poly,
                    H=H, lines=sorted(keep), verts=verts, cand=cand)

    def in_poly(poly, x, y):
        n = len(poly)
        pos = neg = False
        for i in range(n):
            x1, y1 = poly[i]
            x2, y2 = poly[(i+1) % n]
            cr = (x2-x1)*(y-y1) - (y2-y1)*(x-x1)
            if cr > 0:
                pos = True
            elif cr < 0:
                neg = True
        return not (pos and neg)

    def intersect(l1, l2):
        a1, b1, c1 = l1
        a2, b2, c2 = l2
        det = a1*b2 - a2*b1
        if det == 0:
            return None
        return (F(c1*b2 - c2*b1, det), F(a1*c2 - a2*c1, det))

    def cmp_angle(u, w):
        def half(v):
            x, y = v
            return 0 if (y > 0 or (y == 0 and x > 0)) else 1
        hu, hw = half(u), half(w)
        if hu != hw:
            return -1 if hu < hw else 1
        cr = u[0]*w[1] - u[1]*w[0]
        if cr > 0:
            return -1
        if cr < 0:
            return 1
        return 0

    def base_cells_graph(S):
        lines = S['lines']
        poly = S['poly']
        t0 = time.time()
        verts = {}
        vlist = []
        inc = set()
        for i in range(len(lines)):
            for j in range(i+1, len(lines)):
                p = intersect(lines[i], lines[j])
                if p is None:
                    continue
                x, y = p
                if in_poly(poly, x, y):
                    if p not in verts:
                        verts[p] = len(vlist)
                        vlist.append(p)
                    inc.add((i, verts[p]))
                    inc.add((j, verts[p]))
        for p in poly:
            if p not in verts:
                verts[p] = len(vlist)
                vlist.append(p)
        nv = len(vlist)
        linepts = {}
        for li, vi in inc:
            linepts.setdefault(li, []).append(vi)
        edges = set()
        for li, pts in linepts.items():
            a, b, c = lines[li]
            dx, dy = -b, a
            pts = sorted(set(pts), key=lambda vi: vlist[vi][0]*dx + vlist[vi][1]*dy)
            for t in range(len(pts)-1):
                u = pts[t]
                v = pts[t+1]
                x1, y1 = vlist[u]
                x2, y2 = vlist[v]
                xm = (x1+x2)/2
                ym = (y1+y2)/2
                if not in_poly(poly, xm, ym):
                    continue
                if u != v:
                    edges.add((min(u, v), max(u, v)))
        adj = [set() for _ in range(nv)]
        for (u, v) in edges:
            adj[u].add(v)
            adj[v].add(u)
        adjlist = []
        for u in range(nv):
            x0, y0 = vlist[u]
            lst = list(adj[u])

            def cmpv(v, w):
                return cmp_angle((vlist[v][0]-x0, vlist[v][1]-y0),
                                 (vlist[w][0]-x0, vlist[w][1]-y0))
            lst.sort(key=functools.cmp_to_key(cmpv))
            adjlist.append(lst)
        pos_in = {}
        for v, lst in enumerate(adjlist):
            for idx, w in enumerate(lst):
                pos_in[(v, w)] = idx
        visited = set()
        faces = []
        for (u, v) in edges:
            for (a, b) in [(u, v), (v, u)]:
                if (a, b) in visited:
                    continue
                cyc = []
                ca, cb = a, b
                ok = True
                while (ca, cb) not in visited:
                    visited.add((ca, cb))
                    cyc.append(ca)
                    lst = adjlist[cb]
                    idx = pos_in[(cb, ca)]
                    w = lst[(idx-1) % len(lst)]
                    ca, cb = cb, w
                    if len(cyc) > 1000000:
                        ok = False
                        break
                if not ok:
                    continue
                area = F(0)
                for i in range(len(cyc)):
                    x1, y1 = vlist[cyc[i]]
                    x2, y2 = vlist[cyc[(i+1) % len(cyc)]]
                    area += x1*y2 - x2*y1
                if area > 0 and len(cyc) >= 3:
                    faces.append(cyc)
        cells = []
        for cyc in faces:
            pts = [vlist[i] for i in cyc]
            cen = (sum(p[0] for p in pts)/len(pts),
                   sum(p[1] for p in pts)/len(pts))
            cells.append((2, cen, pts))
        for (u, v) in edges:
            pts = [vlist[u], vlist[v]]
            cen = ((pts[0][0]+pts[1][0])/2, (pts[0][1]+pts[1][1])/2)
            cells.append((1, cen, pts))
        for i in range(nv):
            cells.append((0, vlist[i], [vlist[i]]))
        euler = nv - len(edges) + len(faces)
        assert euler == 1, ('planar graph Euler mismatch', nv, len(edges), len(faces))
        print('graph V', nv, 'E', len(edges), 'F', len(faces),
              'euler', euler, 'time', round(time.time()-t0, 2), file=sys.stderr)
        return cells

    def eval_eta_ints(An, Ad, Xn, Xd, Yn, Yd, l1, l2, cands):
        M = 1
        for z in (Ad, Xd, Yd):
            M = M*z // gcd(M, z)
        A = An*(M//Ad)
        X = Xn*(M//Xd)
        Y = Yn*(M//Yd)
        best = {0: (0, 0)}
        get = best.get
        Qloc = Q
        for (c1, c2, r, lc) in cands:
            num = lc*M + c1*X + c2*Y + A
            lev = num // M
            if lev <= Qloc:
                res = (c1*X + c2*Y) % M
                cur = get(res)
                if cur is None or lev < cur[0] or (lev == cur[0] and r < cur[1]):
                    best[res] = (lev, r)
        eta = [0]*(Qloc+1)
        for res, (lev, sz) in best.items():
            if res != 0 and sz >= 2 and 2 <= lev <= Qloc:
                eta[lev] += 1
        return eta

    def run_profile(prof, queries=(), prune_above=None):
        S = setup(prof)
        facets = S['facets']
        H = S['H']
        l1, l2 = S['l1'], S['l2']
        cells = base_cells_graph(S)
        baseC = 3 * ((Q - 1) * {0: 2, 1: 1, 2: 0}[prof] +
                     (Q - 2) * {0: 0, 1: 1, 2: 2}[prof])
        coef = {j: 3*(Q-j) - Q for j in range(2, Q+1)}
        cands = [(c1, c2, c1+c2, c1*l1 + c2*l2)
                 for (c1, c2) in S['cand'] if c1+c2 >= 1]
        ah = [h for h in H if h[0] != 0]
        fpos = [(A, B, C, D) for (A, B, C, D) in facets if A > 0]
        fneg = [(A, B, C, D) for (A, B, C, D) in facets if A < 0]
        fzero = [(A, B, C, D) for (A, B, C, D) in facets if A == 0]

        def aval(h, x, y):
            A, B, C, D = h
            return F(D - B*x - C*y, A)

        minC = 10**9
        arg = None
        cnt = 0
        qs = list(queries)
        qmin = [10**9]*len(qs)
        qarg = [None]*len(qs)
        t0 = time.time()
        for dim, (x, y), verts in cells:
            bad = False
            for (A, B, C, D) in fzero:
                if B*x + C*y > D:
                    bad = True
                    break
            if bad:
                continue
            # active lower / upper facet functions at the centroid
            lo = None; lo_h = None
            for h in fneg:
                v = aval(h, x, y)
                if lo is None or v > lo:
                    lo = v; lo_h = h
            hi = None; hi_h = None
            for h in fpos:
                v = aval(h, x, y)
                if hi is None or v < hi:
                    hi = v; hi_h = h
            if lo is None or hi is None or lo > hi:
                continue
            crit = {}
            for h in ah:
                v = aval(h, x, y)
                if lo <= v <= hi:
                    crit.setdefault(v, h)
            if lo == hi:
                if lo not in crit:
                    crit[lo] = lo_h or hi_h
            crit_vals = sorted(crit)
            samples = []
            if lo < hi:
                prev = lo
                prev_h = crit.get(lo, lo_h)
                for v in crit_vals:
                    if v > prev:
                        samples.append(((prev+v)/2, prev_h, False))
                    samples.append((v, crit[v], True))
                    prev = v
                    prev_h = crit[v]
                if hi > prev:
                    samples.append(((prev+hi)/2, prev_h, False))
                    # upper boundary hi itself is a facet, already in crit_vals
            else:
                samples = [(lo, hi_h, True)]
            for alpha, low_h, is_point in samples:
                vals_at = [aval(low_h, vx, vy) for (vx, vy) in verts]
                mnv = min(vals_at); mxv = max(vals_at)
                if prune_above is not None and mnv > prune_above:
                    continue
                eta = eval_eta_ints(alpha.numerator, alpha.denominator,
                                    x.numerator, x.denominator,
                                    y.numerator, y.denominator,
                                    l1, l2, cands)
                C = baseC + sum(coef[j]*eta[j] for j in range(2, Q+1))
                cnt += 1
                if C < minC:
                    minC = C
                    arg = (dim, x, y, alpha, eta)
                for qi, t in enumerate(qs):
                    if is_point:
                        if mnv == mxv:
                            hit = (mnv <= t)
                        else:
                            hit = (mnv < t)
                    else:
                        # open alpha interval: lower boundary is low_h
                        hit = (mnv < t)
                    if hit and C < qmin[qi]:
                        qmin[qi] = C
                        qarg[qi] = (dim, x, y, alpha, low_h, mnv, mxv, is_point)
        print('Q', Q, 'tmax', tmax, 'PROF', prof,
              'cells', len(cells), 'samples', cnt,
              'time', round(time.time()-t0, 2), 'minC', minC,
              'arg', (arg[0], str(arg[1]), str(arg[2]), str(arg[3]), arg[4]),
              file=sys.stderr)
        print('CADRES', Q, tmax, prof, len(cells), cnt, minC, arg[4],
              'queries', [(str(t), v) for t, v in zip(qs, qmin)])
        return dict(minC=minC, arg=arg, cells=len(cells), samples=cnt,
                    queries=[(str(t), v) for t, v in zip(qs, qmin)],
                    qarg=qarg)

    return setup, run_profile, base_cells_graph


if __name__ == '__main__':
    print('module; use driver')
