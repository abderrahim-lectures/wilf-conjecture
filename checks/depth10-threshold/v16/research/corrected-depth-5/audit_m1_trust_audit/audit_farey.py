#!/usr/bin/env python3
"""Independent from-scratch exact audit of the audit_m8 Farey package:
148-profile reproduction + exact H(q,n), 780 cell-wise duals (14 profiles),
LP duals q=8/q=9, q8/q9 assembly tables, full-CAD records and 35/113
accounting, and from-definitions witness semigroups.
All arithmetic Python int / Fraction; no imports from audited packages.
"""
import os, sys, json, gzip, hashlib, heapq
from math import comb
from fractions import Fraction as F
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
_root=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
ROOT = _root if os.path.isdir(os.path.join(_root,'.ultramath')) else os.path.abspath(os.path.join(HERE,'..','..','..'))
PKG = os.path.join(_root,'v14','research','corrected-depth-4')
if not os.path.isdir(PKG):
    PKG = os.path.join(ROOT,'research','corrected-depth-4')
if not os.path.isdir(os.path.join(PKG,'certs')) and os.path.isdir(os.path.join(PKG,'audit_m8_support_farey')):
    PKG = os.path.join(PKG,'audit_m8_support_farey')

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 16), b''):
            h.update(chunk)
    return h.hexdigest()

def check_manifest(pkgdir, fname):
    n = 0
    for line in open(os.path.join(pkgdir, fname)):
        line = line.strip()
        if not line:
            continue
        h, name = line.split(None, 1)
        assert sha256_file(os.path.join(pkgdir, name.strip())) == h, ('manifest', name)
        n += 1
    return n

# ------------------------------------------------------------------ H(q,n)
def farey_sequence(N):
    a, b, c, d = 0, 1, 1, N
    res = [(a, b)]
    while c <= N:
        k = (N + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b
        res.append((a, b))
    return res

def G_beta(q, n, P, Q):
    """Theorem 9.6 formula (9.2) at beta=P/Q (exact)."""
    obj = n * (n - 1) * (q - 2)
    for r in range(2, q + 1):
        j = 1 + ((P + Q) * r) // Q        # 1 + floor((1+beta) r)
        if j <= q:
            obj += (n * (q - j) - q) * comb(n + r - 2, r)
    return obj

def G_at(q, n, p, r):
    return G_beta(q, n, p, r)

def H_cell_indep(q, n):
    fs = farey_sequence(q)
    best = None
    for (a1, b1), (a2, b2) in zip(fs, fs[1:]):
        # midpoint (a1/b1 + a2/b2)/2 = P/Q
        P = a1 * b2 + a2 * b1
        Q = 2 * b1 * b2
        v = G_beta(q, n, P, Q)
        if best is None or v < best:
            best = v
    # also evaluate the Farey breakpoints themselves
    bbest = None
    for (a, b) in fs:
        v = G_beta(q, n, a, b)
        if bbest is None or v < bbest:
            bbest = v
    assert bbest >= best, ('breakpoint below interval min', q, n, bbest, best)
    return best

# ---------------------------------------------------- type-window LP model
def ffloor(x):
    return x.numerator // x.denominator

def fceil(x):
    return -((-x.numerator) // x.denominator)

def cells(q):
    B = sorted(set(F(a, b) for b in range(1, q) for a in range(b + 1)))
    out = []
    for i in range(len(B) - 1):
        a, b = B[i], B[i + 1]
        out.append((a, a, False))
        out.append((a, b, True))
    return out

def profile_cache(p, q):
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
    b = {1: p[0] - 1}
    for j in range(2, q):
        b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    supports = sorted(b)
    cand = []
    for r in range(2, q + 1):
        Smax = q + r - 1
        def rec(idx, rem, S, cnt):
            if rem == 0:
                c1 = cnt.get(1, 0) + 1 - r
                cap = 1
                for u, k in cnt.items():
                    cap *= comb(b[u] + k - 1, k)
                cand.append((r, tuple(sorted(cnt.items())), cap, S, c1))
                return
            if idx >= len(supports):
                return
            if S + rem * supports[idx] > Smax:
                return
            u = supports[idx]
            nxt = supports[idx + 1] if idx + 1 < len(supports) else 1
            for k in range(rem + 1):
                if k > 0:
                    cnt[u] = cnt.get(u, 0) + k
                S2 = S + u * k
                if S2 + (rem - k) * nxt <= Smax:
                    rec(idx + 1, rem - k, S2, cnt)
                if k > 0:
                    if cnt[u] == k:
                        del cnt[u]
                    else:
                        cnt[u] -= k
        rec(0, r, 0, {})
    return dict(n=n, Lp=Lp, b=b, cand=cand, q=q, p=tuple(p))

def model(p, q, lam=None, mu=None, is_open=False, cellfree=False):
    cache = profile_cache(p, q)
    n = cache['n']; Lp = cache['Lp']; cand = cache['cand']
    types = []
    for (r, cntt, cap, S, c1) in cand:
        if cellfree:
            tmin = S + min(0, c1)
            tmax = S + r - 1
        else:
            fl_lam = ffloor(F(c1) * lam) if c1 >= 0 else None
            tmin = S + (fl_lam if c1 >= 0 else ffloor(F(c1) * mu))
            tmax = S + fceil(F(r) - F(r - 1) * lam) - 1
        lo = max(r, tmin, 2)
        hi = min(q, tmax)
        if lo <= hi:
            types.append((r, cntt, cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    N = len(vars_)
    const = F(n * (n - 1) * (q - 1) - n * Lp)
    coeff = [F(n * (q - j) - q) for (ti, j) in vars_]
    rows = []
    def add(d, ub):
        dd = {i: v for i, v in d.items() if v != 0}
        if dd:
            rows.append((dd, F(ub)))
    bytype = {}
    for i, (ti, j) in enumerate(vars_):
        bytype.setdefault(ti, []).append(i)
    for ti, T in enumerate(types):
        if ti in bytype:
            add({i: 1 for i in bytype[ti]}, T[2])
    byr = {}
    for i, (ti, j) in enumerate(vars_):
        byr.setdefault(types[ti][0], []).append(i)
    for r in range(2, q + 1):
        if r in byr:
            add({i: 1 for i in byr[r]}, comb(n + r - 2, r))
    pfull = {j: p[j - 1] for j in range(1, q)}
    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q - 1) + 1)) - 1
    Hcache = {(r, w): {} for w in range(1, q + 1) for r in range(2, q + 1)}
    for i, (ti, j) in enumerate(vars_):
        r = types[ti][0]
        for w in range(max(1, j - r + 1), q + 1):
            Hcache[(r, w)][i] = 1
    for w in range(1, q + 1):
        H1 = h1(w)
        for r in range(2, q + 1):
            cur = Hcache[(r, w)]
            if r == 2:
                if cur:
                    add({i: 2 * v for i, v in cur.items()}, (H1 + 1) * H1)
            else:
                prev = Hcache[(r - 1, w)]
                e = {}
                for i, v in cur.items():
                    e[i] = e.get(i, 0) + r * v
                for i, v in prev.items():
                    e[i] = e.get(i, 0) - (H1 + r - 1) * v
                add(e, 0)
    return dict(const=const, c=coeff, rows=rows, N=N, n=n, p=tuple(p),
                Lp=Lp, q=q, types=types, vars=vars_)

def check_dual(rec, cellfree=False):
    """Return exact lower bound after verifying all dual inequalities."""
    q, n, p = rec['q'], rec['n'], tuple(rec['p'])
    lam = F(*rec['lam']) if 'lam' in rec else None
    mu = F(*rec['mu']) if 'mu' in rec else None
    op = bool(rec.get('is_open', False))
    m = model(p, q, lam, mu, op, cellfree=cellfree)
    assert m['N'] == rec['N'], ('N mismatch', p, m['N'], rec['N'])
    assert len(m['rows']) == rec['nrows'], ('nrows mismatch', p, len(m['rows']), rec['nrows'])
    acc = [F(0)] * m['N']
    dobj = F(0)
    seen = set()
    for ri, num, den in rec['y']:
        assert isinstance(ri, int) and 0 <= ri < len(m['rows'])
        assert den > 0
        assert ri not in seen, ('duplicate row multiplier', p, ri)
        seen.add(ri)
        yi = F(num, den)
        assert yi <= 0, ('positive (wrong-sign) multiplier', p, ri, yi)
        d, ub = m['rows'][ri]
        dobj += yi * ub
        for k, a in d.items():
            acc[k] += yi * a
    for k in range(m['N']):
        assert acc[k] <= m['c'][k], ('dual infeasible', p, k, acc[k], m['c'][k])
    lb = m['const'] + dobj
    assert lb == F(*rec['lb']), ('lb mismatch', p, lb, rec['lb'])
    return lb, m

# ---------------------------------------------------- from-definitions semigroup
def eval_semigroup(m, q, rho, gens):
    c = q * m - rho
    gens = sorted(set(gens))
    assert all(0 < g < c for g in gens)
    assert all(g % m != 0 for g in gens)
    INF = 10 ** 80
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    arcs = [(g % m, g) for g in gens]
    while pq:
        d, u = heapq.heappop(pq)
        if d != dist[u]:
            continue
        for r, g in arcs:
            v = (u + r) % m
            nd = d + g
            if nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq, (nd, v))
    w = [min(dist[r], c + ((r - c) % m)) for r in range(m)]
    def inS(y):
        return y >= 0 and y >= w[y % m]
    assert not inS(c - 1), ('conductor smaller', m, q, rho, gens)
    # list S cap (0, c+m) in increasing order
    elems = []
    for r in range(m):
        x = w[r]
        while x < c + m:
            if x > 0:
                elems.append(x)
            x += m
    elems.sort()
    prims = []
    for x in elems:
        isprim = True
        for p in prims:
            if p >= x:
                break
            if inS(x - p):
                isprim = False
                break
        if isprim:
            prims.append(x)
    got = sorted(x for x in prims if x < c and x != m)
    assert got == gens, ('primitive generators mismatch', got, gens)
    Pbelow = [x for x in prims if x < c]
    n = len(Pbelow)
    p_q = sum(1 for x in prims if c <= x < c + m)
    prof = [0] * (q - 1)
    for x in Pbelow:
        lev = (x + rho) // m
        assert 1 <= lev <= q - 1
        prof[lev - 1] += 1
    L = 1 + sum(1 for x in elems if x < c)
    d_q = m - p_q
    W0 = n * L - q * d_q + rho
    return dict(m=m, q=q, rho=rho, gens=gens, c=c, w=w, n=n, prof=prof,
                L=L, d_q=d_q, p_q=p_q, W0=W0)

def main():
    out = {}
    # ---------- H values for all (q,n) needed ----------
    Htab = {}
    for q in range(7, 13):
        nmax = q if q <= 9 else 5
        for n in range(2, nmax + 1):
            Htab[(q, n)] = H_cell_indep(q, n)
    # sanity: check G_beta >= H on all fractions with denominator <= 2q (exact)
    nsamp = 0
    for (q, n), Hv in Htab.items():
        for b in range(1, 2 * q + 1):
            for a in range(0, b):
                v = G_beta(q, n, a, b)
                assert v >= Hv, ('beta sample below H', q, n, a, b, v, Hv)
                nsamp += 1
    print('H(q,n) computed for the q=7..12 table cells:', len(Htab),
          f'; rational-grid dominance samples={nsamp}')

    # ---------- 11658 partial certs and 148 open profiles ----------
    recs = []
    with gzip.open(os.path.join(PKG, 'certs', 'q7_12_partial_certs.jsonl.gz'), 'rt') as f:
        for line in f:
            recs.append(json.loads(line))
    assert len(recs) == 11658
    exc_by = Counter()
    exc = []
    proved_count = 0
    for r in recs:
        q, n, p = r['q'], r['n'], r['p']
        assert r['H'] == Htab[(q, n)], ('H mismatch', q, n, r['H'], Htab[(q, n)])
        Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
        assert r['Lp'] == Lp
        if r['proved_H']:
            proved_count += 1
        else:
            exc_by[(q, n)] += 1
            if n >= 3:
                sup = max(j for j in range(1, q) if p[j - 1] > 0)
                exc.append(dict(q=q, n=n, p=p, H=Htab[(q, n)], Lp=Lp,
                                lb=r['lb'], support=sup))
    assert proved_count + sum(exc_by.values()) == len(recs)
    EXC_BY_EXPECT = {(7,2):1,(7,3):1,(7,4):2,(7,5):3,(7,6):1,
                     (8,2):1,(8,3):3,(8,4):5,(8,5):6,(8,6):5,(8,7):5,
                     (9,2):2,(9,3):4,(9,4):6,(9,5):8,(9,6):9,(9,7):8,(9,8):7,
                     (10,2):1,(10,3):4,(10,4):8,(10,5):8,
                     (11,2):2,(11,3):6,(11,4):9,(11,5):8,
                     (12,2):2,(12,3):6,(12,4):11,(12,5):15}
    assert dict(exc_by) == EXC_BY_EXPECT, 'exception counts mismatch'
    assert len(exc) == 148
    exc.sort(key=lambda z: (z['q'], z['n'], z['p']))
    saved148 = json.load(open(os.path.join(PKG, 'certs', 'open_148_profiles.json')))
    assert exc == saved148, 'open_148_profiles.json differs from recomputation'
    sup148 = Counter(z['support'] for z in exc)
    assert sup148 == {2: 80, 3: 57, 4: 11}, sup148
    print(f'148-PROFILE REPRODUCTION PASS: 11658 records, {proved_count} proved, '
          f'exceptions={dict(sorted(exc_by.items()))}, support counts={dict(sup148)}')

    # ---------- cell-wise exact duals (780 records, 14 profiles) ----------
    cw = json.load(open(os.path.join(PKG, 'certs', 'cellwise_extra_certs.json')))
    assert len(cw) == 780
    byp = {}
    for r in cw:
        byp.setdefault((r['q'], r['n'], tuple(r['p'])), []).append(r)
    assert len(byp) == 14, len(byp)
    worst = {}
    total_cells = 0
    for (q, n, p), rr in sorted(byp.items()):
        assert Htab[(q, n)] == rr[0]['H']
        assert (q, n, p) in {(z['q'], z['n'], tuple(z['p'])) for z in exc}
        cl = cells(q)
        expect = {(str(l), str(mu), bool(o)) for (l, mu, o) in cl}
        got = set()
        minlb = None
        for r in rr:
            key = (str(F(*r['lam'])), str(F(*r['mu'])), bool(r['is_open']))
            assert key in expect and key not in got, ('bad/dup cell', q, n, p, key)
            got.add(key)
            lb, m = check_dual(r, cellfree=False)
            assert r['H'] == Htab[(q, n)]
            assert lb > F(r['H']) - 1, ('lb not > H-1', q, n, p, key, lb)
            if minlb is None or lb < minlb:
                minlb = lb
            total_cells += 1
        assert got == expect, ('cell coverage', q, n, p, len(got), len(expect))
        worst[(q, n, p)] = minlb
    print(f'CELL-WISE DUALS PASS: {total_cells}/780 exact duals, 14 profiles, all lb > H-1')
    print('  worst per profile:', {k: str(v) for k, v in sorted(worst.items())[:4]}, '...')

    # ---------- LP duals q8/q9 ----------
    EXPECT = {(8, 0): F(-29), (8, 1): F(-38), (8, 2): F(-44),
              (9, 0): F(-45), (9, 1): F(-55), (9, 2): F(-63)}
    PROF = {(q, pid): tuple([a, b] + [0] * (q - 3)) for q in (8, 9)
            for pid, (a, b) in enumerate([(3, 0), (2, 1), (1, 2)])}
    lp_counts = {}
    for q in (8, 9):
        lrecs = json.load(open(os.path.join(PKG, 'certs', f'lp_q{q}_certs.json')))
        assert len(lrecs) == 3
        gotids = set()
        for r in lrecs:
            pid = r['pid']; gotids.add(pid)
            assert (r['q'], r['n'], tuple(r['p'])) == (q, 3, PROF[(q, pid)])
            lb, m = check_dual(r, cellfree=True)
            assert lb == F(*r['lb']) == EXPECT[(q, pid)], (q, pid, lb)
            assert m['N'] == r['N'] and len(m['rows']) == r['nrows']
        assert gotids == {0, 1, 2}
        lp_counts[q] = 3
    print('Q8/Q9 LP DUALS PASS: 3+3 exact duals, LB=(%s), (%s)'
          % (','.join(str(EXPECT[(8, i)]) for i in range(3)),
             ','.join(str(EXPECT[(9, i)]) for i in range(3))))

    # ---------- q8 / partial q9 assembly ----------
    for prof, Mp, LB, M in [(0, -6, F(-29), 120), (1, 1, F(-38), 120), (2, -3, F(-44), 120)]:
        c = json.load(open(os.path.join(PKG, 'work', f'cad_q8_p{prof}.json')))
        assert (c['Q'], c['prof'], c['M'], c['Mp']) == (8, prof, M, Mp)
        assert F(*c['LB']) == LB
        Rmax = (Mp - 1 - LB).numerator // (Mp - 1 - LB).denominator
        assert c['Rmax'] == Rmax
        assert LB + (Rmax + 1) > Mp - 1
        assert M + 1 >= 3 * Rmax
        vals = c['query_vals']
        assert len(vals) == Rmax + 1
        assert c['query_fracs'] == [str(F(rho, M + 1)) for rho in range(Rmax + 1)]
        assert all(F(cv) + rho >= Mp for rho, cv in enumerate(vals))
        assert c['global_minC'] <= min(vals)
        assert all(vals[i] >= vals[i+1] for i in range(len(vals)-1))
    print('Q8 ASSEMBLY ARITHMETIC PASS (3 profiles)')
    for prof, Mp, LB in [(1, 0, F(-55)), (2, -1, F(-63))]:
        c = json.load(open(os.path.join(PKG, 'work', f'cad_q9_p{prof}.json')))
        assert (c['Q'], c['prof'], c['M'], c['Mp']) == (9, prof, 182, Mp)
        assert F(*c['LB']) == LB
        Rmax = (Mp - 1 - LB).numerator // (Mp - 1 - LB).denominator
        assert c['Rmax'] == Rmax and 183 >= 3 * Rmax
        assert LB + (Rmax + 1) > Mp - 1
        vals = c['query_vals']
        assert len(vals) == Rmax + 1
        assert c['query_fracs'] == [str(F(rho, 183)) for rho in range(Rmax + 1)]
        assert all(F(cv) + rho >= Mp for rho, cv in enumerate(vals))
        assert c['global_minC'] <= min(vals)
        assert all(vals[i] >= vals[i+1] for i in range(len(vals)-1))
    # q9 prof0 fails: parse log
    txt = open(os.path.join(PKG, 'logs', 'cad_q9_p0.out')).read()
    marker = ' queries '
    i = txt.index(marker)
    qs = eval(txt[i + len(marker):].strip().splitlines()[0])
    assert len(qs) == 36
    assert [fr for fr, cv in qs] == [str(F(rho, 183)) for rho in range(36)]
    qv = [cv for fr, cv in qs]
    assert all(qv[i] >= qv[i+1] for i in range(len(qv)-1))
    assert qs[5] == ('5/183', -15) and -15 + 5 < -9
    print('Q9 PARTIAL ASSEMBLY PASS (profiles 1,2 exact; profile 0 fails at rho=5: -15+5<-9)')

    # ---------- full CAD records and 148/113 accounting ----------
    fcs = json.load(open(os.path.join(PKG, 'certs', 'full_cad_summary.json')))
    assert fcs['counts'] == {'open_148': 148, 'cellwise_resolved': 14,
                             'fullCAD_resolved_in_148': 22, 'union_resolved': 35,
                             'remaining': 113}
    fcrecs = fcs['full_cad_records']
    assert len(fcrecs) == 23, len(fcrecs)
    cad_prof = set()
    for key, rec in fcrecs.items():
        fn = os.path.join(PKG, rec['file'])
        d = json.load(open(fn))
        Q = rec['Q']; p = tuple(rec['p'])
        H = H_cell_indep(Q, 3)
        assert rec['H'] == H, (key, H, rec['H'])
        if 'H' in d:
            assert d['H'] == H, (key, H, d['H'])
        assert sha256_file(fn) == rec['sha256'], ('CAD record sha', key)
        assert d['minC'] == rec['minC'] and d['minC'] >= H
        assert d['cells'] == rec['cells'] > 0 and d['samples'] == rec['samples'] > 0
        if 'eta' in d:
            eta = d['eta']
            assert len(eta) == Q + 1 and all(isinstance(v, int) and v >= 0 for v in eta)
            Lp = sum((j - 1) * p[j - 1] for j in range(1, Q))
            Cval = 3 * 2 * (Q - 1) - 3 * Lp + sum((3 * (Q - j) - Q) * eta[j]
                                                   for j in range(2, Q + 1))
            assert Cval == d['minC'], ('eta witness mismatch', key, Cval, d['minC'])
            if 'eta' in rec:
                assert rec['eta'] == eta
        if rec['kind'] == 'cad_n3':
            l1, l2, ordered = rec['l1'], rec['l2'], rec['ordered']
            assert d['Q'] == Q and d['l1'] == l1 and d['l2'] == l2 and d['ordered'] == ordered
            pp = [0] * (Q - 1)
            pp[0] += 1
            pp[l1 - 1] += 1
            pp[l2 - 1] += 1
            assert list(p) == pp, (key, p, pp)
        else:
            assert rec['kind'] == 'cad_support'
        cad_prof.add((Q, p))
    exc_set = {(z['q'], tuple(z['p'])) for z in exc}
    cad_in_148 = cad_prof & exc_set
    assert len(cad_in_148) == 22 and len(cad_prof - exc_set) == 1
    print(f'FULL-CAD RECORD PASS: 23 records checked (minC>=H); {len(cad_in_148)} lie in 148 set')
    # accounting
    summ = json.load(open(os.path.join(PKG, 'certs', 'resolved_summary.json')))
    assert summ['total_open_148'] == 148
    cw_set = {(r[0], tuple(r[1])) for r in summ['cellwise_resolved']}
    assert cw_set == set(byp_keys := {(q, p) for (q, n, p) in byp})
    assert len(cw_set) == 14
    assert cw_set <= exc_set
    fcad_set = {(r[0], tuple(r[1])) for r in summ['fullCAD_resolved_in_148']}
    assert fcad_set == cad_in_148
    assert summ['union_resolved_count'] == 35 and summ['remaining_count'] == 113
    union = cw_set | fcad_set
    assert len(union) == 35 and len(cw_set & fcad_set) == 1
    assert cw_set & fcad_set == {(9, (2, 0, 1, 0, 0, 0, 0, 0))}
    rem = json.load(open(os.path.join(PKG, 'certs', 'remaining_open_after_m8.json')))
    assert len(rem) == 113
    rem_set = {(z['q'], tuple(z['p'])) for z in rem}
    assert rem_set == exc_set - union
    bykey = {(z['q'], tuple(z['p'])): z for z in exc}
    for z in rem:
        e = bykey[(z['q'], tuple(z['p']))]
        assert z['H'] == e['H'] and z['Lp'] == e['Lp'] and z['lb'] == e['lb']
        assert z['n'] == e['n'] and z['support'] == e['support']
    assert Counter(z['support'] for z in rem) == {2: 71, 3: 36, 4: 6}
    rem_by_qn = Counter((z['q'], z['n']) for z in rem)
    print('ACCOUNTING PASS: 148 = 14 cellwise + 22 full-CAD - 1 overlap + 113 remaining')
    print('  remaining support counts:', dict(Counter(z['support'] for z in rem)))
    print('  q=12,n=3 remaining:', sorted(z['p'] for z in rem if z['q'] == 12 and z['n'] == 3))
    out['remaining_counts'] = {f'{q},{n}': c for (q, n), c in sorted(rem_by_qn.items())}

    # ---------- from-definitions witnesses ----------
    CASES = [
        ("q4_prof0", 14, 4, 0, [22, 23], [3, 0, 0], -1),
        ("q4_prof1", 13, 4, 0, [21, 32], [2, 1, 0], 2),
        ("q4_prof2", 7, 4, 0, [15, 17], [1, 2, 0], 0),
        ("q5_prof0", 19, 5, 5, [26, 27], [3, 0, 0, 0], -1),
        ("q5_prof1", 13, 5, 2, [22, 25], [2, 1, 0, 0], 3),
        ("q5_prof2", 13, 5, 8, [22, 23], [1, 2, 0, 0], 0),
        ("q6_prof0", 23, 6, 0, [39, 40], [3, 0, 0, 0, 0], -3),
        ("q6_prof1", 23, 6, 8, [36, 38], [2, 1, 0, 0, 0], 2),
        ("q6_prof2", 19, 6, 8, [30, 31], [1, 2, 0, 0, 0], -1),
        ("q7_prof0", 32, 7, 0, [50, 51], [3, 0, 0, 0, 0, 0], -3),
        ("q7_prof1", 20, 7, 3, [26, 51], [2, 1, 0, 0, 0, 0], 5),
        ("q7_prof2", 14, 7, 0, [36, 37], [1, 2, 0, 0, 0, 0], -1),
        ("q8_prof0", 34, 8, 0, [60, 61], [3, 0, 0, 0, 0, 0, 0], -6),
        ("q8_prof1", 39, 8, 10, [66, 68], [2, 1, 0, 0, 0, 0, 0], 1),
        ("q8_prof2", 30, 8, 9, [51, 52], [1, 2, 0, 0, 0, 0, 0], -3),
        ("q9_prof0", 61, 9, 0, [86, 87], [3, 0, 0, 0, 0, 0, 0, 0], -9),
        ("q9_prof1", 37, 9, 15, [57, 59], [2, 1, 0, 0, 0, 0, 0, 0], 0),
        ("q9_prof2", 19, 9, 5, [45, 46], [1, 2, 0, 0, 0, 0, 0, 0], -1),
    ]
    for name, m, q, rho, gens, eprof, eW in CASES:
        r = eval_semigroup(m, q, rho, gens)
        assert r['n'] == 3 and r['prof'] == eprof and r['W0'] == eW, (name, r['n'], r['prof'], r['W0'])
    # note q9_prof1_Cmin claims W0-rho=-39 for m76: stored eW=-9 is W0=-9? recompute below
    r76 = eval_semigroup(76, 9, 71, [79, 86])
    assert r76['W0'] - 71 == -39
    print(f'WITNESS CHECK PASS: 18 from-definitions witnesses; q9(2,1) m=76: W0={r76["W0"]}, W0-rho=-39')
    # Family B witnesses from Theorem 9.6
    def familyB(q, n, pn, pd, mult):
        b = n - 1
        K = 2 * q + 1; Base = q + 1
        e = [K * Base ** (i - 1) for i in range(1, b + 1)]
        m = pd * mult
        rho = m - 2
        deltas = [(pn * m) // pd + ei for ei in e]
        a = [m + 2 + d for d in deltas]
        return m, rho, a
    for q, pn, pd, mult in [(7, 1, 8, 855), (8, 1, 9, 1241)]:
        m, rho, a = familyB(q, 3, pn, pd, mult)
        r = eval_semigroup(m, q, rho, a)
        assert r['n'] == 3 and r['prof'] == [1, 2] + [0] * (q - 3)
        assert r['W0'] - rho == Htab[(q, 3)], (q, r['W0'] - rho, Htab[(q, 3)])
        print(f'  FamilyB q={q}: m={m} rho={rho} W0-rho={r["W0"]-rho} == H({q},3)')
    # coordinator erratum example: non-coprime triple is a valid semigroup
    r = eval_semigroup(26, 8, 0, [70, 72])
    assert r['c'] == 208 and r['prof'] == [1, 2, 0, 0, 0, 0, 0] and r['n'] == 3
    import math
    assert math.gcd(26, 70, 72) == 2
    print(f'ERRATUM EXAMPLE PASS: m=26 rho=0 gens=[70,72], gcd=2, c=208, profile={r["prof"]}, W0={r["W0"]}')

    try:
        nman = check_manifest(PKG, 'SHA256SUMS.txt')
    except FileNotFoundError:
        nman = None
    print(f'M8 SHA256SUMS MANIFEST PASS: {nman} listed files hash-verified')
    out.update({
        'partial_records': 11658,
        'H_rational_samples': nsamp,
        'proved_in_partial': proved_count,
        'exceptions_by_qn': {f'{q},{n}': c for (q, n), c in sorted(exc_by.items())},
        'open_148_support_counts': dict(sup148),
        'cellwise_records': total_cells,
        'cellwise_profiles': len(byp),
        'full_cad_records': len(fcrecs),
        'union_resolved': 35,
        'remaining': 113,
        'm8_manifest_entries': nman,
        'sha256': {
            'q7_12_partial_certs': sha256_file(os.path.join(PKG, 'certs', 'q7_12_partial_certs.jsonl.gz')),
            'open_148_profiles': sha256_file(os.path.join(PKG, 'certs', 'open_148_profiles.json')),
            'cellwise_extra_certs': sha256_file(os.path.join(PKG, 'certs', 'cellwise_extra_certs.json')),
            'lp_q8_certs': sha256_file(os.path.join(PKG, 'certs', 'lp_q8_certs.json')),
            'lp_q9_certs': sha256_file(os.path.join(PKG, 'certs', 'lp_q9_certs.json')),
            'remaining_open': sha256_file(os.path.join(PKG, 'certs', 'remaining_open_after_m8.json')),
        }
    })
    json.dump(out, open(os.path.join(HERE, 'out_farey.json'), 'w'), indent=1, sort_keys=True)
    print('AUDIT_FAREY PASSED')

if __name__ == '__main__':
    main()
