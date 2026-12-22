#!/usr/bin/env python3
"""Independent exact audit of the q=4, |L|=30 reduction chain in
.ultramath/smxy17cya/m2:
  * row list 704049 rows (independent re-enumeration + full row predicate);
  * LP Farkas keys: 13945 keys, 13734 certified, 211 surviving keys -> 1908 rows;
  * sharpened/width Farkas certificates: 1038 -> 870 rows, 529 -> 341 rows;
  * all rational certificates re-checked in exact Fraction arithmetic by an
    independent implementation (lp_core.py, no import of m2/m3 generators or
    verifiers);
  * LP model soundness positive controls on actual numerical semigroups.
Exact integer/Fraction arithmetic only.
"""
import gzip, hashlib, json, os, sys, time
from math import comb
from collections import defaultdict, Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lp_core
from lp_core import F

ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
M2 = os.path.join(ROOT, '.ultramath/smxy17cya/m2')
CELL = os.path.join(M2, 'cells/q4_L30')
DATA = os.path.join(M2, 'data')

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def nlines(path):
    return sum(1 for _ in open(path, 'rb'))

def Phi(q, n):
    return n*n - comb(n + q - 2, q - 1)

def caps_n5(q, alpha, rho, m):
    # alpha list indexed 1..q-1 (alpha[0] unused)
    Lm = rho; L0 = m; Lp = max(0, m - rho - 1)
    cap = [0]*(q+1)
    for s in range(2, q+1):
        tot = 0
        for kap in (-1, 0, 1):
            prodsum = 0
            for j in range(1, q):
                k = s - kap - j
                if k < j or k < 1 or k > q-1:
                    continue
                if kap == -1 and (j == 1 or k == 1):
                    continue
                aj = alpha[j]; ak = alpha[k]
                prodsum += aj*(aj+1)//2 if j == k else aj*ak
            if prodsum == 0:
                continue
            ln = Lm if kap == -1 else (L0 if kap == 0 else Lp)
            tot += min(ln, prodsum)
        cap[s] = tot
    return cap

def row_checks(t, q=4):
    """Return ok(bool), msg for one signature row against all necessary
    conditions from definitions.  t is list of ints in saved row format."""
    try:
        L = t[0]
        alpha = [0] + list(t[1:q])
        ps = list(t[q:2*q-2])
        idx = 2*q - 2
        n, D, delta, aq, pq, m, e, rho, lo0, hi0 = t[idx:idx+10]
        assert lo0 == 0 and hi0 == 0
        if not (0 <= len(t) <= 20): pass
        H = 1 + sum(alpha[1:q])
        p = [0]*(q)
        p[1] = alpha[1] + 1
        for j in range(2, q):
            p[j] = ps[j-2]
        if p[1] != alpha[1] + 1: return False, 'p1'
        for j in range(2, q):
            if not (0 <= p[j] <= alpha[j]): return False, 'p_j range'
        if L != q + sum((q-j)*alpha[j] for j in range(1, q)): return False, 'L identity'
        if n != sum(p[1:q]): return False, 'n identity'
        D2 = sum(alpha[j]-p[j] for j in range(2, q))
        if D != D2 or H != n + D: return False, 'D identity'
        delta2 = sum((q-1-j)*alpha[j] for j in range(1, q-1))
        if delta != delta2: return False, 'delta identity'
        if m != H + aq + pq: return False, 'm identity'
        if e != n + pq: return False, 'e identity'
        if pq < 0: return False, 'pq negative'
        if not (n >= 5 and m >= 20 and 3*e < m): return False, 'N1'
        if not (0 <= rho <= m-2): return False, 'rho range'
        if not (aq >= 1): return False, 'aq>=1'
        nT = n - p[q-1]
        if not (nT >= 2): return False, 'nT'
        if not (delta >= q//2 - 1): return False, 'delta lower'
        if aq*(q+delta) <= (n-1)*H: return False, 'strict cond'
        W0 = rho - ((q-n)*D + q*aq - n*(n-1+delta))
        if W0 < Phi(q, n): return False, 'Phi_q'
        LT = q - 1 + delta
        pT = p[q-1] + pq + aq
        W0T = nT*LT - (q-1)*(m - pT) + rho
        if W0T < Phi(q-1, nT): return False, 'Phi_{q-1}'
        A0 = (q-n)*D + q*aq - n*(n-1+delta)
        B0 = (q-1)*D - (n+aq)*delta
        W = rho - A0 + pq*(H + delta - 1)
        WT = rho - B0 + pq*delta
        if not (W < 0 <= WT): return False, 'W/WT criterion'
        if alpha[1] > m - 1 - rho: return False, 'alpha1<=rstar'
        cap = caps_n5(q, alpha, rho, m)
        for j in range(2, q):
            if alpha[j] - p[j] > cap[j]: return False, 'N5 mid'
        if aq > cap[q]: return False, 'N5 aq'
        return True, ''
    except Exception as ex:
        return False, f'exception {ex}'

def enum_q4_L30_indep():
    """Independent enumeration of all (q=4,L=30) rows satisfying the admitted
    necessary conditions.  Returns a set of tuples in saved row format."""
    q = 4; L = 30
    out = set()
    raw = 0
    # alpha compositions 3a1+2a2+a3 = L-q = 26
    for a1 in range((L-q)//3 + 1):
        for a2 in range(((L-q) - 3*a1)//2 + 1):
            rem = (L-q) - 3*a1 - 2*a2
            a3 = rem
            alpha = [0, a1, a2, a3]
            H = 1 + a1 + a2 + a3
            delta = 2*a1 + a2
            if delta < q//2 - 1:
                continue
            # raw alpha_q cap from pair products with |j+k-q|<=1
            raw = 0
            for j in range(1, q):
                for k in range(j, q):
                    if abs(j+k-q) <= 1:
                        raw += (alpha[j]*(alpha[j]+1)//2 if j == k else alpha[j]*alpha[k])
            if raw == 0:
                continue
            for p2 in range(0, a2+1):
                for p3 in range(0, a3+1):
                    p = [0, a1+1, p2, p3]
                    n = sum(p[1:q])
                    if n < 5:
                        continue
                    nT = n - p3
                    if nT < 2:
                        continue
                    D = (a2 - p2) + (a3 - p3)
                    for aq in range(1, raw+1):
                        if aq*(q+delta) <= (n-1)*H:
                            continue
                        A0 = (q-n)*D + q*aq - n*(n-1+delta)
                        B0 = (q-1)*D - (n+aq)*delta
                        num = B0 - H - aq + 1
                        pmin = max(0, -((-num)//(delta+1)))
                        pmax = min((A0-1)//(H+delta-1),
                                   (A0-B0-1)//(H-1),
                                   (H+aq-3*n-1)//2)
                        if pmin > pmax:
                            continue
                        for pq in range(pmin, pmax+1):
                            m = H + aq + pq
                            e = n + pq
                            if m < 20 or 3*e >= m:
                                continue
                            A = A0 - pq*(H+delta-1)
                            B = B0 - pq*delta
                            lo = max(0, B)
                            hi = min(A-1, m-1, m-2)
                            if lo > hi:
                                continue
                            lo = max(lo, A0 + Phi(q, n))
                            if lo > hi:
                                continue
                            pT = p3 + pq + aq
                            lo = max(lo, B + pT*delta + Phi(q-1, nT))
                            if lo > hi:
                                continue
                            for rho in range(lo, hi+1):
                                if a1 > m - 1 - rho:
                                    continue
                                cap = caps_n5(q, alpha, rho, m)
                                if a2 - p2 > cap[2] or a3 - p3 > cap[3] or aq > cap[4]:
                                    continue
                                row = (L, a1, a2, a3, p2, p3, n, D, delta,
                                       aq, pq, m, e, rho, 0, 0)
                                out.add(row)
    return out

def check_actual_semigroup_models(limit=120):
    """Positive control: for actual numerical semigroups of depth q=4 (and a
    few q=5), construct x_{tau,j} from minimal-length primitive
    representations of Apéry elements and check that every constraint of both
    the coarse and sharp LP models holds.  Returns (tested_coarse,
    tested_sharp)."""
    import itertools, random
    random.seed(20261222)
    tested = 0
    def apery_from_gens(m, gens):
        INF = 10**18
        dist = [INF]*m; dist[0] = 0
        import heapq
        h = [(0, 0)]
        gs = [g for g in gens if g % m != 0]
        while h:
            d, r = heapq.heappop(h)
            if d != dist[r]: continue
            for g in gs:
                nr = (r + g) % m; nd = d + g
                if nd < dist[nr]:
                    dist[nr] = nd; heapq.heappush(h, (nd, nr))
        if any(v >= INF for v in dist): return None
        return dist

    def analyze(m, gens):
        w = apery_from_gens(m, gens)
        if w is None: return False
        c = max(w) - m + 1
        q = (c + m - 1)//m
        if q < 3 or q > 5: return False
        rho = q*m - c
        Hm = max(w)
        # S membership via Apéry
        def insp(x):
            return x >= 0 and w[x % m] <= x
        # primitives up to c+m-1 (sufficient: any larger element is decomposable by m)
        P = []
        for x in range(1, c+m):
            if not insp(x): continue
            prim = True
            for a in range(1, x//2 + 1):
                if insp(a) and insp(x-a):
                    prim = False; break
            if prim: P.append(x)
        # levels
        def lev(x): return (x + rho)//m
        alpha = [0]*(q+1); pj = [0]*(q+1)
        for v in w:
            j = lev(v)
            if 0 <= j <= q: alpha[j] += 1
        for v in P:
            j = lev(v)
            if 0 <= j <= q: pj[j] += 1
        if pj[1] != alpha[1] + 1: return False
        aq = alpha[q] - pj[q]
        if aq < 0: return False
        # check identities
        L = sum((q-i)*alpha[i] for i in range(0, q))
        assert L == q + sum((q-j)*alpha[j] for j in range(1, q))
        assert m == 1 + sum(alpha[1:q]) + aq + pj[q]
        n = sum(pj[1:q]); e = n + pj[q]
        assert e == len(P)
        # B = primitives below c excluding m
        B = [x for x in P if x < c and x != m]
        assert len(B) == n - 1
        # minimal-length representation of each Apéry element as sum of B-elements
        # (exclude m): dynamic programming over integers 0..max(w)
        maxw = max(w)
        INF = 10**9
        # min number of B-elements to sum to s, and predecessor
        best = [INF]*(maxw+1); prev = [-1]*(maxw+1)
        best[0] = 0
        # unbounded shortest path by increasing sum
        for s in range(1, maxw+1):
            for b in B:
                if b > s: break
                if best[s-b] + 1 < best[s]:
                    best[s] = best[s-b] + 1; prev[s] = b
        # assignment x[(type tuple, level j)] counts
        x = Counter()
        for r in range(1, m):
            val = w[r]
            j = lev(val)
            if j < 1 or j > q: return False
            # Primitives are counted in p_j (or p_1 includes m; X_1=P_1\{m});
            # only decomposable Apéry elements enter x_{tau,j}.
            if val in P:
                continue
            # find min-length representation
            if best[val] >= INF: return False
            facs = []
            s = val
            while s > 0:
                b = prev[s]
                if b < 0: return False
                facs.append(b); s -= b
            if len(facs) < 2: return False
            cts = Counter(lev(b) for b in facs)
            tau = tuple(sorted(cts.items()))
            x[(tau, j)] += 1
        # Check coarse and sharp model constraints with this x
        for sharpen in (False, True):
            model = lp_core.make_model(q, tuple(alpha[1:q]), tuple(pj[1:q]),
                                       aq, m if sharpen else None,
                                       rho if sharpen else None, sharpen)
            # equalities
            bj = [alpha[j] - pj[j] for j in range(2, q)] + [aq]
            for j in range(2, q+1):
                lhs = sum(cnt for (tau, jj), cnt in x.items() if jj == j)
                if lhs != bj[j-2]:
                    raise AssertionError(('E mismatch', q, m, rho, sharpen, j, lhs, bj[j-2]))
            # every x variable present in model and window
            for (tau, j), cnt in x.items():
                # find type in model
                found = None
                for ti, (ct, r, S, lo, hi, cap) in enumerate(model['tys']):
                    if ct == tau:
                        found = ti; break
                if found is None:
                    raise AssertionError(('type missing', q, m, rho, sharpen, tau, j))
                ct, r, S, lo, hi, cap = model['tys'][found]
                if not (lo <= j <= hi):
                    raise AssertionError(('level outside window', q, m, rho, sharpen, tau, j, lo, hi))
            # C rows
            for ti, (ct, r, S, lo, hi, cap) in enumerate(model['tys']):
                s = sum(x.get((ct, j), 0) for j in range(lo, hi+1))
                if s > cap:
                    raise AssertionError(('C violation', q, m, rho, sharpen, ct, s, cap))
            # D rows
            for r in range(2, q+1):
                s = sum(cnt for (tau, j), cnt in x.items() if sum(k for _, k in tau) == r)
                ub = comb(n + r - 2, r)
                if s > ub:
                    raise AssertionError(('D violation', q, m, rho, sharpen, r, s, ub))
            # M2 / M rows
            for w_ in range(1, q+1):
                H1 = sum(pj[j] for j in range(1, min(w_, q-1)+1)) - 1
                # h_r^(w)
                hr = {}
                for r in range(2, q+1):
                    s = 0
                    for (tau, j), cnt in x.items():
                        if sum(k for _, k in tau) == r and j <= r + w_ - 1:
                            s += cnt
                    hr[r] = s
                if 2*hr[2] > (H1+1)*H1:
                    raise AssertionError(('M2 violation', q, m, rho, sharpen, w_, hr[2], H1))
                for r in range(3, q+1):
                    if r*hr[r] > (H1+r-1)*hr[r-1]:
                        raise AssertionError(('M violation', q, m, rho, sharpen, r, w_, hr[r], hr[r-1], H1))
        return q

    tested = 0
    attempts = 0
    qdist = {}
    tested = 0
    while tested < limit and attempts < 30000:
        attempts += 1
        m = random.randint(5, 20)
        k = random.randint(2, 4)
        gens = [m] + [random.randint(m+1, 4*m) for _ in range(k)]
        import math
        if math.gcd(*gens) != 1: continue
        qq = analyze(m, gens)
        if qq:
            tested += 1
            qdist[qq] = qdist.get(qq, 0) + 1
    if tested < limit:
        raise AssertionError(f'only {tested} positive semigroups tested')
    assert qdist.get(4, 0) >= 1 and qdist.get(5, 0) >= 1, qdist
    return tested, qdist

def main():
    t0 = time.time()
    print('=== D8 audit: q=4 |L|=30 reduction chain (independent) ===')
    sig = os.path.join(CELL, 'sigs_q4_L30.txt')
    lp_surv = os.path.join(CELL, 'sigs_q4_L30_lp_surv.txt')
    sharp_f = os.path.join(DATA, 'q4_L30_sharp_feasible.txt')
    width_f = os.path.join(DATA, 'q4_L30_width_feasible.txt')
    lp_cert = os.path.join(CELL, 'farkas_q4_L30.jsonl.gz')
    sharp_cert = os.path.join(DATA, 'q4_L30_sharp_farkas.jsonl.gz')
    width_cert = os.path.join(DATA, 'q4_L30_width_farkas.jsonl.gz')
    # 0. hashes and counts
    exp = {
        sig: 'db57af5ce5b539ceb1f2d64fb7033bd41a4905f3dc5ea05d84476c90925d54d1',
        lp_surv: '8ee911696a7b5b6ef19d730fc6ed03fa4502357f620786bb93b067fe5f4f70d5',
        sharp_f: '2f8631169573013bc7b92eddc6664c21503485912982bd2903b4339cae8edbcf',
        width_f: '4509ae7b09eff16c98b2a887dc09cac31b7e5c3fa0ec4c31f6363e51e863efbc',
    }
    for path, h in exp.items():
        got = sha256(path)
        assert got == h, (path, got, h)
    print('[1] hashes OK: 4 saved row lists match documented SHA-256')

    # 1. row validation of the full 704049-row list
    rows = []
    with open(sig) as f:
        for ln in f:
            t = tuple(map(int, ln.split()))
            if not t: continue
            rows.append(t)
    assert len(rows) == 704049, len(rows)
    assert len(set(rows)) == len(rows), 'duplicate rows'
    for i, t in enumerate(rows):
        ok, msg = row_checks(t, 4)
        if not ok:
            raise AssertionError(f'row {i+1} fails necessary conditions: {msg}: {t}')
    print(f'[2] all {len(rows)} rows pass independent necessary-condition row predicate')

    # 2. independent re-enumeration from definitions
    t_enum = time.time()
    re_rows = enum_q4_L30_indep()
    saved_set = set(rows)
    if re_rows != saved_set:
        print('MISMATCH: indep rows', len(re_rows), 'saved', len(saved_set),
              'symdiff', len(re_rows ^ saved_set))
        raise SystemExit(1)
    print(f'[3] independent re-enumeration matches saved 704049-row list exactly '
          f'({time.time()-t_enum:.1f}s)')

    # 3. partition keys and LP certificates
    key_rows = defaultdict(list)
    for idx, t in enumerate(rows):
        k = lp_core.key_of_row(t, 4)
        key_rows[k].append(idx)
    assert len(key_rows) == 13945, len(key_rows)
    # LP certificates
    lp_cert_keys = set()
    ncert = 0
    nbad = 0
    t_lp = time.time()
    with gzip.open(lp_cert, 'rt') as f:
        for line in f:
            rec = json.loads(line)
            ncert += 1
            k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])
            if k in lp_cert_keys:
                print('DUPLICATE LP CERT KEY', k); nbad += 1
            lp_cert_keys.add(k)
            ok, msg = lp_core.verify_cert(rec, 4, False)
            if not ok:
                nbad += 1
                if nbad <= 5:
                    print('BAD LP CERT', k, msg)
    assert ncert == 13734 and nbad == 0, (ncert, nbad)
    missing = lp_cert_keys - set(key_rows)
    assert not missing, f'LP cert keys not in row keys: {len(missing)}'
    surv_keys = set(key_rows) - lp_cert_keys
    assert len(surv_keys) == 211, len(surv_keys)
    lp_surv_set = set()
    with open(lp_surv) as f:
        for ln in f:
            if ln.strip():
                lp_surv_set.add(tuple(map(int, ln.split())))
    expected_lp_surv = {rows[i] for k in surv_keys for i in key_rows[k]}
    assert expected_lp_surv == lp_surv_set
    assert len(lp_surv_set) == 1908
    # also compare saved survkeys jsonl set
    sk = set()
    for ln in open(os.path.join(CELL, 'survkeys_q4_L30.jsonl')):
        if not ln.strip(): continue
        r = json.loads(ln)
        sk.add((tuple(r['alpha']), tuple(r['p']), r['aq']))
    assert sk == surv_keys, (len(sk), len(surv_keys))
    print(f'[4] LP partition: 13945 keys, {ncert} exact certs verified, 211 keys -> '
          f'{len(lp_surv_set)} rows ({time.time()-t_lp:.1f}s)')

    # 4. sharp certificates partition LP-surviving rows
    sharp_rows = {}
    sharp_by_sig = {}
    with open(sharp_f) as f:
        for ln in f:
            if ln.strip():
                t = tuple(map(int, ln.split()))
                r = lp_core.parse_row(t, 4)
                sharp_rows[t] = r
                sharp_by_sig[(r['alpha'], r['p'], r['aq'], r['m'], r['rho'])] = r
    sharp_keyset = set(sharp_rows)
    assert sharp_keyset <= lp_surv_set
    cert_sharp_rows = set()
    nbad = 0; ncert = 0
    with gzip.open(sharp_cert, 'rt') as f:
        for line in f:
            rec = json.loads(line); ncert += 1
            k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])
            # reconstruct matching row key
            row_key = None
            # find row among lp_surv with matching (alpha,p,aq,m,rho)
            # build lookup below once
            cert_sharp_rows.add(k)
            if ncert <= 3: pass
    assert ncert == 1038, ncert
    # index lp_surv rows by (alpha,p,aq,m,rho)
    lp_by_sig = {}
    for t in lp_surv_set:
        r = lp_core.parse_row(list(t), 4)
        k = (r['alpha'], r['p'], r['aq'], r['m'], r['rho'])
        assert k not in lp_by_sig
        lp_by_sig[k] = r
    assert len(lp_by_sig) == 1908
    seen = set(); nbad = 0
    with gzip.open(sharp_cert, 'rt') as f:
        for line in f:
            rec = json.loads(line)
            k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])
            if k in seen:
                nbad += 1; print('DUP SHARP CERT', k)
            seen.add(k)
            if k not in lp_by_sig:
                nbad += 1; print('SHARP CERT NOT IN LP-SURV', k); continue
            ok, msg = lp_core.verify_cert(rec, 4, True, row=lp_by_sig[k])
            if not ok:
                nbad += 1
                if nbad <= 5: print('BAD SHARP CERT', k, msg)
    assert len(seen) == 1038 and nbad == 0, (len(seen), nbad)
    # reconstruct row tuples for sharp certs and check partition
    sharp_cert_rows = set()
    for k in seen:
        r = lp_by_sig[k]
        # find tuple with that key
        pass
    # simpler: complement rows
    cert_complement = lp_surv_set - sharp_keyset
    assert len(cert_complement) == 1038 and len(sharp_keyset) == 870
    # check cert key set equals complement by signatures
    comp_sigs = set()
    for t in cert_complement:
        r = lp_core.parse_row(list(t), 4)
        comp_sigs.add((r['alpha'], r['p'], r['aq'], r['m'], r['rho']))
    assert comp_sigs == seen, (len(comp_sigs), len(seen))
    # sharp feasible rows must all satisfy row predicate
    for t in sharp_keyset:
        ok, msg = row_checks(list(t), 4)
        assert ok, msg
    print(f'[5] sharp LP partition: 1908 rows -> 870 feasible + 1038 exact certs verified')

    # 5. width certificates partition sharp-feasible rows
    width_rows = {}
    width_by_sig = {}
    with open(width_f) as f:
        for ln in f:
            if ln.strip():
                t = tuple(map(int, ln.split()))
                r = lp_core.parse_row(t, 4)
                width_rows[t] = r
                width_by_sig[(r['alpha'], r['p'], r['aq'], r['m'], r['rho'])] = r
    width_set = set(width_rows)
    assert width_set <= sharp_keyset
    assert len(width_set) == 341
    cert_complement = sharp_keyset - width_set
    assert len(cert_complement) == 529
    wcomp_sigs = set()
    for t in cert_complement:
        r = lp_core.parse_row(list(t), 4)
        wcomp_sigs.add((r['alpha'], r['p'], r['aq'], r['m'], r['rho']))
    wseen = set(); wbad = 0
    with gzip.open(width_cert, 'rt') as f:
        for line in f:
            rec = json.loads(line)
            k = (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])
            if k in wseen:
                wbad += 1; print('DUP WIDTH CERT', k)
            wseen.add(k)
            if k not in sharp_by_sig:
                wbad += 1; print('WIDTH CERT NOT SHARP-FEAS', k); continue
            ok, msg = lp_core.verify_cert(rec, 4, True, row=sharp_by_sig[k])
            if not ok:
                wbad += 1
                if wbad <= 5: print('BAD WIDTH CERT', k, msg)
    assert len(wseen) == 529 and wbad == 0
    assert wseen == wcomp_sigs, (len(wseen), len(wcomp_sigs))
    # final width-feasible rows: all p_q=0 and W=e*L-c in [-16,-1]
    pqv = set(); wvals = []
    for t in width_set:
        r = lp_core.parse_row(list(t), 4)
        pqv.add(r['pq'])
        W = r['e']*r['L'] - (4*r['m'] - r['rho'])
        wvals.append(W)
    assert pqv == {0} and min(wvals) == -16 and max(wvals) == -1
    print(f'[6] width LP partition: 870 rows -> 341 feasible + 529 exact certs verified; '
          f'final rows all p_q=0, W in [{min(wvals)},{max(wvals)}]')

    # 6. certificate tamper negative control
    with gzip.open(lp_cert, 'rt') as f:
        rec = json.loads(f.readline())
    ok, _ = lp_core.verify_cert(rec, 4, False)
    assert ok
    bad = json.loads(json.dumps(rec))
    bad['zlabel'][0][1] = -abs(bad['zlabel'][0][1]) if bad['zlabel'] else 0
    okb, _ = lp_core.verify_cert(bad, 4, False)
    assert not okb
    bad2 = json.loads(json.dumps(rec))
    bad2['zlabel'][0][2] += 1
    okb2, _ = lp_core.verify_cert(bad2, 4, False)
    assert not okb2
    print('[7] negative controls: tampered certificates rejected')

    # 7. LP model soundness positive controls on actual semigroups
    tested, qdist = check_actual_semigroup_models(limit=120)
    print(f'[8] LP model positive controls: {tested} actual semigroups {qdist} '
          f'satisfy all coarse and sharpened constraints')
    print(f'D8_Q4_L30_AUDIT_PASSED time={time.time()-t0:.1f}s')
    return 0

if __name__ == '__main__':
    sys.exit(main())
