#!/usr/bin/env python3
"""Independent exact audit of the depth-28 reduction (swarm smxzs320m, member m5, d6).

All arithmetic is exact Python int / fractions.Fraction; no float is used
anywhere in this script.

What it re-derives from first principles:
  * B_28(n), Phi_28(n), Delta_28(n), Slack_28(n);
  * the diagonal-chain cap bound CH(28,n,J) by two independent exact
    implementations (direct layer-cake integration on the chain polytope and
    the closed form), for every n=3..26 and every J=2..27;
  * J_min(28,n) and the exact residual universe (4,984 profiles), including
    the per-n composition counts and the comparison with the stored cap table;
  * the exact margin_J and margin_profile values for every residual profile
    (profile-cap layer-cake chain bound), hence the split of the 4,984
    profiles into margin-covered and kept profiles;
  * the exact coverage accounting: 2,256 certified profiles (parsed from the
    v2 certificate file and checked for structural completeness: free or full
    460-cell bundle), 2,333 margin-covered (2,282 margin_J + 51
    margin_profile), 395 open profiles (75 at n=10, 320 at n=14), disjoint
    union = 4,984;
  * SHA-256 of every input/output file and the byte-exact concatenation
    structure of q28_residual_v2.jsonl;
  * the completed boundary reduction: the 53 support-{1,2} boundary profiles
    (26 at n=27, 27 at n=28), the 4-coarse-cell partition, exact containment
    of all 460 fine Farey cells of order 28, and the partition of boundary
    profiles into support-{1,2} (p_2>=1), concentrated, and the rest covered
    by the inherited q>=11 boundary theorem.

It does NOT recheck dual feasibility of the 4,092 residual v2 dual records or
of the 212 boundary dual records (those are exact certificate checks handled
by the Lean/CertCheck layer and by verify_boundary_duals.py respectively).
The only certificate assertion made here is structural coverage/accounting.
"""

import os, sys, json, hashlib, time, argparse
from fractions import Fraction as F
from math import comb
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
D28 = os.path.join(REPO, 'research', 'corrected-depth-6', 'depth28')
CAP_TABLE = os.path.join(REPO, 'research', 'corrected-depth-4',
                         'audit_m6_chain_margin', 'out', 'cap_table_ext_17_200.jsonl')
Q = 28

# ---------------------------------------------------------------- exact helpers
def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()

def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Delta(q, n):
    return Phi(q, n) - Bfun(q, n)

def Slack(q, n):
    return Delta(q, n) - Delta(q - 1, n)

def const_term(q, n):
    return -(n - 1) * n - comb(n + q - 3, q - 1)

def Br(n, r):
    return comb(n + r - 2, r)

def Hval(q, n, r):
    return q * comb(n + r - 2, r) - (n - 1) * comb(n + r - 2, r - 1) + n * (n - 1)

# ------------------------------------------- diagonal-chain cap bound: two ways
def chain_cells(q, n, J):
    out = []
    for r in range(2, q + 1):
        W = q + 1 - r
        for w, kind in ((W, 'b'), (W - 1, 'a')):
            if kind == 'a' and r == q:
                continue
            Pw = n - 1 if w < J else n
            cap = F(comb(Pw + r - 2, r), Br(n, r))
            gamma = q * Br(n, r) if kind == 'b' else -(q + n - 1) * Br(n, r)
            out.append((gamma, cap))
    return out

def _layer_cake(cells):
    """Exact max of sum gamma_i y_i on {y_1>=...>=y_L>=0, y_i<=c_i}."""
    L = len(cells)
    S = [0] * (L + 1)
    m = []
    cur = None
    for idx, (g, c) in enumerate(cells):
        S[idx + 1] = S[idx] + g
        cur = c if cur is None else min(cur, c)
        m.append(cur)
    bps = sorted(set(m), reverse=True)
    if not bps or bps[-1] != 0:
        bps = bps + [F(0)]
    tot = F(0)
    for idx in range(len(bps) - 1):
        hi, lo = bps[idx], bps[idx + 1]
        K = max(k for k in range(1, L + 1) if m[k - 1] >= hi)
        best = max([0] + S[1:K + 1])
        tot += best * (hi - lo)
    return tot

def ch_layer(q, n, J):
    return F(const_term(q, n)) + _layer_cake(chain_cells(q, n, J))

def ch_closed(q, n, J):
    r0 = q + 1 - J
    assert 2 <= r0 <= q - 1, (q, n, J, r0)
    def theta(r):
        if r > q:
            return F(0)
        if r <= r0:
            return F(1)
        return F(n - 2, n + r - 2)
    M = [0] * (q + 1)
    cur = 0
    for r in range(2, q + 1):
        cur = max(cur, Hval(q, n, r))
        M[r] = cur
    tot = M[r0] * (F(1) - theta(r0 + 1))
    for r in range(r0 + 1, q + 1):
        tot += M[r] * (theta(r) - theta(r + 1))
    return F(const_term(q, n)) + tot

def jmin_table(q):
    """Return dict n -> (Jmin, CH(Jmin), CH(Jmin-1), Slack, residual_count)."""
    out = {}
    for n in range(3, q - 1):
        sl = Slack(q, n)
        vals = {}
        first = None
        for J in range(2, q):
            v1 = ch_layer(q, n, J)
            v2 = ch_closed(q, n, J)
            assert v1 == v2, ('CH mismatch', q, n, J, v1, v2)
            vals[J] = v1
            if first is None and v1 <= sl:
                first = J
        # monotonicity of CH in J: caps decrease as J grows (w<J uses n-1)
        for J in range(2, q - 1):
            assert vals[J] >= vals[J + 1], ('CH not monotone', q, n, J)
        assert first is not None, ('no Jmin', q, n)
        Jm = first
        assert vals[Jm] <= sl
        if Jm >= 3:
            assert vals[Jm - 1] > sl
        resid = (comb(n + Jm - 3, Jm - 2) - 1) if Jm >= 2 else 0
        out[n] = dict(Jmin=Jm, ch=vals[Jm], ch_prev=(vals[Jm - 1] if Jm > 2 else None),
                      slack=sl, resid=resid)
    return out

# --------------------------------------------- profile-cap chain bound / margins
def ch_profile(i, p):
    n = sum(p)
    P = [0] * (i + 2)
    for j in range(1, i + 1):
        P[j] = P[j - 1] + (p[j - 1] if j - 1 < len(p) else 0)
    cells = []
    for r in range(2, i + 1):
        W = i + 1 - r
        for w, kind in ((W, 'b'), (W - 1, 'a')):
            if kind == 'a' and r == i:
                continue
            Pw = P[w] if w < len(P) else n
            cap = F(comb(Pw + r - 2, r), Br(n, r))
            gamma = i * Br(n, r) if kind == 'b' else -(i + n - 1) * Br(n, r)
            cells.append((gamma, cap))
    return F(const_term(i, n)) + _layer_cake(cells)

def jmax_of(p):
    return max(j for j in range(1, len(p) + 1) if p[j - 1] > 0)

_marginJ_cache = {}
def margin_J(q, n, Jp):
    key = (q, n, Jp)
    v = _marginJ_cache.get(key)
    if v is None:
        v = F(0)
        for i in range(Jp + 2, q + 1):
            v += F(Slack(i, n)) - ch_layer(i, n, Jp)
        _marginJ_cache[key] = v
    return v

def margin_profile(q, p):
    n = sum(p)
    Jp = jmax_of(p)
    v = F(0)
    for i in range(Jp + 2, q + 1):
        v += F(Slack(i, n)) - ch_profile(i, p)
    return v

# ------------------------------------------------------------- residual universe
def comps_nonneg(total, length):
    if length == 1:
        yield (total,)
        return
    for v in range(total + 1):
        for tail in comps_nonneg(total - v, length - 1):
            yield (v,) + tail

def residual_profiles(q, n, Jm):
    if Jm is None or Jm <= 2:
        return []
    L = Jm - 1
    out = []
    for c in comps_nonneg(n - 1, L):
        p = (1 + c[0],) + tuple(c[1:]) + (0,) * (q - 2 - L)
        if p[0] == n:
            continue
        out.append(p)
    return out

# ------------------------------------------------------------------- fine cells
def farey_points(q):
    return sorted({F(a, b) for b in range(1, q) for a in range(0, b + 1)})

def fine_cells(q):
    B = farey_points(q)
    out = []
    for i in range(len(B) - 1):
        a, b = B[i], B[i + 1]
        out.append((a, a, False))
        out.append((a, b, True))
    return out

def floorF(x):
    return x.numerator // x.denominator

def ceilF(x):
    return -((-x.numerator) // x.denominator)

def tmin(c1, lam, mu):
    return floorF(c1 * lam) if c1 >= 0 else floorF(c1 * mu)

def tmax_add(r, lam):
    return ceilF(F(r) - F(r - 1) * lam) - 1

def extra_of(lam, op):
    return (F(1) if lam == 0 else F(1, lam.denominator)) if op else F(0)

def coarse_of(lam, mu, op):
    if not op and lam == 0:
        return (F(0), F(0), False)
    if not op and lam == F(1, 2):
        return (F(1, 2), F(1, 2), False)
    if lam >= F(1, 2):
        return (F(1, 2), F(1), True)
    return (F(0), F(1, 2), True)

COARSE = [(F(0), F(0), False), (F(0), F(1, 2), True),
          (F(1, 2), F(1, 2), False), (F(1, 2), F(1), True)]
COARSE_KEYS = [('0', '0', 0), ('0', '1/2', 1), ('1/2', '1/2', 0), ('1/2', '1', 1)]

def check_coarse_containment(q):
    ncells = 0
    seen_coarse = set()
    for fl, fm, fo in fine_cells(q):
        cl, cm, co = coarse_of(fl, fm, fo)
        seen_coarse.add((cl, cm, co))
        for r in range(2, q + 1):
            for c1 in range(1 - r, 2):
                assert tmin(c1, cl, cm) <= tmin(c1, fl, fm)
                assert tmax_add(r, cl) >= tmax_add(r, fl)
        for n in (q - 1, q):
            assert cl * n + extra_of(cl, co) <= fl * n + extra_of(fl, fo)
        ncells += 1
    assert seen_coarse == set(COARSE), seen_coarse
    return ncells

# ----------------------------------------------------------------------- steps
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--outdir', default=HERE)
    ap.add_argument('--skip-margin-recompute', action='store_true')
    a = ap.parse_args()
    outdir = a.outdir
    t0 = time.time()
    print('=== depth-28 reduction audit (exact int/Fraction only) ===', flush=True)

    # --- input hashes and v2 concatenation structure
    files = {
        'cap_table': CAP_TABLE,
        'residual_v2': os.path.join(D28, 'certs', 'q28_residual_v2.jsonl'),
        'residual_orig': os.path.join(D28, 'certs', 'q28_residual.jsonl'),
        'm2_free': os.path.join(D28, 'certs', 'q28_residual_m2_free.jsonl'),
        'm2_cells': os.path.join(D28, 'certs', 'q28_residual_m2_cells.jsonl'),
        'kept_after_margin': os.path.join(D28, 'q28_residual_after_margin.jsonl'),
        'open_v2': os.path.join(D28, 'q28_open_residual_v2.json'),
        'open_sorted_v2': os.path.join(D28, 'q28_open_sorted_v2.jsonl'),
        'margin_summary': os.path.join(D28, 'q28_margin_summary.json'),
        'boundary': os.path.join(D28, 'certs', 'q28_boundary_fast.jsonl'),
    }
    hashes = {k: sha256_file(v) for k, v in files.items()}
    expected_hashes = {
        'cap_table': 'e134bcc80a43dac1dcc05ee236d83a9a994bdb5c55d0f128aed05a66de42c798',
        'residual_v2': '24b9272b3a02f38238108e38a1a818a6bf8ef5b8bc8613552143c4596c345290',
        'residual_orig': '259b2d3dc69d4f51af95eab9043840b40ef0114ed7933457da2b4d20890227c0',
        'm2_free': '274accab2ebf0e8f7a1f8efff11d9233d8a71f746370956f957676e35026cb30',
        'm2_cells': '34a512dbff6d5f57e0b4190d3dc1abbaf585e857a91d3ee5c165df7131553d68',
        'kept_after_margin': '2745a61588f7339db72f49310465748db1518a6f4edbedd5cee1a05c1ab0daf2',
        'open_v2': '46c982efaf7a36b6db81853d13a1426680299c035749ea03b4f1fb25e634ec9e',
        'boundary': 'd38ab1d8a01129d3529d47f51f928d3743e393ebd050014a8a9d5644313dc776',
    }
    for k, h in expected_hashes.items():
        assert hashes[k] == h, ('SHA mismatch', k, hashes[k], h)
    # v2 is the byte-exact concatenation of original + m2_free + m2_cells
    hcat = hashlib.sha256()
    for k in ('residual_orig', 'm2_free', 'm2_cells'):
        with open(files[k], 'rb') as f:
            for chunk in iter(lambda: f.read(1 << 20), b''):
                hcat.update(chunk)
    assert hcat.hexdigest() == hashes['residual_v2']
    print('input SHA-256 checks passed (incl. v2 = orig || m2_free || m2_cells)', flush=True)

    # --- exact B / Phi / Slack table at q=28
    bvals = {n: Bfun(Q, n) for n in range(1, 30)}
    assert bvals[1] == 0
    assert bvals[2] <= 0
    # self-contained proof skeleton for B_28(n)=Phi_28(n) for all n>=28:
    # for 1<=k<=q-2, C(n+q-2,q-1)/C(n+k-1,k) is a product of increasing
    # factors in n, so it suffices to check n=q; k=q-1 is equality; k=q is 0.
    Cq = comb(2 * Q - 2, Q - 1)
    for k in range(1, Q - 1):
        assert Cq >= (Q - k) * comb(Q + k - 1, k), ('B=Phi base inequality', k)
    assert Phi(Q, Q) < 0
    for n in range(28, 201):
        assert Bfun(Q, n) == Phi(Q, n), ('B!=Phi', n)
    print('B_28(1)=%d, B_28(2)=%d; B_28(n)=Phi_28(n) base inequalities at n=28 '
          'hold for all k, and equality verified n=28..200' %
          (bvals[1], bvals[2]), flush=True)

    # --- Jmin table by two CH implementations, compared to cap table
    jt = jmin_table(Q)
    caprows = []
    for line in open(CAP_TABLE):
        if not line.strip():
            continue
        r = json.loads(line)
        if r['q'] == Q:
            caprows.append(r)
    assert len(caprows) == Q - 4, len(caprows)
    capmap = {r['n']: r for r in caprows}
    assert set(capmap) == set(jt), (sorted(capmap), sorted(jt))
    jmin_out = {}
    for n, v in sorted(jt.items()):
        r = capmap[n]
        assert r['J'] == v['Jmin'], (n, r['J'], v['Jmin'])
        assert F(*r['ch']) == v['ch'], (n, 'ch')
        assert r['slack'] == v['slack'], (n, 'slack')
        assert r['resid'] == v['resid'], (n, 'resid')
        if v['Jmin'] > 2:
            assert F(*r['ch_prev']) == v['ch_prev'], (n, 'ch_prev')
        else:
            assert r['ch_prev'] is None
        jmin_out[str(n)] = dict(
            Jmin=v['Jmin'], slack=v['slack'], resid=v['resid'],
            ch=[v['ch'].numerator, v['ch'].denominator],
            ch_prev=([v['ch_prev'].numerator, v['ch_prev'].denominator]
                     if v['ch_prev'] is not None else None),
        )
    resid_total_formula = sum(v['resid'] for v in jt.values())
    print('J_min(28,n) recomputed for n=3..26 (two CH implementations agree); '
          'residual formula count=%d' % resid_total_formula, flush=True)

    # --- residual universe
    U = []
    per_n = {}
    for n in sorted(jt):
        profs = residual_profiles(Q, n, jt[n]['Jmin'])
        assert len(profs) == jt[n]['resid'], (n, len(profs), jt[n]['resid'])
        for p in profs:
            assert len(p) == Q - 2 and sum(p) == n and p[0] >= 1
            assert jmax_of(p) <= jt[n]['Jmin'] - 1
            U.append(p)
        per_n[n] = len(profs)
    assert len(set(U)) == len(U) == 4984, len(U)
    Uset = set(U)
    print('residual universe enumerated: %d profiles; per n=%s' %
          (len(U), {k: v for k, v in per_n.items() if v}), flush=True)

    # --- parse v2 cert file structurally
    cert_by_p = defaultdict(list)
    v2_records = 0
    stored_v2_min_lb = None
    stored_v2_min_lb_info = None
    for line in open(files['residual_v2']):
        if not line.strip():
            continue
        r = json.loads(line)
        v2_records += 1
        p = tuple(r['p'])
        assert r['q'] == Q and r['n'] == sum(p) and len(p) == Q - 2 and p[0] >= 1
        assert 'lb' in r
        lb_stored = F(r['lb'][0], r['lb'][1])
        if stored_v2_min_lb is None or lb_stored < stored_v2_min_lb:
            stored_v2_min_lb = lb_stored
            stored_v2_min_lb_info = (p, r['mode'])
        if r['mode'] == 'free':
            assert 'lam' not in r and 'mu' not in r and 'op' not in r
            cert_by_p[p].append(('free', None))
        elif r['mode'] == 'cell':
            cert_by_p[p].append(('cell', (str(r['lam']), str(r['mu']), int(r['op']))))
        else:
            raise AssertionError(('bad mode', r['mode']))
    Cset = set(cert_by_p)
    assert len(Cset) == 2256, len(Cset)
    cellkeys28 = set((str(x), str(y), int(o)) for x, y, o in fine_cells(Q))
    assert len(cellkeys28) == 460, len(cellkeys28)
    modes_count = {'free': 0, 'cell': 0}
    for p, lst in cert_by_p.items():
        assert p in Uset, ('cert profile not residual', p[:5])
        has_free = any(m == 'free' for m, _ in lst)
        cell_lst = [k for m, k in lst if m == 'cell']
        if has_free:
            assert len(lst) == 1, (p[:5], len(lst))
            modes_count['free'] += 1
        else:
            assert len(cell_lst) == len(set(cell_lst)) == 460
            assert set(cell_lst) == cellkeys28, ('incomplete cell bundle', p[:5])
            modes_count['cell'] += 1
    assert modes_count == {'free': 2252, 'cell': 4}, modes_count
    assert v2_records == 2252 + 4 * 460 == 4092, v2_records
    print('v2 certificate file: 4,092 records; 2,256 profiles (%d free, %d cell '
          'with complete 460-cell bundles); all in residual universe' %
          (modes_count['free'], modes_count['cell']), flush=True)

    # --- kept-after-margin list structure and stored margin values
    kept = {}
    kept_order = []
    for line in open(files['kept_after_margin']):
        if not line.strip():
            continue
        r = json.loads(line)
        p = tuple(r['p'])
        assert len(p) == Q - 2 and sum(p) == r['n'] and p[0] >= 1
        assert p not in kept
        assert p in Uset
        kept[p] = r
        kept_order.append(p)
    Kset = set(kept)
    assert len(Kset) == 2651, len(Kset)
    summary_stored = json.load(open(files['margin_summary']))
    assert summary_stored['kept_total'] == 2651
    assert summary_stored['sha256'] == hashes['kept_after_margin']

    # --- recompute margins for every residual profile
    margin_digest = None
    margin_class = None
    min_covJ = None; min_covJinfo = None
    min_covP = None; min_covPinfo = None
    if not a.skip_margin_recompute:
        t1 = time.time()
        cls = {}
        cls_by_n = defaultdict(lambda: {'total': 0, 'covJ': 0, 'covP': 0, 'kept': 0})
        mj_by_n = {}
        stored_checked = 0
        min_covJ = None; min_covJinfo = None
        min_covP = None; min_covPinfo = None
        canon = hashlib.sha256()
        for p in sorted(U, key=lambda x: (sum(x), x)):
            n = sum(p)
            Jp = jmax_of(p)
            assert Jp == kept[p]['Jmax'] if p in kept else True
            mj = margin_J(Q, n, Jp)
            if mj >= 0:
                c = 'margin_J'
                mp = None
            else:
                mp = margin_profile(Q, p)
                c = 'margin_profile' if mp >= 0 else 'kept'
            cls[p] = (c, mj, mp)
            st = cls_by_n[n]
            st['total'] += 1
            if c == 'margin_J':
                st['covJ'] += 1
                if min_covJ is None or mj < min_covJ:
                    min_covJ = mj; min_covJinfo = p
            elif c == 'margin_profile':
                st['covP'] += 1
                if min_covP is None or mp < min_covP:
                    min_covP = mp; min_covPinfo = p
            else:
                st['kept'] += 1
            if p in kept:
                r = kept[p]
                assert r['Jmax'] == Jp and r['Jmin'] == jt[n]['Jmin'], (n, p[:5])
                assert F(*r['margin_J']) == mj, ('stored margin_J mismatch', n, p[:5])
                assert mp is not None and F(*r['margin_profile']) == mp, (
                    'stored margin_profile mismatch', n, p[:5])
                assert mj < 0 and mp < 0
                stored_checked += 1
            else:
                assert c != 'kept', ('profile should be kept', n, p[:5], mj, mp)
            # canonical digest of recomputation
            mj_s = '%d/%d' % (mj.numerator, mj.denominator)
            mp_s = ('%d/%d' % (mp.numerator, mp.denominator)) if mp is not None else 'na'
            canon.update(('%d:%s:%s:%s:%s\n' % (
                n, ','.join(map(str, p)), c, mj_s, mp_s)).encode())
        assert stored_checked == len(Kset) == 2651
        tot_covJ = sum(v['covJ'] for v in cls_by_n.values())
        tot_covP = sum(v['covP'] for v in cls_by_n.values())
        tot_kept = sum(v['kept'] for v in cls_by_n.values())
        assert (tot_covJ, tot_covP, tot_kept) == (2282, 51, 2651), (tot_covJ, tot_covP, tot_kept)
        assert tot_covJ + tot_covP + tot_kept == 4984
        # kept set exactly the recomputed non-covered set
        kept_recomputed = {p for p, (c, _, _) in cls.items() if c == 'kept'}
        assert kept_recomputed == Kset, (len(kept_recomputed), len(Kset))
        for n, v in cls_by_n.items():
            s = summary_stored['summary'][str(n)]
            assert (s['Jmin'], s['total'], s['covJ'], s['covP'], s['kept']) == (
                jt[n]['Jmin'], v['total'], v['covJ'], v['covP'], v['kept']), (n, s, v)
        assert set(str(n) for n in cls_by_n) == set(summary_stored['summary'])
        print('margin recomputation: 4,984 profiles; margin_J covers %d, '
              'margin_profile covers %d, kept %d; all 2,651 stored margin pairs match exactly '
              '(%.1fs)' % (tot_covJ, tot_covP, tot_kept, time.time() - t1), flush=True)
        margin_digest = canon.hexdigest()
        margin_class = cls
    else:
        margin_digest = None
        margin_class = None
        print('margin recomputation SKIPPED', flush=True)

    # --- open list / coverage accounting
    assert Cset <= Kset
    Oset = Kset - Cset
    assert len(Oset) == 395, len(Oset)
    nO = defaultdict(int)
    for p in Oset:
        nO[sum(p)] += 1
    assert dict(nO) == {10: 75, 14: 320}, dict(nO)
    open_v2 = set(tuple(p) for p in json.load(open(files['open_v2'])))
    assert len(open_v2) == 395 and open_v2 == Oset
    open_sorted = set()
    for line in open(files['open_sorted_v2']):
        if not line.strip():
            continue
        r = json.loads(line)
        assert r['q'] == Q and r['n'] == sum(r['p'])
        open_sorted.add(tuple(r['p']))
    assert open_sorted == Oset
    # margin-covered complement if recomputed
    if margin_class is not None:
        Mset = {p for p, (c, _, _) in margin_class.items() if c != 'kept'}
        assert Mset == Uset - Kset and len(Mset) == 2333
    else:
        Mset = Uset - Kset
        assert len(Mset) == 2333
    print('coverage accounting: |U|=4984 = |certified 2256| + |margin-covered 2333| '
          '+ |open 395| (open: n10=75, n14=320); disjoint, open list matches file', flush=True)

    # --- boundary profiles and coarse containment
    bexp = set()
    for n in (Q - 1, Q):
        for p2 in range(1, n):
            bexp.add((n - p2, p2) + (0,) * (Q - 4))
    assert len(bexp) == 53
    assert sum(1 for p in bexp if sum(p) == 27) == 26
    assert sum(1 for p in bexp if sum(p) == 28) == 27
    conc = {(27,) + (0,) * (Q - 3), (28,) + (0,) * (Q - 3)}
    assert bexp.isdisjoint(conc)
    bd_recs = [json.loads(l) for l in open(files['boundary']) if l.strip()]
    assert len(bd_recs) == 212
    bseen = set()
    bprof = set()
    for r in bd_recs:
        p = tuple(r['p'])
        assert r['q'] == Q and r['n'] == sum(p) and len(p) == Q - 2 and p[0] >= 1
        assert r['mode'] == 'cell' and p in bexp
        key = (str(r['lam']), str(r['mu']), int(r['op']))
        assert key in COARSE_KEYS
        assert (p, key) not in bseen
        bseen.add((p, key))
        bprof.add(p)
    assert bprof == bexp
    assert bseen == {(p, k) for p in bexp for k in COARSE_KEYS}
    ncells_coarse = check_coarse_containment(Q)
    assert ncells_coarse == len(fine_cells(Q)) == 460
    # partition of profiles with n in {q-1,q}: support-{1,2} p2>=1 (53),
    # concentrated (2), rest (for the inherited q>=11 boundary theorem)
    # total p length 26, p1>=1, sum n = C(n+24,25)
    total_27 = comb(27 + 24, 25)
    total_28 = comb(28 + 24, 25)
    rest_27 = total_27 - 26 - 1
    rest_28 = total_28 - 27 - 1
    assert rest_27 > 0 and rest_28 > 0
    partition_per_n = {}
    for n, v in sorted(jt.items()):
        total_n = comb(n + 24, 25)  # compositions of n into 26 parts with p1>=1
        cap_covered = total_n - 1 - v['resid']
        assert cap_covered >= 0
        partition_per_n[str(n)] = {
            'all_profiles': total_n, 'concentrated': 1,
            'cap_covered_Jmax_ge_Jmin': cap_covered,
            'residual_nonconcentrated': v['resid'],
        }
        assert cap_covered + 1 + v['resid'] == total_n
    max_jmin = max(v['Jmin'] for v in jt.values())
    assert max_jmin == 22
    print('boundary: 53 profiles (n27=26, n28=27), 212 records = 53 x 4 coarse cells; '
          'coarse containment verified on all %d fine Farey cells; boundary profile '
          'partition (support-{1,2} p2>=1 / concentrated / rest) exact' % ncells_coarse,
          flush=True)

    # --- write data files
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, 'jmin_q28.json'), 'w') as f:
        json.dump({'q': Q, 'table': jmin_out,
                   'total_residual': resid_total_formula}, f, indent=1, sort_keys=True)
    with open(os.path.join(outdir, 'residual_universe_q28.json'), 'w') as f:
        json.dump({'q': Q, 'count': len(U), 'per_n': {str(k): v for k, v in per_n.items()},
                   'profiles': [list(p) for p in sorted(U, key=lambda x: (sum(x), x))]},
                  f, separators=(',', ':'))
    accounting = {
        'q': Q,
        'universe_count': len(U),
        'universe_per_n': {str(k): v for k, v in per_n.items() if v},
        'certified_profiles': len(Cset),
        'certified_records': v2_records,
        'certified_modes': modes_count,
        'certified_by_n': dict(sorted((str(n), sum(1 for p in Cset if sum(p) == n))
                                      for n in sorted({sum(p) for p in Cset}))),
        'margin_covered_total': len(Mset),
        'margin_J_covered': (sum(1 for p in Mset if margin_class[p][0] == 'margin_J')
                             if margin_class is not None else 2282),
        'margin_profile_covered': (sum(1 for p in Mset if margin_class[p][0] == 'margin_profile')
                                   if margin_class is not None else 51),
        'kept_count': len(Kset),
        'open_count': len(Oset),
        'open_by_n': dict(sorted((str(k), v) for k, v in nO.items())),
        'boundary_profiles': len(bexp),
        'boundary_records': len(bd_recs),
        'boundary_profiles_by_n': {'27': 26, '28': 27},
        'boundary_partition': {
            'n27': {'all_profiles': total_27, 'support12_p2ge1': 26,
                    'concentrated': 1, 'rest_qge11_boundary_theorem': rest_27},
            'n28': {'all_profiles': total_28, 'support12_p2ge1': 27,
                    'concentrated': 1, 'rest_qge11_boundary_theorem': rest_28},
        },
        'profile_partition_per_n': partition_per_n,
        'max_Jmin': max_jmin,
        'max_base_depth_for_margin_telescoping': max_jmin,
        'fine_farey_cells_q28': len(fine_cells(Q)),
        'coarse_cells': len(COARSE),
        'input_sha256': hashes,
        'stored_v2_min_lb': ([stored_v2_min_lb.numerator, stored_v2_min_lb.denominator]
                             if stored_v2_min_lb is not None else None),
        'stored_v2_min_lb_at': ([list(stored_v2_min_lb_info[0]), stored_v2_min_lb_info[1]]
                                if stored_v2_min_lb_info is not None else None),
        'stored_v2_min_lb_note': 'parsed from record lb fields; dual feasibility checked by Lean layer, not here',
        'min_margin_J_covered_lb': ([min_covJ.numerator, min_covJ.denominator]
                                    if min_covJ is not None else None),
        'min_margin_J_covered_at': (list(min_covJinfo) if min_covJinfo is not None else None),
        'min_margin_profile_covered_lb': ([min_covP.numerator, min_covP.denominator]
                                          if min_covP is not None else None),
        'min_margin_profile_covered_at': (list(min_covPinfo) if min_covPinfo is not None else None),
        'margin_recompute_digest_sha256': margin_digest,
        'margin_recompute_performed': margin_class is not None,
        'B28_1': bvals[1],
        'B28_2': bvals[2],
        'B28_eq_Phi_checked_range': [28, 200],
        'zero_float_used': True,
    }
    with open(os.path.join(outdir, 'accounting_q28.json'), 'w') as f:
        json.dump(accounting, f, indent=1, sort_keys=True)
    print('wrote jmin_q28.json, residual_universe_q28.json, accounting_q28.json '
          '(%.1fs)' % (time.time() - t0), flush=True)
    print('AUDIT REDUCTION PASSED', flush=True)

if __name__ == '__main__':
    main()
