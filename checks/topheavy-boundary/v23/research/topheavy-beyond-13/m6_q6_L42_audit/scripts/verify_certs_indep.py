#!/usr/bin/env python3
"""Independent exact-Fraction verifier for the three (q=6,L=42) Farkas
certificate files (coarse, sharpened-window, width-bounded).

Written independently from the LP definitions in TB3 Theorem 2.1 and the
sharpened-window/width lemma; it does not import m7's generators or verifiers.

Usage:
  python3 scripts/verify_certs_indep.py coarse <certs.jsonl.gz> <rows_sigs.txt>
  python3 scripts/verify_certs_indep.py sharp  <certs.jsonl.gz> <lp_surv_rows.txt>
  python3 scripts/verify_certs_indep.py width  <certs.jsonl.gz> <lp_surv_rows.txt>

Exact Python integers and fractions.Fraction only. Floating point is never
used. Verifies every certificate, key membership in the allowed row set,
uniqueness of keys, and prints exact counts.
"""
import gzip, json, sys, time
from fractions import Fraction as F
from math import comb

def mcount(b, k):
    if k == 0:
        return 1
    if b <= 0:
        return 0
    return comb(b + k - 1, k)

def floor_div(a, b):
    # b > 0, exact floor
    return a // b

def parse_row_key(line, with_m_rho):
    t = list(map(int, line.split()))
    # L, a1..a5, p2..p5, n,D,delta,aq,pq,m,e,rho,0,0  (q=6)
    q = 6
    alpha = tuple(t[1:q])
    p = (alpha[0] + 1,) + tuple(t[q:2 * q - 2])
    idx = 2 * q - 2
    aq = t[idx + 3]
    if not with_m_rho:
        return (alpha, p, aq)
    m = t[idx + 5]
    rho = t[idx + 7]
    return (alpha, p, aq, m, rho)

def make_structure(q, alpha, p, aq, m=None, rho=None, sharpen=False, width=False):
    """Build variables and row coefficient getters from the LP definition.
    alpha = (alpha_1..alpha_{q-1}), p = (p_1..p_{q-1}), p_1=alpha_1+1.
    """
    # b_u: number of B-elements at level u (b_1=alpha_1, b_u=p_u for u>=2)
    b = {1: alpha[0]}
    for u in range(2, q):
        b[u] = p[u - 1]
    n = sum(p)
    pfull = (0,) + tuple(p)  # pfull[1..q-1] = p_1..p_{q-1}
    levels = [u for u in range(1, q) if b[u] > 0]
    raw_types = []
    def rec(i, r, S, n1, cap, counts):
        if r > q:
            return
        if i == len(levels):
            if r < 2:
                return
            ct = tuple((u, k) for u, k in counts if k > 0)
            Tmin = Tmax = None
            if sharpen:
                rstar = m - 1 - rho
                if n1 > 0 and rstar < 2:
                    return
                Tmin = n1 - rho * (r - n1)
                tmax = (rstar - 1) if rstar >= 2 else -1
                Tmax = r * tmax
                lo = max(r, S + floor_div(Tmin + rho, m), 2)
                hi = min(q, S + floor_div(Tmax + rho, m))
            else:
                c1 = n1 + 1 - r
                lo = max(r, S + min(0, c1), 2)
                hi = min(q, S + r - 1)
            if lo <= hi and cap > 0:
                raw_types.append((ct, r, S, lo, hi, cap, Tmin, Tmax))
            return
        u = levels[i]
        bv = b[u]
        for k in range(0, q - r + 1):
            w = mcount(bv, k)
            if k > 0 and (w == 0 or S + u * k > 2 * q):
                break
            counts.append((u, k))
            rec(i + 1, r + k, S + u * k, n1 + (k if u == 1 else 0), cap * w, counts)
            counts.pop()
    rec(0, 0, 0, 0, 1, [])
    raw_types.sort(key=lambda t: t[0])
    type_index = {t[0]: i for i, t in enumerate(raw_types)}
    vars_ = []  # (type_index, j)
    type_vars = []  # per type list of var indices
    for ti, (ct, r, S, lo, hi, cap, Tmin, Tmax) in enumerate(raw_types):
        vs = []
        for j in range(lo, hi + 1):
            vs.append(len(vars_))
            vars_.append((ti, j))
        type_vars.append(vs)
    # equality rhs for j=2..q
    beq = [alpha[j - 1] - p[j - 1] for j in range(2, q)] + [aq]
    # precompute variable lists by (r, j<=...) on demand
    def var_level(v):
        return vars_[v][1]
    def type_r(ti):
        return raw_types[ti][1]
    row_cache = {}
    def row_data(label):
        # returns (list of (var_idx, int_coeff), ub) ; ub may be Fraction/int
        key = label
        if key in row_cache:
            return row_cache[key]
        kind = label[0]
        if kind == 'C':
            ct = tuple((int(u), int(k)) for u, k in label[1])
            if ct not in type_index:
                raise ValueError(f'bad C type {lk}')
            ti = type_index[ct]
            _, r, S, lo, hi, cap, Tmin, Tmax = raw_types[ti]
            d = [(v, 1) for v in type_vars[ti]]
            out = (d, cap)
        elif kind == 'W':
            ct = tuple((int(u), int(k)) for u, k in label[1])
            j = int(label[2])
            if ct not in type_index:
                raise ValueError('bad W type')
            ti = type_index[ct]
            _, r, S, lo, hi, cap, Tmin, Tmax = raw_types[ti]
            if not (lo <= j <= hi):
                raise ValueError('W level outside window')
            if not sharpen:
                raise ValueError('W row in non-sharp LP')
            loT = max(Tmin, (j - S) * m - rho)
            hiT = min(Tmax, (j - S + 1) * m - rho - 1)
            wb = max(0, hiT - loT + 1)
            ub = wb if wb < cap else cap
            # find var index (ti,j)
            vi = type_vars[ti][j - lo]
            out = ([(vi, 1)], ub)
        elif kind == 'D':
            r = int(label[1])
            if not (2 <= r <= q):
                raise ValueError('bad D r')
            d = [(v, 1) for v in range(len(vars_)) if type_r(vars_[v][0]) == r]
            out = (d, comb(n + r - 2, r))
        elif kind == 'M2':
            w = int(label[1])
            if not (1 <= w <= q):
                raise ValueError('bad M2 w')
            H1 = sum(pfull[j] for j in range(1, min(w, q - 1) + 1)) - 1
            d = [(v, 2) for v in range(len(vars_))
                 if type_r(vars_[v][0]) == 2 and vars_[v][1] <= 1 + w]
            out = (d, (H1 + 1) * H1)
        elif kind == 'M':
            r = int(label[1]); w = int(label[2])
            if not (3 <= r <= q and 1 <= w <= q):
                raise ValueError('bad M r,w')
            H1 = sum(pfull[j] for j in range(1, min(w, q - 1) + 1)) - 1
            d = []
            for v in range(len(vars_)):
                ti, j = vars_[v]
                rr = type_r(ti)
                if rr == r and j <= r + w - 1:
                    d.append((v, r))
                if rr == r - 1 and j <= r - 1 + w - 1:
                    d.append((v, -(H1 + r - 1)))
            out = (d, 0)
        else:
            raise ValueError(f'unknown label {label}')
        row_cache[key] = out
        return out
    return dict(q=q, alpha=alpha, p=p, aq=aq, m=m, rho=rho, n=n,
                vars_=vars_, beq=beq, type_r=type_r,
                row_data=row_data, N=len(vars_))

def tupleize(x):
    if isinstance(x, list):
        return tuple(tupleize(y) for y in x)
    return x

def check_cert(rec, mode, struct_cache):
    q = rec.get('q')
    if q != 6:
        return False, 'q'
    alpha = tuple(rec['alpha'])
    p = tuple(rec['p'])
    aq = rec['aq']
    if len(alpha) != 5 or len(p) != 5:
        return False, 'shape'
    if mode == 'coarse':
        m = rho = None
        sharpen = width = False
        key = (alpha, p, aq)
        ck = (alpha, p, aq)
        m_rho = None
    else:
        m = rec.get('m'); rho = rec.get('rho')
        if not (isinstance(m, int) and isinstance(rho, int)):
            return False, 'm_rho'
        sharpen = True
        width = (mode == 'width')
        key = (alpha, p, aq, m, rho)
        ck = (alpha, p, m, rho)
        m_rho = (m, rho)
    sc_key = (alpha, p) if mode == 'coarse' else (alpha, p, m, rho)
    if sc_key not in struct_cache:
        try:
            struct_cache[sc_key] = make_structure(q, alpha, p, aq, m, rho, sharpen, width)
        except Exception as e:
            return False, f'struct:{e}'
    st = struct_cache[sc_key]
    # Note: aq is not part of structure except beq[q], which depends on aq;
    # recompute beq last entry from this record
    beq = st['beq']
    if beq[-1] != aq:
        beq = list(beq); beq[-1] = aq
    y = rec.get('y')
    if not isinstance(y, list) or len(y) != q - 1:
        return False, 'y_len'
    yF = []
    for ent in y:
        if not (isinstance(ent, list) and len(ent) == 2):
            return False, 'y_entry'
        num, den = ent
        if not (isinstance(num, int) and isinstance(den, int) and den > 0):
            return False, 'y_frac'
        yF.append(F(num, den))
    coeff = [F(0)] * st['N']
    vars_ = st['vars_']
    for vi, (ti, j) in enumerate(vars_):
        coeff[vi] = yF[j - 2]
    rhs = sum(yF[i] * beq[i] for i in range(q - 1))
    zl = rec.get('zlabel')
    if not isinstance(zl, list):
        return False, 'zlabel'
    seen = set()
    row_data = st['row_data']
    all_nonneg_int_lists = True
    for ent in zl:
        if not (isinstance(ent, list) and len(ent) == 3):
            return False, 'z_entry'
        label_raw, num, den = ent
        if not (isinstance(num, int) and isinstance(den, int) and den > 0):
            return False, 'z_frac'
        z = F(num, den)
        if z < 0:
            return False, 'z_neg'
        label = tupleize(label_raw)
        if label in seen:
            return False, 'dup_label'
        seen.add(label)
        try:
            d, ub = row_data(label)
        except Exception as e:
            return False, f'row:{e}'
        for vi, c in d:
            coeff[vi] += z * c
        rhs += z * ub
    for c in coeff:
        if c < 0:
            return False, 'neg_coeff'
    if not (rhs < 0):
        return False, 'rhs_nonneg'
    return True, rhs

def main():
    mode = sys.argv[1]
    certfile = sys.argv[2]
    allowfile = sys.argv[3]
    if mode not in ('coarse', 'sharp', 'width'):
        raise SystemExit('mode must be coarse|sharp|width')
    withmr = (mode != 'coarse')
    allow = set()
    with open(allowfile) as f:
        for line in f:
            if line.strip():
                allow.add(parse_row_key(line, withmr))
    print(f'allow_keys={len(allow)} mode={mode}')
    t0 = time.time()
    n = 0; bad = 0; dup = 0; foreign = 0
    seen = set()
    struct_cache = {}
    bad_msgs = []
    op = gzip.open if certfile.endswith('.gz') else open
    with op(certfile, 'rt') as f:
        for line in f:
            if not line.strip():
                continue
            rec = json.loads(line)
            n += 1
            alpha = tuple(rec['alpha']); p = tuple(rec['p']); aq = rec['aq']
            if mode == 'coarse':
                key = (alpha, p, aq)
            else:
                key = (alpha, p, aq, rec.get('m'), rec.get('rho'))
            if key in seen:
                dup += 1
            seen.add(key)
            if key not in allow:
                foreign += 1
            ok, info = check_cert(rec, mode, struct_cache)
            if not ok:
                bad += 1
                if len(bad_msgs) < 10:
                    bad_msgs.append((n, key, info))
            if n % 10000 == 0:
                print(f'checked {n} bad {bad} dup {dup} foreign {foreign} time {time.time()-t0:.1f}', flush=True)
    for m in bad_msgs:
        print('BAD', m)
    print(f'DONE mode={mode} checked={n} bad={bad} dup={dup} foreign={foreign} unique={len(seen)} time={time.time()-t0:.1f}s')
    return 0 if (bad == 0 and dup == 0 and foreign == 0) else 1

if __name__ == '__main__':
    sys.exit(main())
