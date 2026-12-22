#!/usr/bin/env python3
"""Independent exact (Fraction) checker for the level-profile Hilbert-Macaulay
LP Farkas certificates (coarse and sharpened-window / width variants).

Written from the definitions in results/topheavy-beyond.md Theorem 2.1 and
Proposition 3.1; it does not import the m2/m3 generator or verifier code.

Model.  Fix q, signature alpha_1..alpha_{q-1}, p_1..p_{q-1}, alpha_q.
For every type tau = multiset of active levels with multiplicity k_u > 0,
r = sum k_u, S = sum u k_u, c1 = k_1 + 1 - r, cap(tau)=prod C(b_u+k_u-1,k_u)
with b_1=alpha_1 and b_u=p_u (2<=u<=q-1), the variables x_{tau,j} >= 0 are
defined for admissible levels j in a window W(tau):
  coarse: lo=max(r, S+min(0,c1), 2),      hi=min(q, S+r-1);
  sharp : lo=max(r, S+floor((Tmin+rho)/m),2), hi=min(q,S+floor((Tmax+rho)/m)),
          Tmin=k_1-rho*(r-k_1), Tmax=r*rstar  (rstar=m-1-rho),
          with tmax=rstar-1 if rstar>=2 else -1 (the sharpened offset lemma:
          primitive offsets below c lie in [1,rstar-1] for level 1 and in
          [-rho,rstar-1] for levels >=2; rstar itself is impossible because
          any S-element in that residue <=c-1 would force c-1 in S).
Constraints:
  (E_j) sum_{tau: j in W(tau)} x_{tau,j} = b_j           (j=2..q)
        b_j=alpha_j-p_j (2<=j<=q-1), b_q=alpha_q;
  (C_tau) sum_{j in W(tau)} x_{tau,j} <= cap(tau);
  (W_{tau,j}) x_{tau,j} <= min(cap(tau), width(tau,j))     [sharp/width only]
  (D_r) sum_{tau:r(tau)=r} sum_j x_{tau,j} <= C(n+r-2,r), 2<=r<=q;
  (M2_w) 2 h_2^{(w)} <= (h_1^{(w)}+1) h_1^{(w)};
  (M_{r,w}) r h_r^{(w)} <= (h_1^{(w)}+r-1) h_{r-1}^{(w)}, 3<=r<=q,
        h_1^{(w)}=sum_{j=1}^{min(w,q-1)} p_j - 1,
        h_r^{(w)}=sum_{tau:r(tau)=r, j in W(tau), j<=r+w-1} x_{tau,j}.
A certificate is a rational vector y (equality multipliers) and nonnegative
rational z_label (inequality multipliers).  It is valid iff, after summing
z*inequality rows and y*equality rows, every variable coefficient is >=0 and
the total right-hand side is <0.
"""
from fractions import Fraction as F
from math import comb

def parse_row(t, q):
    assert len(t) >= 2*q + 8 or len(t) >= 2*q + 6, (q, len(t))
    L = t[0]
    alpha = tuple(t[1:q])
    ps = tuple(t[q:2*q-2])
    idx = 2*q - 2
    n, D, delta, aq, pq, m, e, rho = t[idx:idx+8]
    p = (alpha[0] + 1,) + ps
    b = {1: alpha[0]}
    for u in range(2, q):
        b[u] = p[u-1]
    return dict(L=L, alpha=alpha, p=p, ps=ps, aq=aq, pq=pq, m=m, e=e,
                rho=rho, n=n, D=D, delta=delta, b=b)

def key_of_row(t, q):
    L = t[0]
    alpha = tuple(t[1:q])
    ps = tuple(t[q:2*q-2])
    idx = 2*q - 2
    aq = t[idx+3]
    p = (alpha[0] + 1,) + ps
    return (alpha, p, aq)

def sharp_window(q, counts, m, rho):
    r = sum(k for _, k in counts)
    if r < 2 or r > q:
        return None
    S = sum(u*k for u, k in counts)
    n1 = sum(k for u, k in counts if u == 1)
    rstar = m - 1 - rho
    if n1 > 0 and rstar < 2:
        return None
    Tmin = n1 - rho*(r - n1)
    tmax = (rstar - 1) if rstar >= 2 else -1
    Tmax = r * tmax
    lo = max(r, S + (Tmin + rho)//m, 2)
    hi = min(q, S + (Tmax + rho)//m)
    return (lo, hi) if lo <= hi else None

def width_bound(q, counts, m, rho, j):
    r = sum(k for _, k in counts)
    if r < 2:
        return 0
    S = sum(u*k for u, k in counts)
    n1 = sum(k for u, k in counts if u == 1)
    rstar = m - 1 - rho
    if n1 > 0 and rstar < 2:
        return 0
    Tmin = n1 - rho*(r - n1)
    tmax = (rstar - 1) if rstar >= 2 else -1
    Tmax = r * tmax
    loT = max(Tmin, (j - S)*m - rho)
    hiT = min(Tmax, (j - S + 1)*m - rho - 1)
    return max(0, hiT - loT + 1)

def coarse_window(q, counts):
    r = sum(k for _, k in counts)
    if r < 2 or r > q:
        return None
    S = sum(u*k for u, k in counts)
    n1 = sum(k for u, k in counts if u == 1)
    c1 = n1 + 1 - r
    lo = max(r, S + min(0, c1), 2)
    hi = min(q, S + r - 1)
    return (lo, hi) if lo <= hi else None

def enumerate_types(q, b, m=None, rho=None, sharpen=False):
    """Enumerate all types with r>=2 and nonempty admissible window.
    No S-cutoff is used; this is a superset of the generator enumeration and
    every genuine type is included."""
    levels = sorted(u for u in range(1, q) if b.get(u, 0) > 0)
    out = []
    def rec(i, r, S, n1, cap, counts):
        if i == len(levels):
            if r < 2 or r > q:
                return
            ct = tuple((u, k) for u, k in counts if k > 0)
            win = sharp_window(q, ct, m, rho) if sharpen else coarse_window(q, ct)
            if win is None:
                return
            lo, hi = win
            if lo <= hi:
                out.append((ct, r, S, lo, hi, cap))
            return
        u = levels[i]
        bv = b[u]
        for k in range(0, q + 1):
            if r + k > q:
                break
            w = comb(bv + k - 1, k) if k > 0 else 1
            counts.append((u, k))
            rec(i+1, r+k, S+u*k, n1 + (k if u == 1 else 0), cap*w, counts)
            counts.pop()
    rec(0, 0, 0, 0, 1, [])
    out.sort(key=lambda x: x[0])
    return out

def make_model(q, alpha, p, aq, m=None, rho=None, sharpen=False):
    assert len(alpha) == q-1 and len(p) == q-1
    assert all(isinstance(v, int) and v >= 0 for v in alpha)
    assert all(isinstance(v, int) and v >= 0 for v in p)
    assert p[0] == alpha[0] + 1, ('p1 != alpha1+1', p[0], alpha[0])
    for u in range(2, q):
        assert p[u-1] <= alpha[u-1], ('p_u>alpha_u', u, p[u-1], alpha[u-1])
    b = {1: alpha[0]}
    for u in range(2, q):
        b[u] = p[u-1]
    tys = enumerate_types(q, b, m, rho, sharpen)
    type_index = {t[0]: ti for ti, t in enumerate(tys)}
    vars_ = []
    vidx = {}
    for ti, (ct, r, S, lo, hi, cap) in enumerate(tys):
        for j in range(lo, hi + 1):
            vidx[(ti, j)] = len(vars_)
            vars_.append((ti, j))
    return dict(q=q, alpha=tuple(alpha), p=tuple(p), aq=aq, m=m, rho=rho,
                sharpen=sharpen, b=b, tys=tys, type_index=type_index,
                vars=vars_, vidx=vidx, n=sum(p))

def row_vector(model, label):
    """Return (dict var_index->int coeff, ub Fraction/int) for a cited row."""
    q = model['q']; p = model['p']; tys = model['tys']
    type_index = model['type_index']; vars_ = model['vars']; vidx = model['vidx']
    n = model['n']; m = model['m']; rho = model['rho']
    if not isinstance(label, list) or len(label) < 2:
        raise ValueError('bad label')
    kind = label[0]
    if kind == 'C':
        ct = tuple((int(u), int(k)) for u, k in label[1])
        if ct not in type_index:
            raise ValueError(f'C type not in enumerated types: {ct}')
        ti = type_index[ct]
        _, r, S, lo, hi, cap = tys[ti]
        return {vidx[(ti, j)]: 1 for j in range(lo, hi+1)}, cap
    if kind == 'W':
        if not model['sharpen']:
            raise ValueError('W label in coarse model')
        ct = tuple((int(u), int(k)) for u, k in label[1])
        j = int(label[2])
        if ct not in type_index:
            raise ValueError(f'W type not in enumerated types: {ct}')
        ti = type_index[ct]
        _, r, S, lo, hi, cap = tys[ti]
        if not (lo <= j <= hi):
            raise ValueError(f'W level {j} outside window [{lo},{hi}]')
        w = width_bound(q, ct, m, rho, j)
        ub = min(w, cap)
        return {vidx[(ti, j)]: 1}, ub
    if kind == 'D':
        r = int(label[1])
        if not (2 <= r <= q):
            raise ValueError(f'bad D r={r}')
        d = {}
        for vi, (ti, j) in enumerate(vars_):
            if tys[ti][1] == r:
                d[vi] = 1
        return d, comb(n + r - 2, r)
    if kind == 'M2':
        w = int(label[1])
        if not (1 <= w <= q):
            raise ValueError(f'bad M2 w={w}')
        H1 = sum(p[j-1] for j in range(1, min(w, q-1) + 1)) - 1
        d = {}
        for vi, (ti, j) in enumerate(vars_):
            if tys[ti][1] == 2 and j <= 1 + w:
                d[vi] = 2
        return d, (H1 + 1) * H1
    if kind == 'M':
        r = int(label[1]); w = int(label[2])
        if not (3 <= r <= q and 1 <= w <= q):
            raise ValueError(f'bad M r={r},w={w}')
        H1 = sum(p[j-1] for j in range(1, min(w, q-1) + 1)) - 1
        d = {}
        for vi, (ti, j) in enumerate(vars_):
            rr = tys[ti][1]
            if rr == r and j <= r + w - 1:
                d[vi] = d.get(vi, 0) + r
            if rr == r - 1 and j <= (r - 1) + w - 1:
                d[vi] = d.get(vi, 0) - (H1 + r - 1)
        return {k: v for k, v in d.items() if v != 0}, 0
    raise ValueError(f'unknown label kind {kind!r}')

def frac_from(pair):
    if not (isinstance(pair, list) and len(pair) == 2):
        raise ValueError('bad rational')
    num, den = pair
    if not isinstance(num, int) or not isinstance(den, int) or den <= 0:
        raise ValueError('bad rational num/den')
    return F(num, den)

def verify_cert(rec, q, sharpen, row=None):
    """Verify one certificate record exactly.  If row is given (parsed row
    dict), require the record to match that row's signature (and m,rho for
    sharp).  Returns (ok, msg)."""
    try:
        if rec.get('q') != q:
            return False, 'q mismatch'
        alpha = tuple(rec['alpha'])
        p = tuple(rec['p'])
        aq = rec['aq']
        if row is not None:
            if alpha != row['alpha'] or p != row['p'] or aq != row['aq']:
                return False, 'signature mismatch'
        if sharpen:
            if 'm' not in rec or 'rho' not in rec:
                return False, 'missing m/rho'
            m = rec['m']; rho = rec['rho']
            if row is not None and (m != row['m'] or rho != row['rho']):
                return False, 'm/rho mismatch'
        else:
            m = rho = None
        model = make_model(q, alpha, p, aq, m, rho, sharpen)
        N = len(model['vars'])
        coeff = [F(0)] * N
        y = rec.get('y', [])
        if len(y) != q - 1:
            return False, 'bad y length'
        b_j = [alpha[j-1] - p[j-1] for j in range(2, q)] + [aq]
        rhs = F(0)
        for idx, yp in enumerate(y):
            yv = frac_from(yp)
            j = idx + 2
            if yv:
                for vi, (ti, jj) in enumerate(model['vars']):
                    if jj == j:
                        coeff[vi] += yv
                rhs += yv * b_j[idx]
        seen = set()
        zl = rec.get('zlabel', [])
        for ent in zl:
            if not (isinstance(ent, list) and len(ent) == 3):
                return False, 'bad zlabel entry'
            label, num, den = ent
            if not isinstance(num, int) or not isinstance(den, int) or den <= 0:
                return False, 'bad z rational'
            z = F(num, den)
            if z < 0:
                return False, 'negative z'
            lkey = repr(label)
            if lkey in seen:
                return False, 'duplicate label'
            seen.add(lkey)
            try:
                vec, ub = row_vector(model, label)
            except Exception as e:
                return False, f'row_vector error: {e}'
            for vi, c in vec.items():
                coeff[vi] += z * c
            rhs += z * ub
        for c in coeff:
            if c < 0:
                return False, 'negative variable coefficient'
        if not (rhs < 0):
            return False, f'rhs not negative: {rhs}'
        # certify all x are nonnegative variables by construction
        return True, str(rhs)
    except Exception as e:
        return False, f'parse/exception: {e}'
