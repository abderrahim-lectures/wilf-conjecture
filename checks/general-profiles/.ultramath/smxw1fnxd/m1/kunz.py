"""Enumerate numerical semigroups with given multiplicity m and depth q via Kunz coordinates.

Kunz: x_1..x_{m-1} >= 1, w_i = x_i*m + i (i=1..m-1), w_0=0.
  x_a + x_b >= x_t + need,  t=(a+b)%m, need = 1 if a+b>=m else 0   (t=0: trivial)
  conductor c = max_i w_i - m + 1 ;  depth q  <=>  max_i x_i = q.
"""
import sys


def enumerate_kunz(m, q):
    x = [0] * m
    res = []

    def rec(i, has_q):
        if i == m:
            if has_q:
                res.append(tuple(x[1:]))
            return
        hi = q
        for a in range(1, i):
            b = i - a
            if a <= b:
                hi = min(hi, x[a] + x[b])
            b2 = i + m - a
            if 1 <= b2 < i:
                hi = min(hi, x[a] + x[b2] + 1)
        lo = 1
        for a in range(1, i):
            b = a + i
            if b < m and b <= i:
                lo = max(lo, x[b] - x[a])
            b2 = a + i - m
            if 1 <= b2 <= i:
                lo = max(lo, x[b2] - x[a] - 1)
        for v in range(lo, hi + 1):
            x[i] = v
            ok = True
            for a in range(1, i + 1):
                for b in range(a, i + 1):
                    s = a + b
                    t = s % m
                    need = 1 if s >= m else 0
                    if 1 <= t <= i:
                        if x[a] + x[b] < x[t] + need:
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                rec(i + 1, has_q or v == q)
        x[i] = 0

    rec(1, False)
    return res


def kunz_gens(m, x):
    """Minimal generators (list) and conductor from Kunz vector x = (x_1..x_{m-1})."""
    w = [0] + [x[i - 1] * m + i for i in range(1, m)]
    c = max(w) - m + 1
    Ap = set(w)
    gens = [m]
    for r in range(1, m):
        wr = w[r]
        dec = False
        for a in range(1, m):
            if w[a] < wr and (wr - w[a]) in Ap:
                dec = True
                break
        if not dec:
            gens.append(wr)
    return gens, c


if __name__ == '__main__':
    m = int(sys.argv[1])
    q = int(sys.argv[2])
    r = enumerate_kunz(m, q)
    print(len(r))
    # sanity: check a few against NS
    from ns import NS
    for x in r[:50]:
        gens, c = kunz_gens(m, x)
        S = NS(gens, c)
        assert S.m == m and S.c == c, (m, x, gens, c, S.m, S.c, S.q)
        assert S.q == q, (m, x, S.q)
