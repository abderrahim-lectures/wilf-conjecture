"""Correct Kunz-vector enumeration (DFS with constraints ordered by max index)."""
from math import comb

def kunz_ok(m, x):
    """x = (x_1..x_{m-1}); check w_i + w_j >= w_{(i+j) mod m} and x_i>=1."""
    if any(v < 1 for v in x):
        return False
    w = [0] + [m * x[i-1] + i for i in range(1, m)]
    for i in range(1, m):
        wi = w[i]
        for j in range(1, m):
            s = i + j
            r = s % m
            if wi + w[j] < w[r] + (0 if s < m else 0):
                # need w_i + w_j in S, i.e. >= w_{r}; S criterion: y in S iff y >= w_{y mod m}
                return False
            if wi + w[j] < w[r]:
                return False
    return True

def gen_kunz(m, Q, depth=None):
    """All valid Kunz vectors with 1 <= x_i <= Q; filter by depth q if given."""
    x = [0] * (m + 1)   # 1-indexed
    out = []
    def rec(s):
        if s == m:
            Ap = [0] + [m * x[i] + i for i in range(1, m)]
            c = max(Ap) - m + 1
            q = -(-c // m)
            if depth is None or q == depth:
                out.append(tuple(x[1:m]))
            return
        for v in range(1, Q + 1):
            ok = True
            # (i) a+b = s
            for a in range(1, s):
                b = s - a
                if b >= 1 and x[a] + x[b] < v:
                    ok = False; break
            if not ok: continue
            # (ii) s+b >= m+1: x_s + x_b + 1 >= x_{s+b-m}
            for b in range(max(1, m + 1 - s), s):
                if x[b] + v + 1 < x[s + b - m]:
                    ok = False; break
            if ok:
                x[s] = v
                rec(s + 1)
        x[s] = 0
    rec(1)
    return out
