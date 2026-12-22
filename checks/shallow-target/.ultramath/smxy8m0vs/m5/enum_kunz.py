"""Enumerate all valid Kunz vectors with k_r <= K by DFS, purely in integers."""
from m5lib import kunz_data

def enum_kunz(m, K):
    """Yield tuples k=(k_1,...,k_{m-1}) with 1<=k_r<=K satisfying Kunz inequalities."""
    k = [0] * m  # k[r] for r=1..m-1 ; index r
    # constraints checked incrementally
    def rec(j, lo_cap=None):
        if j == m:
            yield tuple(k[1:])
            return
        # upper bound from constraints with sum j: k_j <= k_i + k_{j-i}, 1<=i<=j-i
        ub = K
        for i in range(1, j // 2 + 1):
            s = k[i] + k[j - i]
            if s < ub:
                ub = s
        for v in range(1, ub + 1):
            # constraints where j is the largest index and i+j >= m:  k_{i+j-m} <= k_i + v + 1
            ok = True
            for i in range(max(1, m - j), j):
                r = i + j - m
                if r >= 1 and k[r] > k[i] + v + 1:
                    ok = False; break
            if ok and 2 * j >= m:
                r = 2 * j - m
                if r >= 1 and k[r] > 2 * v + 1:
                    ok = False
            if ok:
                k[j] = v
                yield from rec(j + 1)
        k[j] = 0
    yield from rec(1)

if __name__ == '__main__':
    import sys, time
    for m in range(2, 15):
        K = 6
        t0 = time.time()
        cnt = 0
        for kk in enum_kunz(m, K):
            cnt += 1
        print(m, K, cnt, round(time.time() - t0, 2), flush=True)
