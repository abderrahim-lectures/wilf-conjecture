#!/usr/bin/env python3
"""Fresh exact-integer reference implementation of the D9 fast_search engine.

Implements the generic level-freezing search from the mathematical
specification (Apéry distances, level counts, primitive choices, leaf
conditions, W = e*L - c) with the exact cumulative and top-count pruning
rules of fast_search.cpp mode 1 (and mode 0 without the cumulative filter).
All arithmetic is Python int; no floats enter any count.
CLI: ref_fast_search.py q rows_file mode [maxrows]
Output: REFROW / REFDONE lines (exact counts).
"""
import sys

INF = 30000

class Search:
    def __init__(self, q, v, useprune):
        self.q = q
        self.useprune = useprune
        idx = 1
        self.al = [0] * (q + 2)
        for i in range(1, q):
            self.al[i] = v[idx]; idx += 1
        self.pn = [0] * (q + 2)
        for i in range(2, q):
            self.pn[i] = v[idx]; idx += 1
        self.n = v[idx]; self.D = v[idx + 1]; self.delta = v[idx + 2]
        self.aq = v[idx + 3]; self.pq = v[idx + 4]; self.m = v[idx + 5]
        self.e_field = v[idx + 6]; self.rho = v[idx + 7]
        self.pn[1] = self.al[1]
        self.rstar = self.m - 1 - self.rho
        self.c = q * self.m - self.rho
        self.maxv = self.c + self.m - 1
        self.Blev = [0] * (q + 2)
        for l in range(1, q):
            jmax = min(q, q - l + 1)
            B = 1
            for j in range(1, jmax + 1):
                B += self.al[j] if j < q else (self.aq + self.pq)
            self.Blev[l] = B
        self.sufB = [0] * (q + 3)
        self.sufB[q] = 0
        for l in range(q - 1, 0, -1):
            self.sufB[l] = self.sufB[l + 1] + self.pn[l] * self.Blev[l]
        self.Cum = [0] * (q + 2)
        s = 0
        for j in range(1, q):
            s += self.al[j]
            self.Cum[j] = s
        self.Cum[q] = s + self.aq
        self.tailv = [0] * self.m
        for r in range(self.m):
            self.tailv[r] = self.c + (((r - self.c) % self.m + self.m) % self.m)
        self.tailv[0] = 0
        self.nodes = self.leaves = self.valid = self.found = 0

    def add_prim(self, oldd, b, rb):
        m, maxv = self.m, self.maxv
        K = maxv // b
        if K > m - 1:
            K = m - 1
        nd = [INF] * m
        top = 0
        for s in range(m):
            best = oldd[s]
            cur = s
            for k in range(1, K + 1):
                cur -= rb
                if cur < 0:
                    cur += m
                ov = oldd[cur]
                if ov < INF:
                    val = ov + k * b
                    if val < best:
                        best = val
            if best > maxv:
                best = INF
            nd[s] = best
            if s and best > self.tailv[s]:
                top += 1
        return nd, top

    def count_top(self, d):
        cnt = 0
        for r in range(1, self.m):
            if d[r] > self.tailv[r]:
                cnt += 1
        return cnt

    def cum_ok(self, d, lev, rem_lev):
        q, m, rho, pq = self.q, self.m, self.rho, self.pq
        hist = [0] * (q + 2)
        for r in range(1, m):
            dr = d[r]
            if dr < INF:
                x = (dr + rho) // m
                if x < 1: x = 1
                if x > q + 1: x = q + 1
            else:
                x = q + 1
            hist[x] += 1
        tc = hist[q + 1]
        if tc < pq:
            return False, tc
        cum = 0
        for j in range(1, q + 1):
            cum += hist[j]
            if cum > self.Cum[j]:
                return False, tc
        pref = [0] * (q + 1)
        for j in range(1, q + 1):
            pref[j] = pref[j - 1] + hist[j]
        req = 0
        for L in range(q - 1, lev - 1, -1):
            req += rem_lev if L == lev else self.pn[L]
            avail = (m - 1) - pref[L]
            if req > avail:
                return False, tc
        return True, tc

    def leaf(self, d):
        self.leaves += 1
        if d[self.rstar] <= self.c - 1:
            return
        top = self.count_top(d)
        if top != self.pq:
            return
        self.valid += 1
        q = self.q
        L = q
        for j in range(1, q):
            L += (q - j) * self.al[j]
        e = 1 + self.pq
        for j in range(1, q):
            e += self.pn[j]
        W = e * L - self.c
        if W < 0:
            self.found += 1

    def choose(self, lev, cand, idx, left, d):
        if left == 0:
            self.dfs(lev + 1, d)
            return
        if len(cand) - idx < left:
            return
        if len(cand) - idx > left:
            self.choose(lev, cand, idx + 1, left, d)
        self.nodes += 1
        r = cand[idx]
        t = r if r <= self.rstar else r - self.m
        b = lev * self.m + t
        nd, tc = self.add_prim(d, b, r)
        if tc < self.pq:
            return
        bound = (left - 1) * self.Blev[lev] + self.sufB[lev + 1] if left > 0 else self.sufB[lev + 1]
        if tc - self.pq > bound:
            return
        if self.useprune:
            ok, _tc2 = self.cum_ok(nd, lev, left - 1)
            if not ok:
                return
        self.choose(lev, cand, idx + 1, left - 1, nd)

    def dfs(self, lev, d):
        q = self.q
        if lev == q:
            self.leaf(d)
            return
        if self.useprune:
            ok, tc = self.cum_ok(d, lev, self.pn[lev])
            if not ok:
                return
        else:
            tc = self.count_top(d)
            if tc < self.pq:
                return
        if tc - self.pq > self.pn[lev] * self.Blev[lev] + self.sufB[lev + 1]:
            return
        base = 0
        cand = []
        m, rho = self.m, self.rho
        for r in range(1, m):
            dr = d[r]
            if dr < INF:
                x = (dr + rho) // m
                if x < 1: x = 1
                if x > q + 1: x = q + 1
            else:
                x = q + 1
            if x == lev:
                base += 1
            if x > lev and (lev > 1 or r <= self.rstar):
                cand.append(r)
        if base != self.al[lev] - self.pn[lev]:
            return
        need = self.pn[lev]
        if need == 0:
            self.dfs(lev + 1, d)
            return
        if need > len(cand):
            return
        self.choose(lev, cand, 0, need, d)

    def run(self):
        d0 = [INF] * self.m
        d0[0] = 0
        self.dfs(1, d0)
        return self.nodes, self.leaves, self.valid, self.found


def main():
    if len(sys.argv) < 4:
        sys.stderr.write("usage: ref_fast_search.py q rows_file mode [maxrows]\n")
        return 1
    q = int(sys.argv[1])
    path = sys.argv[2]
    mode = int(sys.argv[3])
    maxrows = int(sys.argv[4]) if len(sys.argv) >= 5 else 0
    rows = []
    with open(path) as f:
        for line in f:
            if not line.strip():
                continue
            v = [int(x) for x in line.split()]
            if len(v) < 2 * q + 6:
                continue
            rows.append(v)
    if maxrows > 0 and len(rows) > maxrows:
        rows = rows[:maxrows]
    tn = tl = tv = tf = 0
    for i, v in enumerate(rows):
        S = Search(q, v, mode)
        n, l, vv, ff = S.run()
        tn += n; tl += l; tv += vv; tf += ff
        if vv > 0 or ff > 0:
            print(f"REFROW {i} m={S.m} rho={S.rho} nodes={n} leaves={l} valid={vv} found={ff}")
    print(f"REFDONE q={q} rows={len(rows)} nodes={tn} leaves={tl} valid={tv} found={tf}")
    return 0

if __name__ == "__main__":
    sys.exit(main())
