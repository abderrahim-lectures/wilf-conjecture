#!/usr/bin/env python3
"""Fresh exact-integer reference implementation of the D5 level-freezing search.

Written from the level-freezing specification (apéry distances, level counts
alpha_j - p_j, primitive choices at each level), with the same three exact
pruning rules as the acceptance engine search_v7.cpp:
  * coverage multiset upper bound (repTab)
  * level-2 forced count filter
  * top-count decrease bound
All arithmetic is Python int; no floats in any assertion or count.
CLI: ref_levelfreeze_v7.py q rows_file [maxrows]
Output: REFROW / REFDONE lines (exact counts).
"""
import sys

INF = 30000

def comb_rep(n, k):
    if k == 0:
        return 1
    if n <= 0:
        return 0
    r = 1
    for i in range(1, k + 1):
        r = r * (n + i - 1) // i
    return r

class Search:
    def __init__(self, q, v):
        self.q = q
        idx = 1
        self.al = [0] * (q + 2)
        for i in range(1, q):
            self.al[i] = v[idx]; idx += 1
        self.pn = [0] * (q + 2)
        for i in range(2, q):
            self.pn[i] = v[idx]; idx += 1
        self.n = v[idx]; self.D = v[idx + 1]; self.delta = v[idx + 2]
        self.aq = v[idx + 3]; self.pq = v[idx + 4]; self.m = v[idx + 5]
        self.e = v[idx + 6]; self.rho = v[idx + 7]
        self.pn[1] = self.al[1]
        self.rstar = self.m - 1 - self.rho
        self.c = q * self.m - self.rho
        self.maxv = self.c + self.m - 1
        self.tailv = [0] * self.m
        for r in range(self.m):
            self.tailv[r] = self.c + (((r - self.c) % self.m + self.m) % self.m)
        self.tailv[0] = 0
        self.nodes = self.leaves = self.valid = self.found = 0
        self.lev2_pos = [-1] * self.m
        self.repTab = []
        self.build_rep_tables()

    def rep_accum(self, lvl_now, lev, cost, ways, diff, bmin):
        q = self.q
        if lvl_now == q:
            diff[cost] += ways
            diff[self.maxv + 1] -= ways
            return
        slots = 0 if lvl_now == lev else self.pn[lvl_now]
        maxc = self.maxv // bmin[lvl_now]
        for cc in range(maxc + 1):
            w = comb_rep(slots, cc)
            if w == 0:
                continue
            nc = cost + cc * bmin[lvl_now]
            if nc > self.maxv:
                break
            self.rep_accum(lvl_now + 1, lev, nc, ways * w, diff, bmin)

    def build_rep_tables(self):
        q, m, rho, maxv = self.q, self.m, self.rho, self.maxv
        bmin = [0] * (q + 2)
        bmin[1] = m + 1
        for l in range(2, q):
            bmin[l] = l * m - rho
        self.repTab = [None] * q
        for lev in range(1, q):
            tab = [[0] * (maxv + 1) for _ in range(self.pn[lev] + 1)]
            for left in range(self.pn[lev] + 1):
                diff = [0] * (maxv + 2)
                maxc = maxv // bmin[lev]
                for cc in range(maxc + 1):
                    w = comb_rep(left, cc)
                    if w == 0:
                        continue
                    nc = cc * bmin[lev]
                    if nc > maxv:
                        break
                    self.rep_accum(lev + 1, lev, nc, w, diff, bmin)
                run = 0
                for B in range(maxv + 1):
                    run += diff[B]
                    tab[left][B] = run
            self.repTab[lev] = tab

    def coverage_rep_bound(self, d, lev, left):
        m = self.m
        if lev >= self.q:
            return m - 1
        if left < 0:
            left = 0
        tabs = self.repTab[lev]
        if left >= len(tabs):
            left = len(tabs) - 1
        tab = tabs[left]
        tot = 0
        maxv = self.maxv
        for s in range(m):
            ds = d[s]
            if ds >= INF or ds > maxv:
                continue
            tot += tab[maxv - ds]
        if tot > 0:
            tot -= 1
        if tot > m - 1:
            tot = m - 1
        return tot

    def lev2_forced_ok(self, d, idx, left):
        want3 = self.al[3] - self.pn[3]
        cur3 = 0
        future_avail = 0
        m, rho, q = self.m, self.rho, self.q
        for r in range(1, m):
            if d[r] >= INF:
                continue
            x = (d[r] + rho) // m
            if x < 1: x = 1
            if x > q + 1: x = q + 1
            if x == 3:
                cur3 += 1
                pos = self.lev2_pos[r]
                if pos >= idx:
                    future_avail += 1
                elif pos < 0 and want3 == 0:
                    return False
        if cur3 > want3:
            need_remove = cur3 - want3
            if need_remove > left:
                return False
            if need_remove > future_avail:
                return False
            if want3 == 0 and future_avail < cur3:
                return False
        return True

    def add_prim(self, oldd, b, rb):
        m, maxv = self.m, self.maxv
        K = maxv // b
        if K > m - 1:
            K = m - 1
        nd = [INF] * m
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
        return nd

    def count_top(self, d):
        cnt = 0
        for r in range(1, self.m):
            if d[r] > self.tailv[r]:
                cnt += 1
        return cnt

    def max_dec_bound(self, lev, remaining_at_lev):
        q = self.q
        bound = 0
        for l in range(lev, q):
            cnt = remaining_at_lev if l == lev else self.pn[l]
            if cnt == 0:
                continue
            B = 1
            jmax = min(q, q - l + 1)
            for j in range(1, jmax + 1):
                B += self.al[j] if j < q else (self.aq + self.pq)
            bound += cnt * B
        return bound

    def leaf(self, d):
        self.leaves += 1
        if d[self.rstar] <= self.c - 1:
            return
        top = 0
        for r in range(1, self.m):
            if d[r] > self.tailv[r]:
                top += 1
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
        m = self.m
        if self.coverage_rep_bound(d, lev, left) < (m - 1) - self.pq:
            return
        if lev == 2 and not self.lev2_forced_ok(d, idx, left):
            return
        if left == 0:
            self.dfs(lev + 1, d)
            return
        if len(cand) - idx < left:
            return
        if len(cand) - idx > left:
            self.choose(lev, cand, idx + 1, left, d)
        self.nodes += 1
        r = cand[idx]
        t = r if r <= self.rstar else r - m
        b = lev * m + t
        nd = self.add_prim(d, b, r)
        tc = self.count_top(nd)
        if tc < self.pq:
            return
        if tc - self.pq > self.max_dec_bound(lev, left - 1):
            return
        self.choose(lev, cand, idx + 1, left - 1, nd)

    def dfs(self, lev, d):
        q = self.q
        if lev == q:
            self.leaf(d)
            return
        tc = self.count_top(d)
        if tc < self.pq:
            return
        if tc - self.pq > self.max_dec_bound(lev, self.pn[lev]):
            return
        base = 0
        cand = []
        m, rho = self.m, self.rho
        for r in range(1, m):
            if d[r] < INF:
                x = (d[r] + rho) // m
                if x < 1: x = 1
                if x > q + 1: x = q + 1
            else:
                x = q + 1
            if x == lev:
                base += 1
            if x > lev and (lev > 1 or r <= self.rstar):
                cand.append(r)
        want = self.al[lev] - self.pn[lev]
        if base != want:
            return
        need = self.pn[lev]
        if need == 0:
            self.dfs(lev + 1, d)
            return
        if need > len(cand):
            return
        if lev == 2:
            self.lev2_pos = [-1] * m
            for i, rr in enumerate(cand):
                self.lev2_pos[rr] = i
        self.choose(lev, cand, 0, need, d)

    def run(self):
        m = self.m
        d0 = [INF] * m
        d0[0] = 0
        self.dfs(1, d0)
        return self.nodes, self.leaves, self.valid, self.found


def main():
    if len(sys.argv) < 3:
        sys.stderr.write("usage: ref_levelfreeze_v7.py q rows_file [maxrows]\n")
        return 1
    q = int(sys.argv[1])
    path = sys.argv[2]
    maxrows = int(sys.argv[3]) if len(sys.argv) >= 4 else 0
    rows = []
    seen = set()
    with open(path) as f:
        for line in f:
            if not line.strip():
                continue
            v = [int(x) for x in line.split()]
            if len(v) < 2 * q + 6:
                continue
            key = (v[2 * q + 3], v[2 * q + 5])
            key = key + tuple(v[1:q])
            key = key + tuple(v[i + q - 2] for i in range(2, q))
            key = key + (v[2 * q + 1], v[2 * q + 2])
            if key in seen:
                continue
            seen.add(key)
            rows.append(v)
    if maxrows > 0 and len(rows) > maxrows:
        rows = rows[:maxrows]
    tn = tl = tv = tf = 0
    for i, v in enumerate(rows):
        S = Search(q, v)
        n, l, vv, f = S.run()
        tn += n; tl += l; tv += vv; tf += f
        print(f"REFROW {i} m={S.m} rho={S.rho} nodes={n} leaves={l} valid={vv} found={f}")
    print(f"REFDONE q={q} rows={len(rows)} nodes={tn} leaves={tl} valid={tv} found={tf}")
    return 0

if __name__ == "__main__":
    sys.exit(main())
