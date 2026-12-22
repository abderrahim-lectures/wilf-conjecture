#!/usr/bin/env python3
# Generate exact signature rows of genuine numerical semigroups from Kunz vectors.
# Every output row is realized by the semigroup itself, so fast_search must
# report valid >= 1 on every row.  Exact Python integer arithmetic only.
import itertools, os, sys
from math import ceil

def kunz_ok(m, k):
    # k = [0, k1, ..., k_{m-1}], w_i = i + m*k_i, Kunz inequalities
    for i in range(1, m):
        ki = k[i]
        for j in range(i, m):
            s = i + j
            if s < m:
                if ki + k[j] < k[s]: return False
            elif s > m:
                if ki + k[j] + 1 < k[s - m]: return False
            else:
                if ki + k[j] < 1: return False
    return True

def row_of_semigroup(m, k):
    w = [0]*m
    for i in range(1, m): w[i] = i + m*k[i]
    F = max(w) - m
    c = F + 1
    q = (c + m - 1)//m
    rho = q*m - c
    # decomposability of each nonzero Apery element w[i]
    prim = [False]*m
    wset = set(w[1:])
    for i in range(1, m):
        # check all ordered pairs j in 1..m-1 (including j such that w[j]+w[l]=w[i])
        dec = False
        for j in range(1, m):
            # l residue = (i-j) mod m; careful residue 0 corresponds to 0 or m? summands positive nonzero Apery
            l = (i - j) % m
            if l == 0: continue
            if w[j] + w[l] == w[i]:
                dec = True; break
        prim[i] = not dec
    # level of each w[i] and of m
    def lev(x): return (x + rho)//m
    al = [0]*(q+1)   # al[1..q-1], al[q]=alpha_q
    p  = [0]*(q+1)   # p[1..q-1], p[q]
    # primitive m: level of m
    lm = lev(m)
    if lm <= q-1: p[lm] += 1
    elif lm == q: p[q] += 1
    else: return None
    for i in range(1, m):
        L = lev(w[i])
        if L <= q-1:
            al[L] += 1
            if prim[i]: p[L] += 1
        elif L == q:
            if prim[i]: p[q] += 1
            else: al[q] += 1
        else:
            return None
    H = 1 + sum(al[1:q])
    if H + al[q] + p[q] != m:
        return None
    if p[1] != 1 + al[1]:
        return None
    if p[q] == 0:
        # still a genuine row; keep for positive controls (search supports pq=0)
        pass
    n = sum(p[1:q])
    D = H - n
    delta = sum((q-1-j)*al[j] for j in range(1, q-1))
    e = n + p[q]
    L0 = sum((q-i)*al[i] for i in range(0, q))  # al[0] treated via q
    L0 = q + sum((q-j)*al[j] for j in range(1, q))
    row = [L0] + al[1:q] + p[2:q] + [n, D, delta, al[q], p[q], m, e, rho, 0, 0]
    return row

def main():
    outdir = sys.argv[1] if len(sys.argv) > 1 else 'work/positive2'
    os.makedirs(outdir, exist_ok=True)
    maxm = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    kmax = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    files = {}
    tot = 0
    for m in range(2, maxm+1):
        for ks in itertools.product(range(1, kmax+1), repeat=m-1):
            k = [0] + list(ks)
            if not kunz_ok(m, k): continue
            row = row_of_semigroup(m, k)
            if row is None: continue
            q = (row[0] and 0)  # placeholder
            # recover q from rho/m: c=?, easier: q from row length
            # row length = 2q+8
            q = (len(row) - 8)//2
            if q < 2 or q > 12: continue
            files.setdefault(q, []).append(row)
            tot += 1
    manifest = []
    for q, rows in sorted(files.items()):
        rows.sort()
        # dedup identical rows? Keep duplicates to test multiplicity; report counts
        path = os.path.join(outdir, f'rows_q{q}.txt')
        with open(path, 'w') as f:
            for r in rows:
                f.write(' '.join(map(str, r)) + '\n')
        manifest.append((q, len(rows), len(set(map(tuple, rows)))))
    with open(os.path.join(outdir, 'manifest.txt'), 'w') as f:
        for q, nr, nd in manifest:
            f.write(f'q={q} rows={nr} distinct={nd}\n')
    print('positive2 semigroups written', tot, 'files', manifest)

if __name__ == '__main__':
    main()
