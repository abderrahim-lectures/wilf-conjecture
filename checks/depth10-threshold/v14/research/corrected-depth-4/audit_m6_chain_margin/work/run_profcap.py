#!/usr/bin/env python3
import sys, json, time
from multiprocessing import Pool
from collections import defaultdict
from caplp import Slack
from profcaplp import solve_profcap

def comps_fixed(total, length, p1min=True):
    if length == 1:
        yield (total,); return
    if not p1min:
        for v in range(total + 1):
            for tail in comps_fixed(total - v, length - 1, False):
                yield (v,) + tail
        return
    for p1 in range(1, total + 1):
        for rest in comps_fixed(total - p1, length - 1, False):
            yield (p1,) + rest

def residual_profiles(q, T):
    ent = T[str(q)]
    profs = []
    for n in range(3, q - 1):
        e = ent.get(str(n))
        if not e: continue
        J = e['Jmin']
        if not J or J <= 2: continue
        L = J - 1
        for c in comps_fixed(n, L, True):
            if c[0] == n: continue
            profs.append(tuple(c) + (0,) * (q - 2 - L))
    for n in (q - 1, q):
        for p2 in range(1, n):
            profs.append((n - p2, p2) + (0,) * (q - 4))
    return profs

def work(args):
    q, p = args
    v, res = solve_profcap(q, p)
    return p, v

if __name__ == '__main__':
    q = int(sys.argv[1])
    T = json.load(open('../../../smxxp7k8a/m6/out/cap_table.json'))
    profs = residual_profiles(q, T)
    print('q=%d residual profiles: %d' % (q, len(profs)), flush=True)
    t0 = time.time()
    with Pool(4) as pool:
        out = pool.map(work, [(q, p) for p in profs], chunksize=16)
    stat = defaultdict(lambda: [0, 0, 0]); worst = {}
    for p, v in out:
        n = sum(p); sl = Slack(q, n)
        st = stat[n]; st[0] += 1
        if v is not None and v <= sl + 1e-6:
            st[1] += 1
        else:
            st[2] += 1
            g = (v - sl) if v is not None else float('inf')
            if n not in worst or g > worst[n][0]:
                worst[n] = (g, p)
    tot = [0, 0, 0]
    for n in sorted(stat):
        a, b_, c_ = stat[n]; tot = [tot[0]+a, tot[1]+b_, tot[2]+c_]
        print('  n=%2d total=%5d ok=%5d fail=%5d worstgap=%s' % (n, a, b_, c_, ('%.4g' % worst[n][0]) if n in worst else '-'))
    print('TOTAL', tot, 'elapsed %.1fs' % (time.time() - t0))
    json.dump({'q': q, 'profs': [[list(p), v] for p, v in out]}, open('profcap_q%d.json' % q, 'w'))
