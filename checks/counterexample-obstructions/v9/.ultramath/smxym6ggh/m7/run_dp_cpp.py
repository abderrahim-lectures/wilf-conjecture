#!/usr/bin/env python3
"""Run C++ order-3 DP over all stabilized 3|m pairs for a given t."""
import os, sys, time, subprocess, math
HERE = os.path.dirname(os.path.abspath(__file__))

def parse_classifier(path):
    S = {}
    for line in open(path):
        kv = dict(x.split('=') for x in line.split())
        A1 = int(kv['A1']); A2 = int(kv['A2'])
        rest = tuple(int(x) for x in kv['rest'].split(',')) if kv['rest'] else ()
        S[(A1, A2, rest)] = (int(kv['h']), int(kv['Pany']), int(kv['Ppos']),
                             int(kv['msat']), int(kv['coef']), int(kv['const']), int(kv['q0']))
    return S

def stabilized_pairs(S, t, mmax=200):
    out = set()
    for key in S:
        A1, A2, rest = key
        h, pa, pp = S[key][:3]
        for m in range(max(20, h + 1), mmax):
            if m % 3:
                continue
            B3 = min(pa, pp + m - 1 - h)
            if B3 <= 0:
                continue
            lhs = 3 * B3 - 2 * m
            rhs = t * (m - B3)
            ok = False
            if lhs > 0:
                ok = True
            elif lhs == 0:
                ok = (0 > rhs)
            else:
                if -rhs >= 1:
                    ok = ((-rhs - 1) // (-lhs) >= 41)
            if ok:
                out.add((key, m))
    return out

if __name__ == '__main__':
    t = int(sys.argv[1])
    S = parse_classifier(os.path.join(HERE, f'ce_t{t}.out'))
    stab = stabilized_pairs(S, t)
    items = sorted(stab, key=lambda x: (x[0][0], x[0][1], x[0][2], x[1]))
    print(f"t={t}: survivors={len(S)} pairs={len(items)}", flush=True)
    inp = os.path.join(HERE, f'dp_input_t{t}.txt')
    with open(inp, 'w') as fh:
        for (key, m) in items:
            A1, A2, rest = key
            fh.write(f"{m} {A1} {A2} {','.join(map(str,rest)) if rest else '-'}\n")
    t0 = time.time()
    r = subprocess.run([os.path.join(HERE, 'order3_dp')], stdin=open(inp), capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    lines = r.stdout.strip().splitlines()
    assert len(lines) == len(items), (len(lines), len(items))
    from collections import Counter
    gapcnt = Counter()
    bad = []
    worst = None
    out_rows = []
    for (key, m), line in zip(items, lines):
        toks = line.split()
        mm, A1, A2 = int(toks[0]), int(toks[1]), int(toks[2])
        restr = toks[3]
        d = int(toks[4])
        info = toks[5] if len(toks) > 5 else ''
        assert (mm, A1, A2, restr) == (m, key[0], key[1], ','.join(map(str,key[2])) if key[2] else '-'), (line, key, m)
        Dcrit = 2 * m // 3 + 1
        gap = d - Dcrit
        gapcnt[gap] += 1
        if worst is None or gap > worst[0]:
            worst = (gap, key, m, d, Dcrit, info)
        if d > 2 * m // 3:
            bad.append((key, m, d, Dcrit, info))
        out_rows.append((t, m, key[0], key[1], key[2], d, Dcrit, info))
    dt = time.time() - t0
    print(f"t={t}: DP done in {dt:.1f}s; gap hist={sorted(gapcnt.items())}")
    print(f"  worst gap={worst[0]} key={worst[1]} m={worst[2]} maxD={worst[3]} Dcrit={worst[4]} info={worst[5]}")
    print(f"  BAD (maxD > 2m/3): {len(bad)}")
    for b in bad[:10]:
        print("  BADROW", b)
    with open(os.path.join(HERE, f'dp_t{t}.out'), 'w') as fh:
        for (t_, m, A1, A2, rest, d, Dcrit, info) in out_rows:
            fh.write(f"t={t_} m={m} A1={A1} A2={A2} rest={','.join(map(str,rest))} maxD={d} Dcrit={Dcrit} info={info}\n")
    ms = sorted(set(m for (key, m) in stab))
    print(f"  m values: {ms}")
