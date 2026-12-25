#!/usr/bin/env python3
"""Exact verifier for the minimum-margin case files and audit summaries."""
import gzip, json, collections, re, hashlib, os

HERE = os.path.dirname(os.path.abspath(__file__))

def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def main():
    d = json.load(open(os.path.join(HERE, 'box_comparison.json')))
    cells = {(c['mode'], c['q'], c['m']): c for c in d['cells']}
    assert len(cells) == 109
    # total counts reported
    total = sum(c['audit']['total'] for c in d['cells'])
    bad = sum(c['audit']['bad'] for c in d['cells'])
    eq = sum(c['audit']['eq'] for c in d['cells'])
    assert total == 12335636 and bad == 0 and eq == 2000853
    assert all(c['audit']['min_marg'] == 0 for c in d['cells'])
    assert all(c['orig']['total'] == c['audit']['total'] and
               c['orig']['eq'] == c['audit']['eq'] and
               c['orig']['bad'] == c['audit']['bad'] == 0 and
               c['orig']['best_marg'] == c['audit']['min_marg'] for c in d['cells'])
    # all_min_cases.txt.gz rows
    cnt = collections.Counter(); nt = 0; nD0 = 0
    with gzip.open(os.path.join(HERE, 'all_min_cases.txt.gz'), 'rt') as f:
        for line in f:
            mode, q, m, e, D, vm, kstr = line.rstrip('\n').split('\t')
            mode, q, m, e, D, vm = map(int, (mode, q, m, e, D, vm))
            ks = [int(x) for x in kstr.split(',')]
            assert len(ks) == m - 1 and all(1 <= x <= q for x in ks)
            assert e * vm == 2 * D
            if D == 0:
                assert e == m and vm == 0
                nD0 += 1
            else:
                nt += 1
            cnt[(mode, q, m)] += 1
    assert sum(cnt.values()) == eq == 2000853
    assert nD0 == 1999985 and nt == 868
    for key, c in cells.items():
        assert cnt[key] == c['audit']['eq'], (key, cnt[key], c['audit']['eq'])
        assert c['nontrivial_eq'] == c['audit']['eq'] - c['audit']['eqtypes'].get(f"{key[2]},0,0", 0)
    # nontrivial full record: verify coordinates and generator lists
    seen = collections.Counter(); lines = 0
    for line in open(os.path.join(HERE, 'nontrivial_eq_cases.txt')):
        m = re.search(r'mode=(\d+) q=(\d+) m=(\d+) e=(\d+) D=(\d+) vm=(\d+) V=(\d+) loops=(\d+) k=([0-9,]+) gens=([0-9,]+)', line)
        assert m, line
        mode, q, mm, e, D, vm, V, loops = map(int, m.groups()[:8])
        ks = list(map(int, m.group(9).split(',')))
        gens = list(map(int, m.group(10).split(',')))
        assert len(ks) == mm - 1 and all(1 <= x <= q for x in ks)
        assert D > 0 and e * vm == 2 * D and e == mm - D
        w = [0] + [i + mm * ks[i - 1] for i in range(1, mm)]
        dec = [False] * mm
        for i in range(1, mm):
            for j in range(i, mm):
                s = w[i] + w[j]
                if s <= max(w) and s % mm != 0 and w[s % mm] == s:
                    dec[s % mm] = True
        pred_gens = [mm] + [w[r] for r in range(1, mm) if not dec[r]]
        assert sorted(gens) == sorted(pred_gens), (line, gens, pred_gens)
        assert sum(dec[1:]) == D and len(pred_gens) == e
        seen[(e, D, vm)] += 1
        lines += 1
    assert lines == 868 == sum(seen.values())
    # type counts from summary tsv
    ty = collections.Counter()
    for line in open(os.path.join(HERE, 'nontrivial_eq_types.tsv')).read().splitlines()[1:]:
        e, D, vm, c, ex = line.split('\t')
        ty[(int(e), int(D), int(vm))] = int(c)
    assert ty == seen
    print('MIN_CASE_VERIFICATION_OK rows=2000853 D0=1999985 nontrivial=868 types=12')
    print('sha256 nontrivial_eq_cases.txt', sha(os.path.join(HERE, 'nontrivial_eq_cases.txt')))
    print('sha256 all_min_cases.txt.gz', sha(os.path.join(HERE, 'all_min_cases.txt.gz')))

if __name__ == '__main__':
    main()
