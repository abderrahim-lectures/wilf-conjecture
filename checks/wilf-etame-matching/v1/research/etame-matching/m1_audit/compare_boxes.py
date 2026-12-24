#!/usr/bin/env python3
"""Run original semigroup_tame_kunz enumerator and independent audit_kunz on every
reported (mode,q,m) cell, compare totals/min-margins/equality counts exactly, and
aggregate minimum-margin types.  Exact integer parsing only."""
import subprocess, re, json, sys, os, time

HERE = os.path.dirname(os.path.abspath(__file__))
ORIG = os.path.join(HERE, 'tame_orig')
AUD  = os.path.join(HERE, 'audit_kunz')

boxes = []
for q, maxm in [(2, 15), (3, 15), (4, 15), (5, 12), (6, 12)]:
    boxes.append((1, q, maxm))
for q, maxm in [(2, 15), (3, 12), (4, 12), (5, 11), (6, 10)]:
    boxes.append((0, q, maxm))

def parse_orig(line):
    d = {}
    for key in ['total', 'bad', 'eq', 'exact_used']:
        m = re.search(r'\b' + key + r' (\d+)', line)
        d[key] = int(m.group(1))
    m = re.search(r'best_marg (-?\d+)', line)
    d['best_marg'] = int(m.group(1))
    m = re.search(r'at e,D,vm (\d+),(\d+),(\d+)', line)
    d['best_eDvm'] = tuple(map(int, m.groups()))
    m = re.search(r'best_k(.*)$', line)
    d['best_k'] = list(map(int, m.group(1).split())) if m and m.group(1).strip() else []
    return d

def parse_aud(line):
    d = {}
    for key in ['total', 'bad', 'eq', 'errors', 'min_marg', 'D0', 'Dpos', 'V0', 'allloop', 'dp']:
        m = re.search(r'\b' + key + r' (-?\d+)', line)
        d[key] = int(m.group(1))
    m = re.search(r'skipped (\d+),(\d+)', line)
    d['skipped'] = tuple(map(int, m.groups()))
    m = re.search(r'eqtypes(.*)$', line)
    types = {}
    for mm in re.finditer(r'\[(\d+),(\d+),(\d+):(\d+)\]', m.group(1)):
        e, D, vm, cnt = map(int, mm.groups())
        types[f'{e},{D},{vm}'] = cnt
    d['eqtypes'] = types
    return d

def main():
    out_path = os.path.join(HERE, 'box_comparison.json')
    cells = []
    box_agg = {}
    t0 = time.time()
    for mode, q, maxm in boxes:
        tag = 'SPECIAL' if mode == 1 else 'GENERAL'
        agg = dict(total=0, bad=0, eq=0, min_marg=None, errors=0, D0=0, Dpos=0,
                   nontrivial_eq=0, eqtypes={})
        for m in range(3, maxm + 1):
            lo = subprocess.check_output([ORIG, str(m), str(q), str(mode)], text=True)
            la = subprocess.check_output([AUD, str(m), str(q), str(mode)], text=True)
            ol = [l for l in lo.splitlines() if l.startswith('DONE')][-1]
            al = [l for l in la.splitlines() if l.startswith('AUDIT')][-1]
            o = parse_orig(ol); a = parse_aud(al)
            # compare exact invariants of the two independent implementations
            assert o['total'] == a['total'], (mode, q, m, o, a)
            assert o['bad'] == 0 and a['bad'] == 0, (mode, q, m, o, a)
            assert o['eq'] == a['eq'], (mode, q, m, o, a)
            assert o['best_marg'] == a['min_marg'], (mode, q, m, o, a)
            assert a['errors'] == 0, (mode, q, m, a)
            # sanity: audit skipped invalid Kunz vectors only in special mode (or none)
            if mode == 0:
                assert a['skipped'][0] == 0
            eq_D0 = a['eqtypes'].get(f"{m},0,0", 0)
            # all D=0 have e=m,vm=0; could be split? check
            nontriv = a['eq'] - eq_D0
            assert nontriv >= 0
            rec = dict(mode=mode, q=q, m=m, orig=o, audit=a, nontrivial_eq=nontriv)
            cells.append(rec)
            agg['total'] += a['total']
            agg['bad'] += a['bad']
            agg['eq'] += a['eq']
            agg['errors'] += a['errors']
            agg['D0'] += a['D0']
            agg['Dpos'] += a['Dpos']
            agg['nontrivial_eq'] += nontriv
            agg['min_marg'] = a['min_marg'] if agg['min_marg'] is None else min(agg['min_marg'], a['min_marg'])
            for k, v in a['eqtypes'].items():
                agg['eqtypes'][k] = agg['eqtypes'].get(k, 0) + v
        box_agg[f'{tag}_q{q}_m{maxm}'] = agg
        print(f'{tag} q={q} m<={maxm}: total={agg["total"]} bad={agg["bad"]} eq={agg["eq"]} '
              f'min_margin={agg["min_marg"]} D0={agg["D0"]} Dpos={agg["Dpos"]} '
              f'nontrivial_eq={agg["nontrivial_eq"]} eqtypes={agg["eqtypes"]}', flush=True)
        print(f'  elapsed_total={time.time()-t0:.1f}s', flush=True)
    json.dump(dict(cells=cells, boxes=box_agg), open(out_path, 'w'), indent=1)
    # global aggregates
    tot = sum(a['total'] for a in box_agg.values())
    eq = sum(a['eq'] for a in box_agg.values())
    bad = sum(a['bad'] for a in box_agg.values())
    d0 = sum(a['D0'] for a in box_agg.values())
    print(f'GLOBAL cells={len(cells)} total={tot} bad={bad} eq={eq} D0={d0} nontrivial_eq={eq-d0}')
    print('COMPARE_BOXES_OK')

if __name__ == '__main__':
    main()
