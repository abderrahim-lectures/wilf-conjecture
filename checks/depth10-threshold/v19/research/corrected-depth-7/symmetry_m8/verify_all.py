#!/usr/bin/env python3
"""Self-contained exact verifier for the m8 symmetry / canonicalization package.

All assertions use Python integers / fractions.Fraction only; no floating point.
Usage:  python3 verify_all.py
"""
import os, sys, json, hashlib, itertools
from fractions import Fraction as F
from collections import defaultdict, Counter
from math import comb, factorial

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib'))
import chain_cap as CC
import h_farey as HF
import typewindow as TW
import ambient as AM

INP = os.path.join(HERE, 'inputs')
OUT = os.path.join(HERE, 'certs')

PINNED_INPUT_SHA = {
    'open_148_profiles.json':
        'c554cd9820b49d0cd319f2ca95dabcf7fa2431673fec9605e28a0743f7459c9c',
    'q28_open_residual_v2.json':
        '46c982efaf7a36b6db81853d13a1426680299c035749ea03b4f1fb25e634ec9e',
    'q28_residual_after_margin.jsonl':
        '2745a61588f7339db72f49310465748db1518a6f4edbedd5cee1a05c1ab0daf2',
    'remaining_after_m1.json':
        '90a00044dfe8e875b23cf23c07d4f3b50a765785a226a3cec09210e207de819a',
    'remaining_open_after_m7.json':
        'c9112c41f1b40967201d8b77bb7ee3869066bc1a3edf643202386298a4944a21',
    'remaining_open_after_m8.json':
        '8d307a81d5993151e33cd33fa2ca0241ce38e053d9adff7732b2285c5fa48ace',
}


def hash_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def load_json(name):
    with open(os.path.join(OUT, name)) as f:
        return json.load(f)


def check_manifest():
    listed = {}
    with open(os.path.join(HERE, 'SHA256SUMS.txt')) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            h, rel = line.split()
            listed[rel] = h
    actual = {}
    for sub in ('inputs', 'certs', 'lib'):
        base = os.path.join(HERE, sub)
        for fn in sorted(os.listdir(base)):
            full = os.path.join(base, fn)
            if os.path.isfile(full):
                rel = sub + '/' + fn
                actual[rel] = hash_file(full)
    assert set(listed) == set(actual), (set(listed) ^ set(actual))
    for rel, h in actual.items():
        assert listed[rel] == h, ('manifest mismatch', rel)
    print('manifest: %d files SHA-256 verified' % len(listed))
    return listed


def load_inputs():
    with open(os.path.join(INP, 'q28_open_residual_v2.json')) as f:
        open28 = [tuple(p) for p in json.load(f)]
    rm_recs = []
    with open(os.path.join(INP, 'q28_residual_after_margin.jsonl')) as f:
        for line in f:
            if line.strip():
                rm_recs.append(json.loads(line))
    rm = [tuple(r['p']) for r in rm_recs]
    farey = {}
    for nm, fn in [('148', 'open_148_profiles.json'),
                   ('113', 'remaining_open_after_m8.json'),
                   ('72', 'remaining_open_after_m7.json'),
                   ('66', 'remaining_after_m1.json')]:
        with open(os.path.join(INP, fn)) as f:
            farey[nm] = json.load(f)
    return open28, rm_recs, rm, farey


def check_inputs(open28, rm_recs, rm, farey, summary):
    # hashes
    for fn, h in PINNED_INPUT_SHA.items():
        assert hash_file(os.path.join(INP, fn)) == h, fn
    # q28 inputs
    assert len(open28) == 395 and len(set(open28)) == 395
    assert Counter(sum(p) for p in open28) == {10: 75, 14: 320}
    assert all(len(p) == 26 and p[0] >= 1 and sum(p) in (10, 14) for p in open28)
    assert len(rm) == 2651 and len(set(rm)) == 2651
    assert all(len(p) == 26 and sum(p) == r['n'] and r['q'] == 28
               and len(r['margin_J']) == 2 and len(r['margin_profile']) == 2
               for p, r in zip(rm, rm_recs))
    # Farey lists: exact fields, H recomputation, nesting
    sets = {}
    farey_stats = {}
    for nm, recs in farey.items():
        assert len(recs) == {'148': 148, '113': 113, '72': 72, '66': 66}[nm]
        s = set()
        Hmin = None; Hmax = None
        for r in recs:
            q = r['q']; n = r['n']; p = tuple(r['p'])
            assert len(p) == q - 1 and sum(p) == n and p[0] >= 1
            Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
            assert Lp == r['Lp']
            assert max(j for j in range(1, q) if p[j - 1]) == r['support']
            H, _ = HF.H_cell(q, n)
            assert H == r['H'], (nm, q, n)
            Hmin = H if Hmin is None else min(Hmin, H)
            Hmax = H if Hmax is None else max(Hmax, H)
            s.add((q, n, p))
        assert len(s) == len(recs)
        sets[nm] = s
        farey_stats[nm] = dict(profiles=len(recs), fields_and_H_ok=len(recs),
                               H_min=Hmin, H_max=Hmax,
                               q_values=sorted(set(r['q'] for r in recs)))
    assert sets['66'] <= sets['72'] <= sets['113'] <= sets['148']
    assert (len(sets['148']) - len(sets['113']),
            len(sets['113']) - len(sets['72']),
            len(sets['72']) - len(sets['66'])) == (35, 41, 6)
    # compare against stored summary
    inp = summary['inputs']
    assert inp['counts'] == dict(universe=4984, after_margin=2651,
                                 certified=2256, open=395, margin=2333)
    assert inp['farey_records'] == farey_stats
    assert inp['open_q_counts'] == {'10': 75, '14': 320}
    # structural note is verified again in check_universe (needs U/partition)
    print('inputs: 395 open q28, 2651 after-margin, Farey lists 148/113/72/66 and H values verified')
    return sets, farey_stats


def check_universe(open28, rm, summary):
    U = AM.residual_universe(28, lambda q, n: CC.Jmin(q, n, CC.CH_closed))
    assert len(U) == 4984
    o28 = set(open28); rmset = set(rm)
    assert o28 <= rmset <= U
    cert = rmset - o28; margin = U - rmset
    assert len(cert) == 2256 and len(o28) == 395 and len(margin) == 2333
    tab = []
    for n in sorted(set(sum(p) for p in U)):
        cnt = lambda S: sum(1 for p in S if sum(p) == n)
        tab.append(dict(n=n, universe=cnt(U), after_margin=cnt(rmset),
                        certified=cnt(cert), open=cnt(o28), margin=cnt(margin),
                        B28=CC.Bfun(28, n), Phi28=CC.Phi(28, n)))
    assert tab == summary['inputs']['slice_table']
    n10 = [p for p in U if sum(p) == 10]
    n10_hi = [p for p in n10 if p[4] > 0]
    n10_lo = [p for p in n10 if p[4] == 0]
    n14 = [p for p in U if sum(p) == 14]
    structural = dict(
        n10_universe=len(n10), n10_p5_positive=len(n10_hi),
        n10_p5_positive_all_margin=all(p in margin for p in n10_hi),
        n10_p5_zero=len(n10_lo),
        n10_p5_zero_status={k: sum(1 for p in n10_lo if (
            p in o28 and k == 'open') or (p in cert and k == 'certified') or
            (p in margin and k == 'margin')) for k in ('open', 'certified', 'margin')},
        n10_open_max_support_level=max(max(j for j in range(1, 27) if p[j - 1])
                                       for p in o28 if sum(p) == 10),
        n14_universe=len(n14),
        n14_open_max_support_level=max(max(j for j in range(1, 27) if p[j - 1])
                                       for p in o28 if sum(p) == 14),
        n14_max_support_dist={str(k): v for k, v in sorted(Counter(
            max(j for j in range(1, 27) if p[j - 1]) for p in n14).items())})
    assert summary['inputs']['q28_structural'] == structural
    assert len(n10_hi) == 495 and all(p in margin for p in n10_hi)
    assert structural['n10_p5_zero_status'] == {'open': 75, 'certified': 144, 'margin': 0}
    print('universe: 4984 = 2256 certified + 395 open + 2333 margin exact partition')
    print('structural: all 495 n=10 profiles with p5>0 are margin-covered; 75 open all have p5=0 (max support 4)')
    return U, cert, margin


def check_q28_orbits(U, open28, cert, margin, summary):
    o28 = set(open28)
    stored = load_json('q28_slice_orbit_census.json')
    assert stored['q'] == 28 and stored['totals']['profiles'] == 4984
    tot_orbs = 0
    tot_mixed = 0
    tot_open = 0
    per_slice_summary = {}
    for srow in stored['slices']:
        n = srow['n']
        J = CC.Jmin(28, n, CC.CH_closed)
        L = J - 1
        assert srow['Jmin'] == J and srow['L'] == L
        fam = sorted(p for p in U if sum(p) == n)
        assert srow['profiles'] == len(fam) == comb(n + L - 2, L - 1) - 1
        # coordinate minima/maxima distinguish coordinate 1 and active tail
        mins = [min(p[i] for p in fam) for i in range(26)]
        maxs = [max(p[i] for p in fam) for i in range(26)]
        assert mins[0] >= 1 and all(mins[i] == 0 for i in range(1, 26))
        assert all(maxs[i] > 0 for i in range(L)) and all(maxs[i] == 0 for i in range(L, 26))
        assert srow['coord0_min'] == mins[0] and srow['tail_coord_min_zero']
        # orbits
        orbits = defaultdict(list)
        for p in fam:
            orbits[(p[0], tuple(sorted(p[1:L], reverse=True)))].append(p)
        exp_orbits = sum(AM.partitions_at_most(k, L - 1) for k in range(1, n))
        assert srow['orbits'] == len(orbits) == exp_orbits
        assert srow['expected_orbits_partition'] == exp_orbits
        stored_map = {}
        for o in srow['orbit_list']:
            stored_map[(o['rep'][0], tuple(o['rep'][1:L]))] = o
        assert set(stored_map) == set(orbits), ('orbit keys mismatch', n)
        sum_sizes = 0
        full_open = partial_open = no_open = 0
        pure = mixed = 0
        for key, mem in orbits.items():
            mem = sorted(mem)
            rep = (key[0],) + key[1] + (0,) * (26 - L)
            assert rep in mem
            mult = Counter(key[1])
            exp_size = factorial(L - 1)
            for v in mult.values():
                exp_size //= factorial(v)
            assert len(mem) == exp_size
            o = stored_map[key]
            assert o['rep'] == list(rep) and o['size'] == len(mem)
            assert o['tail_multiset'] == list(key[1])
            sts = []
            for p in mem:
                sts.append('open' if p in o28 else
                           'certified' if p in cert else 'margin')
            cst = Counter(sts)
            assert o['status'] == dict(open=cst.get('open', 0),
                                       certified=cst.get('certified', 0),
                                       margin=cst.get('margin', 0))
            if len(cst) == 1:
                pure += 1
            else:
                mixed += 1
            if cst.get('open', 0) == len(mem):
                full_open += 1
            elif cst.get('open', 0) > 0:
                partial_open += 1
            else:
                no_open += 1
            Lps = [sum(idx * p[idx] for idx in range(1, L)) for p in mem]
            Kcs = [AM.Kfun(28, n) - n * lp for lp in Lps]
            assert o['Lp_min'] == min(Lps) and o['Lp_max'] == max(Lps)
            assert o['Kconst_min'] == min(Kcs) and o['Kconst_max'] == max(Kcs)
            assert o['B28'] == CC.Bfun(28, n) and o['Phi28'] == CC.Phi(28, n)
            sum_sizes += len(mem)
        assert sum_sizes == len(fam) == srow['orbit_size_sum']
        so = srow['status_orbit_counts']
        assert so == dict(full_open=full_open, partial_open=partial_open,
                          no_open=no_open, pure_status=pure, mixed_status=mixed,
                          with_open=full_open + partial_open)
        # stored mixed examples correspond to actual mixed orbits
        for ex in srow['mixed_examples']:
            rep = tuple(ex['rep'])
            key = (rep[0], tuple(rep[1:L]))
            assert key in orbits
            assert [tuple(m[0]) for m in ex['members']] == sorted(orbits[key])
            sts = [('open' if tuple(m[0]) in o28 else
                    'certified' if tuple(m[0]) in cert else 'margin')
                   for m in ex['members']]
            assert [m[1] for m in ex['members']] == sts
        tot_orbs += len(orbits)
        tot_mixed += mixed
        tot_open += full_open + partial_open
        per_slice_summary[str(n)] = dict(profiles=len(fam), orbits=len(orbits),
                                         status_orbit_counts=so)
    assert stored['totals'] == dict(profiles=4984, orbits=tot_orbs,
                                    mixed_status_orbits=tot_mixed,
                                    orbits_with_open=tot_open)
    assert tot_orbs == 311 and tot_open == 112 and tot_mixed == 160
    assert summary['q28_orbits']['totals'] == stored['totals']
    assert summary['q28_orbits']['per_slice'] == per_slice_summary
    print('q28 orbit census: 311 S_tail-orbits over 4984 profiles; 112 orbits contain open profiles; 160 mixed-status orbits')
    return stored


def check_conjugation(U, summary):
    stored = load_json('q28_conjugation_census.json')
    rows = stored['rows']
    assert len(rows) == 8
    for r in rows:
        n = r['n']; L = r['L']
        assert CC.Jmin(28, n, CC.CH_closed) - 1 == L
        fam = sorted(p for p in U if sum(p) == n)
        all_count = comb(n + L - 2, L - 1)
        assert r['all_compositions'] == all_count and len(fam) == all_count - 1
        allp = list(AM.comps_p1(n, L))
        imgs = set(); conc_img = None
        for p in allp:
            ps = AM.conjugate_profile(p, n, L)
            assert len(ps) == n and sum(ps) == L
            imgs.add(ps)
            if p[0] == n:
                conc_img = ps
        assert len(imgs) == all_count and r['bijection_on_all_compositions']
        inU = 0; out = []; inv_ok = 0
        for p in fam:
            ps = AM.conjugate_profile(p, n, L)
            padded = tuple(ps) + (0,) * (26 - n)
            if padded in U:
                inU += 1
            else:
                out.append((list(p), list(ps)))
            pback = AM.conjugate_profile(ps, L, n)
            if tuple(pback) == tuple(p[:L]):
                inv_ok += 1
        assert r['universe'] == len(fam) and r['in_universe'] == inU
        assert r['out_count'] == len(out) and r['involution_ok'] == inv_ok == len(fam)
        assert r['out_pairs_complete'] == (len(out) <= 2)
        out_j = [[list(a), list(b)] for a, b in out]
        assert r['out_pairs'] == (out_j if len(out) <= 2 else out_j[:2])
        assert r['image_of_concentrated'] == list(conc_img)
        assert r['image_of_concentrated_padded'] == list(conc_img) + [0] * (26 - n)
        tgt_conc = (L,) + (0,) * (n - 1)
        pre = AM.conjugate_profile(tgt_conc, L, n)
        assert r['preimage_of_concentrated_target'] == list(pre)
        pre_pad = tuple(pre) + (0,) * (26 - L)
        assert r['preimage_in_universe'] == (pre_pad in U)
        assert r['n_prime'] == L and r['L_prime'] == n
        assert r['target_slice_exists'] == (L in set(sum(p) for p in U))
    assert [ {k: r[k] for k in ('n','L','n_prime','L_prime','universe',
                                'in_universe','out_count','involution_ok')}
             for r in rows ] == summary['q28_conjugation']['rows']
    print('conjugation census: Ferrers bijection exact on all slices; residual overlap = 0,558,713,0,922,493,713,558')
    return stored


def check_farey_cells(summary):
    stored = load_json('farey_cell_orbits.json')
    assert stored['q_range'] == [4, 28] and len(stored['rows']) == 25
    tot_cells = 0; tot_cplus = 0
    for q, r in zip(range(4, 29), stored['rows']):
        assert r['q'] == q
        B = AM.bps(q); C = AM.cell_list(q); Cset = set(C)
        assert len(B) == r['bps_count'] and len(C) == r['cells'] == 2 * (len(B) - 1)
        missing = [(c, AM.cell_reflect(c)) for c in C if AM.cell_reflect(c) not in Cset]
        assert len(missing) == 1 and missing[0][0] == (F(0), F(0), False)
        assert missing[0][1] == (F(1), F(1), False)
        stored_missing = (tuple(F(*x) if isinstance(x, list) and len(x) == 2 else x
                                for x in r['missing_image'][0]),
                          tuple(F(*x) if isinstance(x, list) and len(x) == 2 else x
                                for x in r['missing_image'][1]))
        assert stored_missing == missing[0]
        Cplus = [c for c in C if c != (F(0), F(0), False)]
        assert len(Cplus) == r['cells_plus']
        assert all(AM.cell_reflect(AM.cell_reflect(c)) == c for c in Cplus)
        assert all(AM.cell_reflect(c) in set(Cplus) for c in Cplus)
        fixed = [c for c in Cplus if AM.cell_reflect(c) == c]
        assert fixed == [(F(1, 2), F(1, 2), False)]
        assert len(fixed) == len(r['fixed_cells_plus'])
        assert r['pair_orbits'] == (len(Cplus) - 1) // 2
        assert r['partial_orbits'] == 1 + 1 + r['pair_orbits']
        types_full = [c[2] for c in C]
        types_plus = [c[2] for c in Cplus]
        # path type reversal criteria
        rev_full = all(types_full[i] == types_full[len(types_full) - 1 - i]
                       for i in range(len(types_full)))
        rev_plus = all(types_plus[i] == types_plus[len(types_plus) - 1 - i]
                       for i in range(len(types_plus)))
        assert rev_full is False and rev_plus is True
        assert r['graph_aut_order_C'] == (2 if rev_full else 1) == 1
        assert r['graph_aut_order_Cplus'] == (2 if rev_plus else 1) == 2
        assert [AM.cell_reflect(c) for c in Cplus] == list(reversed(Cplus))
        assert r['reflection_equals_reversal_on_Cplus']
        tot_cells += len(C); tot_cplus += len(Cplus)
    assert stored['totals'] == dict(q_count=25, cells=tot_cells,
                                    cells_plus=tot_cplus,
                                    all_missing_single_point_zero=True)
    assert tot_cells == 4448 and tot_cplus == 4423
    assert summary['farey_cells'] == stored['totals']
    print('Farey cell complex q=4..28: 4448 cells, reflection exact C2 on 4423 punctured cells; trivial aut on coded list')
    return stored


def check_H_symmetry(farey, summary):
    stored = load_json('farey_H_symmetry.json')
    cases = []
    for q in range(7, 13):
        fs = HF.farey_sequence(q)
        for n in range(3, q):
            vals = []; cells = []
            for i in range(len(fs) - 1):
                a, b = fs[i]; c, d = fs[i + 1]
                vals.append(HF.G_mid(q, n, a, b, c, d))
                cells.append((a, b, c, d))
            m = min(vals)
            valmap = {c: v for c, v in zip(cells, vals)}
            opt = [c for c, v in zip(cells, vals) if v == m]

            def refl(c):
                a, b, cc, d = c
                return (d - cc, d, b - a, b)
            inv = set(refl(c) for c in opt) == set(opt)
            cases.append(dict(q=q, n=n, H=m,
                              opt_cells=[list(c) for c in opt],
                              reflected_opt_cells=[list(refl(c)) for c in opt],
                              reflection_invariant=inv,
                              fixed_opt_count=sum(1 for c in opt if refl(c) == c),
                              mirror_best=min(valmap[refl(c)] for c in opt),
                              mirror_gap=min(valmap[refl(c)] for c in opt) - m))
    assert stored['cases'] == cases
    summ = stored['summary']
    assert summ == dict(cases=39,
                        invariant_count=0, noninvariant_count=39,
                        min_gap=33, max_gap=352705)
    assert all(not c['reflection_invariant'] for c in cases)
    # exact H equality order q vs q-1
    pairs = mism = 0
    for q in range(4, 31):
        fq = HF.farey_sequence(q); fq1 = HF.farey_sequence(q - 1)
        for n in range(2, q):
            a, _ = HF.H_cell(q, n, fq); b, _ = HF.H_cell(q, n, fq1)
            pairs += 1
            if a != b:
                mism += 1
    assert pairs == 405 and mism == 0
    assert stored['order_q_vs_qm1'] == dict(q_range=[4, 30], n_pairs=405, mismatches=0)
    assert summary['farey_H_symmetry'] == summ
    assert summary['farey_H_order_equality'] == stored['order_q_vs_qm1']
    print('Farey H(q,n) symmetry: 39/39 tested minimiser sets NOT reflection-invariant; min mirror gap 33; order q=q-1 on 405 pairs')
    return stored


def brute_stab_order(profs):
    L = len(profs[0]); pset = set(profs); cnt = 0
    for perm in itertools.permutations(range(L)):
        if set(tuple(p[perm[i]] for i in range(L)) for p in profs) == pset:
            cnt += 1
    return cnt


def check_stabilizers(open28, farey, summary):
    stored = load_json('farey_list_stabilizers.json')
    for nm, recs in farey.items():
        byq = defaultdict(list)
        for r in recs:
            byq[(r['q'], r['n'])].append(tuple(r['p']))
        lst = stored['lists'][nm]
        assert len(lst['slices']) == len(byq)
        for s in lst['slices']:
            profs = sorted(byq[(s['q'], s['n'])])
            st = AM.stabilizer_stats(profs)
            assert s['L'] == st['L'] and s['m'] == st['m']
            assert s['kernel'] == st['kernel'] and s['effective'] == st['eff']
            assert s['full'] == st['full'] and s['zero_cols'] == st['zero_cols']
            assert s['effective_perms'] == st['eff_perms']
            assert s['kernel'] == factorial(s['zero_cols'])
            if s['L'] <= 7:
                assert s['brute_force_checked']
                assert s['brute_order'] == brute_stab_order(profs) == st['full']
            else:
                assert not s['brute_force_checked'] and s['brute_order'] is None
        sm = lst['summary']
        assert sm['slices'] == len(lst['slices'])
        assert sm['trivial_effective'] == sum(1 for s in lst['slices'] if s['effective'] == 1)
        assert sm['nontrivial_effective'] == sum(1 for s in lst['slices'] if s['effective'] > 1)
        assert sm['brute_force_slices'] == sum(1 for s in lst['slices'] if s['brute_force_checked'])
        for s in lst['slices']:
            if s['effective'] > 1:
                assert s['effective'] == 2
                assert s['effective_perms'] == [{'1': 2, '2': 1}]
                assert s['kernel'] == factorial(s['zero_cols'])
    # support profiles
    for q in (8, 10):
        profs = [(3,) + (0,) * (q - 2),
                 (2, 1) + (0,) * (q - 3),
                 (1, 2) + (0,) * (q - 3)]
        st = AM.stabilizer_stats(profs)
        r = stored['support'][str(q)]
        assert r['profiles'] == [list(p) for p in profs]
        assert r['kernel'] == st['kernel'] and r['effective'] == st['eff'] == 1
        assert r['full'] == st['full'] and r['effective_perms'] == []
        assert r['brute_order'] == brute_stab_order(profs) == st['full']
    # q28 open slices
    o28 = set(open28)
    for n in (10, 14):
        profs = sorted(p for p in o28 if sum(p) == n)
        st = AM.stabilizer_stats(profs)
        r = stored['q28_open'][str(n)]
        assert r['m'] == len(profs) and r['effective'] == st['eff'] == 1
        assert r['kernel'] == st['kernel'] and r['full'] == st['full']
        assert r['effective_perms'] == [] and r['zero_cols'] == st['zero_cols']
    assert summary['stabilizers']['lists'] == {nm: stored['lists'][nm]['summary']
                                               for nm in stored['lists']}
    assert summary['stabilizers']['q28_open'] == {
        n: dict(effective=stored['q28_open'][n]['effective'],
                full=stored['q28_open'][n]['full'])
        for n in stored['q28_open']}
    assert summary['stabilizers']['support'] == {
        q: dict(effective=stored['support'][q]['effective'],
                full=stored['support'][q]['full'],
                kernel=stored['support'][q]['kernel'])
        for q in stored['support']}
    print('profile-list stabilizers: all effective groups trivial or C2 (swap p1,p2); brute-force checked where L<=7')
    return stored


def check_padcore(open28, rm, farey, U, summary):
    stored = load_json('padcore_orbits.json')
    o28 = set(open28); rmset = set(rm)
    cert = rmset - o28; margin = U - rmset
    fam_lists = {
        'q28_universe': [(28, sum(p), tuple(p)) for p in U],
        'q28_certified': [(28, sum(p), tuple(p)) for p in cert],
        'q28_open': [(28, sum(p), tuple(p)) for p in o28],
        'q28_margin': [(28, sum(p), tuple(p)) for p in margin],
    }
    for nm, recs in farey.items():
        fam_lists[nm] = [(r['q'], r['n'], tuple(r['p'])) for r in recs]
    for q in (8, 10):
        fam_lists['support_q%d' % q] = [
            (q, 3, (3,) + (0,) * (q - 2)),
            (q, 3, (2, 1) + (0,) * (q - 3)),
            (q, 3, (1, 2) + (0,) * (q - 3))]
    cores_by_fam = {}
    for nm, recs in fam_lists.items():
        cores = defaultdict(list)
        for q, n, p in recs:
            cores[AM.profile_core(p)].append((q, n, p))
        cores_by_fam[nm] = cores
        mult = Counter(len(v) for v in cores.values())
        ldist = Counter(len(c) for c in cores)
        f = stored['families'][nm]
        assert f['profiles'] == len(recs)
        assert f['distinct_cores'] == len(cores)
        assert f['core_multiplicity_dist'] == {str(k): v for k, v in sorted(mult.items())}
        assert f['core_length_dist'] == {str(k): v for k, v in sorted(ldist.items())}
        if nm.startswith('q28'):
            assert all(len(v) == 1 for v in cores.values())
        assert summary['padcore']['families'][nm] == dict(
            profiles=len(recs), distinct_cores=len(cores))
    # repeated core groups and padding identities
    pad_pairs = 0; const_ok = 0
    for nm in ('148', '113', '72', '66'):
        exp_groups = []
        for c, mem in sorted(cores_by_fam[nm].items()):
            if len(mem) <= 1:
                continue
            mem = sorted(mem)
            qs = [q for q, _, _ in mem]
            nset = set(n for _, n, _ in mem)
            Lpset = set(sum((j - 1) * p[j - 1] for j in range(1, q)) for q, _, p in mem)
            supset = set(max(j for j in range(1, q) if p[j - 1]) for q, _, p in mem)
            assert len(nset) == len(Lpset) == len(supset) == 1
            n0 = next(iter(nset)); Lp0 = next(iter(Lpset))
            for q, n, p in mem:
                assert p == c + (0,) * (q - 1 - len(c))
            for i in range(len(mem) - 1):
                q1, _, p1 = mem[i]; q2, _, p2 = mem[i + 1]
                assert q2 > q1 and p2 == p1 + (0,) * (len(p2) - len(p1))
                pad_pairs += 1
                assert (AM.c_const(q2, n0, Lp0) - AM.c_const(q1, n0, Lp0)
                        == (q2 - q1) * n0 * (n0 - 1))
                const_ok += 1
        # compare stored group count
        sg = stored['repeated_core_groups'][nm]
        assert len(sg) == sum(1 for c, mem in cores_by_fam[nm].items() if len(mem) > 1)
    assert pad_pairs == 231 and const_ok == 231
    assert stored['padding_identities'] == dict(padding_pairs_checked=231,
                                                 const_shift_pairs_ok=231)
    assert summary['padcore']['padding_identities'] == stored['padding_identities']
    assert summary['padcore']['repeated_core_groups'] == {
        nm: len(stored['repeated_core_groups'][nm]) for nm in ('148', '113', '72', '66')}
    # compare every stored repeated group key facts
    for nm in ('148', '113', '72', '66'):
        exp_map = {}
        for c, mem in cores_by_fam[nm].items():
            if len(mem) > 1:
                mem = sorted(mem)
                exp_map[tuple(c)] = (len(mem), sorted(set(q for q, _, _ in mem)))
        got_map = {}
        for g in stored['repeated_core_groups'][nm]:
            got_map[tuple(g['core'])] = (len(g['members']), g['q_values'])
            Hprev = None; Bprev = None
            Hdec = True; Bdec = True
            for m in g['members']:
                p = tuple(m['p']); q = m['q']
                assert AM.profile_core(p) == tuple(g['core'])
                assert m['Lp'] == g['Lp'] and g['support'] == max(j for j in range(1, q) if p[j - 1])
                Hv, _ = HF.H_cell(q, g['n'])
                assert m['H'] == Hv
                Bv = CC.Bfun(q, g['n'])
                assert m['B'] == Bv
                if Hprev is not None:
                    if not (Hv < Hprev): Hdec = False
                    if not (Bv < Bprev): Bdec = False
                Hprev, Bprev = Hv, Bv
            assert g['H_monotone_decreasing'] == Hdec
            assert g['B_monotone_decreasing'] == Bdec
        assert exp_map == got_map
    # cross intersections: verify the stored counts
    names = ['q28_universe', 'q28_open', 'q28_certified', '148', '113', '72', '66',
             'support_q8', 'support_q10']
    for key, val in stored['cross_intersections'].items():
        a, b = key.split('__')
        ca = set(cores_by_fam[a]); cb = set(cores_by_fam[b])
        assert val['count'] == len(ca & cb)
        if val['cores'] is not None:
            assert val['cores'] == [list(x) for x in sorted(ca & cb)]
    # support flags
    for q in (8, 10):
        profs = [(3,) + (0,) * (q - 2),
                 (2, 1) + (0,) * (q - 3),
                 (1, 2) + (0,) * (q - 3)]
        sd = stored['support_details'][str(q)]
        assert sd['profiles'] == [list(p) for p in profs]
        assert sd['cores'] == [list(AM.profile_core(p)) for p in profs]
        ucores = set(cores_by_fam['q28_universe'])
        f66 = set(cores_by_fam['66'])
        assert sd['in_q28_universe'] == [AM.profile_core(p) in ucores for p in profs]
        assert sd['cores_in_list66'] == [AM.profile_core(p) in f66 for p in profs]
        assert sd['in_list66_as_same_q'] == [any(r['q'] == q and tuple(r['p']) == p
                                                  for r in farey['66']) for p in profs]
    print('padding/core census: 231 exact padding pairs, constant-shift identity verified; core intersections verified')
    return stored


def check_reflection_cases(summary):
    stored = load_json('reflection_counterexamples.json')
    assert len(stored['cases']) == 4
    vals = []
    for c in stored['cases']:
        p = tuple(c['profile']); q = c['q']
        lam = F(c['cell'][0][0], c['cell'][0][1])
        mu = F(c['cell'][1][0], c['cell'][1][1])
        op = bool(c['cell'][2])
        m = TW.model(p, q, lam, mu, op)
        N = m['N']; rows = m['rows']; coeff = m['c']
        assert N == c['N'] and len(rows) == c['rows']
        x = [F(0)] * N
        for k, fr in c['primal']:
            x[k] = F(fr[0], fr[1])
        y = [F(0)] * len(rows)
        for i, fr in c['dual']:
            y[i] = F(fr[0], fr[1])
        assert all(v >= 0 for v in x)
        for d, ub in rows:
            assert sum(d[k] * x[k] for k in d) <= ub
        assert all(v <= 0 for v in y)
        for k in range(N):
            assert sum(d[k] * y[i] for i, (d, ub) in enumerate(rows) if k in d) <= coeff[k]
        primal_obj = m['const'] + sum(coeff[k] * x[k] for k in range(N))
        dual_obj = m['const'] + sum(y[i] * rows[i][1] for i in range(len(rows)))
        assert primal_obj == dual_obj
        assert F(*c['optimum']) == primal_obj == dual_obj
        assert F(*c['const']) == m['const']
        # mirror relation
        ml = F(c['mirror_cell'][0][0], c['mirror_cell'][0][1])
        mm = F(c['mirror_cell'][1][0], c['mirror_cell'][1][1])
        assert (ml, mm, c['mirror_cell'][2]) == (1 - mu, 1 - lam, op)
        vals.append(primal_obj)
    assert vals == [F(-24), F(-30), F(-64), F(-148)]
    assert vals[0] != vals[1] and vals[2] != vals[3]
    assert stored['summary'] == dict(
        cases=4, values=[[-24, 1], [-30, 1], [-64, 1], [-148, 1]],
        min_exact_lower_bound=[-148, 1], max_exact_lower_bound=[-24, 1],
        all_primal_equals_dual=True, mirror_pairs_differ=True)
    assert summary['reflection_lp'] == stored['summary']
    # explicit mirror pair check
    assert stored['cases'][0]['mirror_cell'] == stored['cases'][1]['cell']
    assert stored['cases'][2]['mirror_cell'] == stored['cases'][3]['cell']
    print('reflection LP counterexamples: exact primal=dual optima -24 vs -30 (q=7,p=(1,2,0^5)); -64 vs -148 (q=8,p=(1,3,0^5))')
    return stored


def main():
    listed = check_manifest()
    open28, rm_recs, rm, farey = load_inputs()
    summary = load_json('summary.json')
    sets, fstats = check_inputs(open28, rm_recs, rm, farey, summary)
    U, cert, margin = check_universe(open28, rm, summary)
    check_q28_orbits(U, open28, cert, margin, summary)
    check_conjugation(U, summary)
    check_farey_cells(summary)
    check_H_symmetry(farey, summary)
    check_stabilizers(open28, farey, summary)
    check_padcore(open28, rm, farey, U, summary)
    check_reflection_cases(summary)
    # final summary/hash consistency
    for fn in sorted(PINNED_INPUT_SHA):
        assert summary['input_sha256'][fn] == PINNED_INPUT_SHA[fn]
    print('ALL EXACT CHECKS PASSED; manifest files:', len(listed))


if __name__ == '__main__':
    main()
