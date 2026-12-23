#!/usr/bin/env python3
"""Generate all exact data/certificate files for the m8 symmetry/canonicalization package.

Only Python int / fractions.Fraction arithmetic is used.  No floating point.
Run:  python3 generate.py     (from this directory, or any cwd)
"""
import os, sys, json, hashlib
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


def hash_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def tolist(x):
    if isinstance(x, tuple) or isinstance(x, list):
        return [tolist(v) for v in x]
    if isinstance(x, F):
        return [x.numerator, x.denominator]
    if isinstance(x, dict):
        return {str(k): tolist(v) for k, v in x.items()}
    return x


def write_json(name, obj):
    path = os.path.join(OUT, name)
    with open(path, 'w') as f:
        json.dump(tolist(obj), f, sort_keys=True, indent=1)
        f.write('\n')
    return path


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


def check_farey_records(farey):
    """Exact field + H recomputation checks on all four Farey input lists."""
    out = {}
    for nm, recs in farey.items():
        nbad = 0
        for r in recs:
            q = r['q']; n = r['n']; p = tuple(r['p'])
            assert len(p) == q - 1, (nm, q, n, p)
            assert sum(p) == n
            Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
            assert Lp == r['Lp']
            assert max(j for j in range(1, q) if p[j - 1]) == r['support']
            H, _ = HF.H_cell(q, n)
            assert H == r['H'], (nm, q, n, H, r['H'])
            nbad += 1
        out[nm] = dict(profiles=len(recs), fields_and_H_ok=nbad,
                       H_min=min(r['H'] for r in recs),
                       H_max=max(r['H'] for r in recs),
                       q_values=sorted(set(r['q'] for r in recs)))
    return out


def gen_summary_inputs(open28, rm_recs, rm, farey, U):
    # nested chain of Farey lists
    sets = {nm: set((r['q'], r['n'], tuple(r['p'])) for r in recs)
            for nm, recs in farey.items()}
    nesting = {}
    for a, b in [('66', '72'), ('72', '113'), ('113', '148')]:
        assert sets[a] <= sets[b], (a, b)
        nesting[a + '_subset_' + b] = dict(smaller=len(sets[a]), larger=len(sets[b]),
                                           diff=len(sets[b]) - len(sets[a]))
    # partition of q28 universe
    o28 = set(open28)
    rmset = set(rm)
    assert o28 <= rmset <= U
    cert = rmset - o28
    margin = U - rmset
    assert len(cert) == 2256 and len(o28) == 395 and len(margin) == 2333
    assert len(U) == 4984 and len(rmset) == 2651
    slice_tab = []
    for n in sorted(set(sum(p) for p in U)):
        sl = lambda S: sum(1 for p in S if sum(p) == n)
        slice_tab.append(dict(n=n, universe=sl(U), after_margin=sl(rmset),
                              certified=sl(cert), open=sl(o28), margin=sl(margin),
                              B28=CC.Bfun(28, n), Phi28=CC.Phi(28, n)))
    # exact structural notes on the two open slices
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
    return dict(counts=dict(universe=len(U), after_margin=len(rmset),
                            certified=len(cert), open=len(o28), margin=len(margin)),
                nesting=nesting, slice_table=slice_tab,
                farey_records=check_farey_records(farey),
                open_q_counts=dict(Counter(sum(p) for p in o28)),
                q28_structural=structural)


def gen_q28_orbits(U, open28, rm_recs, rm):
    o28 = set(open28)
    rmset = set(rm)
    cert = rmset - o28
    margin = U - rmset
    slices = []
    tot_orbits = 0
    tot_mixed = 0
    tot_with_open = 0
    for n in sorted(set(sum(p) for p in U)):
        J = CC.Jmin(28, n, CC.CH_closed)
        L = J - 1
        fam = sorted(p for p in U if sum(p) == n)
        assert len(fam) == comb(n + L - 2, L - 1) - 1
        # coordinate minima: coord 1 uniquely always positive
        mins = [min(p[i] for p in fam) for i in range(26)]
        assert mins[0] >= 1 and all(x == 0 for x in mins[1:])
        orbits = defaultdict(list)
        for p in fam:
            assert all(p[i] == 0 for i in range(L, 26))
            key = (p[0], tuple(sorted(p[1:L], reverse=True)))
            orbits[key].append(p)
        # expected number of orbits by partition count
        exp_orbits = sum(AM.partitions_at_most(k, L - 1) for k in range(1, n))
        assert len(orbits) == exp_orbits, (n, len(orbits), exp_orbits)
        B28 = CC.Bfun(28, n)
        Phi28 = CC.Phi(28, n)
        orbit_list = []
        mixed_examples = []
        stat_counts = Counter()
        full_open = partial_open = no_open = 0
        pure = mixed_orbs = 0
        for key in sorted(orbits):
            mem = sorted(orbits[key])
            rep = (key[0],) + key[1] + (0,) * (26 - L)
            # multinomial orbit size check
            mult = Counter(key[1])
            exp_size = factorial(L - 1)
            for v in mult.values():
                exp_size //= factorial(v)
            assert len(mem) == exp_size
            assert rep in mem
            sts = []
            for p in mem:
                if p in o28:
                    s = 'open'
                elif p in cert:
                    s = 'certified'
                else:
                    assert p in margin
                    s = 'margin'
                sts.append(s)
            cst = Counter(sts)
            assert sum(cst.values()) == len(mem)
            if len(cst) == 1:
                pure += 1
            else:
                mixed_orbs += 1
                if len(mixed_examples) < 3:
                    mixed_examples.append(dict(
                        rep=list(rep),
                        members=[[list(p), st] for p, st in zip(mem, sts)]))
            if cst.get('open', 0) == len(mem):
                full_open += 1
            elif cst.get('open', 0) > 0:
                partial_open += 1
            else:
                no_open += 1
            Lps = [sum(idx * p[idx] for idx in range(1, L)) for p in mem]
            Kcs = [AM.Kfun(28, n) - n * lp for lp in Lps]
            orbit_list.append(dict(
                rep=list(rep), p1=key[0], tail_multiset=list(key[1]),
                size=len(mem), status=dict(open=cst.get('open', 0),
                                           certified=cst.get('certified', 0),
                                           margin=cst.get('margin', 0)),
                Lp_min=min(Lps), Lp_max=max(Lps),
                Kconst_min=min(Kcs), Kconst_max=max(Kcs),
                B28=B28, Phi28=Phi28))
            stat_counts[len(cst)] += 1
        tot_orbits += len(orbits)
        tot_mixed += mixed_orbs
        tot_with_open += full_open + partial_open
        slices.append(dict(
            n=n, Jmin=J, L=L, profiles=len(fam), orbits=len(orbits),
            expected_orbits_partition=exp_orbits,
            coord0_min=mins[0], tail_coord_min_zero=True,
            orbit_size_sum=sum(o['size'] for o in orbit_list),
            B28=B28, Phi28=Phi28,
            status_orbit_counts=dict(full_open=full_open,
                                     partial_open=partial_open,
                                     no_open=no_open,
                                     pure_status=pure,
                                     mixed_status=mixed_orbs,
                                     with_open=full_open + partial_open),
            mixed_examples=mixed_examples,
            orbit_list=orbit_list))
    return dict(q=28, slices=slices,
                totals=dict(profiles=len(U), orbits=tot_orbits,
                            mixed_status_orbits=tot_mixed,
                            orbits_with_open=tot_with_open))


def gen_conjugation(U):
    rows = []
    for n in sorted(set(sum(p) for p in U)):
        J = CC.Jmin(28, n, CC.CH_closed)
        L = J - 1
        fam = sorted(p for p in U if sum(p) == n)
        all_count = comb(n + L - 2, L - 1)
        assert len(fam) == all_count - 1
        # full weak-composition set including concentrated, check bijection
        allp = list(AM.comps_p1(n, L))
        assert len(allp) == all_count
        imgs = set()
        conc_img = None
        for p in allp:
            ps = AM.conjugate_profile(p, n, L)
            assert len(ps) == n and sum(ps) == L
            imgs.add(ps)
            if p[0] == n:
                conc_img = ps
        assert len(imgs) == all_count
        # explicit image of concentrated and preimage of concentrated target
        conc_padded = tuple(conc_img) + (0,) * (26 - n)
        tgt_conc = (L,) + (0,) * (n - 1)
        pre_of_tgt = AM.conjugate_profile(tgt_conc, L, n)
        pre_padded = tuple(pre_of_tgt) + (0,) * (26 - L)
        # universe membership + involution
        inU = 0
        out_pairs = []
        inv_ok = 0
        for p in fam:
            ps = AM.conjugate_profile(p, n, L)
            padded = tuple(ps) + (0,) * (26 - n)
            if padded in U:
                inU += 1
            else:
                out_pairs.append((list(p), list(ps)))
            # inverse conjugation: ps has sum L, active parts n
            pback = AM.conjugate_profile(ps, L, n)
            if tuple(pback) == tuple(p[:L]):
                inv_ok += 1
        assert inv_ok == len(fam)
        rows.append(dict(
            n=n, L=L, n_prime=L, L_prime=n,
            all_compositions=all_count, universe=len(fam),
            in_universe=inU, out_count=len(out_pairs),
            out_pairs=(out_pairs if len(out_pairs) <= 2 else out_pairs[:2]),
            out_pairs_complete=(len(out_pairs) <= 2),
            involution_ok=inv_ok, bijection_on_all_compositions=True,
            image_of_concentrated=list(conc_img),
            image_of_concentrated_padded=list(conc_padded),
            preimage_of_concentrated_target=list(pre_of_tgt),
            preimage_in_universe=(pre_padded in U),
            target_slice_exists=(L in set(sum(p) for p in U))))
    return dict(rows=rows)


def gen_farey_cells():
    rows = []
    tot_cells = 0
    tot_cplus = 0
    for q in range(4, 29):
        B = AM.bps(q)
        C = AM.cell_list(q)
        Cset = set(C)
        assert len(B) >= 3
        assert len(C) == 2 * (len(B) - 1)
        missing = [(c, AM.cell_reflect(c)) for c in C if AM.cell_reflect(c) not in Cset]
        assert len(missing) == 1
        assert missing[0][0] == (F(0), F(0), False)
        assert missing[0][1] == (F(1), F(1), False)
        Cplus = [c for c in C if c != (F(0), F(0), False)]
        # reflection is an involution on Cplus
        assert all(AM.cell_reflect(AM.cell_reflect(c)) == c for c in Cplus)
        assert all(AM.cell_reflect(c) in set(Cplus) for c in Cplus)
        fixed = [c for c in Cplus if AM.cell_reflect(c) == c]
        assert fixed == [(F(1, 2), F(1, 2), False)]
        nonfixed = len(Cplus) - len(fixed)
        assert nonfixed % 2 == 0
        pair_orbits = nonfixed // 2
        # graph order: full ordered cell list alternates point/open starting point
        # and ending open, so reversal swaps types => only identity type-preserving
        types_full = [c[2] for c in C]   # False=point, True=open
        types_plus = [c[2] for c in Cplus]
        aut_C = 1 if not AM.path_automorphism_facts(types_full) else 2
        aut_Cplus = 1 if not AM.path_automorphism_facts(types_plus) else 2
        assert aut_C == 1 and aut_Cplus == 2
        # reflection on Cplus equals list reversal
        refl_list = [AM.cell_reflect(c) for c in Cplus]
        assert refl_list == list(reversed(Cplus))
        rows.append(dict(
            q=q, bps_count=len(B), cells=len(C), cells_plus=len(Cplus),
            missing_image=[[AM.frac_pair(x) for x in missing[0][0][:2]] + [missing[0][0][2]],
                           [AM.frac_pair(x) for x in missing[0][1][:2]] + [missing[0][1][2]]],
            fixed_cells_plus=[list(AM.frac_pair(x) for x in fixed[0][:2]) + [fixed[0][2]]],
            pair_orbits=pair_orbits, partial_orbits=1 + len(fixed) + pair_orbits,
            graph_aut_order_C=aut_C, graph_aut_order_Cplus=aut_Cplus,
            reflection_equals_reversal_on_Cplus=True))
        tot_cells += len(C)
        tot_cplus += len(Cplus)
    return dict(q_range=[4, 28], rows=rows,
                totals=dict(q_count=len(rows), cells=tot_cells,
                            cells_plus=tot_cplus,
                            all_missing_single_point_zero=True))


def gen_H_symmetry():
    cases = []
    for q in range(7, 13):
        fs = HF.farey_sequence(q)
        for n in range(3, q):
            vals = []
            cells = []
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

            optset = set(opt)
            imgs = set(refl(c) for c in opt)
            invariant = (imgs == optset)
            fixed_opt = [c for c in opt if refl(c) == c]
            mirror_best = min(valmap[refl(c)] for c in opt)
            cases.append(dict(
                q=q, n=n, H=m,
                opt_cells=[list(c) for c in opt],
                reflected_opt_cells=[list(refl(c)) for c in opt],
                reflection_invariant=invariant,
                fixed_opt_count=len(fixed_opt),
                mirror_best=mirror_best, mirror_gap=mirror_best - m))
    # order q vs q-1 exact H equality check
    pairs = 0
    mism = 0
    for q in range(4, 31):
        fq = HF.farey_sequence(q)
        fq1 = HF.farey_sequence(q - 1)
        for n in range(2, q):
            a, _ = HF.H_cell(q, n, fq)
            b, _ = HF.H_cell(q, n, fq1)
            pairs += 1
            if a != b:
                mism += 1
    return dict(cases=cases,
                summary=dict(cases=len(cases),
                             invariant_count=sum(1 for c in cases if c['reflection_invariant']),
                             noninvariant_count=sum(1 for c in cases if not c['reflection_invariant']),
                             min_gap=min(c['mirror_gap'] for c in cases),
                             max_gap=max(c['mirror_gap'] for c in cases)),
                order_q_vs_qm1=dict(q_range=[4, 30], n_pairs=pairs, mismatches=mism))


def brute_stabilizer_order(profs):
    import itertools
    L = len(profs[0])
    pset = set(profs)
    cnt = 0
    for perm in itertools.permutations(range(L)):
        ns = set(tuple(p[perm[i]] for i in range(L)) for p in profs)
        if ns == pset:
            cnt += 1
    return cnt


def gen_stabilizers(open28, farey, U):
    o28 = set(open28)
    list_out = {}
    for nm, recs in farey.items():
        byq = defaultdict(list)
        for r in recs:
            byq[(r['q'], r['n'])].append(tuple(r['p']))
        slices = []
        nontriv = []
        for q, n in sorted(byq):
            profs = sorted(byq[(q, n)])
            st = AM.stabilizer_stats(profs)
            br = None
            if st['L'] <= 7:
                br = brute_stabilizer_order(profs)
                assert br == st['full'], (nm, q, n, br, st)
            slices.append(dict(q=q, n=n, L=st['L'], m=st['m'],
                               kernel=st['kernel'], effective=st['eff'],
                               full=st['full'], zero_cols=st['zero_cols'],
                               effective_perms=st['eff_perms'],
                               brute_force_checked=(br is not None),
                               brute_order=br))
            if st['eff'] > 1:
                nontriv.append(dict(q=q, n=n, order=st['eff'], perms=st['eff_perms']))
        list_out[nm] = dict(
            slices=slices,
            summary=dict(slices=len(slices),
                         trivial_effective=sum(1 for s in slices if s['effective'] == 1),
                         nontrivial_effective=sum(1 for s in slices if s['effective'] > 1),
                         nontrivial_slices=nontriv,
                         brute_force_slices=sum(1 for s in slices if s['brute_force_checked'])))
    # support-{1,2} profile sets q=8 and q=10, n=3
    sup = {}
    for q in (8, 10):
        profs = [(3,) + (0,) * (q - 2),
                 (2, 1) + (0,) * (q - 3),
                 (1, 2) + (0,) * (q - 3)]
        assert all(len(p) == q - 1 for p in profs)
        st = AM.stabilizer_stats(profs)
        br = brute_stabilizer_order(profs)
        assert br == st['full']
        sup[str(q)] = dict(profiles=[list(p) for p in profs],
                           L=st['L'], m=st['m'], kernel=st['kernel'],
                           effective=st['eff'], full=st['full'],
                           zero_cols=st['zero_cols'],
                           effective_perms=st['eff_perms'],
                           brute_order=br)
    # q28 open slices (length-26 padded profiles)
    byn = defaultdict(list)
    for p in o28:
        byn[sum(p)].append(tuple(p))
    q28 = {}
    for n in sorted(byn):
        profs = sorted(byn[n])
        st = AM.stabilizer_stats(profs)
        q28[str(n)] = dict(n=n, m=st['m'], L=st['L'],
                           kernel=st['kernel'], effective=st['eff'],
                           full=st['full'], zero_cols=st['zero_cols'],
                           effective_perms=st['eff_perms'])
    return dict(lists=list_out, support=sup, q28_open=q28)


def gen_padcore(open28, rm, farey, U):
    o28 = set(open28); rmset = set(rm)
    cert = rmset - o28; margin = U - rmset
    families = {}
    fam_lists = {
        'q28_universe': [(28, sum(p), tuple(p)) for p in U],
        'q28_certified': [(28, sum(p), tuple(p)) for p in cert],
        'q28_open': [(28, sum(p), tuple(p)) for p in o28],
        'q28_margin': [(28, sum(p), tuple(p)) for p in margin],
    }
    for nm, recs in farey.items():
        fam_lists[nm] = [(r['q'], r['n'], tuple(r['p'])) for r in recs]
    # support profiles (q,n=3)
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
        families[nm] = dict(
            profiles=len(recs), distinct_cores=len(cores),
            core_multiplicity_dist={str(k): v for k, v in sorted(mult.items())},
            core_length_dist={str(k): v for k, v in sorted(ldist.items())},
            core_equals_profile_unique=all(len(v) == 1 for v in cores.values())
            if nm.startswith('q28') else None)
    # repeated core groups in Farey lists
    repeated = {}
    pad_pairs = 0
    const_shift_ok = 0
    for nm in ('148', '113', '72', '66'):
        groups = []
        for c, mem in sorted(cores_by_fam[nm].items()):
            if len(mem) <= 1:
                continue
            mem = sorted(mem)
            nvals = set(n for _, n, _ in mem)
            Lps = set(sum((j - 1) * p[j - 1] for j in range(1, q)) for q, n, p in mem)
            sups = set(max(j for j in range(1, q) if p[j - 1]) for q, _, p in mem)
            assert len(nvals) == 1 and len(Lps) == 1 and len(sups) == 1
            n0 = next(iter(nvals)); Lp0 = next(iter(Lps))
            # each member profile must be exactly core padded to length q-1
            for q, n, p in mem:
                assert p == c + (0,) * (q - 1 - len(c))
            members = []
            Hvals = []
            Bvals = []
            for q, n, p in mem:
                Hv, _ = HF.H_cell(q, n)
                hv = None
                for r in farey[nm]:
                    if r['q'] == q and r['n'] == n and tuple(r['p']) == p:
                        hv = r['H']; break
                assert hv == Hv
                members.append(dict(q=q, p=list(p), H=hv, B=CC.Bfun(q, n),
                                    Lp=Lp0))
                Hvals.append((q, hv)); Bvals.append((q, cc_b(q, n)))
            # consecutive padding pairs
            for i in range(len(mem) - 1):
                q1, _, p1 = mem[i]; q2, _, p2 = mem[i + 1]
                assert q2 > q1
                assert p2 == p1 + (0,) * (len(p2) - len(p1))
                pad_pairs += 1
                # constant shift for every unit q increment of the type-window model
                # c_const(q,n,Lp)=n(n-1)(q-1)-nLp
                d1 = AM.c_const(q2, n0, Lp0) - AM.c_const(q1, n0, Lp0)
                assert d1 == (q2 - q1) * n0 * (n0 - 1)
                const_shift_ok += 1
            H_decreasing = all(Hvals[i + 1][1] < Hvals[i][1] for i in range(len(Hvals) - 1))
            B_decreasing = all(Bvals[i + 1][1] < Bvals[i][1] for i in range(len(Bvals) - 1))
            groups.append(dict(core=list(c), n=n0, Lp=Lp0,
                               support=next(iter(sups)),
                               q_values=[q for q, _, _ in mem],
                               members=members,
                               H_monotone_decreasing=H_decreasing,
                               B_monotone_decreasing=B_decreasing))
        repeated[nm] = groups
    # cross-family core intersections
    inter = {}
    names = ['q28_universe', 'q28_open', 'q28_certified', '148', '113', '72', '66',
             'support_q8', 'support_q10']
    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            a = set(cores_by_fam[names[i]])
            b = set(cores_by_fam[names[j]])
            common = sorted(a & b)
            if len(common) <= 60 or names[i].startswith('q28'):
                inter[names[i] + '__' + names[j]] = dict(
                    count=len(common),
                    cores=[list(c) for c in common] if len(common) <= 60 else None)
    # support profiles exact flags
    sup_details = {}
    ucores = set(cores_by_fam['q28_universe'])
    f66cores = set(cores_by_fam['66'])
    for q in (8, 10):
        profs = [(3,) + (0,) * (q - 2),
                 (2, 1) + (0,) * (q - 3),
                 (1, 2) + (0,) * (q - 3)]
        sup_details[str(q)] = dict(
            profiles=[list(p) for p in profs],
            cores=[list(AM.profile_core(p)) for p in profs],
            in_q28_universe=[AM.profile_core(p) in ucores for p in profs],
            cores_in_list66=[AM.profile_core(p) in f66cores for p in profs],
            in_list66_as_same_q=[any(r['q'] == q and tuple(r['p']) == p
                                     for r in farey['66']) for p in profs])
    return dict(families=families, repeated_core_groups=repeated,
                padding_identities=dict(padding_pairs_checked=pad_pairs,
                                        const_shift_pairs_ok=const_shift_ok),
                cross_intersections=inter, support_details=sup_details)


def cc_b(q, n):
    return CC.Bfun(q, n)


def gen_reflection_cases():
    with open(os.path.join(HERE, 'lib', 'refl_cases.json')) as f:
        raw = json.load(f)
    cases = []
    for c in raw:
        p = tuple(c['profile']); q = c['q']
        lam = F(c['cell'][0][0], c['cell'][0][1])
        mu = F(c['cell'][1][0], c['cell'][1][1])
        op = bool(c['cell'][2])
        m = TW.model(p, q, lam, mu, op)
        N = m['N']; rows = m['rows']; coeff = m['c']
        assert N == c['N'] and len(rows) == c['rows']
        # parse exact primal and dual
        x = [F(0)] * N
        for k, fr in c['primal']:
            assert 0 <= k < N
            x[k] = F(fr[0], fr[1])
        y = [F(0)] * len(rows)
        for i, fr in c['dual']:
            assert 0 <= i < len(rows)
            y[i] = F(fr[0], fr[1])
        # exact feasibility / optimality checks
        assert all(v >= 0 for v in x)
        for i, (d, ub) in enumerate(rows):
            assert sum(d[k] * x[k] for k in d) <= ub
        assert all(v <= 0 for v in y)
        for k in range(N):
            lhs = sum(d[k] * y[i] for i, (d, ub) in enumerate(rows) if k in d)
            assert lhs <= coeff[k]
        primal_obj = m['const'] + sum(coeff[k] * x[k] for k in range(N))
        dual_obj = m['const'] + sum(y[i] * rows[i][1] for i in range(len(rows)))
        assert primal_obj == dual_obj
        opt = F(c['optimum'][0], c['optimum'][1])
        assert opt == primal_obj == dual_obj
        assert m['const'] == F(c['const'][0], c['const'][1])
        cases.append(dict(
            profile=list(p), q=q,
            cell=[[c['cell'][0][0], c['cell'][0][1]],
                  [c['cell'][1][0], c['cell'][1][1]], op],
            mirror_cell=[AM.frac_pair(1 - mu), AM.frac_pair(1 - lam), op],
            N=N, rows=len(rows), const=AM.frac_pair(m['const']),
            optimum=AM.frac_pair(opt),
            primal=[[k, AM.frac_pair(x[k])] for k in range(N) if x[k] != 0],
            dual=[[i, AM.frac_pair(y[i])] for i in range(len(rows)) if y[i] != 0]))
    # verify mirror pair structure and different values
    for a, b in [(0, 1), (2, 3)]:
        ca = cases[a]; cb = cases[b]
        assert ca['profile'] == cb['profile'] and ca['q'] == cb['q']
        assert F(*ca['mirror_cell'][0]) == F(*cb['cell'][0])
        assert F(*ca['mirror_cell'][1]) == F(*cb['cell'][1])
        assert ca['mirror_cell'][2] == cb['cell'][2]
        assert ca['optimum'] != cb['optimum']
    vals = [F(*c['optimum']) for c in cases]
    return dict(cases=cases,
                summary=dict(cases=len(cases),
                             values=[AM.frac_pair(v) for v in vals],
                             min_exact_lower_bound=AM.frac_pair(min(vals)),
                             max_exact_lower_bound=AM.frac_pair(max(vals)),
                             all_primal_equals_dual=True,
                             mirror_pairs_differ=True))


def main():
    os.makedirs(OUT, exist_ok=True)
    open28, rm_recs, rm, farey = load_inputs()
    U = AM.residual_universe(28, lambda q, n: CC.Jmin(q, n, CC.CH_closed))
    assert len(U) == 4984
    assert set(rm) <= U and set(open28) <= set(rm)

    summary_inputs = gen_summary_inputs(open28, rm_recs, rm, farey, U)
    orbit_census = gen_q28_orbits(U, open28, rm_recs, rm)
    conj = gen_conjugation(U)
    farey_cells = gen_farey_cells()
    hsym = gen_H_symmetry()
    stabs = gen_stabilizers(open28, farey, U)
    padcore = gen_padcore(open28, rm, farey, U)
    refl = gen_reflection_cases()

    write_json('q28_slice_orbit_census.json', orbit_census)
    write_json('q28_conjugation_census.json', conj)
    write_json('farey_cell_orbits.json', farey_cells)
    write_json('farey_H_symmetry.json', hsym)
    write_json('farey_list_stabilizers.json', stabs)
    write_json('padcore_orbits.json', padcore)
    write_json('reflection_counterexamples.json', refl)

    # global summary
    summary = dict(
        package='m8 symmetry / canonicalization / orbit census',
        inputs=summary_inputs,
        q28_orbits=dict(totals=orbit_census['totals'],
                        per_slice={str(s['n']): dict(profiles=s['profiles'],
                                                     orbits=s['orbits'],
                                                     status_orbit_counts=s['status_orbit_counts'])
                                   for s in orbit_census['slices']}),
        q28_conjugation=dict(rows=[{k: r[k] for k in
                                    ('n', 'L', 'n_prime', 'L_prime', 'universe',
                                     'in_universe', 'out_count', 'involution_ok')}
                                   for r in conj['rows']]),
        farey_cells=farey_cells['totals'],
        farey_H_symmetry=hsym['summary'],
        farey_H_order_equality=hsym['order_q_vs_qm1'],
        stabilizers=dict(
            lists={nm: stabs['lists'][nm]['summary'] for nm in stabs['lists']},
            support={q: dict(effective=stabs['support'][q]['effective'],
                             full=stabs['support'][q]['full'],
                             kernel=stabs['support'][q]['kernel'])
                     for q in stabs['support']},
            q28_open={n: dict(effective=stabs['q28_open'][n]['effective'],
                              full=stabs['q28_open'][n]['full'])
                      for n in stabs['q28_open']}),
        padcore=dict(families={nm: {k: v for k, v in padcore['families'][nm].items()
                                    if k in ('profiles', 'distinct_cores')}
                               for nm in padcore['families']},
                     padding_identities=padcore['padding_identities'],
                     repeated_core_groups={nm: len(padcore['repeated_core_groups'][nm])
                                           for nm in padcore['repeated_core_groups']}),
        reflection_lp=refl['summary'],
        input_sha256={fn: hash_file(os.path.join(INP, fn))
                      for fn in sorted(os.listdir(INP))})
    write_json('summary.json', summary)

    # manifest over inputs/, certs/, lib/
    lines = []
    for sub in ('inputs', 'certs', 'lib'):
        base = os.path.join(HERE, sub)
        for fn in sorted(os.listdir(base)):
            full = os.path.join(base, fn)
            if os.path.isfile(full):
                rel = sub + '/' + fn
                lines.append((rel, hash_file(full)))
    lines.sort()
    with open(os.path.join(HERE, 'SHA256SUMS.txt'), 'w') as f:
        for rel, h in lines:
            f.write('%s  %s\n' % (h, rel))
    print('generated package data; files hashed:', len(lines))


if __name__ == '__main__':
    main()
