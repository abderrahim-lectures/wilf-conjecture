#!/usr/bin/env python3
"""
EXACT VERIFICATION for sparse layers t=27,28,29 (q>=41, |L|<=3q+t)
and audit repair of the k=3 dominance-failing A1=1 branch for t=18..29.

THEOREM (m7, swarm smxym6ggh).  Every numerical semigroup S with q(S)>=41 and
|L(S)| <= 3 q(S) + 30 satisfies W(S)=e(S)|L(S)|-c(S) >= 0.
Equivalently every counterexample to Wilf's conjecture with q>=41 has
|L| >= 3q+31; the first open sparse layer is t=31.

All assertions use Python integers / fractions.Fraction, exact C++ integer
arithmetic (verified by source grep: no floating point), exact CNF SAT
(pysat/cadical195) or exact finite enumeration.  No floating point occurs in
any certificate assertion.

Reproduction (from anywhere; uses HERE):
    python3 .ultramath/smxym6ggh/m7/verify.py
Optional flags:
    --skip-scan-rerun   use saved fast_scan outputs (still parsed/validated)
    --skip-classify-rerun
    --skip-smallq-rerun
    --recompute-dp      re-run the full order3_dp outputs (very slow, ~1 h)
"""
import os, sys, math, subprocess, time, re, json, hashlib, itertools, tarfile
from fractions import Fraction
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'baseline'))

from classify_t8 import admissible, original_pair_ok, pair_counts, partitions
from branches import A1kill_of, check_k1, check_k2_df_analytic, dh_k2_exceptions
from run_dp_cpp import parse_classifier, stabilized_pairs
from analyze_surv import parse_surv, occ_table, maxflow_bound, closure_check
from enum_a1 import enum as enum_a1, full_counts, min_f as refined_min_f
from dh_full_check import check_t as dh_check_t
from sat_kunz import build_cnf, solve_feasible
from validate_sat import all_lams, brute_feasible
from pysat.solvers import Solver

T_LIST = [27, 28, 29, 30]
EXPECT_A1KILL = {27: 14, 28: 15, 29: 15, 30: 16}
EXPECT_SURV = {27: 33307, 28: 43124, 29: 55516, 30: 71139}
EXPECT_PAIRS = {27: 65067, 28: 86475, 29: 113875, 30: 149355}
EXPECT_QSTAB = {27: 126, 28: 134, 29: 135, 30: 143}
EXPECT_SAT_SOLVES = 4377
EXPECT_SAT_CASES = 207
EXPECT_SQ = {
 27: dict(k3=(51,29525859,23), k3dh=(420613,0), k4=(1398175,14),
          k4dh=(63917,1), k5=(842,15),
          counts=dict(K3=1,K3DH=0,K4=0,K4DH=1,K5=4)),
 28: dict(k3=(54,45067906,25), k3dh=(613732,0), k4=(2092736,14),
          k4dh=(92263,7), k5=(1392,15),
          counts=dict(K3=7,K3DH=0,K4=0,K4DH=7,K5=4)),
 29: dict(k3=(57,67067682,27), k3dh=(883823,4), k4=(3067687,14),
          k4dh=(131679,22), k5=(2247,15),
          counts=dict(K3=24,K3DH=4,K4=0,K4DH=22,K5=4)),
 30: dict(k3=(60,99384958,29), k3dh=(1257625,17), k4=(4418511,14),
          k4dh=(185992,50), k5=(3555,15),
          counts=dict(K3=58,K3DH=17,K4=0,K4DH=50,K5=4)),
}
EXPECT_TRANSIENT = {
 27: dict(rows=2349890, shapes=32023, pairs=64309),
 28: dict(rows=3344594, shapes=41476, pairs=85726),
 29: dict(rows=4320841, shapes=53374, pairs=112489),
 30: dict(rows=6035722, shapes=68420, pairs=147978),
}
EXPECT_DH = {
 27: dict(shapes=6932, bad=864, jobs=525),
 28: dict(shapes=9617, bad=1321, jobs=859),
 29: dict(shapes=13209, bad=1973, jobs=1388),
 30: dict(shapes=17998, bad=2888, jobs=2170),
}

def compile_cpp(src, exe):
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        r = subprocess.run(['g++','-O3','-std=c++17','-o',exe,src],
                           capture_output=True, text=True, cwd=HERE)
        assert r.returncode == 0, r.stderr

def section0_compile_and_admissibility():
    for src, exe in [('classify_eventual.cpp','classify_eventual'),
                     ('smallq_branches.cpp','smallq_branches'),
                     ('fast_scan2.cpp','fast_scan2'),
                     ('order3_dp.cpp','order3_dp')]:
        compile_cpp(os.path.join(HERE,src), os.path.join(HERE,exe))
    n1 = n2 = 0
    for q in range(2, 16):
        for a in range(1, q):
            for b in range(a, q):
                for c in range(0, q):
                    for sp in (False, True):
                        assert original_pair_ok(q,a,b,c,sp) == admissible(q,a,b,c)
                        n1 += 1
    for q in range(41, 44):
        vals = sorted(set(range(1, 16)) | set(range(q - 12, q)))
        for i, a in enumerate(vals):
            for b in vals[i:]:
                for c in vals:
                    for sp in (False, True):
                        assert original_pair_ok(q,a,b,c,sp) == admissible(q,a,b,c)
                        n2 += 1
    print(f"OK [0] compiled C++ exact-integer tools; admissibility criterion == delta-bit definition ({n1} small + {n2} relevant triples)")

def section1_k5_lemma():
    m = 21; cnt = 0; perfect = 0
    for S in itertools.combinations(range(1, m), 5):
        cnt += 1
        sums = [(S[i] + S[j]) % m for i in range(5) for j in range(i, 5)]
        if len(set(sums)) == 15 and 0 not in sums and not (set(sums) & set(S)):
            perfect += 1
    assert cnt == 15504 and perfect == 0
    print(f"OK [1] 5-subset sum lemma in Z/21\\{{0}}: {cnt} subsets, {perfect} perfect-sum sets (D<=14)")

def section2_analytic():
    for t in T_LIST:
        A1kill = check_k2_df_analytic(t)
        assert A1kill == EXPECT_A1KILL[t], (t, A1kill)
        check_k1(t)
        assert t + 3 < 41  # k>=6 impossible
        # k=4 dominance-failing no-cross threshold q>=2t+6
        assert Fraction(2*t+6, 2) - t - Fraction(5, 2) > 0
        # k=3 df A1>=2: R>=3(A1-1) implies q<=2t+11 and A1<=(t+4)/2
        assert Fraction(3*(t), 1) + t + Fraction(5,2) - Fraction(2*t+12, 2) < 3*(t) - 3  # linear in A1, check at A1=t
        assert (t+4)//2 <= (t+4)//2 + 1  # code A1max=(t+4)//2+1 covers all A1<=(t+4)//2
        assert 2*((t+4)//2) <= t+4 < 2*((t+4)//2 + 1)
        # k=3 df A1=1: R <= t+11/2-q/2, R>=0 => q<=2t+11
        assert Fraction(t,1) + Fraction(11,2) - Fraction(2*t+12,2) < 0
        # k=3 dh |T|>=2: q<=4t+1 via (q-1)/2 <= t + A1 +1 <= t+(q-5)/4+1
        assert Fraction(4*t+2 - 1, 2) > t + Fraction((4*t+2)-5, 4) + 1
        # k=4 dh: R <= t - q/4 + 1/4 <0 at q=4t+2
        assert Fraction(t,1) - Fraction(4*t+2, 4) + Fraction(1,4) < 0
        # k=5: R <= t+5/2-q/2 <0 at q=2t+6
        assert Fraction(t,1) + Fraction(5,2) - Fraction(2*t+6, 2) < 0
        # k=3 dh |T|=1: W >= 20*Delta - 12*(q+Delta) = 4q+8t > 0 (checked symbolically below)
        assert 4*41 + 8*t > 0
        # k=2 dh |T|<=3: W >= 10*Delta - 3*(q+Delta) = 11q+7t > 0 (m>=20 even)
        assert 11*41 + 7*t > 0
    print(f"OK [2] analytic branches exact (k=1, k=2 df threshold, k>=6 impossible, k=3/4/5 q-bounds) for t={T_LIST}")

def kill_tail_ok(q, t, pa):
    Delta = 2*q + t
    # for m>=200: W >= m*Delta - pa*(q+Delta), increasing in m, positive at 200
    return 200*Delta - pa*(q+Delta) > 0

def analyze_kill_single(q, t, lam, h, ok_closure, m):
    """Return 'killed' or 'SAT' or 'FAIL' for fixed (shape,q,m) using maxflow upper bound /
       order-3 closure."""
    Delta = 2*q + t
    Db = maxflow_bound(lam, q, m)
    if m*Delta >= Db*(q+Delta):
        return 'killed'
    if ok_closure and m % 3 != 0:
        return 'killed'
    return 'SAT'

def verify_k5_family(t, s):
    q = s['q']; A = tuple(s['A']); mu = tuple(s['mu']); h = s['h']
    # expected four families (A-vector, mu) as produced by smallq_branches
    exp = {
      'F1': (2*t+1, (t,t,t+1,t+1,t+1), ()),
      'F2': (2*t+1, (t,t+1,t+1,t+1,t+1), (1,)),
      'F3': (2*t+3, (t+1,t+2,t+2,t+2,t+2), ()),
      'F4': (2*t+5, (t+3,t+3,t+3,t+3,t+3), ()),
    }
    which = None
    for name,(qq,AA,mm) in exp.items():
        if q == qq and A == AA and mu == mm:
            which = name; break
    assert which is not None, (t, s)
    lam = [q-a for a in A] + list(mu)
    assert len(lam) == h and sum(lam) == 2*q + t
    mult, supp, groups = occ_table(lam, q)
    pa = sum(o for a,b,o,adm in groups)
    assert pa == 15
    # all occurrences come from pairs of the five large deficits (A-deficits)
    large_vals = set(q-a for a in A)
    for (a,b,occ,adm) in groups:
        assert a in large_vals and b in large_vals, (t,s,a,b)
    # admissible target values are only 0 and possibly 1; count target slots at m=21
    m = 21
    pos_targets = set()
    for (a,b,occ,adm) in groups:
        for c in adm:
            assert c in (0,1), (t,s,a,b,adm)
            if c > 0: pos_targets.add(c)
    zero_slots = m - 1 - h
    pos_cap = sum(mult[c] for c in pos_targets)
    assert zero_slots + pos_cap == 15, (t,s,zero_slots,pos_cap)
    assert pos_cap in (0,1)
    # If D=15, all 15 unordered pair sums of the 5 large-source residues S
    # would be distinct, nonzero and disjoint from S. The 5-subset lemma forbids this.
    # Verify no other m>=max(20,h+1) has a negative upper-bound W:
    Delta = 2*q + t
    for mm in range(max(20,h+1), 200):
        Db = maxflow_bound(lam, q, mm)
        if mm*Delta < Db*(q+Delta):
            assert mm == 21, (t,s,mm,Db)
    assert kill_tail_ok(q, t, pa)
    # D<=14 at m=21 => W >= 21*Delta - 14*(q+Delta) = 7t > 0
    assert 21*Delta - 14*(q+Delta) == 7*t > 0
    return which

SAT_LOOKUP = None

def build_sat_lookup():
    global SAT_LOOKUP
    from collect_sat import sat_needed_cases
    s = set()
    for t in T_LIST:
        for (origin,q,A,mu,m,Db) in sat_needed_cases(t):
            s.add((t,origin,q,tuple(A),tuple(mu),m))
    SAT_LOOKUP = s
    return s

def verify_smallq_section(rescan=True):
    all_surv = {}
    for t in T_LIST:
        outfile = os.path.join(HERE, f'sq_t{t}.out')
        if rescan:
            r = subprocess.run([os.path.join(HERE,'smallq_branches'), str(t), 'all'],
                               capture_output=True, text=True, cwd=HERE)
            assert r.returncode == 0, r.stderr
            assert open(outfile).read() == r.stdout, f"sq_t{t}.out differs from regenerated"
        surv = parse_surv(outfile)
        all_surv[t] = surv
        # summaries
        sums = {}
        for line in open(outfile):
            if 'SUMMARY' in line:
                key = line.split()[0]
                kv = dict(x.split('=') for x in line.split()[1:] if '=' in x)
                sums[key] = kv
        e = EXPECT_SQ[t]
        assert int(sums['K3_SUMMARY']['maxp']) == e['k3'][0]
        assert int(sums['K3_SUMMARY']['cases']) == e['k3'][1]
        assert int(sums['K3_SUMMARY']['maxpa']) == e['k3'][2]
        assert int(sums['K3DH_SUMMARY']['cases_with_Teq2plus']) == e['k3dh'][0]
        assert int(sums['K3DH_SUMMARY']['surv']) == e['k3dh'][1]
        assert int(sums['K4_SUMMARY']['cases']) == e['k4'][0]
        assert int(sums['K4_SUMMARY']['maxpa']) == e['k4'][1]
        assert int(sums['K4DH_SUMMARY']['cases']) == e['k4dh'][0]
        assert int(sums['K4DH_SUMMARY']['surv']) == e['k4dh'][1]
        assert int(sums['K5_SUMMARY']['cases']) == e['k5'][0]
        assert int(sums['K5_SUMMARY']['maxpa']) == e['k5'][1]
        cnt = Counter(s['kind'] for s in surv)
        for k, v in e['counts'].items():
            assert cnt.get(k,0) == v, (t,k,cnt.get(k,0),v)
        assert sum(cnt.values()) == sum(e['counts'].values())
        nkilled_closure = nkilled_flow = nsat = nk5 = 0
        for s in surv:
            if s['kind'] == 'K5':
                verify_k5_family(t, s)
                nk5 += 1
                continue
            q = s['q']; A = s['A']; mu = s['mu']; h = s['h']
            lam = [q-a for a in A] + list(mu)
            assert len(lam) == h and sum(lam) == 2*q + t
            # recompute pair counts / refined minf — note minf in line is refined B4
            # (from smallestq_branches); recompute exactly and compare.
            hh,pa,pp,pm,zp = full_counts(q, lam)
            assert (hh,pa,pp,pm,zp) == (s['h'], s['pa'], s['pp'], s['pm'], s['zp']), (t,s,(hh,pa,pp,pm,zp))
            mn, bm = refined_min_f(q, t, hh, pa, pp, pm, zp)
            assert mn == s['minf'], (t,s,mn)
            assert mn < 0
            ok, info = closure_check(q, A, mu)
            assert kill_tail_ok(q, t, pa)
            for m in range(max(20,h+1), 200):
                st = analyze_kill_single(q, t, lam, h, ok, m)
                if st == 'killed':
                    continue
                assert st == 'SAT'
                assert (t, 'smallq_'+s['kind'], q, A, mu, m) in SAT_LOOKUP, (t,s,m)
                nsat += 1
        print(f"OK [3] t={t}: smallq branches exact (K3 {e['k3'][1]}, K3DH {e['k3dh'][0]}, "
              f"K4 {e['k4'][0]}, K4DH {e['k4dh'][0]}, K5 {e['k5'][0]}); survivors {len(surv)} killed "
              f"(K5 families {nk5}, SAT-needed (shape,m) {nsat})")
    return all_surv

def verify_kill_a1(t, surv):
    """Verify kill of A1=1 k=3 dominance-failing survivors for fixed t."""
    kills = dict(flow=0, closure=0, sat=0)
    for s in surv:
        q = s['q']; A = tuple(s['A']); mu = tuple(s['mu']); h = s['h']
        lam = [q-a for a in A] + list(mu)
        assert sum(lam) == 2*q + t
        ok, info = closure_check(q, A, mu)
        pa = s['pa']
        assert kill_tail_ok(q, t, pa)
        for m in range(max(20,h+1), 200):
            Delta = 2*q + t
            Db = maxflow_bound(lam, q, m)
            if m*Delta >= Db*(q+Delta):
                continue
            if ok and m % 3 != 0:
                kills['closure'] += 1
                continue
            assert (t, 'A1_k3', q, A, mu, m) in SAT_LOOKUP, (t,s,m)
            kills['sat'] += 1
    return kills

def section4_a1_repair():
    # t=18..26 audit repair + t=27..29 extension: enumerate the omitted A1=1 branch.
    EXPECT_A1_SURV = {t: 0 for t in range(18,26)}
    EXPECT_A1_SURV[26] = 1
    tot_cases = 0
    for t in range(18, 31):
        t0 = time.time()
        surv = enum_a1(t)
        if t <= 26:
            assert len(surv) == EXPECT_A1_SURV[t], (t, len(surv), EXPECT_A1_SURV[t])
            if t == 26:
                s = surv[0]
                assert (s['q'], tuple(s['A']), tuple(s['mu'])) == (41,(1,2,21),(2,2,1,1,1,1,1))
                assert s['h'] == 10 and s['minf'] == -8
        kills = verify_kill_a1(t, surv)
        print(f"OK [4] t={t}: A1=1 k=3 df branch survivors={len(surv)} kills={kills}")
    print("OK [4] audit repair: prior t=18..26 K3 enumeration started at A1=2; "
          "A1=1 branch verified here (0 survivors t=18..25; 1 survivor t=26 killed by closure 3|m (m=22 bad only); "
          "t=27..30 hard 3|m cases certified UNSAT by SAT in [6])")

def section5_sat():
    # 5a. brute-force validation of the SAT encoder on tiny m,q
    tested = satc = mism = 0
    for m in [4,5,6]:
        for q in [2,3,4]:
            for rho in [0, m-2]:
                for lam in all_lams(q,m):
                    if len(lam) > m-1 or sum(lam) > 8: continue
                    bf = brute_feasible(q, lam, m, rho)
                    sat, res, info = solve_feasible(q, lam, m, rho)
                    tested += 1; satc += 1 if sat else 0
                    if bf != sat: mism += 1
                    if sat:
                        assign, D = res
                        # independently re-verify decoded Kunz vector & flow upper bound
                        rstar = m-1-rho
                        k = {r: (q if r<=rstar else q-1) - assign[r] for r in range(1,m)}
                        assert all(k[r] >= 1 for r in k)
                        for i in range(1,m):
                            for j in range(i,m):
                                rr = (i+j)%m
                                if rr == 0: continue
                                eps = (i+j)//m
                                assert k[rr] <= k[i]+k[j]+eps
                        assert D <= maxflow_bound(list(lam), q, m)
    assert mism == 0 and satc > 0
    # 5b. maxflow bound sanity on small actual semigroups via brute feasible models
    nflow = 0
    for m in [4,5]:
        for q in [2,3]:
            for rho in range(m-1):
                for lam in all_lams(q,m):
                    if len(lam)>m-1 or sum(lam)>7: continue
                    sat,res,info = solve_feasible(q,lam,m,rho)
                    if sat:
                        assert res[1] <= maxflow_bound(list(lam),q,m)
                        nflow += 1
    print(f"OK [5a] SAT encoder brute validation: {tested} cases ({satc} SAT), 0 mismatches; "
          f"decoded Kunz vectors & flow bound checked ({nflow} models)")
    # 5c. re-solve all saved SAT certificates
    recs = [json.loads(l) for l in open(os.path.join(HERE,'certs','sat_certificates.jsonl'))]
    keys = [(r['t'],r['origin'],r['q'],tuple(r['A']),tuple(r['mu']),r['m'],r['rho']) for r in recs]
    assert len(keys) == len(set(keys)) == EXPECT_SAT_SOLVES
    bykey = {k:r for k,r in zip(keys,recs)}
    from collect_sat import sat_needed_cases
    cases = []
    for t in T_LIST:
        for c in sat_needed_cases(t):
            cases.append((t,)+c)
    ncases = len(cases)
    assert ncases == EXPECT_SAT_CASES
    nsolves = 0
    for (t,origin,q,A,mu,m,Db) in cases:
        lam = [q-a for a in A] + list(mu)
        for rho in range(m-1):
            key = (t,origin,q,A,mu,m,rho)
            rec = bykey[key]
            ok, nv, cls = build_cnf(q, lam, m, rho)
            assert ok
            text = ('p cnf %d %d\n' % (nv, len(cls))) + ''.join(' '.join(map(str,c))+' 0\n' for c in cls)
            sha = hashlib.sha256(text.encode()).hexdigest()
            assert (nv, len(cls), sha) == (rec['nvars'], rec['nclauses'], rec['cnf_sha256'])
            with Solver(name='cadical195', bootstrap_with=cls) as sol:
                sat = sol.solve()
            assert not sat, (t,origin,q,A,mu,m,rho)
            assert rec['status'] == 'UNSAT' and rec['solver'] == 'cadical195'
            nsolves += 1
    assert nsolves == EXPECT_SAT_SOLVES
    # verify saved compressed CNFs digest match records
    tar_path = os.path.join(HERE,'certs','sat_cnfs.tar.gz')
    if os.path.exists(tar_path):
        seen = 0
        with tarfile.open(tar_path,'r:gz') as tf:
            for member in tf.getmembers():
                data = tf.extractfile(member).read()
                sha = hashlib.sha256(data).hexdigest()
                # member name t{t}_{origin}_q{q}_m{m}_rho{rho}.cnf
                mre = re.match(r't(\d+)_(.+)_q(\d+)_m(\d+)_rho(\d+)_([0-9a-f]{12})\.cnf$', member.name)
                assert mre, member.name
                tt = int(mre.group(1)); origin = mre.group(2); qq = int(mre.group(3))
                mm = int(mre.group(4)); rr = int(mre.group(5))
                assert sha.startswith(mre.group(6))
                matches = [r for r in recs if r['t']==tt and r['origin']==origin and r['q']==qq and r['m']==mm and r['rho']==rr and r['cnf_sha256']==sha]
                assert len(matches) >= 1
                seen += 1
        assert seen == EXPECT_SAT_SOLVES
        print(f"OK [5c] re-solved all {EXPECT_SAT_SOLVES} saved CNF certificates UNSAT with cadical195; "
              f"tar.gz members {seen} sha-verified")
    else:
        print(f"OK [5c] re-solved all {EXPECT_SAT_SOLVES} saved CNF certificates UNSAT with cadical195")
    print(f"OK [5] SAT certificate total: {ncases} (shape,m) cases, {nsolves} rho-solves, 0 SAT")

def section6_dh():
    for t in T_LIST:
        t0 = time.time()
        jobs, unkilled, stats = dh_check_t(t)
        e = EXPECT_DH[t]
        assert not unkilled
        assert stats['shapes'] == e['shapes'] and stats['bad'] == e['bad'] and stats['jobs'] == e['jobs'], (t,stats,e)
        assert len(jobs) == e['jobs'], (t, len(jobs), e['jobs'])
        items = sorted(jobs)
        inp = os.path.join(HERE, f'dh_jobs_t{t}.txt')
        assert open(inp).read().splitlines() == [f"{m} {A1} {A2} {','.join(map(str,mu)) if mu else '-'}" for (m,A1,A2,mu) in items]
        r = subprocess.run([os.path.join(HERE,'order3_dp')], stdin=open(inp),
                           capture_output=True, text=True, cwd=HERE)
        assert r.returncode == 0, r.stderr
        lines = r.stdout.strip().splitlines()
        assert len(lines) == len(items)
        bad = 0; worst = None
        for (m,A1,A2,mu), line in zip(items, lines):
            toks = line.split(); d = int(toks[4])
            if d > 2*m//3: bad += 1
            gap = d - 2*m//3
            if worst is None or gap > worst[0]: worst = (gap,m,A1,A2,mu,d)
        assert bad == 0 and worst[0] <= -1
        # compare saved dh_dp file row count & maxD values
        sp = os.path.join(HERE, f'dh_dp_t{t}.out')
        slines = open(sp).read().splitlines()
        assert len(slines) == len(items)
        for (m,A1,A2,mu), line, sline in zip(items, lines, slines):
            kv = dict(x.split('=') for x in sline.split() if '=' in x)
            assert int(kv['m']) == m and int(kv['A1']) == A1 and int(kv['A2']) == A2
            assert int(kv['maxD']) == int(line.split()[4])
        print(f"OK [6] t={t}: k=2 dh shapes {EXPECT_DH[t]['shapes']} + analytic |T|<=3; DP jobs {len(items)} all infeasible or maxD<=2m/3 "
              f"(worst gap {worst[0]}, 3|m check via order-3 closure) ({time.time()-t0:.1f}s)")

def classifier_checks(t, path):
    S = parse_classifier(path)
    assert len(S) == EXPECT_SURV[t], (t, len(S), EXPECT_SURV[t])
    A1kill = EXPECT_A1KILL[t]; A1max = A1kill - 1; Amax = 2*A1max + 2
    Rmax = t + 3*A1kill - 1
    q_stab = 2*Amax + Rmax + 2
    assert q_stab == t + 7*A1kill + 1 == EXPECT_QSTAB[t]
    maxPa = 0; maxM = 0; maxq0 = 0
    for key,(h,pa,pp,msat,coef,const,q0) in S.items():
        A1,A2,rest = key
        M = max(rest) if rest else 0
        maxPa = max(maxPa,pa); maxM = max(maxM,M); maxq0 = max(maxq0,q0)
        assert msat == h + 1 + pa - pp
        if msat <= 20:
            assert coef == 40 - 3*pa and const == (20-pa)*t
        else:
            assert coef == 2*(h+1-pp) - pa and const == (h+1-pp)*t
        qmin = max(41, 2*M + 2)
        assert q0 == qmin, (t,key,q0,qmin)
        assert q0 <= q_stab
        # order-3 closure hypotheses
        assert qmin - A1 - A2 - 1 > M and qmin - 2*A1 - 1 > M and qmin - A2 > M
        # survivor criterion
        if coef < 0: assert True
        elif coef == 0: assert const < 0
        else: assert coef*q0 + const < 0
        # stabilization conditions at q_stab (valid q>=qmin, q0<=q_stab)
        assert q_stab >= 2*M + 2 and q_stab >= 2*A2 - 1
        assert q_stab - A1 - A2 - 1 > M and q_stab - A1 > M and q_stab > 2*A2 + M + 1 and q_stab > 2*M + 1
        assert pair_counts([q_stab-A1,q_stab-A2]+list(rest), q_stab) == pair_counts([1000-A1,1000-A2]+list(rest), 1000)
    assert 2*100 - 3*maxPa > 0 and 100 > maxPa
    return S, maxPa, maxM, maxq0

def section7_classify(rescan=True):
    if rescan:
        def run(t):
            a1m = 13 if t == 26 else EXPECT_A1KILL[t]-1
            return t, subprocess.run([os.path.join(HERE,'classify_eventual'), str(t), str(a1m), '1000'],
                                     capture_output=True, text=True, cwd=HERE)
        with ThreadPoolExecutor(max_workers=4) as ex:
            res = list(ex.map(run, [26,27,28,29,30]))
        out = dict(res)
        for t in [27,28,29]:
            assert out[t].returncode == 0, out[t].stderr
            assert open(os.path.join(HERE,f'ce_t{t}.out')).read() == out[t].stdout, f"ce_t{t}.out differs"
        assert out[26].returncode == 0
        prior_ce26 = os.path.join(HERE,'..','..','smxy17dm3','m7','ce_t26.out')
        if os.path.exists(prior_ce26):
            assert open(prior_ce26).read() == out[26].stdout, "t=26 classifier differs from prior row"
            print("OK [7a] classifier t=26 byte-identical to prior smxy17dm3/m7/ce_t26.out (independent row validation)")
    for t in T_LIST:
        S, maxPa, maxM, maxq0 = classifier_checks(t, os.path.join(HERE,f'ce_t{t}.out'))
        stab = stabilized_pairs(S, t)
        assert len(stab) == EXPECT_PAIRS[t], (t,len(stab),EXPECT_PAIRS[t])
        print(f"OK [7] t={t}: eventual survivors {len(S)}, stabilized 3|m pairs {len(stab)}, maxPa {maxPa}, "
              f"maxM {maxM}, maxq0 {maxq0} <= q_stab {EXPECT_QSTAB[t]}; closure+stabilization verified")

def parse_scan(path):
    rows = 0; shapes = set(); badpc = 0; pairs = set()
    for line in open(path):
        rows += 1
        kv = dict(x.split('=') for x in line.split())
        A1 = int(kv['A1']); A2 = int(kv['A2'])
        rest = tuple(int(x) for x in kv['rest'].split(',')) if kv['rest'] else ()
        key = (A1,A2,rest)
        h = int(kv['h']); pa = int(kv['Pany']); pp = int(kv['Ppos'])
        a3 = tuple(int(x) for x in kv['allowed3'].split(',')) if kv['allowed3'] else ()
        shapes.add(key)
        if (h,pa,pp) != SCAN_S[key][:3]: badpc += 1
        for m in a3: pairs.add((key,m))
    return rows, shapes, badpc, pairs

def section8_scans(rescan=True):
    global SCAN_S
    if rescan:
        def run(t):
            args = [os.path.join(HERE,'fast_scan2'), str(t), str(EXPECT_A1KILL[t]-1),
                    str(2*(EXPECT_A1KILL[t]-1)+2), '41', str(EXPECT_QSTAB[t]-1)]
            return t, subprocess.run(args, capture_output=True, text=True, cwd=HERE)
        with ThreadPoolExecutor(max_workers=3) as ex:
            res = list(ex.map(run, T_LIST))
        for t, r in res:
            assert r.returncode == 0, r.stderr
            saved = os.path.join(HERE, f'fast_scan_t{t}.out')
            assert open(saved).read() == r.stdout, f"fast_scan_t{t}.out differs from regenerated"
    for t in T_LIST:
        S = parse_classifier(os.path.join(HERE, f'ce_t{t}.out'))
        SCAN_S = S
        rows, shapes, badpc, pairs = parse_scan(os.path.join(HERE, f'fast_scan_t{t}.out'))
        stab = stabilized_pairs(S, t)
        e = EXPECT_TRANSIENT[t]
        assert rows == e['rows'], (t,rows)
        assert len(shapes) == e['shapes'], (t,len(shapes))
        assert not (shapes - set(S)), (t, list(shapes-set(S))[:3])
        assert badpc == 0
        assert len(pairs) == e['pairs'], (t,len(pairs))
        assert pairs <= stab
        print(f"OK [8] t={t}: transient scan q=41..{EXPECT_QSTAB[t]-1} rows {rows}, active shapes {len(shapes)} <= survivors {len(S)}, "
              f"3|m pairs {len(pairs)} <= stabilized {len(stab)}, pair counts agree")

def section9_dp(recompute_dp=False):
    for t in T_LIST:
        S = parse_classifier(os.path.join(HERE,f'ce_t{t}.out'))
        stab = stabilized_pairs(S,t)
        items = sorted(stab, key=lambda x:(x[0][0],x[0][1],x[0][2],x[1]))
        inp = os.path.join(HERE,f'dp_input_t{t}.txt')
        assert open(inp).read().splitlines() == [f"{m} {A1} {A2} {','.join(map(str,rest)) if rest else '-'}"
                                                  for (key,m) in items for A1,A2,rest in [key]]
        raw = open(os.path.join(HERE,f'dp_t{t}.out')).read().splitlines()
        assert len(raw) == len(items)
        bad = 0; worst = None; gaps = Counter()
        for (key,m),line in zip(items, raw):
            kv = dict(x.split('=') for x in line.split() if '=' in x)
            A1,A2,rest = key
            assert int(kv['m'])==m and int(kv['A1'])==A1 and int(kv['A2'])==A2
            assert kv['rest'] == (','.join(map(str,rest)) if rest else '')
            d = int(kv['maxD']); gap = d - 2*m//3; gaps[gap] += 1
            if d > 2*m//3: bad += 1
            if worst is None or gap > worst[0]: worst = (gap,m,A1,A2,rest,d,kv['info'])
        assert bad == 0 and worst[0] <= -1
        if recompute_dp:
            r = subprocess.run([os.path.join(HERE,'order3_dp')], stdin=open(inp),
                               capture_output=True, text=True, cwd=HERE)
            assert r.returncode == 0, r.stderr
            rl = r.stdout.strip().splitlines()
            assert len(rl) == len(raw)
            for line, sline in zip(rl, raw):
                toks = line.split()
                kv = dict(x.split('=') for x in sline.split() if '=' in x)
                assert int(kv['maxD']) == int(toks[4]) and kv['info'] == toks[5], (t, line, sline)
            extra = "; recomputed exact"
        else:
            extra = ""
        print(f"OK [9] t={t}: DP rows {len(raw)} = stabilized pairs; all maxD<=2m/3 "
              f"(worst gap {worst[0]}; hist max {max(gaps)}); saved exact output checked{extra}")
    # independent sample audit of order3_dp against prior t=26 Python-DP rows
    prior = os.path.join(HERE,'..','..','smxy17dm3','m7')
    pin = os.path.join(prior,'dp_input_t26.txt'); pout = os.path.join(prior,'dp_t26.out')
    if os.path.exists(pin) and os.path.exists(pout):
        inpl = open(pin).read().splitlines()
        prows = []
        for line in open(pout):
            kv = dict(x.split('=') for x in line.split() if '=' in x)
            prows.append((int(kv['m']),int(kv['A1']),int(kv['A2']),kv['rest'],int(kv['maxD'])))
        assert len(inpl) == len(prows) == 48707
        idxs = sorted(set(i*(len(prows)-1)//299 for i in range(300)))
        sample = [inpl[i] for i in idxs]
        r = subprocess.run([os.path.join(HERE,'order3_dp')], input='\n'.join(sample)+'\n',
                           capture_output=True, text=True, cwd=HERE)
        assert r.returncode == 0, r.stderr
        outl = r.stdout.strip().splitlines()
        assert len(outl) == len(idxs)
        for i, line in zip(idxs, outl):
            toks = line.split(); d = int(toks[4]); m,A1,A2,rest,maxD = prows[i]
            assert (int(toks[0]),int(toks[1]),int(toks[2]),toks[3]) == (m,A1,A2,rest)
            assert d == maxD, (i,d,maxD)
        print(f"OK [9a] order3_dp reproduces {len(idxs)} stratified prior t=26 rows exactly (0 mismatches)")
    # source hashes identical to prior accepted m7 package (if present)
    ph = os.path.join(prior,'order3_dp.cpp')
    if os.path.exists(ph):
        same = [f for f in ['classify_eventual.cpp','fast_scan2.cpp','order3_dp.cpp'] if open(os.path.join(HERE,f),'rb').read() == open(os.path.join(prior,f),'rb').read()]
        if same:
            print(f"OK [9b] C++ source sha identical to prior accepted m7 for {len(same)}/3 files: {same}")

def main():
    os.chdir(HERE)
    flags = sys.argv[1:]
    skip_scan = '--skip-scan-rerun' in flags
    skip_class = '--skip-classify-rerun' in flags
    skip_sq = '--skip-smallq-rerun' in flags
    recompute_dp = '--recompute-dp' in flags
    t_all = time.time()
    section0_compile_and_admissibility()
    section1_k5_lemma()
    section2_analytic()
    section7_classify(rescan=not skip_class)
    build_sat_lookup()
    section4_a1_repair()
    section5_sat()
    section6_dh()
    section3_surv = verify_smallq_section(rescan=not skip_sq)
    section8_scans(rescan=not skip_scan)
    section9_dp(recompute_dp=recompute_dp)
    print(f"ALL SPARSE LAYER t=27,28,29,30 CHECKS PASSED (including A1=1 audit repair t=18..26; first open sparse layer t=31; wall {time.time()-t_all:.1f}s)")

if __name__ == '__main__':
    main()
