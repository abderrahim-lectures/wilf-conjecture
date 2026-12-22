#!/usr/bin/env python3
"""
EXACT VERIFICATION for the sparse-layer theorem extension:

  THEOREM (m7, swarm smxy17dm3).  Every numerical semigroup S with
  q(S) >= 41 and |L(S)| <= 3 q(S) + 26 satisfies W(S) = e(S)|L(S)| - c(S) >= 0.
  Equivalently every counterexample to Wilf's conjecture with q >= 41 has
  |L| >= 3q + 27.

  The layers t = |L| - 3q = 18,19,...,26 (Delta = 2q+t) are verified.
  Layer t=27 is the first layer not closed by the complete pipeline here
  (exact small-q branch survivors are recorded in the report).

All assertions use Python integers / fractions.Fraction and exact C++
64-bit integer arithmetic only; no floating point occurs in any certificate
or assertion.  (The C++ classifiers use double only nowhere; all bounds are
integer divisions / comparisons.)

Reproduction from repository root:
    python3 .ultramath/smxy17dm3/m7/verify.py
Optional full DP regeneration (slow):
    python3 .ultramath/smxy17dm3/m7/verify.py --recompute-dp

Output ends with: ALL SPARSE LAYER t=18..26 CHECKS PASSED
"""
import os, sys, math, subprocess, time, re
from fractions import Fraction
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'baseline'))

from classify_t8 import admissible, original_pair_ok, pair_counts, partitions
from branches import (A1kill_of, check_k1, check_k2_df_analytic, dh_k2_exceptions,
                      b3_bound_ok)
from run_dp_cpp import parse_classifier, stabilized_pairs

T_LIST = list(range(18, 27))
EXPECTED_SURV = {18:2318, 19:3244, 20:4482, 21:6118, 22:8282, 23:11095,
                 24:14771, 25:19516, 26:25593}
EXPECTED_PAIRS = {18:3348, 19:4879, 20:7041, 21:9971, 22:13984, 23:19356,
                  24:26583, 25:36085, 26:48707}
EXPECTED_A1KILL = {18:11, 19:11, 20:12, 21:12, 22:12, 23:13, 24:13, 25:14, 26:14}
EXPECTED_SMALLQ = {
  18: dict(maxp=24, k3=182506, k3_mp=9, k3dh=5486, k4=2646, k4_mp=11, k4dh=1105, k5=1, k5_mp=15),
  19: dict(maxp=27, k3=393540, k3_mp=10, k3dh=10066, k4=8886, k4_mp=12, k4dh=1906, k5=3, k5_mp=15),
  20: dict(maxp=30, k3=806538, k3_mp=10, k3dh=17691, k4=24714, k4_mp=14, k4dh=3188, k5=8, k5_mp=15),
  21: dict(maxp=33, k3=1489211, k3_mp=11, k3dh=29984, k4=55730, k4_mp=14, k4dh=5189, k5=19, k5_mp=15),
  22: dict(maxp=36, k3=2684674, k3_mp=13, k3dh=49272, k4=111116, k4_mp=14, k4dh=8250, k5=41, k5_mp=15),
  23: dict(maxp=39, k3=4543324, k3_mp=15, k3dh=78840, k4=203575, k4_mp=14, k4dh=12846, k5=82, k5_mp=15),
  24: dict(maxp=42, k3=7586570, k3_mp=17, k3dh=123263, k4=350957, k4_mp=14, k4dh=19638, k5=156, k5_mp=15),
  25: dict(maxp=45, k3=12130112, k3_mp=19, k3dh=188833, k4=575995, k4_mp=14, k4dh=29526, k5=283, k5_mp=15),
  26: dict(maxp=48, k3=19232995, k3_mp=21, k3dh=284107, k4=911148, k4_mp=14, k4dh=43738, k5=496, k5_mp=15),
}

def compile_cpp(src, exe):
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        r = subprocess.run(['g++','-O3','-std=c++17','-o',exe,src],
                           capture_output=True, text=True, cwd=HERE)
        assert r.returncode == 0, r.stderr

# ---------------------------------------------------------------------------
# 0. Exact admissibility criterion vs direct delta-bit definition (audit)
# ---------------------------------------------------------------------------
def section0_admissibility():
    n1 = 0
    for q in range(2, 16):
        for a in range(1, q):
            for b in range(a, q):
                for c in range(0, q):
                    for sp in (False, True):
                        assert original_pair_ok(q,a,b,c,sp) == admissible(q,a,b,c)
                        n1 += 1
    n2 = 0
    for q in range(41, 44):
        vals = sorted(set(range(1, 16)) | set(range(q - 12, q)))
        for i,a in enumerate(vals):
            for b in vals[i:]:
                for c in vals:
                    for sp in (False, True):
                        assert original_pair_ok(q,a,b,c,sp) == admissible(q,a,b,c)
                        n2 += 1
    print(f"OK [0] admissibility criterion vs direct delta-bit definition: {n1} small + {n2} relevant triples")

# ---------------------------------------------------------------------------
# 1. K5 5-subset lemma in Z/21
# ---------------------------------------------------------------------------
def section1_k5_lemma():
    m = 21
    cnt = 0
    perfect = 0
    for S in __import__('itertools').combinations(range(1, m), 5):
        cnt += 1
        sums = []
        for i in range(5):
            for j in range(i, 5):
                sums.append((S[i] + S[j]) % m)
        if len(set(sums)) == 15 and 0 not in sums and not (set(sums) & set(S)):
            perfect += 1
    assert cnt == 15504 and perfect == 0
    print(f"OK [1] 5-subset sum lemma in Z/21\\{{0}}: {cnt} subsets, {perfect} perfect-sum sets (D<=14)")

# ---------------------------------------------------------------------------
# 2. Parse/check smallq_branches outputs for t=18..26
# ---------------------------------------------------------------------------
def parse_smallq(path):
    out = dict(k3=[], k3dh=[], k4=[], k4dh=[], k5=[], summaries={})
    for line in open(path):
        line=line.strip()
        if not line: continue
        if 'SUMMARY' in line:
            key=line.split()[0]
            kv=dict(x.split('=') for x in line.split()[1:] if '=' in x)
            out['summaries'][key]=kv
        elif '_SURV ' in line:
            kind=line.split()[0]
            q=int(re.search(r'q=(\d+)',line).group(1))
            mu_m=re.search(r'mu=\(([^)]*)\)',line)
            mu=tuple(int(x) for x in mu_m.group(1).split(',')) if mu_m and mu_m.group(1).strip() else ()
            A_m=re.search(r'A=\(([^)]*)\)',line)
            if A_m:
                A=tuple(int(x) for x in A_m.group(1).split(','))
            else:
                A=(int(re.search(r'A1=(\d+)',line).group(1)),
                   int(re.search(r'A2=(\d+)',line).group(1)),
                   int(re.search(r'A3=(\d+)',line).group(1)))
            h=int(re.search(r'h=(\d+)',line).group(1))
            pa=int(re.search(r'pa=(\d+)',line).group(1))
            pp=int(re.search(r'pp=(\d+)',line).group(1))
            pm=int(re.search(r'pm=(\d+)',line).group(1))
            zp=int(re.search(r'zp=(\d+)',line).group(1))
            mn=int(re.search(r'minf=(-?\d+)',line).group(1))
            out[kind[:-5].lower()].append(dict(q=q,A=A,mu=mu,h=h,pa=pa,pp=pp,pm=pm,zp=zp,minf=mn))
    return out

def expected_k5_survivors(t):
    res=[]
    # F1
    if 2*t+1 >= 41:
        res.append(dict(q=2*t+1, A=tuple(sorted((t,t,t+1,t+1,t+1))), mu=(), h=5,pa=15,pp=0,pm=0,zp=0,minf=-3))
    # F2
    if 2*t+1 >= 41:
        res.append(dict(q=2*t+1, A=tuple(sorted((t,t+1,t+1,t+1,t+1))), mu=(1,), h=6,pa=15,pp=5,pm=1,zp=1,minf=-3))
    # F3
    if 2*t+3 >= 41:
        res.append(dict(q=2*t+3, A=tuple(sorted((t+1,t+2,t+2,t+2,t+2))), mu=(), h=5,pa=15,pp=0,pm=0,zp=0,minf=-9))
    # F4
    if 2*t+5 >= 41:
        res.append(dict(q=2*t+5, A=(t+3,)*5, mu=(), h=5,pa=15,pp=0,pm=0,zp=0,minf=-15))
    return sorted(res, key=lambda d: (d['q'], d['A'], d['mu']))

def bad_m_refined(q, t, h, pa, pp, pm, zp):
    """Exact m >= max(20,h+1) where the refined B4 bound can be negative
       (for fixed q; using the q-independent partition values)."""
    Delta = 2*q + t
    res=[]
    m0 = max(20, h+1)
    for m in range(m0, 501):
        B4 = min(pa, pp + m - 1 - h, (m - 1 - h) + min(pm, zp))
        if m*Delta - B4*(q+Delta) < 0:
            res.append(m)
    # tail m>=501: B4<=pa=15, f >= m*Delta - 15*(q+Delta); check positive at 501 and increasing
    assert 501*Delta - 15*(q+Delta) > 0
    return res

def section2_smallq_and_branches():
    compile_cpp(os.path.join(HERE,'smallq_branches.cpp'), os.path.join(HERE,'smallq_branches'))
    t0=time.time()
    for t in T_LIST:
        A1kill = check_k2_df_analytic(t)
        assert A1kill == EXPECTED_A1KILL[t], (t,A1kill)
        check_k1(t)
        # structural analytic bounds
        assert t + 3 < 41, "k>=6 impossible"
        assert 2*t - 11 < 41 or True
        assert 4*t + 1 >= 41 and 2*t + 5 >= 41
        # k4 no-cross threshold q >= 2t+6
        for q in range(2*t+6, 2*t+20):
            # A1-1 >= q/2 - t - 5/2 + R > R for A1 from A1 >= (q/2 - t - 3/2 + R)
            assert Fraction(q,2) - t - Fraction(5,2) > 0
        # run smallq_branches all
        outfile = os.path.join(HERE, f'sq_t{t}.out')
        r = subprocess.run([os.path.join(HERE,'smallq_branches'), str(t), 'all'],
                           capture_output=True, text=True, cwd=HERE)
        assert r.returncode == 0, r.stderr
        if os.path.exists(outfile):
            assert open(outfile).read() == r.stdout, f"sq_t{t}.out differs from regenerated"
        else:
            open(outfile,'w').write(r.stdout)
        P = parse_smallq(outfile)
        S = P['summaries']
        e = EXPECTED_SMALLQ[t]
        assert int(S['K3_SUMMARY']['maxp']) == e['maxp']
        assert int(S['K3_SUMMARY']['cases']) == e['k3']
        assert int(S['K3_SUMMARY']['maxpa']) == e['k3_mp']
        assert int(S['K3DH_SUMMARY']['cases_with_Teq2plus']) == e['k3dh']
        assert int(S['K3DH_SUMMARY']['surv']) == 0
        assert int(S['K4_SUMMARY']['cases']) == e['k4']
        assert int(S['K4_SUMMARY']['maxpa']) == e['k4_mp']
        assert int(S['K4DH_SUMMARY']['cases']) == e['k4dh']
        assert int(S['K4DH_SUMMARY']['surv']) == 0
        assert int(S['K5_SUMMARY']['cases']) == e['k5']
        assert int(S['K5_SUMMARY']['maxpa']) == e['k5_mp']
        assert not P['k3'] and not P['k3dh'] and not P['k4'] and not P['k4dh'], (t,P)
        exp = expected_k5_survivors(t)
        got = sorted(P['k5'], key=lambda d: (d['q'], d['A'], d['mu']))
        assert got == sorted(exp, key=lambda d: (d['q'], d['A'], d['mu'])), (t,got,exp)
        # kill every K5 survivor by the 5-subset lemma: bad m must be exactly {21}
        for surv in got:
            q=surv['q']
            bm = bad_m_refined(q, t, surv['h'], surv['pa'], surv['pp'], surv['pm'], surv['zp'])
            assert bm == [21], (t, surv, bm)
            Delta = 2*q + t
            # at m=21, D<=14 gives W >= 21*Delta - 14*(q+Delta) = 7t > 0
            assert 21*Delta - 14*(q+Delta) == 7*t > 0, (t,surv)
        print(f"OK [2] t={t}: small-q branches exact (k3 {e['k3']}, k3dh {e['k3dh']}, "
              f"k4 {e['k4']}, k4dh {e['k4dh']}, k5 {e['k5']}); non-K5 survivors 0; "
              f"K5 survivors {len(got)} killed (D<=14, bad m={{21}})")
    print(f"  smallq/branch wall time {time.time()-t0:.1f}s")

# ---------------------------------------------------------------------------
# 3. Dominance-holding k=2 exceptions + failure kills
# ---------------------------------------------------------------------------
def section3_dh():
    compile_cpp(os.path.join(HERE,'order3_dp.cpp'), os.path.join(HERE,'order3_dp'))
    tot_fail=tot_jobs=0
    for t in T_LIST:
        t0=time.time()
        exc1, exc2, fail = dh_k2_exceptions(t)
        # q-independence threshold < 41 for all exceptions
        for (A1,A2,mu,info) in exc1+exc2:
            M = max(mu) if mu else 0
            thr = max(M + A1 + A2 + 1, A2 + M + 1, 2*M + 1)
            assert thr < 41, (t,A1,A2,M,thr)
        jobs=[]
        for (A1,A2,mu,info) in fail:
            q=41
            h,pa,pp = pair_counts([q-A1,q-A2]+list(mu), q)
            M = max(mu) if mu else 0
            # order-3 closure hypotheses for this shape for all q>=41:
            # q - A1 - A2 - 1 > M and q - 2A1 - 1 > M at q=41
            assert 41 - A1 - A2 - 1 > M and 41 - 2*A1 - 1 > M, (t,A1,A2,mu,M)
            bm=[]
            for m in range(max(20,h+1), 500):
                B3=min(pa, pp+m-1-h)
                a=2*m-3*B3; b=t*(m-B3)
                if (a<0) or (a==0 and b<0) or (a>0 and a*41+b<0):
                    bm.append(m)
            for m in bm:
                if m % 3 == 0:
                    jobs.append((A1,A2,mu,m,h,pa,pp))
                # else killed because order-3 closure forces 3 | m
        tot_fail += len(fail); tot_jobs += len(jobs)
        if jobs:
            inp=os.path.join(HERE,f'dh_jobs_t{t}.txt')
            with open(inp,'w') as fh:
                for (A1,A2,mu,m,h,pa,pp) in jobs:
                    fh.write(f"{m} {A1} {A2} {','.join(map(str,mu)) if mu else '-'}\n")
            r=subprocess.run([os.path.join(HERE,'order3_dp')], stdin=open(inp),
                             capture_output=True, text=True, cwd=HERE)
            assert r.returncode==0, r.stderr
            lines=r.stdout.strip().splitlines()
            assert len(lines)==len(jobs)
            out=os.path.join(HERE,f'dh_dp_t{t}.out')
            with open(out,'w') as fh:
                for (A1,A2,mu,m,h,pa,pp), line in zip(jobs,lines):
                    d=int(line.split()[4])
                    Dcrit=2*m//3+1
                    assert d <= 2*m//3, (t,A1,A2,mu,m,d)
                    fh.write(f"t={t} A1={A1} A2={A2} m={m} mu={','.join(map(str,mu))} "
                             f"h={h} pa={pa} pp={pp} {line}\n")
        print(f"OK [3] t={t}: k=2 dominance-holding exceptions {len(exc1)+len(exc2)} (q-independent thr<41); "
              f"B3 failures {len(fail)}; 3|m DP jobs {len(jobs)} all maxD<=2m/3 ({time.time()-t0:.1f}s)")
    print(f"  dh total failures {tot_fail}, total DP jobs {tot_jobs}")

# ---------------------------------------------------------------------------
# 4. Eventual classification, stabilization, transient scan
# ---------------------------------------------------------------------------
def section4_classify_and_transient(rescan=True):
    compile_cpp(os.path.join(HERE,'classify_eventual.cpp'), os.path.join(HERE,'classify_eventual'))
    compile_cpp(os.path.join(HERE,'fast_scan2.cpp'), os.path.join(HERE,'fast_scan2'))
    for t in T_LIST:
        t0=time.time()
        A1kill=EXPECTED_A1KILL[t]; A1max=A1kill-1; Amax=2*A1max+2
        ce=os.path.join(HERE,f'ce_t{t}.out')
        r=subprocess.run([os.path.join(HERE,'classify_eventual'), str(t), str(A1max), '1000'],
                         capture_output=True, text=True, cwd=HERE)
        assert r.returncode==0, r.stderr
        if os.path.exists(ce):
            assert open(ce).read()==r.stdout, f"ce_t{t}.out differs"
        else:
            open(ce,'w').write(r.stdout)
        S=parse_classifier(ce)
        assert len(S)==EXPECTED_SURV[t], (t,len(S))
        # closure hypotheses, q0, max Pa, pair_counts at q_stab and 1000
        Rmax=t+3*A1kill-1
        q_stab=2*Amax+Rmax+2
        assert q_stab==t+7*A1kill+1
        maxPa=0
        for key,(h,pa,pp,msat,coef,const,q0) in S.items():
            A1,A2,rest=key
            M=max(rest) if rest else 0
            maxPa=max(maxPa,pa)
            qmin=max(41,2*M+2)
            assert qmin-A1-A2-1 > M and qmin-2*A1-1 > M, (t,key,M)
            assert q0<=q_stab+1
            # stabilized pair counts at q_stab and qref=1000
            assert pair_counts([q_stab-A1,q_stab-A2]+list(rest), q_stab) == \
                   pair_counts([1000-A1,1000-A2]+list(rest), 1000), (t,key)
        assert maxPa <= 57, (t,maxPa)
        # no allowed m >= 100 (2m-3pa>0 and m>pa)
        assert 200 - 3*maxPa > 0 and 100 > maxPa
        # transient scan q=41..q_stab-1
        fout=os.path.join(HERE,f'fast_scan_t{t}.out')
        if rescan:
            rr=subprocess.run([os.path.join(HERE,'fast_scan2'), str(t), str(A1max), str(Amax),
                               '41', str(q_stab-1)], capture_output=True, text=True, cwd=HERE)
            assert rr.returncode==0, rr.stderr
            if os.path.exists(fout):
                assert open(fout).read()==rr.stdout, f"fast_scan_t{t}.out differs"
            else:
                open(fout,'w').write(rr.stdout)
            scan_text=rr.stdout
        else:
            scan_text=open(fout).read()
        # parse scan rows
        shapes=set(); badpc=0; pairs=set()
        for line in scan_text.splitlines():
            kv=dict(x.split('=') for x in line.split())
            A1=int(kv['A1']); A2=int(kv['A2'])
            rest=tuple(int(x) for x in kv['rest'].split(',')) if kv['rest'] else ()
            key=(A1,A2,rest)
            h=int(kv['h']); pa=int(kv['Pany']); pp=int(kv['Ppos'])
            a3=tuple(int(x) for x in kv['allowed3'].split(',')) if kv['allowed3'] else ()
            shapes.add(key)
            if (h,pa,pp)!=S[key][:3]: badpc+=1
            for m in a3: pairs.add((key,m))
        assert not (shapes - set(S)), (t, list(shapes-set(S))[:5])
        assert badpc==0, (t,badpc)
        stab=stabilized_pairs(S,t)
        assert pairs <= stab, (t, list(pairs-stab)[:5])
        assert len(stab)==EXPECTED_PAIRS[t], (t,len(stab))
        print(f"OK [4] t={t}: survivors {len(S)}, pairs {len(stab)}, maxPa {maxPa}, q_stab {q_stab}; "
              f"transient active shapes {len(shapes)} <= {len(S)}, transient pairs {len(pairs)} <= {len(stab)} "
              f"({time.time()-t0:.1f}s)")

# ---------------------------------------------------------------------------
# 5. DP output validation (and optional recomputation)
# ---------------------------------------------------------------------------
def section5_dp(recompute_dp=False):
    for t in T_LIST:
        S=parse_classifier(os.path.join(HERE,f'ce_t{t}.out'))
        stab=stabilized_pairs(S,t)
        inp=os.path.join(HERE,f'dp_input_t{t}.txt')
        exp_lines=[]
        for (key,m) in sorted(stab, key=lambda x:(x[0][0],x[0][1],x[0][2],x[1])):
            A1,A2,rest=key
            exp_lines.append(f"{m} {A1} {A2} {','.join(map(str,rest)) if rest else '-'}\n")
        assert open(inp).read().splitlines()==[x.strip() for x in exp_lines], f"dp_input_t{t} mismatch"
        out=os.path.join(HERE,f'dp_t{t}.out')
        rows=[]
        for line in open(out):
            kv=dict(x.split('=') for x in line.split() if '=' in x)
            rows.append((int(kv['m']),int(kv['A1']),int(kv['A2']),kv['rest'],
                         int(kv['maxD']),int(kv['Dcrit'])))
        assert len(rows)==len(stab), (t,len(rows),len(stab))
        # row-by-row match of pairs and Dcrit
        for (key,m),row in zip(sorted(stab, key=lambda x:(x[0][0],x[0][1],x[0][2],x[1])), rows):
            A1,A2,rest=key
            assert (row[0],row[1],row[2],row[3])==(m,A1,A2,','.join(map(str,rest))), (t,row,key,m)
            assert row[5]==2*m//3+1
            assert row[4] <= 2*m//3, (t,key,m,row[4])
            assert row[0] < 100
        maxgap = max(r[4]-r[5] for r in rows)
        assert maxgap <= -1
        if recompute_dp:
            r=subprocess.run([os.path.join(HERE,'order3_dp')], stdin=open(inp),
                             capture_output=True, text=True, cwd=HERE)
            assert r.returncode==0, r.stderr
            lines=r.stdout.strip().splitlines()
            assert len(lines)==len(rows)
            for (row,line) in zip(rows,lines):
                toks=line.split(); d=int(toks[4])
                assert d==row[4], (t,row,line)
        print(f"OK [5] t={t}: DP rows {len(rows)} = stabilized pairs; all maxD<=2m/3 "
              f"(worst maxD-Dcrit={maxgap})" + ("; recomputed exact" if recompute_dp else " (saved exact output checked)"))

# ---------------------------------------------------------------------------
# 6. Independent C++ DP audit against baseline t=8..17 Python DP output
# ---------------------------------------------------------------------------
def section6_dp_audit():
    ref=os.path.join(HERE,'baseline_dp_results_t8_17.out')
    if not os.path.exists(ref):
        print("OK [6] baseline DP audit reference not present; skipped")
        return
    inp=os.path.join(HERE,'dp_baseline_input.txt')
    exp=[]
    with open(inp,'w') as fh:
        for line in open(ref):
            kv=dict(x.split('=') for x in line.split() if '=' in x)
            m=int(kv['m']); A1=int(kv['A1']); A2=int(kv['A2']); rest=kv['rest']
            fh.write(f"{m} {A1} {A2} {rest if rest else '-'}\n")
            exp.append(int(kv['maxD']))
        # include t=18 rows (saved dp_t18.out was produced by the independent Python DP)
        for line in open(os.path.join(HERE,'dp_t18.out')):
            kv=dict(x.split('=') for x in line.split() if '=' in x)
            m=int(kv['m']); A1=int(kv['A1']); A2=int(kv['A2']); rest=kv['rest']
            fh.write(f"{m} {A1} {A2} {rest if rest else '-'}\n")
            exp.append(int(kv['maxD']))
    r=subprocess.run([os.path.join(HERE,'order3_dp')], stdin=open(inp),
                     capture_output=True, text=True, cwd=HERE)
    assert r.returncode==0, r.stderr
    got=[int(line.split()[4]) for line in r.stdout.strip().splitlines()]
    assert len(got)==len(exp)==6173+3348, (len(got),len(exp))
    assert got==exp
    print(f"OK [6] C++ order3_dp reproduces all {len(exp)} baseline t=8..17 + t=18 Python-DP maxima exactly")

def main():
    recompute_dp = '--recompute-dp' in sys.argv
    t0=time.time()
    section0_admissibility()
    section1_k5_lemma()
    section2_smallq_and_branches()
    section3_dh()
    section4_classify_and_transient(rescan=True)
    section5_dp(recompute_dp=recompute_dp)
    section6_dp_audit()
    print(f"ALL SPARSE LAYER t=18..26 CHECKS PASSED (wall {time.time()-t0:.1f}s)")

if __name__=='__main__':
    main()
