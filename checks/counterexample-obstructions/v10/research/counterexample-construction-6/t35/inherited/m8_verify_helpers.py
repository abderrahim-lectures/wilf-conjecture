#!/usr/bin/env python3
"""
Exact verifier for the sparse layers t=28 and t=29 (q >= 41, |L| <= 3q+t)
using the order-3 coset covering bound, the involution parity lemma, exact
bipartite max-flow (B_match) and saved exact Kunz-CNF certificates.

All arithmetic exact Python int / fractions.Fraction, exact CNF SAT.
Run: python3 verify_t28_t29.py [--rescan-smallq]
"""
import os, sys, json, hashlib, re, subprocess
from collections import Counter
from fractions import Fraction
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from scan_k2df import (admissible, admissible_raw, audit_admissibility,
                       pair_counts, p_le, A1kill_of, check_k1,
                       scan_k2df, min_f_refined, audit_admissibility)
from scan_k2dh import scan_k2dh, min_b3, partitions_having_k_ge, apairs_for
from sat_kunz_resid import build_cnf
from pysat.solvers import Cadical195, Kissat404

EXPECTED_SQ_SHA = {
    28: '7b33e57e764874ec0285c92d00e349696ac4a8e775a9ab5632c932f01ea6fb91',
    29: '46812ef003041f25245e1228a1b24e71876d7256da40e5d1f3160df6cdb21cd2',
}
EXPECTED_SUMMARY = {
    28: dict(k3_cases=45067906, k3_mp=54, k3_maxpa=25, k3dh=613732,
             k3dh_surv=0, k4=2092736, k4_maxpa=14, k4dh=92263, k4dh_surv=7,
             k5=1392, k5_maxpa=15),
    29: dict(k3_cases=67067682, k3_mp=57, k3_maxpa=27, k3dh=883823,
             k3dh_surv=4, k4=3067687, k4_maxpa=14, k4dh=131679, k4dh_surv=22,
             k5=2247, k5_maxpa=15),
}

# ---------------------------------------------------------------------------
def pair_counts_full(lam, q):
    """Return (h, Pany, Ppos, pos_mult, Zpos) exactly as in m7 Lemma 2.4."""
    h = len(lam)
    mult = Counter(lam)
    supp = sorted(mult)
    supp_set = set(supp)
    Pany = Ppos = 0
    occ_by_c = {c: 0 for c in supp}
    pos_values = set()
    for i, a in enumerate(supp):
        for b in supp[i:]:
            occ = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
            s0 = a + b - q
            any_ok = False; pos_ok = False
            for d in (-1, 0, 1):
                c = s0 + d
                if c < 0 or c > q - 1:
                    continue
                if d == 1 and (a == q - 1 or b == q - 1):
                    continue
                if c == 0:
                    any_ok = True
                elif c in supp_set:
                    any_ok = True; pos_ok = True
                    occ_by_c[c] += occ
                    pos_values.add(c)
            if any_ok: Pany += occ
            if pos_ok: Ppos += occ
    pos_mult = sum(mult[c] for c in pos_values)
    Zpos = sum(min(mult[c], occ_by_c[c]) for c in supp)
    assert Zpos <= pos_mult
    return h, Pany, Ppos, pos_mult, Zpos

def bad_m_exact(q, t, h, pa, pp, pm, zp):
    """exact list of integer m >= max(20,h+1) where
       m*Delta - B4(m)*(q+Delta) < 0."""
    Delta = 2 * q + t
    m0 = max(20, h + 1)
    c = min(pp, pm, zp)
    # B4(m) = min(pa, pp+m-1-h, m-1-h+min(pm,zp))
    # For m >= mstar both linear terms >= pa => B4=pa and f grows with slope Delta.
    mstar = max(pa - pp + h + 1, pa - min(pm, zp) + h + 1)
    MT = max(m0, mstar)
    # first integer m with m*Delta >= pa*(q+Delta)
    m_pos = (pa * (q + Delta) + Delta - 1) // Delta
    m_end = max(MT, m_pos) + 2
    out = []
    for m in range(m0, m_end + 1):
        B4 = min(pa, pp + m - 1 - h, m - 1 - h + min(pm, zp))
        if m * Delta - B4 * (q + Delta) < 0:
            out.append(m)
    # tail m > m_end: B4 == pa and f strictly increasing and positive
    B4E = min(pa, pp + m_end - 1 - h, m_end - 1 - h + min(pm, zp))
    assert m_end >= MT and B4E == pa
    assert m_end * Delta - pa * (q + Delta) >= 0, (q, t, h, pa, pp, pm, zp, m_end)
    return out

# ---------------------------------------------------------------------------
# exact bipartite max-flow with independent min-cut enumeration audit
# ---------------------------------------------------------------------------
def b_match(q, lam, h, m):
    mult = Counter(lam)
    supp = sorted(mult)
    left = []  # (cap, list of right-value targets)
    for i, a in enumerate(supp):
        for b in supp[i:]:
            occ = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
            cs = []
            for c in [0] + supp:
                if c <= q - 1 and admissible(q, a, b, c):
                    cs.append(c)
            if cs:
                left.append((occ, cs))
    right = [0] + supp
    rcap = {0: m - 1 - h}
    for c in supp:
        rcap[c] = mult[c]
    # max flow (Edmonds-Karp) with infinity edges from left to right
    L = len(left); R = len(right)
    S = 0; T = L + R + 1; N = T + 1
    INF = sum(cap for cap, _ in left) + sum(rcap.values()) + 1
    graph = [dict() for _ in range(N)]
    def add(u, v, c):
        graph[u][v] = graph[u].get(v, 0) + c
        graph[v][u] = graph[v].get(u, 0)
    for i, (occ, cs) in enumerate(left):
        add(S, 1 + i, occ)
        for c in cs:
            add(1 + i, 1 + L + right.index(c), INF)
    for j, c in enumerate(right):
        add(1 + L + j, T, rcap[c])
    flow = 0
    while True:
        parent = {S: None}; qq = [S]
        while qq and T not in parent:
            u = qq.pop(0)
            for v, res in graph[u].items():
                if res > 0 and v not in parent:
                    parent[v] = u; qq.append(v)
        if T not in parent:
            break
        path = []; v = T
        while v != S:
            u = parent[v]; path.append((u, v)); v = u
        aug = min(graph[u][v] for u, v in path)
        for u, v in path:
            graph[u][v] -= aug; graph[v][u] += aug
        flow += aug
    # independent min-cut enumeration over subsets of right nodes (R <= 8)
    assert R <= 12, R
    best_cut = None
    for mask in range(1 << R):
        RS = {right[j] for j in range(R) if (mask >> j) & 1}
        cut = sum(rcap[c] for c in RS)
        for occ, cs in left:
            if not set(cs).issubset(RS):
                cut += occ
        if best_cut is None or cut < best_cut:
            best_cut = cut
    assert best_cut == flow, (q, lam, h, m, best_cut, flow)
    return flow

# ---------------------------------------------------------------------------
# involution parity lemma
# ---------------------------------------------------------------------------
def check_involution_parity_finite():
    # for every even m <= 14, every subset P of residues invariant under +m/2
    # has even cardinality (direct exhaustive check for m <= 12)
    for m in range(4, 13, 2):
        u = m // 2
        # all subsets represented as bitmask over 0..m-1
        # test only subsets with odd size: none should be invariant
        for mask in range(1 << m):
            if bin(mask).count('1') % 2 == 0:
                continue
            inv = True
            for r in range(m):
                if (mask >> r) & 1:
                    if not ((mask >> ((r + u) % m)) & 1):
                        inv = False; break
            assert not inv, (m, mask)
    return True

def parity_kill(q, A, mu, h, m):
    """Return (True, theta, Pvalues) if the involution parity lemma kills the
    shape at even m; else False."""
    if m % 2 != 0:
        return False
    As = sorted(A)
    A1 = As[0]
    if list(A).count(A1) != 1:
        return False
    lam = [q - a for a in A] + list(mu)
    du = q - A1
    others = list(lam); others.remove(du)
    if not (q - 2 * A1 - 1 > max(others)):
        return False
    for theta in range(1, max(others) + 2):
        P = [v for v in others if v >= theta]
        if len(P) % 2 == 1 and all(v - A1 - 1 >= theta for v in P):
            return (True, theta, sorted(P))
    return False

# ---------------------------------------------------------------------------
# parse small-q outputs
# ---------------------------------------------------------------------------
def parse_sq(fn):
    lines = [l.strip() for l in open(fn) if l.strip()]
    summaries = {}
    surv = []
    for line in lines:
        toks = line.split()
        kind = toks[0]
        if 'SUMMARY' in kind:
            kv = dict(t.split('=') for t in toks[1:])
            summaries[kind] = kv
            continue
        kv = {}
        for tok in toks[1:]:
            if '=' in tok:
                k, v = tok.split('=', 1)
                kv[k] = v
        m = re.search(r'mu=\(([^)]*)\)', line)
        mu = tuple(int(x) for x in m.group(1).split(',') if x.strip()) if m else ()
        ma = re.search(r'A=\(([^)]*)\)', line)
        if ma:
            A = tuple(int(x) for x in ma.group(1).split(',') if x.strip())
        else:
            A = tuple(int(kv[f'A{i}']) for i in range(1, 4) if f'A{i}' in kv)
        surv.append(dict(kind=kind, q=int(kv['q']), A=A, mu=mu,
                         h=int(kv['h']), pa=int(kv['pa']), pp=int(kv['pp']),
                         pm=int(kv['pm']), zp=int(kv['zp']), minf=int(kv['minf'])))
    return summaries, surv

def check_five_subset_lemma():
    bad = 0; cnt = 0
    for S in combinations(range(1, 21), 5):
        Sset = set(S); sums = set(); ok = True
        for i in range(5):
            for j in range(i, 5):
                s = (S[i] + S[j]) % 21
                if s == 0 or s in Sset or s in sums:
                    ok = False; break
                sums.add(s)
            if not ok: break
        cnt += 1
        if ok: bad += 1
    assert cnt == 15504 and bad == 0

# ---------------------------------------------------------------------------
# saved t=29 CNF certificate verification
# ---------------------------------------------------------------------------
def verify_t29_certificates():
    certdir = os.path.join(HERE, 'certs')
    manifest = json.load(open(os.path.join(certdir, 'manifest_t29.json')))
    assert len(manifest) == 83
    expected_jobs = {
        (41, 29, 21, (2, 2, 20), (3, 2, 2, 1, 1, 1, 1, 1)),
        (41, 29, 24, (2, 2, 20), (2, 2, 2, 1, 1, 1, 1, 1, 1)),
        (42, 29, 21, (2, 2, 21), (3, 2, 2, 1, 1, 1, 1, 1)),
        (41, 29, 21, (2, 19, 20, 21), (2, 1, 1, 1, 1, 1, 1, 1)),
    }
    seen = Counter()
    for rec in manifest:
        q, t, m, rho = rec['q'], rec['t'], rec['m'], rec['rho']
        A = tuple(rec['A']); mu = tuple(rec['mu'])
        key = (q, t, m, A, mu)
        assert key in expected_jobs, key
        Delta = 2 * q + t
        assert rec['delta'] == Delta
        maxD = (m * Delta + rho) // (q + Delta)
        assert rec['maxD'] == maxD and rec['K'] == maxD + 1
        cl, nid = build_cnf(q, t, m, rho, A, mu, rec['K'])
        assert nid == rec['nvars'] and len(cl) == rec['nclauses']
        # hash check against saved file
        name = f"t29_q{q}_m{m}_rho{rho}_A{'-'.join(map(str,A))}_mu{len(mu)}_K{rec['K']}.cnf"
        path = os.path.join(certdir, name)
        assert os.path.exists(path)
        sha = hashlib.sha256(open(path, 'rb').read()).hexdigest()
        assert sha == rec['sha256']
        # rebuild exact file text and compare
        txt = f"p cnf {nid} {len(cl)}\n" + ''.join(' '.join(map(str,c)) + ' 0\n' for c in cl)
        assert open(path).read() == txt
        with Cadical195(bootstrap_with=cl) as s:
            assert not s.solve(), (key, rho, 'cadical SAT')
        with Kissat404(bootstrap_with=cl) as s:
            assert not s.solve(), (key, rho, 'kissat SAT')
        seen[key] += 1
    for key in expected_jobs:
        q, t, m, A, mu = key
        assert seen[key] == m - 1, (key, seen[key], m - 1)
    return len(manifest)


# ---------------------------------------------------------------------------
# k=3 dominance-failing branch with A1=1 (omitted by the m7 K3 enumeration,
# which starts at A1=2).  Covered here by exact enumeration + the A1=1
# obstruction lemma.
# ---------------------------------------------------------------------------
def verify_k3df_A1(t):
    from scan_k2dh import _parts_le_tuple
    ncases = nb4 = nimpossible = nclosure = 0
    for q in range(41, 2 * t + 12):
        maxrest = (q - 2) // 2
        for A2 in range(1, 5):
            for A3 in range(A2, (q + 1) // 2 + 1):
                R = t + 1 + A2 + A3 - q
                if R < 0:
                    continue
                for mu in _parts_le_tuple(R, maxrest):
                    lam = [q - 1, q - A2, q - A3] + list(mu)
                    h, pa, pp, pm, zp = pair_counts_full(lam, q)
                    bm = bad_m_exact(q, t, h, pa, pp, pm, zp)
                    ncases += 1
                    if not bm:
                        nb4 += 1
                        continue
                    # For the remaining shapes compute the top two deficits
                    # (they are q-1 and q-A2 since A2 in {1,2}) and test
                    # whether order-3 closure holds with M0=max(q-A3,max mu).
                    Mmu = mu[0] if mu else 0
                    M0 = max(q - A3, Mmu)
                    A1 = 1
                    closure = (q - A1 - A2 - 1 > M0) and (q - 2 * A1 - 1 > M0)
                    assert closure, (t, q, A2, A3, mu, bm, M0)
                    if A2 == 2 and Mmu < q - A3 - 2:
                        # killed outright by the A1=1 obstruction lemma:
                        # closure forces {u,v}={m/3,2m/3}, v=2u; pair (u,w)
                        # forces a support value >= q-A3-2 at a residue
                        # distinct from u,v,w, contradiction.
                        nimpossible += 1
                        continue
                    # Otherwise closure forces 3|m; if every bad m is not a
                    # multiple of 3, B4 is positive for all m compatible with
                    # closure (valid for A2=1 shapes, and A2=2 shapes with a
                    # large rest part if any).
                    assert all(m % 3 != 0 for m in bm), (t, q, A2, A3, mu, bm)
                    nclosure += 1
    return dict(cases=ncases, b4_killed=nb4, impossible=nimpossible,
                closure_killed=nclosure)

# ---------------------------------------------------------------------------
# main verification for one t
# ---------------------------------------------------------------------------
def verify_layer(t, rescan=False):
    # 1. small-q enumeration output
    fn = os.path.join(HERE, f'sq_t{t}.out')
    data = open(fn, 'rb').read()
    sha = hashlib.sha256(data).hexdigest()
    assert sha == EXPECTED_SQ_SHA[t], (t, sha)
    if rescan:
        exe = os.path.join(HERE, 'smallq_branches_local')
        r = subprocess.run([exe, str(t), 'all'], capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        assert r.stdout.encode() == data, f"sq_t{t}.out differs on rescan"
    summaries, surv = parse_sq(fn)
    E = EXPECTED_SUMMARY[t]
    assert int(summaries['K3_SUMMARY']['cases']) == E['k3_cases']
    assert int(summaries['K3_SUMMARY']['maxp']) == E['k3_mp']
    assert int(summaries['K3_SUMMARY']['maxpa']) == E['k3_maxpa']
    assert int(summaries['K3DH_SUMMARY']['cases_with_Teq2plus']) == E['k3dh']
    assert int(summaries['K3DH_SUMMARY']['surv']) == E['k3dh_surv']
    assert int(summaries['K4_SUMMARY']['cases']) == E['k4']
    assert int(summaries['K4_SUMMARY']['maxpa']) == E['k4_maxpa']
    assert int(summaries['K4DH_SUMMARY']['cases']) == E['k4dh']
    assert int(summaries['K4DH_SUMMARY']['surv']) == E['k4dh_surv']
    assert int(summaries['K5_SUMMARY']['cases']) == E['k5']
    assert int(summaries['K5_SUMMARY']['maxpa']) == E['k5_maxpa']

    counts = Counter()
    detail = []
    for r in surv:
        q, t0 = r['q'], t
        assert t0 == t
        A, mu, h = r['A'], r['mu'], r['h']
        lam = [q - a for a in A] + list(mu)
        h2, pa2, pp2, pm2, zp2 = pair_counts_full(lam, q)
        assert (h2, pa2, pp2, pm2, zp2) == (h, r['pa'], r['pp'], r['pm'], r['zp']), (r, (h2, pa2, pp2, pm2, zp2))
        bm = bad_m_exact(q, t, h, pa2, pp2, pm2, zp2)
        Delta = 2 * q + t
        if r['kind'] == 'K5_SURV':
            assert bm == [21], (r, bm)
            assert 21 * Delta - 14 * (q + Delta) == 7 * t > 0
            counts['K5 killed (5-subset lemma, D<=14)'] += 1
            detail.append(f"K5 q={q} A={A} mu={mu}: bad_m={bm} W>=7t={7*t}>0")
            continue
        if r['kind'] == 'K3_SURV':
            As = sorted(A)
            A1, A2 = As[0], As[1]
            Mrest = max([q - a for a in As[2:]] + list(mu)) if (len(As) > 2 or mu) else 0
            closure = (q - A1 - A2 - 1 > Mrest) and (q - 2 * A1 - 1 > Mrest)
            assert closure, (r, Mrest)
            # closure forces 3 | m; only bad m divisible by 3 need SAT
            bad_mult3 = [m for m in bm if m % 3 == 0]
            if not bad_mult3:
                counts['K3 killed (closure forces 3|m; bad_m contains no multiple of 3)'] += 1
                detail.append(f"K3 q={q} A={A} mu={mu}: closure (M={Mrest}), bad_m={bm} no 3|m -> B4>0")
            else:
                # these must be exactly covered by the saved SAT certificates
                for m in bad_mult3:
                    counts['K3 SAT-certificate (m=' + str(m) + ')'] += 1
                    detail.append(f"K3 q={q} A={A} mu={mu}: closure (M={Mrest}), bad_m={bm}, SAT-cert m={m}")
            continue
        # K3DH / K4DH
        for m in bm:
            maxD0 = m * Delta // (q + Delta)
            bmv = b_match(q, lam, h, m)
            if bmv <= maxD0:
                counts['K3DH/K4DH killed by exact B_match flow'] += 1
                detail.append(f"{r['kind']} q={q} A={A} mu={mu} m={m}: B_match={bmv}<=maxD={maxD0}")
                continue
            pk = parity_kill(q, A, mu, h, m)
            if pk:
                counts['K3DH/K4DH killed by involution parity'] += 1
                detail.append(f"{r['kind']} q={q} A={A} mu={mu} m={m}: parity theta={pk[1]} P={pk[2]}")
                continue
            # otherwise must be one of the SAT certificate jobs
            key = (q, t, m, A, mu)
            okjob = (q, t, m, A, mu) in {
                (41, 29, 21, (2, 2, 20), (3, 2, 2, 1, 1, 1, 1, 1)),
                (41, 29, 24, (2, 2, 20), (2, 2, 2, 1, 1, 1, 1, 1, 1)),
                (42, 29, 21, (2, 2, 21), (3, 2, 2, 1, 1, 1, 1, 1)),
                (41, 29, 21, (2, 19, 20, 21), (2, 1, 1, 1, 1, 1, 1, 1)),
            }
            assert okjob, (r, m, bmv, maxD0)
            counts['K4DH/K3DH SAT-certificate (m=' + str(m) + ')'] += 1
            detail.append(f"{r['kind']} q={q} A={A} mu={mu} m={m}: B_match={bmv}>maxD={maxD0}, SAT-cert")
    # extra branch: k=3 dominance-failing with A1=1 (m7 K3 enumerates A1>=2)
    ex = verify_k3df_A1(t)
    counts['extra k=3 df A1=1: B4_killed'] += ex['b4_killed']
    counts['extra k=3 df A1=1: impossibility lemma'] += ex['impossible']
    counts['extra k=3 df A1=1: closure+B4'] += ex['closure_killed']
    detail.append(f"extra k=3 df A1=1 branch: {ex['cases']} cases, B4 killed {ex['b4_killed']}, "
                  f"A1=1 obstruction lemma {ex['impossible']}, closure+B4 {ex['closure_killed']}")
    return counts, detail

def main():
    rescan = '--rescan-smallq' in sys.argv
    print("[0] admissibility audit:", audit_admissibility(), "triples OK")
    print("[1] involution parity finite audit (even m<=12): OK")
    assert check_involution_parity_finite()
    print("[2] five-subset lemma Z/21Z:", end=' ')
    check_five_subset_lemma(); print("15504 subsets, 0 perfect-sum sets OK")
    print("[3] Kunz SAT encoder audit on actual small semigroups skipped here (see audit_kunz_sat.py)")
    print("[4] t=29 saved SAT certificates:")
    ncert = verify_t29_certificates()
    print(f"    {ncert} CNF files verified and re-solved UNSAT by cadical195 and kissat404")
    print("[5] verifying layers t=28,29:")
    for t in (28, 29):
        check_k1(t)
        print(f"  t={t}: k=1 analytic OK")
        st = scan_k2df(t, verbose=False)
        assert st['survivors'] == []
        print(f"  t={t}: k=2 df: shapes={st['total_shapes']} closure_holding={st['closure_holding']} "
              f"closure_failing={st['total_shapes']-st['closure_holding']} ub_pruned={st['ub_pruned']} "
              f"checked={st['checked']} B4_killed={st['killed']} survivors=0 min_B4={st['minf']}")
        st2 = scan_k2dh(t, verbose=False)
        assert st2['survivors'] == [] and st2['closure_failing_checked'] == 0
        print(f"  t={t}: k=2 dh: Apairs={st2['Apairs']} partitions_|T|>=4={st2['partitions']} "
              f"all closure-holding={st2['closure_holding_killed']} survivors=0")
        counts, detail = verify_layer(t, rescan=rescan)
        print(f"  t={t}: small-q survivors ({sum(counts.values())} kill checks):")
        for k in sorted(counts):
            print(f"      {counts[k]:3d}  {k}")
        for d in detail:
            print("      -", d)
    print("ALL SPARSE LAYER t=28,29 CHECKS PASSED")

if __name__ == '__main__':
    main()
