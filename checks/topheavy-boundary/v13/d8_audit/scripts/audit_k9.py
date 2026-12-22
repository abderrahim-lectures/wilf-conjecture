#!/usr/bin/env python3
"""Independent exact audit of the K=9 concentrated depth-4 reduction.

Reads the inherited accepted auxiliary enumeration
.ultramath/smxxp4gfx/m5/work/sols_k9.txt (SHA-256 verified), validates every
SOL line against the exact Theorem C / Macaulay / carry-corrected identities
with an independent implementation, and recomputes from scratch:
  * 941 signatures, 403 forced-both, 538 nonforced;
  * bound A partition (73 killed, 330 survivors);
  * p_max for the 330 survivors (exactly 9 with p_max=1);
  * sharp D3 filter and the exact D3 tables m<=4 (independently brute-forced);
  * 299 surviving signatures / 4163 p4=0 rho-cases, no p4>=1 case;
  * canonical allowed/cases files and comparison byte-for-byte with the
    d5 (smxyij5i2/m5) data files, plus the inherited m5/k9_*_a9 subset.
Also checks the K=9 format/adaptation of search_k on capped cases and runs a
small independent brute-force cross-check of search_k for K=3,4.
Exact Python integer/C++ integer arithmetic only.
"""
import hashlib, json, os, pickle, subprocess, sys, time
from math import comb
from collections import defaultdict, Counter
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
PKG = os.path.dirname(HERE)
BUILD = os.path.join(PKG, 'build')
LOGS = os.path.join(PKG, 'logs')
os.makedirs(BUILD, exist_ok=True); os.makedirs(LOGS, exist_ok=True)

SOLS = os.path.join(ROOT, '.ultramath/smxxp4gfx/m5/work/sols_k9.txt')
SOLS_SHA = '27f3f975ef4834f973133ad142f2f8f664f305797fe75b9a57f2112b28b50631'
D5 = os.path.join(PKG, '..', 'd5', 'data')
M5W = os.path.join(ROOT, '.ultramath/smxy17cya/m5/work')

def sha_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

# ---- independent Macaulay shadow h^{<d>} ----
_mc = {2: [0], 3: [0]}
def macc(h, d):
    if h <= 0:
        return 0
    arr = _mc[d]
    while len(arr) <= h:
        x = len(arr)
        # standard Macaulay expansion of x with respect to d
        parts = []
        rem = x
        kd = 0
        while comb(kd + 1, d) <= rem:
            kd += 1
        dd = d
        while rem > 0 and dd >= 1:
            while kd >= dd and comb(kd, dd) > rem:
                kd -= 1
            if kd < dd:
                break
            rem -= comb(kd, dd)
            parts.append((kd, dd))
            kd -= 1; dd -= 1
        assert rem == 0
        arr.append(sum(comb(k + 1, e + 1) for k, e in parts))
    return arr[h]

def ceil_div(a, b):
    return -((-a) // b)

def d3ub(m, L, D3):
    if L <= 0 or m <= 0:
        return 0
    if m > L:
        m = L
    if m <= 4:
        return D3.get((m, L), {1:1, 2:4, 3:10, 4:20}[m])
    return min(comb(m + 2, 3), L)

def main():
    t0 = time.time()
    print('=== D8 audit: K=9 concentrated depth-4 reduction (independent) ===', flush=True)
    assert sha_file(SOLS) == SOLS_SHA
    print('[1] sols_k9.txt SHA-256 verified', flush=True)

    K = 9
    MAXA = comb(K + 1, 2)        # 45
    R = 3*(K + 1)*K + comb(K + 1, 3)  # 390
    DMAX = comb(K + 1, 3) - 1    # 119
    assert (MAXA, R, DMAX) == (45, 390, 119)
    by = defaultdict(set)
    cnt = Counter(); minW = {}; maxW = {}; minV = {}; maxA2U = {}; allA2Umax = {}
    nsol = 0
    sig_lines = {}
    tparse = time.time()
    with open(SOLS) as f:
        for lineno, line in enumerate(f, 1):
            if line.startswith('SOL '):
                v = list(map(int, line.split()[1:]))
                assert len(v) == 15, lineno
                K0, a, a3, a4, de, U, V, W, o, r, q0, z, q, S2, S3 = v
                assert K0 == K
                assert 0 <= a and a + U <= MAXA
                assert U >= 0 and V >= 0 and W >= 0
                assert 0 <= o <= min(U, V) and r == V - o
                assert V + W <= macc(a + U, 2)
                assert r <= macc(a, 2)
                assert z <= macc(V + W, 3)
                assert q0 <= z and q == z - q0 and q <= W
                assert q0 <= macc(r, 3)
                assert a3 == U + r and a4 == W + q0
                assert S2 == R + (K - 3)*(a + U) - 4*(V + W) and S2 >= 0
                assert S3 == (K + 1)*(a + r) - 4*q0 and S3 >= 0
                assert de == S2 + S3 + 4*o
                assert de == R + (2*K - 2)*a + (K - 3)*a3 - 4*a4
                assert 0 <= de <= DMAX
                sig = (a, a3, a4)
                by[sig].add((a + U, V, W))
                cnt[sig] += 1
                if sig not in minW or W < minW[sig]: minW[sig] = W
                if sig not in maxW or W > maxW[sig]: maxW[sig] = W
                if sig not in minV or V < minV[sig]: minV[sig] = V
                if sig not in maxA2U or a + U > maxA2U[sig]: maxA2U[sig] = a + U
                if sig not in allA2Umax: allA2Umax[sig] = 1
                if a + U != MAXA: allA2Umax[sig] = 0
                nsol += 1
            elif line.startswith('SIG '):
                p = line.split()
                d = dict(x.split('=') for x in p if '=' in x)
                sig = (int(p[2]), int(p[3]), int(p[4]))
                sig_lines[sig] = (int(d['def']), int(d['cnt']), int(d['minW']),
                                  int(d['maxW']), int(d['minV']), int(d['maxA2U']),
                                  int(d['allA2Umax']))
            else:
                # summary header line
                assert line.startswith('K=9 '), line[:100]
    assert nsol == 2655082, nsol
    assert len(by) == 941, len(by)
    assert len(sig_lines) == 941
    for sig, (de_e, cnt_e, minW_e, maxW_e, minV_e, maxA2U_e, all_e) in sig_lines.items():
        a, a3, a4 = sig
        de = R + (2*K - 2)*a + (K - 3)*a3 - 4*a4
        assert de == de_e
        assert cnt[sig] == cnt_e and minW[sig] == minW_e and maxW[sig] == maxW_e
        assert minV[sig] == minV_e and maxA2U[sig] == maxA2U_e and allA2Umax[sig] == all_e
    print(f'[2] validated all {nsol} SOL lines and all 941 SIG summaries '
          f'({time.time()-tparse:.1f}s)', flush=True)

    # pickle cross-check
    old = pickle.load(open(os.path.join(M5W, 'k9_uvw.pkl'), 'rb'))
    assert set(old.keys()) == set(by.keys())
    for k in old:
        assert sorted(old[k]) == sorted(by[k])
    print('[3] m5/work/k9_uvw.pkl matches recomputed distinct (a+U,V,W) sets', flush=True)

    # forced-both and bound A
    forced = sorted(sig for sig in by if all(g == MAXA and V >= 1 for g, V, W in by[sig]))
    nonforced = sorted(sig for sig in by if sig not in set(forced))
    assert len(forced) == 403 and len(nonforced) == 538
    killA = []; bA_surv = []; bA_pmax = {}
    for sig in forced:
        a, a3, a4 = sig
        de = R + (2*K - 2)*a + (K - 3)*a3 - 4*a4
        rmax = DMAX - de
        minWs = min(W for g, V, W in by[sig] if g == MAXA)
        nA = K + 2 - a
        cA = comb(nA, 3) if nA >= 3 else 0
        bA = comb(K + 2, 3) - cA + max(0, rmax - 1)
        if minWs > bA:
            killA.append(sig)
        else:
            bA_surv.append(sig)
            bA_pmax[sig] = rmax // (3*K + 2*a + a3)
    assert len(killA) == 73 and len(bA_surv) == 330
    pmax1 = sorted(s for s in bA_surv if bA_pmax[s] >= 1)
    assert len(pmax1) == 9, pmax1
    assert pmax1 == [(2,44,162),(2,44,163),(2,44,164),(2,44,165),(2,45,164),
                     (2,45,165),(3,43,164),(3,43,165),(3,44,165)]
    print('[4] 403 forced-both; bound A kills 73 -> 330 survivors; '
          '9 have p_max=1', flush=True)

    # independent brute-force verification of exact D3 tables m<=4, L<=60
    cpp = os.path.join(BUILD, 'd3_indep.cpp')
    open(cpp, 'w').write(r'''
#include <bits/stdc++.h>
using namespace std;
int D3(int m, int L){
    if(L<=0 || m<=0) return 0;
    if(m>L) m=L;
    vector<int> Y(m); int best=0;
    function<void(int,int)> rec=[&](int pos,int start){
        if(pos==m){
            static bool seen[400];
            fill(seen,seen+3*L+1,false);
            int cnt=0;
            for(int i=0;i<m;i++) for(int j=i;j<m;j++) for(int k=j;k<m;k++){
                int v=Y[i]+Y[j]+Y[k];
                if(v<L && !seen[v]){ seen[v]=true; cnt++; }
            }
            if(cnt>best) best=cnt;
            return;
        }
        for(int v=start; v<=L-(m-pos); v++){ Y[pos]=v; rec(pos+1,v+1); }
    };
    rec(0,0);
    return best;
}
int main(){
    for(int m=1;m<=4;m++) for(int L=0;L<=60;L++) cout<<m<<" "<<L<<" "<<D3(m,L)<<"\n";
    return 0;
}
''')
    d3bin = os.path.join(BUILD, 'd3_indep')
    r = subprocess.run(['g++','-O3','-march=native','-o',d3bin,cpp], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    r = subprocess.run([d3bin], capture_output=True, text=True, timeout=120)
    assert r.returncode == 0, r.stderr
    D3 = {}
    for line in r.stdout.splitlines():
        m, L, v = map(int, line.split())
        D3[(m, L)] = v
    # compare with saved inherited tables (L=1..60; L=0 is trivial)
    ntab = 0
    for m in range(1, 5):
        path = os.path.join(ROOT, f'.ultramath/smxxp4gfx/m5/work/d3_m{m}_60.txt')
        for line in open(path):
            mm, L, v = map(int, line.split())
            if mm == m and 1 <= L <= 60:
                assert D3[(m, L)] == v, (m, L, D3[(m, L)], v)
                ntab += 1
    assert ntab == 4*60, ntab
    print(f'[5] exact D3 tables m<=4,L<=60 match independent brute force ({ntab} entries)', flush=True)

    # sharp D3 filter
    surv_sig = []; cases0 = []; allowed = {}
    for sig in sorted(bA_surv):
        a, a3, a4 = sig
        de = R + (2*K - 2)*a + (K - 3)*a3 - 4*a4
        rmax = DMAX - de
        m0 = K + 1 + a + a3 + a4   # p4=0
        mup = max(0, K - a)
        Cm = comb(mup + 2, 3)
        anyfeas = False
        for rho in range(rmax + 1):
            tau = m0 - rho; T = 2*tau + rho
            b0 = (2*tau)//3 + 1
            L = T - 3*b0
            dd = d3ub(mup, max(0, L), D3)
            tuples = []
            for g, V, W in sorted(by[sig]):
                if g != MAXA or V < 1:
                    continue
                if W <= comb(K + 2, 3) - Cm - V + dd:
                    tuples.append((g - a, V, W))
            if tuples:
                anyfeas = True
                cases0.append((a, a3, a4, de, rho, 0))
                allowed[(sig, rho, 0)] = tuples
        if anyfeas:
            surv_sig.append(sig)
    assert len(surv_sig) == 299, len(surv_sig)
    assert len(bA_surv) - len(surv_sig) == 31
    assert len(cases0) == 4163, len(cases0)
    cases = list(cases0)
    # p4>=1 cases for p_max=1 signatures
    cases1 = []
    for sig in pmax1:
        a, a3, a4 = sig
        de = R + (2*K - 2)*a + (K - 3)*a3 - 4*a4
        rmax = DMAX - de
        Lm4 = 3*K + 2*a + a3
        for p4 in range(1, bA_pmax[sig] + 1):
            m0 = K + 1 + a + a3 + a4 + p4
            mup = max(0, K - a); Cm = comb(mup + 2, 3)
            for rho in range(0, rmax - p4*Lm4 + 1):
                tau = m0 - rho; T = 2*tau + rho
                b0 = (2*tau)//3 + 1
                L = T - 3*b0
                dd = d3ub(mup, max(0, L), D3)
                tuples = []
                for g, V, W in sorted(by[sig]):
                    if g != MAXA or V < 1:
                        continue
                    if W <= comb(K + 2, 3) - Cm - V + dd:
                        tuples.append((g - a, V, W))
                if tuples:
                    cases1.append((a, a3, a4, de, rho, p4))
                    allowed[(sig, rho, p4)] = tuples
    assert len(cases1) == 0
    print('[6] sharp D3 kills 31 -> 299 signatures / 4163 p4=0 rho-cases; '
          'p4>=1 adds 0 cases', flush=True)

    # canonical files and byte-for-byte comparison with d5 data
    def lines_join(lines):
        return ''.join(lines)
    # signatures all
    txt = lines_join(f'{a} {a3} {a4} {R + (2*K-2)*a + (K-3)*a3 - 4*a4}\n'
                     for a, a3, a4 in sorted(by))
    assert txt == open(os.path.join(D5, 'k9_signatures_all941.txt')).read()
    txt_forced = lines_join(f'{a} {a3} {a4} {R + (2*K-2)*a + (K-3)*a3 - 4*a4}\n'
                            for a, a3, a4 in forced)
    assert txt_forced == open(os.path.join(D5, 'k9_forced403.txt')).read()
    txt_bA = lines_join(f'{a} {a3} {a4} {R + (2*K-2)*a + (K-3)*a3 - 4*a4} {bA_pmax[(a,a3,a4)]}\n'
                        for a, a3, a4 in sorted(bA_surv))
    assert txt_bA == open(os.path.join(D5, 'k9_boundA_survivors330.txt')).read()
    txt_surv = lines_join(f'{a} {a3} {a4} {R + (2*K-2)*a + (K-3)*a3 - 4*a4} {bA_pmax[(a,a3,a4)]}\n'
                          for a, a3, a4 in sorted(surv_sig))
    assert txt_surv == open(os.path.join(D5, 'k9_search_survivors299.txt')).read()
    allow_lines = []
    for (sig, rho, p4), tuples in sorted(allowed.items()):
        a, a3, a4 = sig
        for U, V, W in tuples:
            allow_lines.append(f'{a} {a3} {a4} {rho} {p4} forced {U} {V} {W}\n')
    txt_allow = lines_join(allow_lines)
    assert txt_allow == open(os.path.join(D5, 'k9_allowed_full.txt')).read()
    cases_sorted = sorted(cases, key=lambda c: (c[0], c[1], c[2], c[3], c[4], c[5]))
    case_lines = []
    for a, a3, a4, de, rho, p4 in cases_sorted:
        sig = (a, a3, a4)
        assert all(g == MAXA and V >= 1 for g, V, W in by[sig])
        n = len(allowed[(sig, rho, p4)])
        case_lines.append(f'forced {a} {a3} {a4} {de} {rho} {p4} {n}\n')
    txt_cases = lines_join(case_lines)
    assert txt_cases == open(os.path.join(D5, 'k9_cases_full.txt')).read()
    print('[7] all six canonical d5 data files reproduced byte-for-byte', flush=True)
    for fn in ('k9_signatures_all941.txt','k9_forced403.txt','k9_boundA_survivors330.txt',
               'k9_search_survivors299.txt','k9_allowed_full.txt','k9_cases_full.txt'):
        print(f'    D5 {fn} sha256={sha_file(os.path.join(D5, fn))}', flush=True)

    # inherited a9 subset (alpha2 >= 9)
    a9_allow = open(os.path.join(M5W, 'k9_allowed_a9.txt')).read()
    a9_cases = open(os.path.join(M5W, 'k9_cases_a9.txt')).read()
    assert lines_join(l for l in allow_lines if int(l.split()[0]) >= 9) == a9_allow
    assert lines_join(l for l in case_lines if int(l.split()[1]) >= 9) == a9_cases
    print('[8] inherited m5 k9_allowed_a9.txt / k9_cases_a9.txt = exact alpha2>=9 subset', flush=True)

    # ---- search_k K=9 format/adaptation checks ----
    search_k = os.path.join(BUILD, 'search_k')
    if not os.path.exists(search_k):
        r = subprocess.run(['g++','-O3','-march=native','-std=c++17','-o',search_k,
                            os.path.join(ROOT, '.ultramath/smxy17cya/m5/work/search_k.cpp')],
                           capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
    existing = os.path.join(ROOT, '.ultramath/smxy17cya/m5/work/search_k')
    # bounds sanity for K=9
    max_m = max(10 + a + a3 + a4 for a, a3, a4, de, rho, p4 in cases)
    assert max_m == 235 and max_m < 500
    assert comb(K + 2, 3) == 165 <= 200  # s3/ts buffer capacity
    assert comb(K + 1, 2) == 45 <= 64
    # run first two K=9 cases with a node cap, fresh vs existing binary
    def run_capped(binpath, case, allowfile, cap):
        cat, a, a3, a4, de, rho, p4, n = case.split()
        a = int(a); a3 = int(a3); a4 = int(a4); de = int(de); rho = int(rho); p4 = int(p4)
        assert cat == 'forced' and p4 == 0
        args = [binpath, '9', str(a), str(a3), str(a4), str(de), str(rho), str(rho),
                str(p4), '1', '0', str(cap), allowfile]
        r = subprocess.run(args, capture_output=True, text=True, timeout=60)
        assert r.returncode == 0, (args, r.stderr[-500:])
        assert 'NO_ALLOWED' not in r.stdout
        tot = [l for l in r.stdout.splitlines() if l.startswith('TOTAL')]
        assert len(tot) == 1, r.stdout[-500:]
        return tot[0], r.stdout
    allowpath = os.path.join(D5, 'k9_allowed_full.txt')
    case_lines_saved = [l for l in open(os.path.join(D5, 'k9_cases_full.txt')) if l.strip()]
    for idx in (0, 100, 1000):
        t_fresh, out_fresh = run_capped(search_k, case_lines_saved[idx], allowpath, 50000)
        t_old, _ = run_capped(existing, case_lines_saved[idx], allowpath, 50000)
        import re
        norm = lambda s: re.sub(r'time=[0-9.]+', 'time=X', s)
        assert norm(t_fresh) == norm(t_old), (t_fresh, t_old)
        assert 'CAPPED' in t_fresh
    # empty allowed file must trigger NO_ALLOWED (format parse guard)
    empty = os.path.join(BUILD, 'empty_allowed.txt'); open(empty, 'w').close()
    cat, a, a3, a4, de, rho, p4, n = case_lines_saved[0].split()
    r = subprocess.run([search_k, '9', a, a3, a4, de, rho, rho, p4, '1', '0', '100',
                        empty], capture_output=True, text=True)
    assert 'NO_ALLOWED' in r.stdout and r.returncode == 2
    print('[9] search_k accepts K=9 cases/allowed format (3 capped cases fresh==existing, '
          f'max m={max_m}<500, buffers fit)', flush=True)

    # ---- independent brute-force cross-check of search_k for K=3,4 ----
    # direct concentrated depth-4 semigroup evaluation from definitions
    def eval_concentrated(m, rho, Delta):
        Kd = len(Delta)
        c = 4*m - rho
        # Apéry set of S = <m, m+Delta> U [c,inf)
        INF = 10**18
        w = [INF]*m; w[0] = 0
        import heapq
        gens = [m + d for d in Delta]
        h = [(0, 0)]
        while h:
            val, r = heapq.heappop(h)
            if val != w[r]: continue
            for g in gens:
                nr = (r + g) % m; nv = val + g
                if nv < w[nr] and nv < c + m:
                    w[nr] = nv; heapq.heappush(h, (nv, nr))
        for r in range(m):
            tail = c + ((r - c) % m)
            if tail < w[r]: w[r] = tail
        # the formal conductor c=4m-rho must be the actual conductor
        c_actual = max(w) - m + 1
        if c_actual != c:
            return None
        # levels of Apéry elements
        def lev(x): return (x + rho)//m
        # primitives are Apéry elements not sum of two positive S elements:
        # x in Ap is primitive iff no a in [m, x-m] with a in S and x-a in S
        # equivalently x - m not in S? Careful: x decomposable iff exists a,b>0 S with a+b=x.
        def inS(x):
            return x >= 0 and w[x % m] <= x
        prim = []
        for x in w:
            if x == 0: continue
            isp = True
            for aa in range(m, x - m + 1):
                if inS(aa) and inS(x - aa):
                    isp = False; break
            if isp: prim.append(x)
        al = [0]*5; pl = [0]*5
        for x in w:
            if x == 0: continue
            j = lev(x)
            if 1 <= j <= 4: al[j] += 1
        for x in prim:
            j = lev(x)
            if 1 <= j <= 4: pl[j] += 1
        p4 = pl[4]
        # for concentrated: alpha1=K? Check; alpha2=al[2], alpha3=al[3], alpha4=al[4]-p4? Wait alpha4 in depth-4 concentrated definition:
        # X_q\P = alpha4; al[4] counts all X∩I4 including P4? In standard defs alpha_q=|X_q\P|, while level count = alpha_q+p_q=al[4].
        a2 = al[2]; a3 = al[3]; a4 = al[4] - p4
        return a2, a3, a4, p4

    def brute_counts(Kb, m, rho):
        tau = m - rho
        if tau - 1 < Kb: return {}
        from itertools import combinations
        out = Counter()
        for Delta in combinations(range(1, tau), Kb):
            ev = eval_concentrated(m, rho, Delta)
            if ev is None: continue
            a2, a3, a4, p4 = ev
            if p4 != 0: continue
            out[(a2, a3, a4)] += 1
        return out
    ncase = 0
    for Kb in (3, 4):
        for m in range(Kb + 3, 11 if Kb == 4 else 12):
            for rho in range(0, min(m - 2, 4) + 1):
                tau = m - rho
                if tau - 1 < Kb: continue
                br = brute_counts(Kb, m, rho)
                for (a2, a3, a4), count in br.items():
                    de = (3*(Kb+1)*Kb + comb(Kb+1,3)) + (2*Kb-2)*a2 + (Kb-3)*a3 - 4*a4
                    # def arg is unused except output; direct W<0? search_k tests exact signature only
                    args = [search_k, str(Kb), str(a2), str(a3), str(a4), str(de),
                            str(rho), str(rho), '0', '0', '999']
                    r = subprocess.run(args, capture_output=True, text=True, timeout=120)
                    assert r.returncode == 0, (args, r.stderr[-500:])
                    tot = [l for l in r.stdout.splitlines() if l.startswith('TOTAL')][0]
                    found = int(tot.split('found=')[1].split()[0])
                    assert found == count, (Kb, m, rho, (a2,a3,a4), found, count)
                    ncase += 1
    print(f'[10] search_k brute-force cross-check: {ncase} K=3,4 signature cases '
          f'exact found counts', flush=True)

    print(f'D8_K9_AUDIT_PASSED time={time.time()-t0:.1f}s', flush=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())
