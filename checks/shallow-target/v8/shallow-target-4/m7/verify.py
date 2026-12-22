#!/usr/bin/env python3
# Exact verifier for the h<=3 slice of target (T) and the sharp rho=0 families.
# All arithmetic is exact integer / Fraction; no floating point is used in any assertion.
import json, os, sys, subprocess, itertools, math
from fractions import Fraction
from math import lcm

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = {}
ASSERTS = []

def assert_true(cond, msg):
    if not cond:
        raise AssertionError(msg)
    ASSERTS.append(msg)

# ----------------------------------------------------------------------------
# Exact Kunz / Apery / profile routines
# ----------------------------------------------------------------------------

def kunz_inequalities_ok(m, k):
    # k: list length m+1, k[1..m-1] >=1
    for i in range(1, m):
        for j in range(i, m):
            if i + j < m:
                if k[i] + k[j] < k[i + j]:
                    return False
            elif i + j > m:
                if k[i] + k[j] + 1 < k[i + j - m]:
                    return False
    return True

def direct_invariants(m, k):
    """Compute all invariants from the Apéry set defined by Kunz coordinates k."""
    w = [0] * m
    for r in range(1, m):
        w[r] = r + m * k[r]
    Wmax = max(w[1:])
    c = Wmax - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    ell = 0
    for r in range(m):
        base = w[r]
        if base < c:
            ell += (c - 1 - base) // m + 1
    wpos = {w[r]: r for r in range(1, m)}
    dec = set()
    for i in range(1, m):
        for j in range(i, m):
            s = w[i] + w[j]
            if s in wpos:
                dec.add(wpos[s])
    prim = [m] + [w[r] for r in range(1, m) if r not in dec]
    e = len(prim)
    s = m - e
    P_in_L = [x for x in prim if x < c]
    n = len(P_in_L)
    pq = len([x for x in prim if x >= c])
    Delta = ell - q
    W0 = n * ell - q * (m - pq) + rho
    W = e * ell - c
    return dict(m=m, k=k[1:], w=w[1:], c=c, q=q, rho=rho, ell=ell, e=e, s=s,
                n=n, pq=pq, Delta=Delta, W0=W0, W=W, target=W0 + pq,
                dec=sorted(dec), prim=prim)

def b_of(m, q, rho, r):
    return q if r <= m - 1 - rho else q - 1

def kappa_floor(i, j, m, rho):
    ui = (i + rho) % m
    uj = (j + rho) % m
    num = ui + uj - rho
    return num // m if num >= 0 else -((-num + m - 1) // m)

def kappa_wrap(i, j, m, rho):
    r0 = m - 1 - rho
    wi = i > r0
    wj = j > r0
    if not wi and not wj:
        return 1 if i + j >= m - rho else 0
    if wi != wj:
        return 0
    return -1 if i + j < 2 * m - rho else 0

def profile_eval(m, q, rho, dmap):
    """Exact profile evaluation for h<=3 (works for any H); returns T, alpha and delivered data."""
    H = sorted(dmap)
    h = len(H)
    b = {r: b_of(m, q, rho, r) for r in range(1, m)}
    k = {r: b[r] - dmap.get(r, 0) for r in range(1, m)}
    Tset = set()
    Qset = set()
    pair_records = []
    for idx, i in enumerate(H):
        for j in H[idx:]:
            r = (i + j) % m
            if r == 0:
                continue
            kap = kappa_floor(i, j, m, rho)
            dr = dmap.get(r, 0)
            active = (dmap[i] + dmap[j] - dr == q + kap)
            pair_records.append((i, j, r, kap, active))
            if active:
                if r in dmap:
                    Tset.add(r)
                else:
                    Qset.add(r)
    T = len(Tset)
    alpha = len(Qset)
    Delta = sum(dmap.values())
    n = 1 + h - T
    s = T + alpha
    pq = (m - 1 - h) - alpha
    target = n * Delta - q * s + rho + pq
    return dict(T=T, alpha=alpha, Delta=Delta, h=h, n=n, s=s, pq=pq,
                target=target, pair_records=pair_records,
                k=[k[r] for r in range(1, m)])

# ----------------------------------------------------------------------------
# 1. Structural checks on a small exact Kunz box
# ----------------------------------------------------------------------------
def structural_box_check():
    counts = dict(vectors=0, kunz_valid=0, pair_evals=0, kappa_table_checks=0,
                  strict_parent_witnesses=0)
    for m in range(2, 9):
        for kt in itertools.product(range(1, 5), repeat=m - 1):
            counts['vectors'] += 1
            k = [0] + list(kt)
            if not kunz_inequalities_ok(m, k):
                continue
            counts['kunz_valid'] += 1
            inv = direct_invariants(m, k)
            q, rho = inv['q'], inv['rho']
            if q < 2:
                counts['q_lt_2_skipped'] = counts.get('q_lt_2_skipped', 0) + 1
                continue
            # consistency: max k = q and r0 not in H automatically follows from direct invariants
            b = {r: b_of(m, q, rho, r) for r in range(1, m)}
            dmap = {}
            ok_nonneg = True
            for r in range(1, m):
                dr = b[r] - k[r]
                if dr < 0:
                    ok_nonneg = False
                    break
                if dr > 0:
                    dmap[r] = dr
            if not ok_nonneg:
                raise AssertionError(('negative deficit', m, k, q, rho))
            ev = profile_eval(m, q, rho, dmap)
            # exact identities
            assert ev['Delta'] == inv['Delta'], ('Delta', m, k)
            assert ev['T'] == len([r for r in inv['dec'] if r in dmap]), ('T', m, k, ev, inv)
            assert ev['alpha'] == len([r for r in inv['dec'] if r not in dmap]), ('alpha', m, k, ev, inv)
            assert ev['n'] == inv['n'] and ev['s'] == inv['s'] and ev['pq'] == inv['pq'], ('ns',m,k)
            assert ev['target'] == inv['target'], ('target', m, k)
            assert inv['W'] == inv['W0'] + inv['pq'] * inv['Delta']
            assert inv['W'] == inv['e'] * inv['Delta'] - inv['q'] * inv['s'] + inv['rho']
            # check pair criterion directly against Apery values, and kappa table vs floor
            w = inv['w']  # w[r-1]=w_r
            wpos = {w[r-1]: r for r in range(1, m)}
            for i in dmap:
                for j in dmap:
                    if j < i: continue
                    r = (i + j) % m
                    k1 = kappa_floor(i, j, m, rho)
                    k2 = kappa_wrap(i, j, m, rho)
                    assert k1 == k2, ('kappa mismatch', m, q, rho, i, j, k1, k2)
                    counts['kappa_table_checks'] += 1
                    if r == 0:
                        active_direct = False
                        active_formula = False
                    else:
                        active_direct = (w[i-1] + w[j-1] == w[r-1])
                        active_formula = (dmap[i] + dmap[j] - dmap.get(r, 0) == q + k1)
                    assert active_direct == active_formula, ('pair criterion', m, k, i, j)
                    counts['pair_evals'] += 1
                    if active_formula:
                        counts['strict_parent_witnesses'] += 1
                        assert dmap[i] >= dmap.get(r, 0) + 1 and dmap[j] >= dmap.get(r, 0) + 1
    return counts

# ----------------------------------------------------------------------------
# 2. Finite checks for T=0, alpha=6 (w=0,q even equality; w=3,q odd rho bound)
# ----------------------------------------------------------------------------
def T0_alpha6_finite_checks():
    out = {}
    # (a) w=0, q even, equality would force rho=pq=0, m=10, all kappa=0:
    #     every pair i<=j in H has i+j<=r0=9, hence H subset {1,2,3,4}.
    rows = []
    m = 10
    for H in itertools.combinations(range(1, 5), 3):
        Hset = set(H)
        sums = [(i + j) % m for idx, i in enumerate(H) for j in H[idx:]]
        distinct = len(set(sums)) == 6
        nonzero = all(s != 0 for s in sums)
        outside = all(s not in Hset for s in sums)
        rows.append(dict(H=list(H), sums=sums, distinct=distinct,
                         nonzero=nonzero, outside=outside,
                         feasible=(distinct and nonzero and outside)))
    assert_true(len(rows) == 4 and not any(r['feasible'] for r in rows),
                'T=0 alpha=6 w=0 q-even equality impossible (4 H-subsets checked)')
    out['w0_eq_H_subsets'] = rows
    # (b) w=3, q odd: U subset {0,...,rho-1}, |U|=3, all six pair sums distinct and < rho.
    checked = []
    for rho in range(3, 7):
        bad_examples = []
        total = 0
        for U in itertools.combinations(range(rho), 3):
            total += 1
            sums = [2 * U[0], U[0] + U[1], 2 * U[1], U[0] + U[2], 2 * U[2], U[1] + U[2]]
            if len(set(sums)) == 6 and max(sums) < rho:
                bad_examples.append(list(U))
        assert_true(not bad_examples, ('T0a6 rho lower bound', rho))
        checked.append(dict(rho=rho, subsets=total, examples=bad_examples))
    # rho=7 example exists: U=(0,1,3) gives sums 0,1,3,2,6,4 distinct and max 6 < 7
    U = (0, 1, 3)
    sums = [2 * U[0], U[0] + U[1], 2 * U[1], U[0] + U[2], 2 * U[2], U[1] + U[2]]
    assert_true(len(set(sums)) == 6 and max(sums) < 7, 'rho=7 sharpness for U')
    out['w3_qodd_rho_bound'] = dict(checked_rho=[3, 4, 5, 6], rows=checked,
                                     rho7_example_U=list(U), rho7_sums=sums)
    return out

# ----------------------------------------------------------------------------
# 3. Exact rational linear-system enumeration used for T=0,alpha=5 and T=1
# ----------------------------------------------------------------------------
PAIRS = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]

def rref(eqs):
    rows = len(eqs)
    M = [[Fraction(x) for x in c] + [Fraction(rhs)] for c, rhs in eqs]
    r = 0
    piv = []
    for col in range(4):
        p = None
        for rr in range(r, rows):
            if M[rr][col] != 0:
                p = rr
                break
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        val = M[r][col]
        M[r] = [x / val for x in M[r]]
        for rr in range(rows):
            if rr != r and M[rr][col] != 0:
                f = M[rr][col]
                M[rr] = [a - f * b for a, b in zip(M[rr], M[r])]
        piv.append(col)
        r += 1
        if r == rows:
            break
    for rr in range(rows):
        if all(M[rr][c] == 0 for c in range(4)) and M[rr][4] != 0:
            return None
    free = [c for c in range(4) if c not in piv]
    part = [Fraction(0)] * 4
    for idx, col in enumerate(piv):
        part[col] = M[idx][4]
    basis = []
    for f in free:
        vec = [Fraction(0)] * 4
        vec[f] = Fraction(1)
        for idx, col in enumerate(piv):
            vec[col] = -M[idx][f]
        basis.append(vec)
    return part, basis

def ceil_f(x):
    return -((-x.numerator) // x.denominator)

def floor_f(x):
    return x.numerator // x.denominator

def integer_solutions(part, basis, B_const, B_dir, limit_check=2000000):
    """Enumerate all integer (q,d0,d1,d2), q>=4,d>=1, with B(t)=B_const+B_dir*t<=0.
       Returns (list, unbounded_flag, underdetermined_flag)."""
    if len(basis) > 1:
        return [], False, True
    if len(basis) == 0:
        sols = []
        if all(v.denominator == 1 for v in part):
            ds = [int(part[i]) for i in range(3)]
            q = int(part[3])
            if q >= 4 and all(d >= 1 for d in ds) and B_const <= 0:
                sols.append((int(B_const), q, ds))
        return sols, False, False
    b = basis[0]
    lo = None
    hi = None
    feasible = True
    def update(coef, const):  # coef*t + const >= 0
        nonlocal lo, hi, feasible
        if coef == 0:
            if const < 0:
                feasible = False
            return
        bound = Fraction(-const, coef)
        if coef > 0:
            lo = bound if lo is None or bound > lo else lo
        else:
            hi = bound if hi is None or bound < hi else hi
    update(b[3], part[3] - 4)
    for i in range(3):
        update(b[i], part[i] - 1)
    update(-B_dir, -B_const)
    if not feasible:
        return [], False, False
    if lo is not None and hi is not None and lo > hi:
        return [], False, False
    idx = None
    for cand in [3, 0, 1, 2]:
        if b[cand] != 0:
            idx = cand
            break
    vals = []
    for tt in [lo, hi]:
        if tt is not None:
            vals.append(part[idx] + b[idx] * tt)
    if vals:
        xlo = min(vals)
        xhi = max(vals)
    else:
        xlo = None
        xhi = None
    minx = 4 if idx == 3 else 1
    if xlo is None or xlo < minx:
        xlo = Fraction(minx)
    if xhi is None:
        return None, True, False
    xmin = max(minx, ceil_f(xlo))
    xmax = floor_f(xhi)
    if xmax - xmin > limit_check:
        return None, True, False
    out = []
    for xint in range(xmin, xmax + 1):
        t = (Fraction(xint) - part[idx]) / b[idx]
        if lo is not None and t < lo:
            continue
        if hi is not None and t > hi:
            continue
        vals = [part[i] + t * b[i] for i in range(4)]
        if all(v.denominator == 1 for v in vals) and vals[3] >= 4 and all(vals[i] >= 1 for i in range(3)):
            B = B_const + B_dir * t
            if B.denominator != 1:
                raise AssertionError('non-integer B')
            B = int(B)
            if B <= 0:
                out.append((B, int(vals[3]), [int(vals[i]) for i in range(3)]))
    return out, False, False

def T0_alpha5_patterns():
    negs = []
    total = 0
    under = 0
    unterm = 0
    for missing in PAIRS:
        active = [p for p in PAIRS if p != missing]
        for kappas in itertools.product([-1, 0, 1], repeat=5):
            eqs = []
            for (i, j), kap in zip(active, kappas):
                c = [0, 0, 0, 0]
                c[i] += 1
                c[j] += 1
                c[3] -= 1
                eqs.append((c, kap))
            res = rref(eqs)
            if res is None:
                continue
            total += 1
            part, basis = res
            if len(basis) > 1:
                under += 1
                continue
            cvec = [0, 0, 0, 0]
            if missing[0] == missing[1]:
                cvec[missing[0]] = 2
            else:
                cvec[missing[0]] += 1
                cvec[missing[1]] += 1
            K = sum(kappas)
            B0 = sum(cvec[i] * part[i] for i in range(3)) + K
            if len(basis) == 0:
                Bdir = Fraction(0)
            else:
                b = basis[0]
                Bdir = sum(cvec[i] * b[i] for i in range(3))
            sols, unb, und = integer_solutions(part, basis, B0, Bdir)
            if unb:
                unterm += 1
                continue
            if und:
                under += 1
                continue
            for B, q, ds in sols:
                negs.append(dict(B=B, q=q, ds=ds, missing=list(missing), kappas=list(kappas)))
    assert_true(under == 0 and unterm == 0, 'T0a5 pattern enumeration complete/no unbounded')
    assert_true(len(negs) == 9, 'T0a5 exactly 9 low rows')
    for r in negs:
        if r['B'] < -1:
            raise AssertionError('T0a5 B<-1')
    six_minus1 = [r for r in negs if r['B'] == -1]
    zero_rows = [r for r in negs if r['B'] == 0]
    assert_true(len(six_minus1) == 6 and all(all(k == -1 for k in r['kappas']) and r['q'] == 5 and r['ds'] == [2, 2, 2] for r in six_minus1),
                'T0a5 B=-1 rows all kappa=-1 q=5 d=(2,2,2)')
    assert_true(len(zero_rows) == 3 and all(any(k == -1 for k in r['kappas']) for r in zero_rows),
                'T0a5 B=0 rows contain a kappa=-1')
    return dict(total_consistent=total, underdetermined=under, unbounded=unterm,
                rows=sorted(negs, key=lambda r: (r['B'], r['missing'], r['kappas'])))

def T1_pattern_bounds():
    out = {}
    expected_maxm = {3: 9, 4: 13, 5: 21}
    for alpha in (3, 4, 5):
        size = alpha + 1
        negs = []
        total = 0
        under = 0
        unterm = 0
        for active in itertools.combinations(PAIRS, size):
            for hp in range(size):
                for hk in range(3):
                    for kappas in itertools.product([-1, 0, 1], repeat=size):
                        eqs = []
                        for idx, ((i, j), kap) in enumerate(zip(active, kappas)):
                            c = [0, 0, 0, 0]
                            c[i] += 1
                            c[j] += 1
                            c[3] -= 1
                            if idx == hp:
                                c[hk] -= 1
                            eqs.append((c, kap))
                        res = rref(eqs)
                        if res is None:
                            continue
                        total += 1
                        part, basis = res
                        if len(basis) > 1:
                            under += 1
                            continue
                        B0 = 3 * (part[0] + part[1] + part[2]) - (1 + alpha) * part[3]
                        if len(basis) == 0:
                            Bdir = Fraction(0)
                        else:
                            b = basis[0]
                            Bdir = 3 * (b[0] + b[1] + b[2]) - (1 + alpha) * b[3]
                        sols, unb, und = integer_solutions(part, basis, B0, Bdir)
                        if unb:
                            unterm += 1
                            continue
                        if und:
                            under += 1
                            continue
                        for B, q, ds in sols:
                            i, j = active[hp]
                            if not (ds[i] >= ds[hk] + 1 and ds[j] >= ds[hk] + 1):
                                continue
                            negs.append(dict(B=B, q=q, ds=ds, active=[list(p) for p in active],
                                             Hpair=list(active[hp]), hk=hk,
                                             kappas=list(kappas)))
        assert_true(under == 0 and unterm == 0, ('T1 pattern completeness', alpha))
        if negs:
            maxq = max(r['q'] for r in negs)
            maxd = max(max(r['ds']) for r in negs)
            minB = min(r['B'] for r in negs)
            maxm = max(4 + alpha - r['B'] for r in negs)
            assert_true(maxq <= 9 and maxd <= 6 and maxm <= expected_maxm[alpha],
                        ('T1 bounds', alpha, maxq, maxd, maxm))
        else:
            maxq = maxd = 0
            minB = None
            maxm = 0
        out[str(alpha)] = dict(consistent_patterns=total, underdetermined=under,
                               unbounded=unterm, negative_rows=len(negs),
                               minB=minB, maxq=maxq, maxd=maxd, maxm_bound=maxm,
                               rows=sorted(negs, key=lambda r: (r['B'], r['q'], r['ds'])))
    return out

# ----------------------------------------------------------------------------
# 4. Exact C++ finite box check for T=1, alpha>=3
# ----------------------------------------------------------------------------
H3_BOX_SOURCE = r'''// Exact finite box check for the h=3 profile theorem.
// Enumerates m<=MAXM, 0<=rho<=m-2, 4<=q<=MAXQ, H={a<b<c}, and all deficits
// 1<=d_r<=b_r-1.  Uses the exact profile criterion (proved in report.md)
// w_{i+j mod m}=w_i+w_j  <=>  d_i+d_j-d_{target}=q+floor((u_i+u_j-rho)/m).
// All arithmetic is exact integer arithmetic; no floating point is used.
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  int MAXM=argc>1?atoi(argv[1]):21;
  int MAXQ=argc>2?atoi(argv[2]):9;
  long long profiles=0, cand_le0=0, valid_le0=0, valid_region_viol=0;
  long long total_valid_checked=0;
  long long minF=LLONG_MAX; int minT=-1,minAlpha=-1,minm=-1,minq=-1,minrho=-1;
  vector<array<int,12>> examples;
  for(int m=4;m<=MAXM;m++) for(int rho=0;rho<=m-2;rho++){
    int r0=m-1-rho;
    for(int q=4;q<=MAXQ;q++){
      for(int a=1;a<m;a++) for(int b=a+1;b<m;b++) for(int c=b+1;c<m;c++){
        int H[3]={a,b,c};
        int br[3],u[3];
        for(int t=0;t<3;t++){ br[t]=(H[t]<=r0? q:q-1); u[t]=(H[t]+rho)%m; }
        int dmax[3]; bool skip=false;
        for(int t=0;t<3;t++){ dmax[t]=br[t]-1; if(dmax[t]<1) skip=true; }
        if(skip) continue;
        int kap[3][3],tr[3][3],tgtidx[3][3];
        for(int i=0;i<3;i++)for(int j=0;j<3;j++){
          int num=u[i]+u[j]-rho;
          kap[i][j]= num>=0? num/m : -((-num+m-1)/m);
          int r=(H[i]+H[j])%m; tr[i][j]=r; tgtidx[i][j]=-1;
          for(int t=0;t<3;t++) if(H[t]==r) tgtidx[i][j]=t;
        }
        for(int x=1;x<=dmax[0];x++)for(int y=1;y<=dmax[1];y++)for(int z=1;z<=dmax[2];z++){
          int d[3]={x,y,z};
          bool Tset[3]={false,false,false}; int Qmask=0;
          for(int i=0;i<3;i++)for(int j=i;j<3;j++){
            int r=tr[i][j]; if(r==0) continue;
            int ti=tgtidx[i][j]; int dr=(ti>=0? d[ti]:0);
            if(d[i]+d[j]-dr == q+kap[i][j]){
              if(ti>=0) Tset[ti]=true; else Qmask |= (1<<r);
            }
          }
          int T=(int)Tset[0]+Tset[1]+Tset[2];
          int alpha=__builtin_popcount(Qmask);
          int Delta=x+y+z; int n=4-T; int s=T+alpha; int pq=(m-4)-alpha;
          long long F=(long long)n*Delta - (long long)q*s + rho + pq;
          profiles++;
          bool in_region = (T<=1 && alpha>=3 && pq>=0);
          bool need_check = (F<=0) || (in_region && F<=20);
          if(!need_check) continue;
          // Exact Kunz validity test for the represented semigroup:
          // rho is consistent iff r0 not in H; k_r=b_r-d_r must be >=1 and satisfy Kunz inequalities.
          bool ok = (r0!=H[0] && r0!=H[1] && r0!=H[2]);
          int k[64],dres[64]; for(int r=0;r<m;r++){dres[r]=0;k[r]=0;}
          for(int t=0;t<3;t++) dres[H[t]]=d[t];
          for(int r=1;r<m&&ok;r++){ int bb=(r<=r0?q:q-1); k[r]=bb-dres[r]; if(k[r]<1) ok=false; }
          for(int i=1;i<m&&ok;i++) for(int j=i;j<m;j++){
            if(i+j<m){ if(k[i]+k[j]<k[i+j]) ok=false; }
            else if(i+j>m){ if(k[i]+k[j]+1<k[i+j-m]) ok=false; }
          }
          if(!ok) continue;
          total_valid_checked++;
          if(F<=0){
            cand_le0++;
            if(in_region) valid_region_viol++;
            valid_le0++;
            if(examples.size()<20) examples.push_back({m,q,rho,H[0],H[1],H[2],x,y,z,(int)F,T,alpha});
          }
          if(in_region && F<minF){
            minF=F; minT=T; minAlpha=alpha; minm=m; minq=q; minrho=rho;
          }
        }
      }
    }
  }
  printf("profiles=%lld valid_le0=%lld valid_region_viol=%lld total_valid_checked=%lld\n",
         profiles,valid_le0,valid_region_viol,total_valid_checked);
  printf("minF_region=%lld minT=%d minAlpha=%d at m=%d q=%d rho=%d\n",
         minF,minT,minAlpha,minm,minq,minrho);
  for(auto &e:examples)
    printf("LE0 m=%d q=%d rho=%d H=%d,%d,%d d=%d,%d,%d F=%d T=%d alpha=%d\n",
           e[0],e[1],e[2],e[3],e[4],e[5],e[6],e[7],e[8],e[9],e[10],e[11]);
  return 0;
}
'''

def box_check():
    bdir = os.path.join(HERE, 'build')
    os.makedirs(bdir, exist_ok=True)
    src = os.path.join(bdir, 'h3_box_generated.cpp')
    with open(src, 'w') as f:
        f.write(H3_BOX_SOURCE)
    exe = os.path.join(bdir, 'h3_box')
    subprocess.run(['g++', '-O2', '-std=c++17', '-o', exe, src], check=True)
    res = subprocess.run([exe, '21', '9'], check=True, capture_output=True, text=True)
    text = res.stdout
    lines = text.strip().splitlines()
    header = lines[0].split()
    parsed = {}
    for tok in header:
        k, v = tok.split('=')
        parsed[k] = int(v)
    assert_true(parsed['profiles'] == 102756465, 'h3 box profile count')
    assert_true(parsed['valid_le0'] == 6 and parsed['valid_region_viol'] == 0,
                'h3 box: no valid F<=0 profile with T<=1, alpha>=3')
    minline = lines[1].split()
    mininfo = {}
    for tok in minline:
        if '=' not in tok:
            continue
        k, v = tok.split('=')
        mininfo[k] = int(v)
    assert_true(mininfo['minF_region'] >= 1, 'h3 box min positive in region')
    le0 = []
    for ln in lines[2:]:
        if not ln.startswith('LE0 '):
            continue
        d = {}
        for tok in ln[4:].split():
            k, v = tok.split('=')
            d[k] = v
        le0.append(d)
    assert_true(len(le0) == 6, 'h3 box exactly 6 valid LE0 rows')
    # independent direct verification of the 6 LE0 rows (they are the known m=5 two-generated equality rows)
    le0_cert = []
    for r in le0:
        m = int(r['m']); q = int(r['q']); rho = int(r['rho'])
        H = [int(x) for x in r['H'].split(',')]
        dd = [int(x) for x in r['d'].split(',')]
        F = int(r['F']); T = int(r['T']); al = int(r['alpha'])
        assert_true(T == 2 and al == 1 and F == 0, 'LE0 row has T=2,alpha=1,F=0')
        dmap = dict(zip(H, dd))
        b = {x: b_of(m, q, rho, x) for x in range(1, m)}
        k = [0] + [b[x] - dmap.get(x, 0) for x in range(1, m)]
        assert_true(all(k[x] >= 1 for x in range(1, m)) and kunz_inequalities_ok(m, k),
                    'LE0 row valid Kunz')
        inv = direct_invariants(m, k)
        assert_true(inv['q'] == q and inv['rho'] == rho, 'LE0 q,rho')
        assert_true(inv['e'] == 2 and inv['pq'] == 0 and inv['n'] == 2 and inv['target'] == 0,
                    'LE0 row is two-generated equality e=2,n=2,pq=0,W0=0')
        le0_cert.append(dict(m=m, q=q, rho=rho, k=inv['k'], e=inv['e'], n=inv['n'],
                             pq=inv['pq'], W0=inv['W0'], W=inv['W'], target=inv['target']))
    return dict(MAXM=21, MAXQ=9, profiles=parsed['profiles'], valid_le0=parsed['valid_le0'],
                valid_region_viol=parsed['valid_region_viol'],
                checked_valid_profiles=parsed['total_valid_checked'],
                minF_region=mininfo, le0_rows=le0_cert, raw_output=text)

# ----------------------------------------------------------------------------
# 5. Sharp families and explicit examples
# ----------------------------------------------------------------------------
def family_checks():
    out = {}
    specs = [
        dict(name='F5', m=9, H=[1, 3, 4], alpha=5, pq=0, W0_coeff=1, target_kind='q'),
        dict(name='F6', m=13, H=[1, 4, 6], alpha=6, pq=3, W0_coeff=0, target_kind='constant3'),
    ]
    for sp in specs:
        m = sp['m']; H = set(sp['H'])
        rows = []
        for q in range(4, 61, 2):
            rho = 0
            dmap = {r: q // 2 for r in H}
            b = {r: b_of(m, q, rho, r) for r in range(1, m)}
            k = [0] + [b[r] - dmap.get(r, 0) for r in range(1, m)]
            assert_true(all(k[r] >= 1 for r in range(1, m)) and kunz_inequalities_ok(m, k),
                        (sp['name'], q, 'Kunz valid'))
            inv = direct_invariants(m, k)
            assert_true(inv['q'] == q and inv['rho'] == 0, (sp['name'], q, 'q,rho'))
            ev = profile_eval(m, q, rho, dmap)
            assert_true(ev['h'] == 3 and ev['T'] == 0, (sp['name'], q, 'T=0'))
            assert_true(ev['alpha'] == sp['alpha'], (sp['name'], q, 'alpha'))
            assert_true(ev['n'] == 4 and ev['s'] == sp['alpha'], (sp['name'], q, 'n,s'))
            assert_true(ev['pq'] == sp['pq'] and inv['pq'] == sp['pq'], (sp['name'], q, 'pq'))
            assert_true(ev['Delta'] == 3 * q // 2 and inv['Delta'] == 3 * q // 2, (sp['name'], q, 'Delta'))
            W0_expected = sp['W0_coeff'] * q
            assert_true(inv['W0'] == W0_expected and ev['target'] == inv['target'], (sp['name'], q, 'W0,target'))
            if sp['target_kind'] == 'q':
                assert_true(inv['target'] == q, (sp['name'], q, 'target=q'))
            else:
                assert_true(inv['target'] == 3, (sp['name'], q, 'target=3'))
            assert_true(inv['W'] == inv['W0'] + inv['pq'] * inv['Delta'], (sp['name'], q, 'W identity'))
            rows.append(dict(q=q, k=inv['k'], W0=inv['W0'], W=inv['W'], target=inv['target'],
                             Delta=inv['Delta'], e=inv['e'], s=inv['s'], n=inv['n'], alpha=ev['alpha']))
        # symbolic Kunz inequality proof for all even q>=4
        # k_r = q/2 for r in H, q otherwise; write difference as a*q+b (Fractions)
        def kab(r):
            return (Fraction(1, 2), Fraction(0)) if r in H else (Fraction(1), Fraction(0))
        ineq = []
        for i in range(1, m):
            for j in range(i, m):
                ai, bi = kab(i); aj, bj = kab(j)
                if i + j < m:
                    ar, br = kab(i + j); diff = (ai + aj - ar, bi + bj - br)
                elif i + j > m:
                    ar, br = kab(i + j - m); diff = (ai + aj + 1 - ar, bi + bj - br)
                else:
                    continue
                assert_true(diff[0] >= 0 and diff[0] * 4 + diff[1] >= 0,
                            (sp['name'], 'symbolic Kunz inequality', i, j, diff))
                ineq.append([str(diff[0]), str(diff[1]), i, j])
        out[sp['name']] = dict(m=m, H=sp['H'], rho=0, alpha=sp['alpha'], pq=sp['pq'],
                               q_range='even 4..60 checked', rows=rows,
                               symbolic_inequalities=len(ineq),
                               symbolic_min_at_q4=str(min(Fraction(a)*4 + Fraction(b) for a,b,_,_ in ineq)))
        # explicit q=4 example data
        q = 4
        dmap = {r: 2 for r in H}
        b = {r: b_of(m, q, 0, r) for r in range(1, m)}
        k = [0] + [b[r] - dmap.get(r, 0) for r in range(1, m)]
        inv = direct_invariants(m, k)
        out[sp['name']]['example_q4'] = dict(k=inv['k'], c=inv['c'], ell=inv['ell'],
                                             primitives=sorted(inv['prim']), W0=inv['W0'],
                                             W=inv['W'], target=inv['target'])
    # explicit T=1, alpha=3 example
    m, q, rho = 8, 4, 3
    dmap = {2: 2, 3: 3, 6: 1}
    b = {r: b_of(m, q, rho, r) for r in range(1, m)}
    k = [0] + [b[r] - dmap.get(r, 0) for r in range(1, m)]
    assert_true(all(k[r] >= 1 for r in range(1, m)) and kunz_inequalities_ok(m, k),
                'example C valid Kunz')
    inv = direct_invariants(m, k)
    ev = profile_eval(m, q, rho, dmap)
    assert_true(inv['q'] == q and inv['rho'] == rho, 'example C q,rho')
    assert_true(ev['T'] == 1 and ev['alpha'] == 3 and ev['h'] == 3, 'example C T,alpha')
    assert_true(ev['n'] == 3 and ev['s'] == 4 and ev['pq'] == 1, 'example C n,s,pq')
    assert_true(inv['Delta'] == 6 and inv['W0'] == 5 and inv['W'] == 11 and inv['target'] == 6,
                'example C invariants')
    out['C'] = dict(m=m, q=q, rho=rho, d=[[2, 2], [3, 3], [6, 1]], k=inv['k'],
                    c=inv['c'], ell=inv['ell'], primitives=sorted(inv['prim']),
                    Delta=inv['Delta'], W0=inv['W0'], W=inv['W'], target=inv['target'],
                    T=ev['T'], alpha=ev['alpha'], n=ev['n'], s=ev['s'], pq=ev['pq'])
    return out

# ----------------------------------------------------------------------------
# Main
# ----------------------------------------------------------------------------
def main():
    CERT['package'] = 'smxyo5fti/m7 (direction d8): h<=3 slice of target (T) and sharp rho=0 families'
    CERT['arithmetic'] = 'exact Python integers/Fractions and exact C++ integer arithmetic; no floating point in any assertion'
    CERT['reproduction_command'] = 'cd .ultramath/smxyo5fti/m7 && python3 verify.py'
    CERT['structural_box'] = structural_box_check()
    CERT['T0_alpha6'] = T0_alpha6_finite_checks()
    CERT['T0_alpha5_patterns'] = T0_alpha5_patterns()
    CERT['T1_patterns'] = T1_pattern_bounds()
    CERT['h3_box'] = box_check()
    CERT['families'] = family_checks()
    CERT['status'] = 'PASS'
    CERT['assertion_count'] = len(ASSERTS)
    CERT['assertions_sample'] = ASSERTS[:20]
    with open(os.path.join(HERE, 'certificate.json'), 'w') as f:
        json.dump(CERT, f, indent=1, sort_keys=True)
    print('structural_box:', CERT['structural_box'])
    print('T0_alpha6: H-subsets checked=%d, rho 3..6 checked=%d' % (
        len(CERT['T0_alpha6']['w0_eq_H_subsets']),
        len(CERT['T0_alpha6']['w3_qodd_rho_bound']['rows'])))
    print('T0_alpha5_patterns: consistent=%d, negative_rows=%d, minB=%d' % (
        CERT['T0_alpha5_patterns']['total_consistent'],
        len(CERT['T0_alpha5_patterns']['rows']),
        min(r['B'] for r in CERT['T0_alpha5_patterns']['rows'])))
    for a in ('3', '4', '5'):
        d = CERT['T1_patterns'][a]
        print('T1_alpha%s_patterns: consistent=%d negative=%d minB=%s maxq=%d maxd=%d maxm_bound=%d' % (
            a, d['consistent_patterns'], d['negative_rows'], d['minB'], d['maxq'], d['maxd'], d['maxm_bound']))
    hb = CERT['h3_box']
    print('h3_box: profiles=%d valid_le0=%d valid_region_viol=%d minF_region=%d' % (
        hb['profiles'], hb['valid_le0'], hb['valid_region_viol'], hb['minF_region']['minF_region']))
    for name in ('F5', 'F6', 'C'):
        d = CERT['families'][name]
        print('family %s ok; q=4 example target=%s' % (name, d.get('example_q4', d).get('target')))
    print('assertions passed:', len(ASSERTS))
    print('ALL CHECKS PASSED')

if __name__ == '__main__':
    main()
