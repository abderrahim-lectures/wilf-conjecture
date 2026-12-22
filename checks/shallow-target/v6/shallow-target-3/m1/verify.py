#!/usr/bin/env python3
"""
Exact verifier for member m1 (swarm smxyih9bx), research/shallow-target-3/m1.
All arithmetic is exact Python integer arithmetic; no floating point is used
in any assertion or certificate field.

Checks:
  * exact box m <= 9, k_r <= 5 of valid Kunz vectors: identities, strict-parent
    lemma on every witness pair, Lemma 2 (q <= D_prof+3 for s>=2), Theorems 1-2;
  * exact equality classification of all equality rows in the box;
  * the families <3,a> and <4,a> by direct semigroup closure from generators;
  * writes certificate.json (next to this file).
"""
import json, os, sys, heapq
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "certificate.json")

def valid_kunz(k):
    m = len(k) + 1
    for x in k:
        if x < 1:
            return False
    for i in range(1, m):
        ki = k[i-1]
        for j in range(i, m):
            ssum = i + j
            if ssum < m:
                if ki + k[j-1] < k[ssum-1]:
                    return False
            elif ssum > m:
                if ki + k[j-1] + 1 < k[ssum-m-1]:
                    return False
    return True

def enumerate_m(m, Kmax):
    out = []
    k = [0]*(m-1)
    def dfs(r):
        if r == m:
            out.append(tuple(k))
            return
        for x in range(1, Kmax+1):
            k[r-1] = x
            ok = True
            for i in range(1, r+1):
                for j in range(i, r+1):
                    ssum = i + j
                    if ssum < m and ssum <= r:
                        if k[i-1] + k[j-1] < k[ssum-1]:
                            ok = False; break
                    elif ssum > m and ssum - m <= r:
                        if k[i-1] + k[j-1] + 1 < k[ssum-m-1]:
                            ok = False; break
                if not ok:
                    break
            if ok:
                dfs(r+1)
    dfs(1)
    return out

def invariants_from_kunz(k):
    m = len(k)+1
    w = [0] + [r + m*k[r-1] for r in range(1,m)]
    F = max(w)-m
    c = F+1
    q = max(k)
    assert (c + m - 1)//m == q
    rho = q*m - c
    assert 0 <= rho <= m-2
    def level(x):
        return (x + rho)//m
    ell = sum(1 for x in range(c) if x >= w[x%m])
    pos = {w[r]: r for r in range(1,m)}
    dec = [False]*m
    for a in range(1,m):
        for b in range(a,m):
            ssum = w[a]+w[b]
            if ssum in pos:
                dec[pos[ssum]] = True
    prim = [r for r in range(1,m) if not dec[r]]
    e = len(prim)+1
    sdec = m-e
    pq = sum(1 for r in prim if level(w[r]) == q)
    dq = m-pq
    n = 1 + sum(1 for r in prim if w[r] < c)
    W0 = n*ell - q*dq + rho
    W = e*ell - c
    Delta = ell - q
    d = [0]*m
    for r in range(1,m):
        b = q if r <= m-1-rho else q-1
        d[r] = b - k[r-1]
        assert d[r] >= 0, (k,r,d[r])
    assert sum(d) == Delta
    H = [r for r in range(1,m) if d[r] > 0]
    h = len(H)
    T = sum(1 for r in H if dec[r])
    alphaq = sum(1 for r in range(1,m) if dec[r] and d[r] == 0)
    assert sdec == T + alphaq
    assert n == 1 + h - T
    assert m == 1 + h + pq + alphaq
    assert W0 == n*Delta - q*sdec + rho
    assert W == e*Delta - q*sdec + rho
    return dict(m=m, k=k, w=w, dec=dec, prim=prim, e=e, s=sdec, q=q, rho=rho,
                c=c, ell=ell, pq=pq, dq=dq, n=n, W0=W0, W=W, Delta=Delta,
                d=d, H=H, h=h, T=T, alphaq=alphaq, slack=W0+pq)

def invariants_from_generators(gens):
    """Direct closure for a numerical semigroup given by generators."""
    gens = sorted(set(gens))
    m = min(gens)
    dist = [None]*m
    dist[0] = 0
    pqh = [(0,0)]
    while pqh:
        d, r = heapq.heappop(pqh)
        if dist[r] != d:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pqh, (nd, nr))
    assert all(x is not None for x in dist)
    w = dist
    F = max(w)-m
    c = F+1
    q = (c+m-1)//m
    rho = q*m-c
    def level(x):
        return (x + rho)//m
    ell = sum(1 for x in range(c) if x >= w[x%m])
    pos = {w[r]: r for r in range(1,m)}
    dec = [False]*m
    for a in range(1,m):
        for b in range(a,m):
            ssum = w[a]+w[b]
            if ssum in pos:
                dec[pos[ssum]] = True
    prim = [r for r in range(1,m) if not dec[r]]
    e = len(prim)+1
    sdec = m-e
    pq = sum(1 for r in prim if level(w[r]) == q)
    dq = m-pq
    n = 1 + sum(1 for r in prim if w[r] < c)
    W0 = n*ell - q*dq + rho
    W = e*ell - c
    Delta = ell-q
    k = tuple((w[r]-r)//m for r in range(1,m))
    assert valid_kunz(k)
    return dict(m=m, k=k, w=w, dec=dec, prim=prim, e=e, s=sdec, q=q, rho=rho,
                c=c, ell=ell, pq=pq, dq=dq, n=n, W0=W0, W=W, Delta=Delta,
                slack=W0+pq)

def check_strict_parent(inv):
    m=inv['m']; w=inv['w']; d=inv['d']; q=inv['q']; rho=inv['rho']; dec=inv['dec']
    checks=0
    for r in range(1,m):
        if not dec[r]:
            continue
        for a in range(1,m):
            for b in range(a,m):
                if w[a]+w[b] == w[r]:
                    checks += 1
                    if not (d[a] >= d[r]+1 and d[b] >= d[r]+1):
                        return False, checks
                    C = d[a]+d[b]-d[r]
                    allowed = {q-1,q,q+1} if rho>0 else {q,q+1}
                    if C not in allowed:
                        return False, checks
    return True, checks

def check_box(mmax, Kmax, mmin=2):
    stats = dict(rows=0, violations=0, equality_rows=0,
                 sp_pairs=0, sp_fail=0, lemma2_fail=0,
                 strict_cases=0, strict_fail=0,
                 n_eq_s_cases=0, n_eq_s_fail=0,
                 covered_rows=0, covered_fail=0,
                 min_slack=10**18, by_s={}, by_m={})
    eq_examples=[]
    for m in range(mmin, mmax+1):
        mrows=0
        for k in enumerate_m(m, Kmax):
            assert valid_kunz(k)
            inv = invariants_from_kunz(k)
            stats['rows'] += 1; mrows += 1
            stats['by_m'][str(m)] = stats['by_m'].get(str(m),0)+1
            stats['by_s'][str(inv['s'])] = stats['by_s'].get(str(inv['s']),0)+1
            stats['min_slack'] = min(stats['min_slack'], inv['slack'])
            if inv['slack'] < 0:
                stats['violations'] += 1
            ok, ch = check_strict_parent(inv)
            stats['sp_pairs'] += ch
            if not ok:
                stats['sp_fail'] += 1
            s=inv['s']; n=inv['n']; q=inv['q']
            D = inv['Delta']-inv['h']
            if s >= 2 and q > D + 3:
                stats['lemma2_fail'] += 1
            # Theorems 1-2 coverage
            if s <= 1 or (s >= 2 and n >= s):
                stats['covered_rows'] += 1
                if inv['slack'] < 0:
                    stats['covered_fail'] += 1
            if s >= 2 and n >= s+1:
                stats['strict_cases'] += 1
                if inv['slack'] <= 0:
                    stats['strict_fail'] += 1
            if s >= 2 and n == s:
                stats['n_eq_s_cases'] += 1
                if inv['slack'] < 0:
                    stats['n_eq_s_fail'] += 1
                if inv['slack'] == 0:
                    # only allowed box equality: s=2 prior two-generated <4,a>
                    if not (s == 2 and m == 4 and inv['e'] == 2 and inv['pq'] == 0 and inv['n'] == 2):
                        stats['n_eq_s_fail'] += 1
            if inv['slack'] == 0:
                stats['equality_rows'] += 1
                eq_examples.append(dict(m=m,q=q,k=list(k),s=s,n=n,e=inv['e'],
                                        pq=inv['pq'],rho=inv['rho'],Delta=inv['Delta']))
                # Equality classification path: s<=1, or prior n<=2 (two-generated m>=3),
                # or s=4,n=4 boundary condition allowed (none in box expected)
                standard_two_gen = (inv['e'] == 2 and inv['pq'] == 0
                                    and inv['n'] == 2 and m == s + 2)
                if not standard_two_gen:
                    # s=1 equality m=3 is standard_two_gen since s+2=3
                    stats['equality_unclassified'] = stats.get('equality_unclassified',0)+1
        stats.setdefault('rows_m',{})[str(m)] = mrows
    stats['equality_examples'] = eq_examples[:30]
    return stats

def check_two_generated_families():
    res = {}
    count3=0; bad3=0; eq3=0; min_q3=0; max_q3=0
    for b in range(4,201):
        if gcd(3,b)!=1: continue
        inv = invariants_from_generators([3,b])
        count3 += 1
        min_q3 = inv['q'] if count3==1 else min(min_q3,inv['q'])
        max_q3 = max(max_q3,inv['q'])
        if inv['s']==1 and inv['e']==2 and inv['pq']==0 and inv['n']==2 and inv['slack']==0:
            eq3 += 1
        else:
            bad3 += 1
    res['three_two_generated'] = dict(count=count3, equalities=eq3, bad=bad3,
                                      q_min=min_q3, q_max=max_q3)
    count4=0; bad4=0; eq4=0; min_q4=0; max_q4=0
    for b in range(5,201,2):
        inv = invariants_from_generators([4,b])
        count4 += 1
        min_q4 = inv['q'] if count4==1 else min(min_q4,inv['q'])
        max_q4 = max(max_q4,inv['q'])
        if inv['s']==2 and inv['e']==2 and inv['pq']==0 and inv['n']==2 and inv['slack']==0:
            eq4 += 1
        else:
            bad4 += 1
    res['four_two_generated'] = dict(count=count4, equalities=eq4, bad=bad4,
                                     q_min=min_q4, q_max=max_q4)
    return res

def main():
    print("Exact enumeration box 1: m<=9, k_r<=5; box 2: m=10, k_r<=4 ...")
    stats = check_box(9,5)
    stats2 = check_box(10,4,mmin=10)
    fam = check_two_generated_families()
    def box_ok(st):
        return (st['violations']==0 and st['sp_fail']==0 and st['lemma2_fail']==0
                and st['covered_fail']==0 and st['strict_fail']==0
                and st['n_eq_s_fail']==0 and st.get('equality_unclassified',0)==0)
    ok = (box_ok(stats) and box_ok(stats2)
          and fam['three_two_generated']['bad']==0
          and fam['four_two_generated']['bad']==0)
    cert = dict(status="PASS" if ok else "FAIL",
                box1=dict(m_max=9,k_max=5), box2=dict(m_min=10,m_max=10,k_max=4),
                box_stats=stats, box2_stats=stats2,
                two_generated_families=fam)
    with open(OUT,"w") as f:
        json.dump(cert,f,indent=2,sort_keys=True)
    print(json.dumps(stats, indent=2))
    print("BOX2", json.dumps(stats2, indent=2))
    print(json.dumps(fam, indent=2))
    print("WROTE", OUT, "STATUS", cert['status'])
    if not ok:
        sys.exit(1)

if __name__ == "__main__":
    main()
