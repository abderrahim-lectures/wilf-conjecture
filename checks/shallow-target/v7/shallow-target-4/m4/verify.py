#!/usr/bin/env python3
"""
Exact verifier for member m4 (swarm smxyo5fti), direction d3.

All arithmetic is exact Python integer arithmetic.  No floating-point value
enters any assertion or certificate field.

Checks
  1. Exhaustive valid Kunz boxes:
       box 1: 2 <= m <= 9, 1 <= k_r <= 5
       box 2: m = 10,       1 <= k_r <= 4
     For every valid Kunz vector we recompute the Apery set and all invariants
     from the definition.
  2. Exact identities used in the proof:
       s = T + alpha_q, n = 1 + h - T, m = 1 + h + p_q + alpha_q,
       Delta = sum d_r, d_r >= 0, b_r = q or q-1.
  3. Strict-parent lemma on every witness pair of every decomposable target.
  4. Lemma A (weighted witness-degree inequality):
       s*(q-3+delta) + V_T <= sum_{i in H} deg_i*y_i <= (h+1)*D,
     where delta=1 if rho=0 else 0, y_i=d_i-1, D=sum y_i, and
     V_T=sum_{positive-deficit decomposable targets} d_r.
  5. Parameter inequality:
       (n-alpha_q)*D + s*(D-(q-3)) >= T + delta*s.
  6. Theorem D=q-3: every box row with q>=4,s>=2,n>=3 and D=q-3 has
     target slack W0+p_q > 0.
  7. Theorem T=0,rho=0: every box row with T=0 and rho=0 has
     W0+p_q >= p_q >= 0.
  8. Writes certificate.json and verify.out.
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "certificate.json")

def valid_kunz(k):
    m = len(k) + 1
    for x in k:
        if x < 1:
            return False
    for i in range(1, m):
        ki = k[i-1]
        for j in range(i, m):
            ss = i + j
            if ss < m:
                if ki + k[j-1] < k[ss-1]:
                    return False
            elif ss > m:
                if ki + k[j-1] + 1 < k[ss-m-1]:
                    return False
    return True

def enumerate_m(m, Kmax):
    """All valid Kunz vectors of length m-1 with entries in [1,Kmax]."""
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
                    ss = i + j
                    if ss < m and ss <= r:
                        if k[i-1] + k[j-1] < k[ss-1]:
                            ok = False; break
                    elif ss > m and ss-m <= r:
                        if k[i-1] + k[j-1] + 1 < k[ss-m-1]:
                            ok = False; break
                if not ok:
                    break
            if ok:
                dfs(r+1)
    dfs(1)
    return out

def row_data(k):
    """Recompute everything from the Kunz vector, exact integers only."""
    m = len(k)+1
    w = [0] + [r + m*k[r-1] for r in range(1,m)]
    F = max(w) - m
    c = F + 1
    q = max(k)
    rho = q*m - c
    # Apery levels and deficits
    level = [0]*m
    for r in range(1,m):
        level[r] = (w[r] + rho)//m
    d = [0]*m
    for r in range(1,m):
        b = q if r <= m-1-rho else q-1
        d[r] = b - k[r-1]
    # decomposable nonzero Apery elements and all witness pairs
    pos = {w[r]: r for r in range(1,m)}
    witness = [[] for _ in range(m)]
    dec = [False]*m
    for a in range(1,m):
        for b in range(a,m):
            val = w[a] + w[b]
            if val in pos:
                r = pos[val]
                dec[r] = True
                witness[r].append((a,b))
    prim = [r for r in range(1,m) if not dec[r]]
    e = 1 + len(prim)
    s = m - e
    pq = sum(1 for r in prim if level[r] == q)
    n = 1 + sum(1 for r in prim if w[r] < c)
    ell = sum(1 for x in range(c) if x >= w[x % m])
    W0 = n*ell - q*(m-pq) + rho
    W = e*ell - c
    Delta = ell - q
    H = [r for r in range(1,m) if d[r] > 0]
    h = len(H)
    T = sum(1 for r in H if dec[r])
    alpha_q = sum(1 for r in range(1,m) if dec[r] and d[r] == 0)
    return dict(m=m,k=k,w=w,c=c,q=q,rho=rho,d=d,level=level,dec=dec,
                witness=witness,prim=prim,e=e,s=s,pq=pq,n=n,ell=ell,
                W0=W0,W=W,Delta=Delta,H=H,h=h,T=T,alpha_q=alpha_q,
                D=Delta-h,slack=W0+pq)

def check_row(k, st):
    st['rows'] += 1
    inv = row_data(k)
    m,q,rho,d,w = inv['m'],inv['q'],inv['rho'],inv['d'],inv['w']
    H,h,T,alpha,s,n,pq,Delta,D = (inv['H'],inv['h'],inv['T'],inv['alpha_q'],
                                  inv['s'],inv['n'],inv['pq'],inv['Delta'],inv['D'])
    # basic range / identities
    if not (0 <= rho <= m-2): st['identity_failures'] += 1
    if any(d[r] < 0 for r in range(1,m)): st['identity_failures'] += 1
    if sum(d[1:]) != Delta: st['identity_failures'] += 1
    if s != T + alpha: st['identity_failures'] += 1
    if n != 1 + h - T: st['identity_failures'] += 1
    if m != 1 + h + pq + alpha: st['identity_failures'] += 1
    if inv['W0'] != n*Delta - q*s + rho: st['identity_failures'] += 1
    if inv['W'] != inv['W0'] + pq*Delta: st['identity_failures'] += 1
    if inv['slack'] < 0: st['target_violations'] += 1
    if inv['slack'] == 0: st['target_equalities'] += 1
    if inv['slack'] < st['min_slack']: st['min_slack'] = inv['slack']

    # strict-parent on every witness pair; collect a deterministic selection
    # (first witness pair in lexicographic enumeration) for degree accounting.
    chosen = []
    seen_pairs = set()
    delta = 1 if rho == 0 else 0
    V_T = 0
    for r in range(1,m):
        if not inv['dec'][r]:
            continue
        if d[r] > 0:
            V_T += d[r]
        if not inv['witness'][r]:
            st['identity_failures'] += 1
            continue
        for (a,b) in inv['witness'][r]:
            st['strict_parent_pair_checks'] += 1
            if not (d[a] >= d[r]+1 and d[b] >= d[r]+1):
                st['strict_parent_failures'] += 1
            allowed = {q,q+1} if rho == 0 else {q-1,q,q+1}
            if d[a]+d[b]-d[r] not in allowed:
                st['strict_parent_failures'] += 1
            # equivalent y-sum threshold: y=d-1
            if (d[a]-1)+(d[b]-1) < (q-3+delta)+d[r]:
                st['strict_parent_failures'] += 1
        pair = inv['witness'][r][0]
        if pair in seen_pairs:
            st['pair_injectivity_failures'] += 1
        seen_pairs.add(pair)
        chosen.append((r,pair))

    # Lemma A degree accounting
    deg = [0]*m
    lhs_pair_sum = 0
    for r,(a,b) in chosen:
        lhs_pair_sum += (d[a]-1) + (d[b]-1)
        deg[a] += 1
        deg[b] += 1          # loop a=b correctly contributes 2
        if deg[a] > h+1 or deg[b] > h+1:
            st['lemmaA_failures'] += 1
    rhs_deg = sum(deg[i]*(d[i]-1) for i in H)
    if lhs_pair_sum != rhs_deg:
        st['identity_failures'] += 1
    if rhs_deg > (h+1)*D:
        st['lemmaA_failures'] += 1
    if s*(q-3+delta) + V_T > (h+1)*D:
        st['lemmaA_failures'] += 1

    # parameter inequality (n-alpha)D + s*e0 >= T + delta*s
    e0 = D - (q-3)
    if (n - alpha)*D + s*e0 < T + delta*s:
        st['parameter_ineq_failures'] += 1

    # Theorem D = q-3 (q>=4, s>=2, n>=3): strict target
    if q >= 4 and s >= 2 and n >= 3 and D == q-3:
        st['e0_theorem_rows'] += 1
        if inv['slack'] <= 0:
            st['e0_theorem_failures'] += 1

    # Theorem T=0, rho=0: target >= p_q >= 0
    if T == 0 and rho == 0:
        st['rho0_T0_rows'] += 1
        if inv['slack'] < pq:
            st['rho0_T0_failures'] += 1

    # Direct check of the algebraic inequality used in the T=0,rho=0 theorem
    if T == 0 and rho == 0:
        # q*s <= (h+1)*(h+D) follows by adding (q-2)s <= (h+1)D and 2s<=h(h+1)
        if (q-2)*s > (h+1)*D or 2*s > h*(h+1):
            st['rho0_T0_failures'] += 1
        if q*s > (h+1)*(h+D):
            st['rho0_T0_failures'] += 1

def new_stats():
    return dict(rows=0, identity_failures=0, target_violations=0,
                target_equalities=0, min_slack=10**18,
                strict_parent_pair_checks=0, strict_parent_failures=0,
                pair_injectivity_failures=0, lemmaA_failures=0,
                parameter_ineq_failures=0,
                e0_theorem_rows=0, e0_theorem_failures=0,
                rho0_T0_rows=0, rho0_T0_failures=0)

def run_box(mmin,mmax,Kmax):
    st = new_stats()
    for m in range(mmin,mmax+1):
        for k in enumerate_m(m,Kmax):
            if not valid_kunz(k):
                st['identity_failures'] += 1
                continue
            check_row(k, st)
    return st

def main():
    lines = []
    lines.append("Exact Kunz boxes and structural lemmas (m4, swarm smxyo5fti)")
    st1 = run_box(2,9,5)
    st2 = run_box(10,10,4)
    lines.append("box1 (2<=m<=9, k_r<=5): " + repr(st1))
    lines.append("box2 (m=10, k_r<=4):     " + repr(st2))
    ok = True
    for name,st in (('box1',st1),('box2',st2)):
        for key in ('identity_failures','target_violations','strict_parent_failures',
                    'pair_injectivity_failures','lemmaA_failures',
                    'parameter_ineq_failures','e0_theorem_failures',
                    'rho0_T0_failures'):
            if st[key] != 0:
                ok = False
                lines.append(f"FAIL {name}.{key}={st[key]}")
    cert = {
        "status": "PASS" if ok else "FAIL",
        "arithmetic": "exact Python integers only",
        "box1": {"m_min":2,"m_max":9,"k_max":5,"stats":st1},
        "box2": {"m_min":10,"m_max":10,"k_max":4,"stats":st2},
        "checked_theorems": [
            "strict-parent lemma on every witness pair",
            "Lemma A: s*(q-3+delta)+V_T <= sum deg_i*y_i <= (h+1)*D",
            "parameter inequality: (n-alpha_q)*D+s*(D-(q-3)) >= T+delta*s",
            "Theorem: q>=4,s>=2,n>=3,D=q-3 implies W0+p_q>0",
            "Theorem: T=0,rho=0 implies W0+p_q>=p_q>=0"
        ]
    }
    with open(CERT, "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    lines.append("WROTE " + CERT)
    lines.append("STATUS " + cert["status"])
    out = "\n".join(lines) + "\n"
    with open(os.path.join(HERE,"verify.out"), "w") as f:
        f.write(out)
    sys.stdout.write(out)
    if not ok:
        sys.exit(1)

if __name__ == "__main__":
    main()
