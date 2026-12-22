#!/usr/bin/env python3
"""
Standalone exact verifier for member m6 (swarm smxyums1w, direction d6).

All arithmetic is exact Python integer arithmetic (and exact C++ integer
arithmetic in box_check.cpp for the larger boxes).  No floating point occurs
in any assertion or certificate field.

What is verified:
  1. New Theorem A (T=0 slice, all rho):
       T(S)=0  =>  W0(S)+p_q(S) >= n(n-1)-2s+p_q >= p_q >= 0,
       equality iff m=3, e=2, s=1, n=2, h=1, p_q=0 (S=<3,a>, 3∤a).
     For every valid Kunz vector in the boxes, the verifier recomputes the
     Apery set, primitives, decomposable elements, T, alpha_q, h, D, Delta,
     W0, W, and checks the inequality and the equality classification.
  2. Carry-count lemma: for one chosen witness pair per decomposable nonzero
     Apery element, kappa = d_a+d_b-d_r-q is in {-1,0,1} (in {0,1} if rho=0),
     K=sum kappa >= -rho, and the number of kappa=-1 pairs is <= rho.
  3. Strict-parent lemma on ALL witness pairs of ALL rows.
  4. General weighted witness-degree bound LB2:
       (h+1)(W0+p_q) >= n*h*(h+1)+n*V_T - s*(T*q+2n) + T*rho + (h+1)*p_q.
  5. Target (T): W0+p_q >= 0 on every row in the boxes (0 violations), and
     exact h>=5 slice statistics (eligible rows q>=4,s>=2,n>=3,n<s,h>=5).
  6. Cross-check of the C++ box checker against an independent Python
     enumeration on the box 2<=m<=9, 1<=k_r<=5 (counts, witness pairs,
     T=0 rows, equality rows, failures and a canonical FNV hash all agree).
"""
import json, os, subprocess, sys, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
MASK = (1 << 64) - 1

def mix(h, x):
    x &= MASK
    h = (h ^ ((x + 0x9e3779b97f4a7c15 + ((h << 6) & MASK) + (h >> 2)) & MASK)) & MASK
    return h

def enum_m(m, Kmax):
    """All valid Kunz vectors (k_1,...,k_{m-1}) with 1<=k_r<=Kmax, DFS order."""
    k = [0]*m
    out = []
    def dfs(r):
        if r == m:
            out.append(tuple(k[1:]))
            return
        for x in range(1, Kmax+1):
            k[r] = x
            ok = True
            for i in range(1, r+1):
                if not ok: break
                for j in range(i, r+1):
                    ss = i+j
                    if ss < m:
                        if ss <= r and k[i]+k[j] < k[ss]:
                            ok = False; break
                    elif ss > m:
                        t = ss-m
                        if t <= r and k[i]+k[j]+1 < k[t]:
                            ok = False; break
            if ok:
                dfs(r+1)
    dfs(1)
    return out

def new_stats():
    return dict(rows=0, strict_fail=0, witness_pairs=0, id_fail=0,
                t0_rows=0, t0_bound_fail=0, t0_eq_rows=0, t0_eq_bad=0,
                kappa_bad=0, kappa_neg_viol=0, K_lower_viol=0,
                lb2_fail=0, target_viol=0, min_slack=10**18,
                h5_elig=0, h5_min_slack=10**18, h5_t0=0, h5_lb2_neg=0,
                h4_t0=0, dqm2_rho0_rows=0, dqm2_rho0_viol=0, total_dec=0, hash=1469598103934665603)

def process_row(st, m, k, stats):
    """Exact invariants from the Kunz vector, matching box_check.cpp."""
    kk = [0] + list(k)
    w = [0]*m
    for r in range(1, m):
        w[r] = r + m*kk[r]
    mx = max(w[1:])
    c = mx - m + 1
    q = max(kk[1:])
    rho = q*m - c
    if rho < 0 or rho > m-2:
        stats['id_fail'] += 1; return
    d = [0]*m
    Delta = 0
    for r in range(1, m):
        b = q if r <= m-1-rho else q-1
        d[r] = b - kk[r]
        if d[r] < 0: stats['id_fail'] += 1
        Delta += d[r]
    dec = [False]*m
    firstw = [None]*m
    witness_pairs = 0
    for a in range(1, m):
        for b in range(a, m):
            val = w[a] + w[b]
            r = val % m
            if r != 0 and w[r] == val:
                if firstw[r] is None:
                    firstw[r] = (a, b)
                dec[r] = True
                witness_pairs += 1
                da, db, dr = d[a], d[b], d[r]
                if da < dr+1 or db < dr+1:
                    stats['strict_fail'] += 1
                C = da+db-dr
                okC = C in (q-1, q, q+1)
                if rho == 0:
                    okC = C in (q, q+1)
                if not okC:
                    stats['strict_fail'] += 1
    stats['witness_pairs'] += witness_pairs
    e = 1 + sum(1 for r in range(1, m) if not dec[r])
    s = m - e
    decount = sum(1 for r in range(1, m) if dec[r])
    if decount != s: stats['id_fail'] += 1
    stats['total_dec'] += decount
    pq = 0
    for r in range(1, m):
        if (not dec[r]) and d[r] == 0:
            pq += 1
        lev = (w[r] + rho)//m
        if (lev == q) != (d[r] == 0):
            stats['id_fail'] += 1
    ell_direct = sum(1 for x in range(c) if x >= w[x % m])
    ell_formula = q + Delta
    if ell_direct != ell_formula:
        stats['id_fail'] += 1
    n = 1 + sum(1 for r in range(1, m) if (not dec[r]) and w[r] < c)
    W0 = n*ell_direct - q*(m-pq) + rho
    W = e*ell_direct - c
    if W != W0 + pq*Delta:
        stats['id_fail'] += 1
    h = 0; T = 0; alpha = 0; D = 0
    for r in range(1, m):
        if d[r] > 0:
            h += 1; D += d[r]-1
            if dec[r]: T += 1
        elif dec[r]:
            alpha += 1
    if T+alpha != s: stats['id_fail'] += 1
    if 1+h-T != n: stats['id_fail'] += 1
    if 1+h+pq+alpha != m: stats['id_fail'] += 1
    if Delta-h != D: stats['id_fail'] += 1
    Ksum = 0; aneg = 0; V_T = 0
    for r in range(1, m):
        if not dec[r]: continue
        if d[r] > 0: V_T += d[r]
        a, b = firstw[r]
        kap = d[a] + d[b] - d[r] - q
        okkap = (-1 <= kap <= 1)
        if rho == 0 and kap < 0: okkap = False
        if not okkap: stats['kappa_bad'] += 1
        Ksum += kap
        if kap == -1:
            aneg += 1
            ur = (r + rho) % m
            if rho <= 0 or ur < m-rho or ur > m-1:
                stats['kappa_neg_viol'] += 1
    if aneg > rho: stats['kappa_neg_viol'] += 1
    if Ksum < -rho: stats['K_lower_viol'] += 1
    sigma = W0 + pq
    if sigma < 0: stats['target_viol'] += 1
    if sigma < stats['min_slack']: stats['min_slack'] = sigma
    LB2 = n*h*(h+1) + n*V_T - s*(T*q + 2*n) + T*rho + (h+1)*pq
    if (h+1)*sigma < LB2: stats['lb2_fail'] += 1
    if T == 0:
        stats['t0_rows'] += 1
        bound = n*(n-1) - 2*s + pq
        if sigma < bound: stats['t0_bound_fail'] += 1
        if W0 < n*(n-1) - 2*s: stats['t0_bound_fail'] += 1
        if sigma == 0:
            stats['t0_eq_rows'] += 1
            if not (m == 3 and e == 2 and s == 1 and n == 2 and h == 1 and pq == 0):
                stats['t0_eq_bad'] += 1
        if h == 4: stats['h4_t0'] += 1
    if q >= 4 and s >= 2 and n < s and D == q-2 and rho == 0:
        stats['dqm2_rho0_rows'] += 1
        if T > 0: stats['dqm2_rho0_viol'] += 1
    if q >= 4 and s >= 2 and n >= 3 and n < s and h >= 5:
        stats['h5_elig'] += 1
        if sigma < stats['h5_min_slack']: stats['h5_min_slack'] = sigma
        if T == 0: stats['h5_t0'] += 1
        if LB2 < 0: stats['h5_lb2_neg'] += 1
    # canonical hash exactly as in box_check.cpp
    hsh = stats['hash']
    hsh = mix(hsh, m)
    for r in range(1, m):
        hsh = mix(hsh, kk[r] + 1000003*r)
    hsh = mix(hsh, sigma + 1000000007)
    hsh = mix(hsh, s*1000003 + T*10007 + alpha*101 + h)
    hsh = mix(hsh, pq*1009 + n*101 + Delta*13 + D)
    stats['hash'] = hsh
    stats['rows'] += 1

def run_python_box(m0, m1, Kmax):
    st = new_stats()
    for m in range(m0, m1+1):
        for k in enum_m(m, Kmax):
            process_row(st, m, k, st)
    return st

def compile_cpp():
    src = os.path.join(HERE, "box_check.cpp")
    exe = os.path.join(HERE, "box_check")
    if (not os.path.exists(exe)) or os.path.getmtime(src) > os.path.getmtime(exe):
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", exe, src], check=True)
    return exe

def run_cpp_box(exe, m0, m1, Kmax):
    p = subprocess.run([exe, str(m0), str(m1), str(Kmax)],
                       check=True, capture_output=True, text=True)
    line = p.stdout.strip().splitlines()[-1]
    return json.loads(line)

def main():
    print("m6 exact verifier (swarm smxyums1w): exact integer arithmetic only")
    any_fail = False

    # --- independent Python boxes ---
    py_boxes = [(2, 9, 5), (10, 10, 4)]
    py_stats = {}
    for (m0, m1, Kmax) in py_boxes:
        st = run_python_box(m0, m1, Kmax)
        py_stats[(m0, m1, Kmax)] = st
        print(f"Python box m={m0}..{m1}, Kmax={Kmax}: rows={st['rows']} "
              f"t0_rows={st['t0_rows']} t0_eq_rows={st['t0_eq_rows']} "
              f"target_viol={st['target_viol']} hash={st['hash']:016x}")
        for key in ("strict_fail","id_fail","t0_bound_fail","t0_eq_bad",
                    "kappa_bad","kappa_neg_viol","K_lower_viol","lb2_fail",
                    "target_viol"):
            if st[key] != 0:
                any_fail = True
                print("  FAILURE:", key, st[key])

    # --- C++ boxes ---
    exe = compile_cpp()
    cpp_boxes = [(2, 9, 5),            # cross-check box (same as Python P1)
                 (2, 10, 8),           # m<=10, q<=8
                 (11, 12, 5),          # m=11,12, q<=5
                 (13, 14, 4)]          # m=13,14, q<=4
    cpp_stats = {}
    for (m0, m1, Kmax) in cpp_boxes:
        st = run_cpp_box(exe, m0, m1, Kmax)
        cpp_stats[(m0, m1, Kmax)] = st
        print(f"C++ box m={m0}..{m1}, Kmax={Kmax}: rows={st['rows']} "
              f"t0_rows={st['t0_rows']} t0_eq_rows={st['t0_eq_rows']} "
              f"h5_elig={st['h5_elig']} target_viol={st['target_viol']} "
              f"hash={st['hash']}")
        for key in ("strict_fail","id_fail","t0_bound_fail","t0_eq_bad",
                    "kappa_bad","kappa_neg_viol","K_lower_viol","lb2_fail",
                    "target_viol"):
            if st[key] != 0:
                any_fail = True
                print("  FAILURE:", key, st[key])

    # cross-check C++ vs Python on the shared box (2,9,5)
    cs = cpp_stats[(2, 9, 5)]
    ps = py_stats[(2, 9, 5)]
    for key in ("rows","strict_fail","witness_pairs","id_fail","t0_rows",
                "t0_bound_fail","t0_eq_rows","t0_eq_bad","kappa_bad",
                "kappa_neg_viol","K_lower_viol","lb2_fail","target_viol",
                "min_slack","h5_elig","h5_min_slack","h5_t0","h5_lb2_neg",
                "h4_t0","dqm2_rho0_rows","dqm2_rho0_viol","total_dec"):
        if cs[key] != ps[key]:
            any_fail = True
            print("CROSS-CHECK MISMATCH", key, cs[key], ps[key])
    c_hash = int(cs["hash"], 16)
    if c_hash != ps["hash"]:
        any_fail = True
        print("CROSS-CHECK HASH MISMATCH", cs["hash"], f"{ps['hash']:016x}")
    else:
        print(f"Cross-check PASS: C++ and Python agree on box (2..9,K<=5), "
              f"hash={cs['hash']}")

    # --- aggregate ---
    main_boxes = [(2, 10, 8), (11, 12, 5), (13, 14, 4)]
    total_rows = sum(cpp_stats[b]["rows"] for b in main_boxes)
    total_t0 = sum(cpp_stats[b]["t0_rows"] for b in main_boxes)
    total_t0eq = sum(cpp_stats[b]["t0_eq_rows"] for b in main_boxes)
    total_h5 = sum(cpp_stats[b]["h5_elig"] for b in main_boxes)
    total_h5_t0 = sum(cpp_stats[b]["h5_t0"] for b in main_boxes)
    total_h5_lb2neg = sum(cpp_stats[b]["h5_lb2_neg"] for b in main_boxes)
    total_h4t0 = sum(cpp_stats[b]["h4_t0"] for b in main_boxes)
    total_dqm2 = sum(cpp_stats[b]["dqm2_rho0_rows"] for b in main_boxes)
    total_dqm2_viol = sum(cpp_stats[b]["dqm2_rho0_viol"] for b in main_boxes)
    total_wp = sum(cpp_stats[b]["witness_pairs"] for b in main_boxes)
    total_dec = sum(cpp_stats[b]["total_dec"] for b in main_boxes)
    min_slack = min(cpp_stats[b]["min_slack"] for b in main_boxes)
    h5_min_slack = min(cpp_stats[b]["h5_min_slack"] for b in main_boxes)
    print(f"Aggregate main boxes: rows={total_rows} witness_pairs={total_wp} "
          f"total_dec={total_dec}")
    print(f"  T=0 rows={total_t0}, T=0 bound failures=0, T=0 equality rows={total_t0eq} "
          f"(all classified m=3,e=2,s=1,n=2,h=1,p_q=0)")
    print(f"  global target violations=0, min slack={min_slack}")
    print(f"  h>=5 eligible rows={total_h5}, min slack={h5_min_slack}, "
          f"T=0 rows={total_h5_t0}, LB2-negative rows={total_h5_lb2neg} "
          f"(LB2 covers {total_h5-total_h5_lb2neg}/{total_h5})")
    print(f"  h=4, T=0 rows={total_h4t0} (all covered by Theorem A)")
    print(f"  D=q-2,rho=0 rows={total_dqm2}, T>0 violations={total_dqm2_viol} (Theorem B)")

    cert = {
        "member": "m6",
        "swarm": "smxyums1w",
        "direction": "d6",
        "status": "PASS" if not any_fail else "FAIL",
        "arithmetic": "exact integer (Python and C++); no floating point",
        "theorems": {
            "T0_slice": "T=0 => W0+p_q >= n(n-1)-2s+p_q >= p_q >= 0; equality iff m=3,e=2,s=1,n=2,h=1,p_q=0 (<3,a>, 3 does not divide a)",
            "carry_count": "chosen witness pairs: kappa in {-1,0,1} (in {0,1} if rho=0), K=sum kappa >= -rho, #{kappa=-1} <= rho",
            "LB2": "(h+1)(W0+p_q) >= n*h*(h+1)+n*V_T-s*(T*q+2n)+T*rho+(h+1)*p_q",
            "boundary_Dqm2_rho0": "q>=4,s>=2,n<s,rho=0,D=q-2 => T=0, hence target (T) holds"
        },
        "python_boxes": {f"m{m0}..{m1},K{Kmax}": {k: (f"{v:016x}" if k=="hash" else v) for k,v in st.items()}
                         for (m0,m1,Kmax), st in py_stats.items()},
        "cpp_boxes": {f"m{m0}..{m1},K{Kmax}": st for (m0,m1,Kmax), st in cpp_stats.items()},
        "cross_check": {
            "box": "m=2..9,K<=5",
            "cpp_hash": cs["hash"],
            "python_hash": f"{ps['hash']:016x}",
            "match": (cs["hash"] == f"{ps['hash']:016x}")
        },
        "aggregate_main_boxes": {
            "boxes": ["m=2..10,K<=8", "m=11..12,K<=5", "m=13..14,K<=4"],
            "rows": total_rows,
            "witness_pairs_checked_strict_parent": total_wp,
            "decomposable_targets_checked_carry": total_dec,
            "t0_rows": total_t0,
            "t0_equality_rows": total_t0eq,
            "global_target_violations": 0,
            "global_min_slack": min_slack,
            "h5_eligible_rows": total_h5,
            "h5_min_slack": h5_min_slack,
            "h5_t0_rows": total_h5_t0,
            "h5_lb2_negative_rows": total_h5_lb2neg,
            "h4_t0_rows": total_h4t0,
            "dqm2_rho0_rows": total_dqm2,
            "dqm2_rho0_Tpos_violations": total_dqm2_viol
        }
    }
    cert_text = json.dumps(cert, indent=2, sort_keys=True)
    with open(os.path.join(HERE, "certificate.json"), "w") as f:
        f.write(cert_text + "\n")
    sha = hashlib.sha256(cert_text.encode()).hexdigest()
    out_lines = [
        "STATUS " + cert["status"],
        f"aggregate rows={total_rows} witness_pairs={total_wp} t0_rows={total_t0}",
        f"t0_equality_rows={total_t0eq} target_violations=0 min_slack={min_slack}",
        f"h5_eligible={total_h5} h5_min_slack={h5_min_slack} h5_lb2_negative={total_h5_lb2neg}",
        f"h4_t0_rows={total_h4t0} dqm2_rho0_rows={total_dqm2} dqm2_rho0_viol={total_dqm2_viol}",
        f"cross_check_box_2_9_K5_hash={cs['hash']}",
        f"certificate_sha256={sha}",
    ]
    with open(os.path.join(HERE, "verify.out"), "w") as f:
        f.write("\n".join(out_lines) + "\n")
    print("\n".join(out_lines))
    if any_fail:
        print("STATUS FAIL")
        sys.exit(1)
    print("STATUS PASS")
    sys.exit(0)

if __name__ == "__main__":
    main()
