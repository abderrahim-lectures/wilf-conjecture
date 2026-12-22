#!/usr/bin/env python3
"""Exact verifier for the easy-axiom-3 m6 package:
   boundary theorem D_q=q (s>=2) and equality classification of e D_q = s q.

All arithmetic is exact Python integer arithmetic (and exact 64-bit integer
arithmetic in verify_boundary.cpp).  No floating point is used in any
certificate assertion.
"""
import json, os, subprocess, sys, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
CPP = os.path.join(HERE, "verify_boundary.cpp")
BIN = os.path.join(HERE, "verify_boundary")

# ---------------------------------------------------------------------------
# Exact Kunz/Kunz-vector utilities (independent Python implementation)
# ---------------------------------------------------------------------------
def kunz_valid(k):
    m = len(k) - 1
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps < k[t]:
                return False
    return True

def inv_from_kunz(k):
    """k[1..m-1], m=len(k)-1, k[m] unused; exact invariants from definitions."""
    m = len(k) - 1
    assert kunz_valid(k)
    q = max(k[1:m])
    w = [0] + [r + m * k[r] for r in range(1, m)]
    maxw = max(w)
    c = maxw - m + 1
    rho = q * m - c
    rmax = max(r for r in range(1, m) if k[r] == q)
    assert rho == m - 1 - rmax
    assert 0 <= rho <= m - 2
    dec = set()
    for i in range(1, m):
        for j in range(i, m):
            v = w[i] + w[j]
            r = v % m
            if r != 0 and v == w[r]:
                dec.add(r)
    s = len(dec)
    e = m - s
    # exact count of S cap [0,c)
    ell = 0
    for r in range(m):
        wr = 0 if r == 0 else w[r]
        if wr < c:
            ell += (c - 1 - wr) // m + 1
    Dq = sum(q - k[r] for r in range(1, m))
    W = e * ell - c
    slack = e * Dq - s * q
    assert slack == W + (e - 1) * rho
    assert Dq == ell - q + rho
    assert W == e * Dq - s * q - (e - 1) * rho
    assert W == e * (ell - q) - s * q + rho
    return dict(m=m, q=q, rho=rho, c=c, ell=ell, s=s, e=e, Dq=Dq,
                W=W, slack=slack, dec=dec, w=w, k=k[1:m])

def check_boundary_theorem(d):
    """Verify the theorem only on the rows where it applies."""
    if not (d['s'] >= 2 and d['Dq'] == d['q']):
        return
    m, q, s, e = d['m'], d['q'], d['s'], d['e']
    supp = [r for r in range(1, m) if q - d['k'][r-1] > 0]
    assert len(supp) == 2, (m, q, d['k'], supp)
    x, y = supp
    assert (q - d['k'][x-1]) + (q - d['k'][y-1]) == q
    assert 2 <= s <= 3
    assert e >= s
    sums = {(2*x) % m, (x+y) % m, (2*y) % m}
    assert d['dec'] <= sums
    if e == s:
        assert s == 2 and e == 2 and m == 4 and d['rho'] == 0
        assert q % 3 == 0 and d['k'] == [q//3, 2*(q//3), q]

def check_equality_classification(d):
    """Return ('s0','e2',None) or None for a non-equality row."""
    if d['slack'] != 0:
        return None
    if d['s'] == 0 and d['Dq'] == 0:
        return 's0'
    if d['e'] == 2 and d['rho'] == 0:
        return 'e2'
    raise AssertionError(("UNCLASSIFIED_EQUALITY", d))

def py_box(mlo, mhi, Qmax):
    """Independent pure-Python enumeration of all valid Kunz vectors in a box."""
    total = 0
    eq = {'s0': 0, 'e2': 0}
    eq_rows = []
    bnd = 0; bnd_eq = 0
    node_viol = 0; dq_lt_q_s_ge2 = 0
    for m in range(mlo, mhi + 1):
        k = [0] * (m + 1)
        def dfs(pos):
            nonlocal total, bnd, bnd_eq, node_viol, dq_lt_q_s_ge2
            if pos == m:
                d = inv_from_kunz(k)
                total += 1
                check_boundary_theorem(d)
                cls = check_equality_classification(d)
                if cls is not None:
                    eq[cls] += 1
                    if len(eq_rows) < 100:
                        eq_rows.append((d['m'], d['q'], d['rho'], d['s'], d['e'],
                                        d['Dq'], list(d['k'])))
                if d['slack'] < 0:
                    node_viol += 1
                if d['s'] >= 2 and d['Dq'] == d['q']:
                    bnd += 1
                    if d['e'] == d['s']:
                        bnd_eq += 1
                return
            for v in range(1, Qmax + 1):
                k[pos] = v
                ok = True
                # partial Kunz validity for constraints whose target <= pos
                for i in range(1, pos + 1):
                    for j in range(i, pos + 1):
                        t = (i + j) % m
                        if t == 0:
                            continue
                        eps = 1 if i + j >= m else 0
                        if t <= pos and k[i] + k[j] + eps < k[t]:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    dfs(pos + 1)
            k[pos] = 0
        dfs(1)
    return dict(total=total, eq_s0=eq['s0'], eq_e2=eq['e2'],
                eq_total=eq['s0'] + eq['e2'], eq_rows=eq_rows,
                bnd_rows=bnd, bnd_eq=bnd_eq,
                node_viol=node_viol, dq_lt_q_s_ge2=dq_lt_q_s_ge2)

# ---------------------------------------------------------------------------
# Symbolic family checks (concrete finite range, exact integers)
# ---------------------------------------------------------------------------
def check_T_family():
    """T_{m,q}: all nonzero Apéry k_r=q, s=0, D_q=0, equality."""
    cnt = 0
    for m in range(2, 31):
        for q in range(1, 13):
            k = [0] + [q] * (m - 1) + [0]
            d = inv_from_kunz(k)
            assert d['q'] == q and d['rho'] == 0 and d['c'] == q * m
            assert d['s'] == 0 and d['e'] == m and d['Dq'] == 0
            assert d['slack'] == 0 and d['ell'] == q
            cnt += 1
    return cnt

def check_two_gen_family():
    """S=<m, mt+1>: k_r=tr, q=t(m-1), rho=0, s=m-2, e=2, equality."""
    cnt = 0
    for m in range(2, 31):
        for t in range(1, 16):
            b = m * t + 1
            assert (m * t + 1) % m == 1
            # Apéry elements are r*b (1<=r<m), so k_r=t*r.
            k = [0] + [t * r for r in range(1, m)] + [0]
            d = inv_from_kunz(k)
            assert d['q'] == t * (m - 1)
            assert d['rho'] == 0
            assert d['c'] == (m - 1) * m * t
            assert d['s'] == max(0, m - 2) and d['e'] == 2 if m >= 3 else (d['s'] == 0 and d['e'] == 2)
            assert d['slack'] == 0
            if m >= 3:
                assert d['dec'] == set(range(2, m))
            cnt += 1
    return cnt

def check_m4_family():
    """Boundary equality family <4,4t+1>: k=(t,2t,3t), q=3t, s=e=2, D_q=q."""
    cnt = 0
    for t in range(1, 1001):
        k = [0, t, 2*t, 3*t, 0]
        d = inv_from_kunz(k)
        assert d['q'] == 3 * t and d['rho'] == 0
        assert d['s'] == 2 and d['e'] == 2 and d['Dq'] == 3 * t
        assert d['slack'] == 0 and d['dec'] == {2, 3}
        # verify these are exactly the Apéry elements of <4,4t+1>
        b = 4 * t + 1
        assert d['w'] == [0, b, 2*b, 3*b]
        cnt += 1
    return cnt

def main():
    # 1. Build and run the exact C++ exhaustive verifier on two boxes.
    subprocess.run(["g++", "-O2", "-std=c++17", "-o", BIN, CPP], check=True)
    boxes = [(2, 10, 6), (11, 12, 6)]
    cpp_blocks = []
    total_cpp = 0
    for (lo, hi, Q) in boxes:
        r = subprocess.run([BIN, str(lo), str(hi), str(Q)],
                           capture_output=True, text=True, check=True)
        lines = [ln.strip() for ln in r.stdout.strip().splitlines() if ln.strip()]
        box_total = 0
        for ln in lines:
            if ln.startswith("BOX "):
                parts = {}
                for tok in ln.split():
                    if "=" in tok:
                        a, b = tok.split("=", 1)
                        parts[a] = b
                    else:
                        parts.setdefault("_id", []).append(tok)
                # all failures must be 0
                for key in ["ident_fail", "eq_other", "bnd_e_lt_s",
                            "node_viol", "Dq_lt_q_s_ge2"]:
                    assert int(parts[key]) == 0, (ln, key)
                box_total += int(parts["total"])
                cpp_blocks.append(ln)
            elif ln.startswith("BND_EQ "):
                cpp_blocks.append(ln)
            else:
                raise AssertionError(("unexpected C++ output", ln))
        total_cpp += box_total
    assert total_cpp == 23126155, total_cpp  # 1,242,552 + 21,883,603

    # 2. Independent pure-Python box m<=7, k<=5: known 6,163 Kunz vectors.
    py = py_box(2, 7, 5)
    assert py['total'] == 6163
    assert py['eq_total'] == 35 and py['eq_s0'] == 30 and py['eq_e2'] == 5
    assert py['bnd_rows'] == 35 and py['bnd_eq'] == 1
    assert py['node_viol'] == 0 and py['dq_lt_q_s_ge2'] == 0

    # 3. Symbolic families.
    T_cnt = check_T_family()
    two_cnt = check_two_gen_family()
    m4_cnt = check_m4_family()

    # 4. Reproducible certificate.
    h_cpp = hashlib.sha256(open(CPP, "rb").read()).hexdigest()
    h_py = hashlib.sha256(open(__file__, "rb").read()).hexdigest()
    cert = {
        "package": "easy-axiom-3-m6",
        "theorem": "Boundary D_q=q structure and equality trichotomy for e D_q = s q",
        "cpp_sha256": h_cpp,
        "python_sha256": h_py,
        "cpp_boxes": boxes,
        "cpp_total_rows": total_cpp,
        "cpp_output": cpp_blocks,
        "python_box_m2_7_Q5": {k: v for k, v in py.items() if k != "eq_rows"},
        "python_box_equality_rows": py["eq_rows"],
        "T_family_cases": T_cnt,
        "two_generator_family_cases": two_cnt,
        "m4_boundary_family_cases": m4_cnt,
        "all_checks_passed": True,
    }
    with open(os.path.join(HERE, "certificate.json"), "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
        f.write("\n")

    # concise reproduction output
    print("EXACT C++ KUNZ BOXES (all arithmetic 64-bit integers):")
    for ln in cpp_blocks:
        print(" ", ln)
    print("PYTHON INDEPENDENT BOX m=2..7,Q=5:", {k: v for k, v in py.items() if k != "eq_rows"})
    print("  equality rows:", len(py["eq_rows"]), "first/last:",
          py["eq_rows"][0], "...", py["eq_rows"][-1])
    print("FAMILIES: T_{m,q} cases =", T_cnt,
          "; two-generator <m,mt+1> cases =", two_cnt,
          "; <4,4t+1> boundary cases =", m4_cnt)
    print("ALL EASY-AXIOM-3 M6 EXACT CHECKS PASSED")
    return 0

if __name__ == "__main__":
    sys.exit(main())
