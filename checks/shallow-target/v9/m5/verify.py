#!/usr/bin/env python3
"""
Exact verifier for member m5 (direction d7), shallow-target-5, swarm smxyums1w.

"Profile-coordinate reduction of Target (T): the T=0 slice and pair accounting"

All arithmetic is exact integer arithmetic (`int`, `math.comb`); no floating
point number occurs in any assertion or certificate value.

Usage:   python3 verify.py          (writes certificate.json, prints PASS)
Exit 0 iff every check passes.
"""
import itertools, json, os, subprocess, sys, hashlib
from math import comb

FAIL = []          # list of failed check names
COUNTS = {}        # counters written into certificate.json

def bad(name, detail=""):
    FAIL.append(name + (":" + detail if detail else ""))

# --------------------------------------------------------------------------
# 1. Semigroup invariants, computed from the definition (no Kunz shortcuts
#    except the equivalence "k vector -> Ap(S,m)"; membership is checked
#    independently from the Apéry set and the primitive set is computed from
#    the decomposition definition).
# --------------------------------------------------------------------------
def kunz_ok(m, k):
    for i in range(1, m):
        for j in range(i, m):
            r = i + j
            if r < m:
                if k[r - 1] > k[i - 1] + k[j - 1]:
                    return False
            elif r > m:
                if k[r - m - 1] > k[i - 1] + k[j - 1] + 1:
                    return False
    return True

def invariants(m, k):
    """Return dict of invariants or None if not a numerical semigroup of depth >= 2
    with max_r k_r = q = ceil(c/m)."""
    if not kunz_ok(m, k):
        return None
    w = [0] + [r + m * k[r - 1] for r in range(1, m)]
    maxw = max(w)
    c = maxw - m + 1
    if c <= 0:
        return None
    q = (c + m - 1) // m
    if q < 2:
        return None
    rho = q * m - c
    if rho < 0 or rho > m - 2:
        return None
    def inS(x):
        return x >= w[x % m]
    for x in range(c, c + m):
        if not inS(x):
            return None
    if inS(c - 1):
        return None
    dec = [False] * m                       # decomposable nonzero Apery elements
    for r in range(1, m):
        for i in range(1, m):
            d = w[r] - w[i]
            if d > 0 and inS(d):
                dec[r] = True
                break
    s = sum(1 for r in range(1, m) if dec[r])
    e = m - s
    ell = sum(1 for x in range(0, c) if inS(x))
    # primitive set P from the definition: x in S, x>0, no x = a+b with a,b in S, a,b>=1
    P = []
    for x in range(1, maxw + 1):
        if not inS(x):
            continue
        isprim = True
        for a in range(1, x // 2 + 1):
            if inS(a) and inS(x - a):
                isprim = False
                break
        if isprim:
            P.append(x)
    ep = len(P)
    n = sum(1 for x in P if x < c)
    pq = sum(1 for x in P if c <= x < c + m)
    r0 = m - 1 - rho
    d = [0] * m
    for r in range(1, m):
        b = q if r <= r0 else q - 1
        d[r] = b - k[r - 1]
    Delta = sum(d[1:])
    h = sum(1 for r in range(1, m) if d[r] > 0)
    D = Delta - h
    T = sum(1 for r in range(1, m) if dec[r] and d[r] > 0)
    aq = sum(1 for r in range(1, m) if dec[r] and d[r] == 0)
    W = e * ell - c
    W0 = n * ell - q * (m - pq) + rho
    lam = {r: (w[r] + rho) // m for r in range(1, m)}
    u = {r: (w[r] + rho) % m for r in range(1, m)}
    # profile quantities
    Lp = sum((lam[r] - 1) for r in range(1, m) if (not dec[r]) and w[r] < c and w[r] != m)
    VT = sum(d[r] for r in range(1, m) if dec[r])
    return dict(m=m, q=q, rho=rho, c=c, ell=ell, e=e, ep=ep, s=s, n=n, pq=pq,
                d=d, w=w, Delta=Delta, h=h, D=D, T=T, aq=aq, W=W, W0=W0,
                Tp=W0 + pq, Lp=Lp, VT=VT, dec=dec, lam=lam, u=u, k=list(k))

# --------------------------------------------------------------------------
# 2. The exact profile identity and Lemma A, checked on every enumerated row
# --------------------------------------------------------------------------
ident_fail = 0; lemA_fail = 0
t0_rows = 0; t0_viol = 0; t0_lemmB_fail = 0; t0_cap_fail = 0
gen_fail = 0; cap_fail = 0; pair_cnt_fail = 0
open_rows = 0; open_viol = 0; minTp_open = None; minTp_t0open = None
all_rows = 0

def check_row(iv):
    global ident_fail, lemA_fail, t0_rows, t0_viol, t0_lemmB_fail, t0_cap_fail
    global gen_fail, cap_fail, pair_cnt_fail, open_rows, open_viol
    global minTp_open, minTp_t0open, all_rows
    m, q, rho = iv['m'], iv['q'], iv['rho']
    n, s, T, aq, pq = iv['n'], iv['s'], iv['T'], iv['aq'], iv['pq']
    h, Delta, Lp, VT, Tp = iv['h'], iv['Delta'], iv['Lp'], iv['VT'], iv['Tp']
    all_rows += 1
    # (I1) recalled identities
    if iv['ell'] - q != Delta: ident_fail += 1
    if s != T + aq: ident_fail += 1
    if n != 1 + h - T: ident_fail += 1
    if m != 1 + h + pq + aq: ident_fail += 1
    if iv['W'] != iv['W0'] + pq * Delta: ident_fail += 1
    # (I2) new profile identities
    if Delta != (q - 1) * (n - 1) - Lp + VT: ident_fail += 1
    if Tp != rho + pq + n * (n - 1) * (q - 1) - n * Lp + n * VT - q * s: ident_fail += 1
    # (I3) Lemma A
    if Tp < rho + pq + n * (n - 1) + (n - q) * T - q * aq: lemA_fail += 1
    # --- pair accounting over H = {r : d_r > 0} ---
    H = [r for r in range(1, m) if iv['d'][r] > 0]
    xd = [iv['d'][r] for r in H]
    sumall = 0; nsmall = 0; sumsmall = 0
    for i in range(len(xd)):
        for j in range(i, len(xd)):
            dd = xd[i] + xd[j]
            sumall += dd
            if dd <= q - 2:
                nsmall += 1; sumsmall += dd
    if sumall != (h + 1) * Delta: pair_cnt_fail += 1
    # chosen witness pairs: first pair (i<=j) with w_i+w_j = w_r
    w = iv['w']; dec = iv['dec']; lam = iv['lam']
    summ = 0; cp1 = 0; cm1 = 0; chosen = set()
    for r in range(1, m):
        if not dec[r]:
            continue
        got = None
        for i in range(1, m):
            for j in range(i, m):
                if w[i] + w[j] == w[r]:
                    got = (i, j); break
            if got: break
        if got is None:
            gen_fail += 1; continue
        i, j = got
        kap = lam[r] - lam[i] - lam[j]
        summ += iv['d'][i] + iv['d'][j]
        if kap == 1: cp1 += 1
        if kap == -1: cm1 += 1
        if kap < -1 or kap > 1: gen_fail += 1
    sumunch = sumall - summ
    if sumunch < 0: gen_fail += 1
    if Tp != rho + pq - T * Delta + VT + sumunch + cp1 - cm1: gen_fail += 1
    if cm1 > rho: cap_fail += 1
    # B1 lower bound (recorded tool)
    unch = h * (h + 1) // 2 - s
    B1 = pq + VT + sumsmall + 2 * max(0, unch - nsmall) - T * Delta
    if B1 > Tp: gen_fail += 1
    # --- T = 0 structure and theorem (R3)/(R4) ---
    if T == 0:
        t0_rows += 1
        # every decomposable is an exact 2-sum of two elements of B
        Bset = [r for r in range(1, m) if (not dec[r]) and w[r] < iv['c'] and w[r] != m]
        if len(Bset) != n - 1: t0_lemmB_fail += 1
        if aq > comb(n, 2): t0_lemmB_fail += 1
        # every decomposable is a 2-sum of two B-elements
        for r in range(1, m):
            if dec[r]:
                okk = any(w[a] + w[b] == w[r]
                          for ii, a in enumerate(Bset) for b in Bset[ii:])
                if not okk: t0_lemmB_fail += 1
        if cm1 > rho: t0_cap_fail += 1
        if Tp < pq: t0_viol += 1
    # --- open region (q>=4, n>=3, s>=2, n<s, h>=4) ---
    if s >= 2 and n >= 3 and n < s and h >= 4:
        open_rows += 1
        if minTp_open is None or Tp < minTp_open: minTp_open = Tp
        if Tp < 0: open_viol += 1
        if T == 0 and (minTp_t0open is None or Tp < minTp_t0open): minTp_t0open = Tp

# --------------------------------------------------------------------------
# 3. Brute force census (all k-vectors, small box) - independent of the C++
print("== exact census, brute force over all k-vectors ==")
for (M, Q) in [(7, 4), (6, 5)]:
    cnt = 0
    for m in range(2, M + 1):
        if m < Q: continue
        for k in itertools.product(range(1, Q + 1), repeat=m - 1):
            if max(k) != Q: continue
            iv = invariants(m, list(k))
            if iv is None or iv['q'] != Q: continue
            cnt += 1
            check_row(iv)
    print("  box m<=%d q=%d : rows=%d" % (M, Q, cnt))
    COUNTS["brute_m<=%d_q=%d" % (M, Q)] = cnt

# ---------------------------------------------------------------- ----------
# 3b. The converse of Corollary 2.1 is FALSE (only the sufficient direction
#     is claimed): exact witness row S = <7,11,12,27>, m=7, k=(3,3,3,1,1,3).
#     It satisfies q <= n and q*alpha_q > n(n-1)+rho+p_q+(n-q)T, yet W0+p_q >= 0.
# --------------------------------------------------------------------------
iv = invariants(7, [3, 3, 3, 1, 1, 3])
if iv is None:
    bad("converse_witness_invalid")
else:
    got = (iv['m'], iv['q'], iv['rho'], iv['n'], iv['pq'], iv['T'], iv['aq'], iv['W0'], iv['Tp'])
    want = (7, 3, 0, 3, 1, 0, 3, 3, 4)
    if got != want:
        bad("converse_witness_values", repr(got))
    lhs = iv['q'] * iv['aq']
    rhs = iv['n'] * (iv['n'] - 1) + iv['rho'] + iv['pq'] + (iv['n'] - iv['q']) * iv['T']
    if not (lhs > rhs and iv['Tp'] >= 0):
        bad("converse_witness_inequality")
    print("  converse-of-Cor-2.1 witness S=<7,11,12,27>: q=%d n=%d aq=%d W0=%d pq=%d Tp=%d, q*aq=%d > %d yet Tp>=0"
          % (iv['q'], iv['n'], iv['aq'], iv['W0'], iv['pq'], iv['Tp'], lhs, rhs))
COUNTS["converse_witness_ok"] = 1

# --------------------------------------------------------------------------
# 4. Exact finite combinatorial lemma behind Theorem C (R4):
#    for all q, n, all deficit multisets x of size n-1 in [1,q-1] and all
#    subsets P of *admissible* unordered pairs (x_a+x_b in {q-1,q,q+1}):
#          q*|P| <= n*sum(x) + c_{-1}(P),
#    where c_{-1}(P) = #{ {a,b} in P : x_a+x_b = q-1 }.
# --------------------------------------------------------------------------
def multisets_range(q, parts):
    """nondecreasing tuples of length `parts` with entries in [1, q-1]"""
    if parts == 0:
        yield ()
        return
    def rec(lo, remaining, prefix):
        if remaining == 1:
            for v in range(lo, q):
                yield tuple(prefix) + (v,)
            return
        for v in range(lo, q):
            yield from rec(v, remaining - 1, prefix + [v])
    yield from rec(1, parts, [])

comb_fail = 0; comb_cases = 0
for q in range(4, 8):
    for n in range(2, 5):
        for x in multisets_range(q, n - 1):
            pairs = [(i, j) for i in range(n - 1) for j in range(i, n - 1)
                     if x[i] + x[j] in (q - 1, q, q + 1)]   # admissible witness pairs
            for r in range(len(pairs) + 1):
                for P in itertools.combinations(pairs, r):
                    cm1 = sum(1 for (i, j) in P if x[i] + x[j] == q - 1)
                    comb_cases += 1
                    if q * len(P) > n * sum(x) + cm1:
                        comb_fail += 1
print("  finite pair-accounting lemma: cases=%d failures=%d" % (comb_cases, comb_fail))
COUNTS["finite_pair_lemma_cases"] = comb_cases

# --------------------------------------------------------------------------
# 5. Compile and rerun the exact C++ census (boxes A and B), compare with the
#    saved certificate values and the SHA-256 hashes of the dumped rows.
# --------------------------------------------------------------------------
BOXES = [("A", 12, 4, 6, "boxA_open.txt.gz"), ("B", 13, 4, 5, "boxB_open.txt.gz")]
EXPECT = {
    "A": dict(valid=23032809, t0_rows=15190520, open_rows=89869, t0_open=621,
              minTp_open=4, minTp_t0open=12, minTp_t0=1, viol_open=0, viol_t0=0,
              eq_open=0, t0eq=149, t0eq_open=0,
              fail_ident=0, fail_lemA=0, fail_genident=0, fail_cap=0, fail_B1=0,
              fail_lemB=0, fail_t0pair=0),
    "B": dict(valid=17295401, t0_rows=10885478, open_rows=159688, t0_open=2312,
              minTp_open=3, minTp_t0open=8, minTp_t0=1, viol_open=0, viol_t0=0,
              eq_open=0, t0eq=112, t0eq_open=0,
              fail_ident=0, fail_lemA=0, fail_genident=0, fail_cap=0, fail_B1=0,
              fail_lemB=0, fail_t0pair=0),
}
cxx_ran = False
if os.path.exists("enum3.cpp") and subprocess.run(["which","g++"], capture_output=True).returncode == 0:
    r = subprocess.run(["g++","-O2","-o","enum3_bin","enum3.cpp"], capture_output=True)
    if r.returncode != 0:
        bad("compile_enum3", r.stderr.decode()[:200])
    else:
        for (name, M, QMIN, QMAX, gz) in BOXES:
            out = "rerun_box%s.txt" % name
            rr = subprocess.run(["./enum3_bin", str(M), str(QMIN), str(QMAX), out],
                                capture_output=True)
            txt = rr.stdout.decode()
            print("  C++ box", name, ":", txt.splitlines()[0] if txt else "(no output)")
            got = {}
            for line in txt.splitlines():
                for tok in line.split():
                    if "=" in tok:
                        kk, vv = tok.split("=", 1)
                        if vv.lstrip("-").isdigit():
                            got[kk] = int(vv)
            for kk, vv in EXPECT[name].items():
                if got.get(kk) != vv:
                    bad("box%s_%s" % (name, kk), "%r != %r" % (got.get(kk), vv))
            # saved dump hash
            if os.path.exists(gz) and os.path.exists(out):
                import gzip
                with gzip.open(gz, "rb") as gh:
                    h_saved = hashlib.sha256(gh.read()).hexdigest()
                with open(out, "rb") as fh2:
                    h_new = hashlib.sha256(fh2.read()).hexdigest()
                COUNTS["sha256_box%s_dump" % name] = h_new
                if h_saved != h_new:
                    bad("box%s_dump_hash" % name)
                os.remove(out)
            cxx_ran = True
    if os.path.exists("enum3_bin"):
        os.remove("enum3_bin")
else:
    print("  NOTE: g++ not available; C++ boxes skipped (pure-Python census above still checked)")
    COUNTS["cxx_boxes_run"] = 0
if cxx_ran:
    COUNTS["cxx_boxes_run"] = 1

# --------------------------------------------------------------------------
# 6. verdict
# --------------------------------------------------------------------------
COUNTS["brute_rows_total"] = all_rows
COUNTS["t0_rows_brute"] = t0_rows
COUNTS["open_rows_brute"] = open_rows
COUNTS["minTp_open_brute"] = minTp_open
COUNTS["minTp_t0open_brute"] = minTp_t0open
COUNTS["ident_fail"] = ident_fail
COUNTS["lemA_fail"] = lemA_fail
COUNTS["gen_fail"] = gen_fail
COUNTS["cap_fail"] = cap_fail
COUNTS["pair_cnt_fail"] = pair_cnt_fail
COUNTS["t0_viol"] = t0_viol
COUNTS["t0_lemmB_fail"] = t0_lemmB_fail
COUNTS["t0_cap_fail"] = t0_cap_fail
COUNTS["open_viol"] = open_viol
COUNTS["finite_pair_lemma_fail"] = comb_fail

checks = [("ident_fail", ident_fail), ("lemA_fail", lemA_fail), ("gen_fail", gen_fail),
          ("cap_fail", cap_fail), ("pair_cnt_fail", pair_cnt_fail), ("t0_viol", t0_viol),
          ("t0_lemmB_fail", t0_lemmB_fail), ("t0_cap_fail", t0_cap_fail),
          ("open_viol", open_viol), ("finite_pair_lemma_fail", comb_fail)]
for name, v in checks:
    if v != 0:
        bad(name, str(v))

cert = dict(certificate="m5/shallow-target-5/d7 profile-coordinate reduction",
            pass_=(len(FAIL) == 0), failures=FAIL, counts=COUNTS)
with open("certificate.json", "w") as fh:
    json.dump(cert, fh, indent=1, sort_keys=True)
print("certificate.json written")
if FAIL:
    print("FAIL:", FAIL)
    sys.exit(1)
print("PASS")
sys.exit(0)
