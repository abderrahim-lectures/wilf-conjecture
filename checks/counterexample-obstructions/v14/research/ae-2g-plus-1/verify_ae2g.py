#!/usr/bin/env python3
"""Exact verifier for the S6 (Hellus-Hubl-Rechenauer) a_e=2g+1 package.

All arithmetic is exact integer arithmetic (Python int; no floats anywhere).
It checks:
  * source locators (exact lines + verbatim whitespace-normalized fragments);
  * exact enumeration of all numerical semigroups of genus <= 16 via Kunz
    vectors, cross-checked on genus <= 12 against an independent semigroup-tree
    enumeration;
  * the S6 definitions, Proposition 2.3, Lemma 5.2, Theorem 5.3 and the
    auxiliary Lemma 2.1 / Remark 5.4 statements in the project's series
    notation, on every class semigroup in the exhaustive range and on
    explicitly constructed large-genus families (both boundary branches);
  * exact class identities and transfer formulas for S <-> S' and S <-> T;
  * named MEMORY/paper families, boundary families, and residual frontier /
    open-node checks;
  * hashes and positive controls.
"""
import hashlib, json, os, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT.joinpath("sources", "ae-2g-plus-1-2026.txt")
OUTDIR = Path(__file__).resolve().parent
CERTDIR = OUTDIR.joinpath("certificates")

def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()

def sha256_file(p):
    return sha256_bytes(Path(p).read_bytes())

def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))

# ---------------------------------------------------------------- definitions
class NS:
    """Numerical semigroup from minimal generators or from a membership predicate."""
    def __init__(self, gens=None, mem=None, m_hint=None):
        if gens is not None:
            gs = sorted(set(int(x) for x in gens))
            assert gs and gs[0] >= 1
            if gs[0] == 1:
                self.m = 1; self.w = [0]; self.c = 0; self.F = -1; self.g = 0
                self._from_ap()
                return
            self.m = gs[0]
            # exact Dijkstra on residues
            import heapq
            dist = [None] * self.m
            dist[0] = 0
            heap = [(0, 0)]
            while heap:
                d, r = heapq.heappop(heap)
                if d != dist[r]: continue
                for a in gs:
                    nr = (r + a) % self.m
                    nd = d + a
                    if dist[nr] is None or nd < dist[nr]:
                        dist[nr] = nd
                        heapq.heappush(heap, (nd, nr))
            assert all(d is not None for d in dist), "generators do not give a numerical semigroup"
            self.w = dist
            self._from_ap()
            return
        assert mem is not None
        self._mem_pred = mem
        if m_hint is not None:
            self.m = int(m_hint)
        else:
            v = 1
            while not mem(v): v += 1
            self.m = v
        if self.m == 1:
            self.w = [0]; self.c = 0; self.F = -1; self.g = 0
            self._from_ap()
            return
        w = []
        for r in range(self.m):
            x = r
            while not mem(x):
                x += self.m
            w.append(x)
        self.w = w
        self._from_ap()

    def _from_ap(self):
        self.c = max(self.w) - self.m + 1
        self.F = self.c - 1
        if self.m == 1:
            self.g = 0
        else:
            self.g = sum((self.w[r] - r) // self.m for r in range(self.m))
        # primitive set via Apéry lemma: P = {m} u {w_r != 0 : w_r not sum of two nonzero w_i}
        if self.m == 1:
            self.P = [1]
        else:
            nz = [self.w[r] for r in range(1, self.m)]
            nzset = set(nz)
            dec = set()
            for i in range(len(nz)):
                for j in range(i, len(nz)):
                    s = nz[i] + nz[j]
                    if s in nzset: dec.add(s)
            self.P = sorted([self.m] + [x for x in nz if x not in dec])
        self.e = len(self.P)
        self.Pset = set(self.P)

    def mem(self, x):
        if x < 0: return False
        if x == 0: return True
        if self.m == 1: return True
        r = x % self.m
        return x >= self.w[r]

    def decomposable(self, x):
        """Raw definition x in S^* + S^* (only called on genus<=16 instances)."""
        if x <= 0 or not self.mem(x): return False
        # positive S elements are >= m
        for a in range(self.m, x - self.m + 1):
            if self.mem(a) and self.mem(x - a):
                return True
        return False

    def raw_primitive_set(self):
        if self.m == 1: return [1]
        c = self.c
        P = []
        for x in range(self.m, c + self.m):
            if self.mem(x) and not self.decomposable(x):
                P.append(x)
        return P

    def pf_set(self):
        """Pseudo-Frobenius elements: p not in S, p+s in S for all s in S^+.
        It suffices to test generators P."""
        if self.m == 1: return []
        res = []
        for p in range(1, self.c):
            if not self.mem(p):
                if all(self.mem(p + a) for a in self.P):
                    res.append(p)
        return res

    def is_symmetric(self):
        if self.m == 1: return True
        F = self.F
        for x in range(0, F + 1):
            if self.mem(x) == self.mem(F - x):
                return False
        return True

    def invariants(self, verify_raw=False):
        m = self.m
        if m == 1:
            return dict(m=1, F=-1, c=0, g=0, e=1, P=[1], ell=0, n=0,
                        q=0, rho=0, p_q=0, d_q=0, alpha=[], W0=0, W=0,
                        X=[0], L=[0] if False else [], Dq=[])
        c = self.c; q = (c + m - 1) // m; rho = q * m - c
        L = [x for x in range(c) if self.mem(x)]
        ell = len(L)
        n = sum(1 for p in self.P if p < c)
        Iq = list(range(c, c + m))
        p_q = sum(1 for p in self.P if c <= p < c + m)
        assert p_q + n == self.e
        assert all(self.mem(x) for x in Iq)
        Dq = [x for x in Iq if x not in self.Pset]
        d_q = len(Dq)
        assert d_q == m - p_q
        X = sorted(set(self.w))
        # alpha_j
        alpha = []
        Xs = []
        for j in range(q + 1):
            lo = j * m - rho; hi = (j + 1) * m - rho
            Xj = [x for x in X if lo <= x < hi]
            Xs.append(Xj)
            if j < q:
                alpha.append(len(Xj))
            else:
                alpha.append(sum(1 for x in Xj if x not in self.Pset))
        W0 = n * ell - q * d_q + rho
        W = self.e * ell - c
        assert W == W0 + p_q * (ell - q)
        if verify_raw:
            assert self.raw_primitive_set() == self.P
            assert all(x not in self.Pset for x in Dq)
        return dict(m=m, F=self.F, c=c, g=self.g, e=self.e, P=list(self.P),
                    ell=ell, n=n, q=q, rho=rho, p_q=p_q, d_q=d_q,
                    alpha=alpha, W0=W0, W=W, X=X, L=L, Dq=Dq, Xs=Xs)

# --------------------------------------------------------------- enumeration
def enum_kunz(maxg):
    """All numerical semigroups of genus <= maxg except N, as (m, kunz tuple)."""
    out = []
    for m in range(2, maxg + 2):
        x = [0] * m
        def rec(i, s):
            if i == m:
                out.append((m, tuple(x[1:])))
                return
            for v in range(1, maxg - s + 1):
                x[i] = v
                good = True
                for a in range(1, i + 1):
                    for b in range(a, i + 1):
                        rr = a + b
                        if rr < m:
                            if rr <= i and x[rr] > x[a] + x[b]:
                                good = False; break
                        else:
                            rr -= m
                            if rr >= 1 and rr <= i and x[rr] > x[a] + x[b] + 1:
                                good = False; break
                    if not good: break
                if good:
                    rec(i + 1, s + v)
                x[i] = 0
        rec(1, 0)
    return out

def ns_from_kunz(m, x):
    w = [0] + [r + m * x[r - 1] for r in range(1, m)]
    S = NS.__new__(NS)
    S.m = m; S.w = w; S._from_ap()
    return S

def enum_tree(maxg):
    """Independent semigroup-tree enumeration of all semigroups genus <= maxg.
    Root N (genus 0); genus-1 seed <2,3>; children of S are S\\{p} for
    p in P(S) with p > F(S)."""
    root = NS(gens=[1])
    levels = {0: [root], 1: [NS(gens=[2, 3])]}
    for g in range(1, maxg):
        nxt = []
        for S in levels[g]:
            F = S.F
            for p in S.P:
                if p > F:
                    T = NS(mem=lambda v, S=S, p=p: S.mem(v) and v != p)
                    nxt.append(T)
        levels[g + 1] = nxt
    out = []
    for g in range(0, maxg + 1):
        out.extend(levels[g])
    return out, [len(levels[g]) for g in range(maxg + 1)]

# ---------------------------------------------------------------- source check
def norm_ws(s):
    return "".join(s.split())

LOCATORS = [
    ("S6 standing notation", 71, 74, "Throughout this paper S ="),
    ("Lemma 2.1", 76, 78, "Lemma 2.1. In the above situation"),
    ("Proposition 2.2", 100, 104, "Proposition 2.2. Let S"),
    ("Proposition 2.3", 121, 124, "Proposition 2.3. Let S"),
    ("Lemma 2.4", 143, 144, "Lemma 2.4. Let S"),
    ("Remark 2.5", 151, 156, "Remark 2.5. The symmetric numerical semigroup"),
    ("Corollary 2.6", 159, 161, "Corollary 2.6."),
    ("reflected gaps and Apery definitions", 163, 176, "is called the set of reflected gaps"),
    ("Proposition 2.7", 182, 187, "Proposition 2.7."),
    ("Remark 2.8", 247, 259, "Remark 2.8."),
    ("Remark 2.9", 260, 266, "Remark 2.9."),
    ("Lemma 3.1", 272, 273, "Lemma 3.1."),
    ("Corollary 3.2", 281, 282, "Corollary 3.2."),
    ("Theorem 4.1", 321, 325, "Theorem 4.1 (Wilf’s inequality)"),
    ("Remark 4.2", 330, 374, "Remark 4.2."),
    ("Remark 4.2 display (8)", 371, 372, "(8)"),
    ("distinguished set of gaps definition", 401, 405, "A set D of gaps of S is called"),
    ("Lemma 5.1", 407, 410, "Lemma 5.1."),
    ("Section 5 T setup", 425, 427, "nontrivial"),
    ("Lemma 5.2", 429, 430, "Lemma 5.2."),
    ("Theorem 5.3", 449, 453, "Theorem 5.3 (Wilf’s inequality)"),
    ("Remark 5.4", 487, 488, "Remark 5.4."),
]

def check_locators():
    lines = SRC.read_text().split("\n")
    out = []
    bad = []
    for label, a, b, frag in LOCATORS:
        seg = "\n".join(lines[a - 1:b])
        ok = norm_ws(frag) in norm_ws(seg)
        out.append(dict(label=label, lines=[a, b], fragment=frag, ok=ok))
        if not ok:
            bad.append((label, a, b, frag))
    if bad:
        raise AssertionError("source locator failures: %r" % (bad,))
    return out

# ------------------------------------------------------------ S6 test helpers
def prop22_bijective(S, inv=None):
    g = S.g
    if g == 0:
        return True
    # domain {1,...,2g} cap S, codomain {1,...,2g} \ S
    dom = [x for x in range(1, 2 * g + 1) if S.mem(x)]
    gaps = [x for x in range(1, 2 * g + 1) if not S.mem(x)]
    imgs = [2 * g + 1 - x for x in dom]
    return len(imgs) == len(set(imgs)) and sorted(imgs) == sorted(gaps)

def ss_from_largest_primitives(S):
    """Return (largest primitive a_e, S' = S \\ {a_e} as NS)."""
    a = S.P[-1]
    Sp = NS(mem=lambda v, S=S, a=a: S.mem(v) and v != a)
    return a, Sp

def check_lemma51_bound(S, D):
    """g(S)/(F(S)+1) <= d/(d+1) for a distinguished gap set D."""
    d = len(D)
    return S.g * (d + 1) <= d * (S.c)

def distinguished_gaps_ok(T, D):
    """Literally: for every gap a of T there is s in T (s>=0) with a+s in D."""
    Dset = set(D)
    for a in range(1, T.c):
        if not T.mem(a):
            ok = False
            for s in range(0, T.c + 1):
                if T.mem(s) and (a + s) in Dset:
                    ok = True; break
            if not ok:
                return False
    return True

def class_record(S, stats, certify_records=None, verify_raw=True):
    """Verify every S6/transfer statement for a class semigroup S.
    stats is a dict of counters; raises AssertionError on any failure."""
    invS = S.invariants(verify_raw=False)
    m = invS["m"]; c = invS["c"]; F = invS["F"]; g = invS["g"]
    e = invS["e"]; ell = invS["ell"]; n = invS["n"]
    q = invS["q"]; rho = invS["rho"]; p_q = invS["p_q"]; d_q = invS["d_q"]
    W0 = invS["W0"]; W = invS["W"]
    P = invS["P"]; a = P[-1]
    stats["class_semigroups"] += 1
    if verify_raw:
        assert S.raw_primitive_set() == P
    # class definition and boundary
    assert a == 2 * g + 1, ("not class", m, g, a)
    assert rho == q * m - c and 0 <= rho < m
    if a > 2 * m:
        stats["boundary_gt"] += 1
    elif a < 2 * m:
        stats["boundary_lt"] += 1
    else:
        stats["boundary_eq"] += 1
        raise AssertionError("a_e = 2m is impossible for a_e = 2g+1 odd")
    # Prop 2.2 bijection
    assert prop22_bijective(S, invS)
    stats["prop22_bijection"] += 1
    # Prop 2.3 symmetric partner S'
    a2, Sp = ss_from_largest_primitives(S)
    assert a2 == a
    assert Sp.m == m, ("m(S') != m(S)", m, Sp.m)
    assert Sp.is_symmetric(), ("S' not symmetric", m, P)
    assert Sp.g == g + 1, ("g(S')", Sp.g, g)
    assert Sp.F == a, ("F(S')", Sp.F, a)
    if e == 2:
        assert m == 2 and Sp.P == [2, a + 2], ("e=2 partner form", m, Sp.P, a)
    else:
        assert Sp.P == P[:-1], ("e>2 partner gens", P, Sp.P)
    stats["prop23_partner"] += 1
    # C1-C5 universal class identities
    assert F == 2 * g + 1 - m
    assert c == 2 * g + 2 - m
    assert ell == g - m + 2
    assert c == 2 * ell + m - 2
    assert W == e * ell - c == (e - 2) * ell - m + 2
    assert W0 == W - p_q * (ell - q)
    assert W0 == (n - 2) * ell - m + 2 + q * p_q
    assert c - 2 * ell == m - 2  # duality defect d = m-2 on the class
    assert W == (e - 2) * ell - (m - 2)
    assert W0 - rho == n * ell - q * d_q
    assert W0 >= 0, ("W0 >= 0", m, P)
    assert W >= 0, ("W >= 0", m, P)
    assert d_q == m - p_q and n + p_q == e
    assert p_q >= 1 and d_q >= 0
    stats["class_identities"] += 1
    # S' invariants and increments (all class, both boundary branches)
    invSp = Sp.invariants(verify_raw=False)
    eps = 1 if m == 2 else 0
    assert invSp["c"] == c + m
    assert invSp["q"] == q + 1
    assert invSp["rho"] == rho
    assert invSp["ell"] == ell + m - 1
    assert invSp["n"] == e - 1
    assert invSp["p_q"] == eps, ("S' p_q'", invSp["p_q"], eps)
    assert invSp["d_q"] == m - eps
    # e' = e-1 for m>=3, e'=2 for m=2 (Prop 2.3); n'=e-1 both
    assert invSp["e"] == (2 if m == 2 else e - 1)
    if m >= 3:
        assert invSp["g"] == g + 1 and invSp["e"] == e - 1
        assert invSp["W"] == invSp["W0"] == (e - 3) * (g + 1)
    else:
        assert invSp["W"] == invSp["W0"] == 0
    dW0_sp = (p_q - 1) * ell + (e - 1) * (m - 1) - m - q * p_q + (q + 1) * eps
    assert invSp["W0"] - W0 == dW0_sp, ("dW0 S'", invSp["W0"] - W0, dW0_sp)
    assert invSp["n"] - n == p_q - 1
    assert invSp["d_q"] - d_q == p_q - eps
    assert invSp["ell"] - ell == m - 1
    assert invSp["q"] - q == 1 and invSp["rho"] == rho
    if m >= 3:
        dW_sp = (e - 1) * (m - 1) - m - ell
    else:
        dW_sp = 0
    assert invSp["W"] - W == dW_sp, ("dW S'", invSp["W"] - W, dW_sp)
    stats["transfer_sym_partner"] += 1
    # T = S union {F(S)}
    T = NS(mem=lambda v, S=S, F=F: S.mem(v) or v == F)
    invT = T.invariants(verify_raw=False)
    if a > 2 * m:
        # s_+ = min(S cap (m,infinity)) = min(a_2,2m)
        s_plus = next(v for v in range(m + 1, 2 * m + 1) if S.mem(v))
        delta = s_plus - m
        assert 1 <= delta <= m
        assert invT["m"] == m
        assert invT["c"] == c - delta
        eps_q = 1 if rho + delta >= m else 0
        qT = q - eps_q
        rhoT = rho + delta - m * eps_q
        assert invT["q"] == qT and invT["rho"] == rhoT
        assert invT["ell"] == ell + 1 - delta
        assert invT["e"] == e
        # Lemma 5.2 minimal generators of T
        PT_expected = sorted(P[:-1] + [a - m])
        assert invT["P"] == PT_expected, ("Lemma 5.2 P(T)", m, P, invT["P"])
        # r_T strip count and n_T,d_T,p_T
        cT = c - delta
        rT = sum(1 for p in P if cT <= p < c)
        assert invT["n"] == n - rT
        assert invT["d_q"] == d_q - rT
        assert invT["p_q"] == p_q + rT
        assert d_q - rT >= 0 and n - rT >= 0 and rT >= 0
        assert invT["W"] - W == e - (e - 1) * delta
        dW0_T = n * (1 - delta) + rT * (qT - (ell + 1 - delta)) + eps_q * d_q + delta - m * eps_q
        assert invT["W0"] - W0 == dW0_T, ("dW0 T", m, invT["W0"] - W0, dW0_T)
        # Theorem 5.3 / Wilf and distinguished set D = PF(T)
        assert invT["W"] >= 0
        assert invT["e"] * invT["g"] <= (invT["e"] - 1) * (invT["F"] + 1)
        D = sorted(set([a - 2 * m] + [a - p for p in P[1:-1]]))
        assert len(D) == e - 1
        assert all((not T.mem(x)) and x > 0 for x in D), ("D not gaps of T", m, D)
        assert distinguished_gaps_ok(T, D), ("D not distinguished", m, D)
        # Remark 5.4: D = PF(T)
        assert sorted(T.pf_set()) == D, ("Remark 5.4 PF(T)", m, T.pf_set(), D)
        assert check_lemma51_bound(T, D)
        # Lemma 5.1 bound direct
        assert T.g * (len(D) + 1) <= len(D) * (T.F + 1)
        stats["transfer_T_gt"] += 1
        stats["thm53_D_distinguished"] += 1
        stats["remark54_D_eq_PF"] += 1
    else:
        # boundary a_e < 2m : a_e = 2m-1 and S = {0} union [m,infinity)
        assert a == 2 * m - 1
        assert m >= 2 and g == m - 1 and e == m
        assert invS["ell"] == 1 and invS["n"] == 0 and q == 1 and rho == 0
        assert p_q == m and d_q == 0 and W0 == 0 and W == 0
        assert P == list(range(m, 2 * m))
        assert [x for x in range(1, 2 * m) if S.mem(x)] == list(range(m, 2 * m))
        # T gens = <m-1, m, ..., 2m-3>; for m=2 T=N
        if m == 2:
            assert T.m == 1 and T.F == -1 and invT["W"] == 0
        else:
            assert invT["m"] == m - 1
            assert invT["P"] == list(range(m - 1, 2 * m - 2))
            assert invT["c"] == m - 1 and invT["F"] == m - 2
            assert invT["g"] == m - 2 and invT["e"] == m - 1
            assert invT["q"] == 1 and invT["rho"] == 0
            assert invT["ell"] == 1 and invT["n"] == 0
            assert invT["p_q"] == m - 1 and invT["d_q"] == 0
            assert invT["W0"] == 0 and invT["W"] == 0
        stats["transfer_T_lt"] += 1
    # record output
    if certify_records is not None:
        rec = dict(m=m, g=g, c=c, F=F, e=e, ell=ell, n=n, q=q, rho=rho,
                   p_q=p_q, d_q=d_q, W0=W0, W=W, P=P,
                   Sp=dict(m=invSp["m"], g=invSp["g"], c=invSp["c"], F=invSp["F"],
                           e=invSp["e"], ell=invSp["ell"], n=invSp["n"], q=invSp["q"],
                           rho=invSp["rho"], p_q=invSp["p_q"], d_q=invSp["d_q"],
                           W0=invSp["W0"], W=invSp["W"], P=invSp["P"]),
                   T=dict(m=invT["m"], g=invT["g"], c=invT["c"], F=invT["F"],
                          e=invT["e"], ell=invT["ell"], n=invT["n"], q=invT["q"],
                          rho=invT["rho"], p_q=invT["p_q"], d_q=invT["d_q"],
                          W0=invT["W0"], W=invT["W"], P=invT["P"]))
        certify_records.append(rec)
    # new W0 bound test (conjecture W0(S) >= rho)
    if W0 < rho:
        stats["w0_lt_rho_witnesses"].append((m, g, P))
    return invS, invSp, invT

# --------------------------------------------------------------- families etc
def ns_gens_conductor(gens, T):
    """Exact NS = <gens> union [T, infinity) built from a finite generating set."""
    gens = sorted(set(int(x) for x in gens))
    m0 = min(gens)
    # adding T, T+1, ..., T+m0-1 generates every integer >= T together with m0
    allgens = sorted(set(gens) | set(range(T, T + m0)))
    return NS(gens=allgens)

def nonclass_info(S):
    inv = S.invariants()
    a = inv["P"][-1]
    is_cls = (a == 2 * inv["g"] + 1)
    return dict(m=inv["m"], g=inv["g"], F=inv["F"], c=inv["c"],
                ell=inv["ell"], n=inv["n"], e=inv["e"], q=inv["q"],
                rho=inv["rho"], p_q=inv["p_q"], d_q=inv["d_q"],
                W0=inv["W0"], W=inv["W"], a_e=a, two_g_plus_1=2 * inv["g"] + 1,
                in_class=is_cls,
                class_identity_2ell_eq_c_minus_m_plus_2=(2 * inv["ell"] == inv["c"] - inv["m"] + 2),
                class_identity_defect_eq_m_minus_2=(inv["c"] - 2 * inv["ell"] == inv["m"] - 2))

NAMED_FAMILIES = [
    ("EF_concentrated_14_22_23_56", [14, 22, 23], 56),
    ("EF_near_16_25_26_64", [16, 25, 26], 64),
    ("EF_near_17_26_28_68", [17, 26, 28], 68),
    ("EF_near_17_27_28_68", [17, 27, 28], 68),
    ("EF_near_18_28_29_72", [18, 28, 29], 72),
    ("genus221_nearness_60_91_94_98_240", [60, 91, 94, 98], 240),
    ("depth5_concentrated_m19", [19, 26, 27], 90),
    ("depth5_concentrated_m21", [21, 29, 30], 100),
    ("sparse_n5_147_253_255_262_265_648", [147, 253, 255, 262, 265], 648),
    ("bacher_14_17_19_50", [14, 17, 19], 50),
    ("bacher_14_36_37_98", [14, 36, 37], 98),
    ("bacher_50_68_69_300", [50, 68, 69], 300),
    ("bacher_62_82_90_91_304", [62, 82, 90, 91], 304),
    ("bacher_55_82_85_90_91_219", [55, 82, 85, 90, 91], 219),
    ("bacher_19_30_31_106", [19, 30, 31], 106),
    ("bacher_30_51_52_231", [30, 51, 52], 231),
    ("bacher_71_122_123_923", [71, 122, 123], 923),
    ("mixed_B3_480_witness_1920", [480, 728, 729, 732, 741, 760, 799, 1194], 1920),
    ("delgado_p6_23_39_40_138", [23, 39, 40], 138),
    ("delgado_p8_34_60_61_272", [34, 60, 61], 272),
    ("EF43_family_m10", [10, 12, 13], 32),
    ("EF43_boundary_m9_class", [9, 11, 12], 29),
    ("paper_equality_family_m6_z0", [6], 24),
    ("paper_equality_family_m2_z0_class", [2], 8),
    ("delgado_near_m3_39_40", [3, 39, 40], 138),
]

# recorded Bacher huge witnesses (exact rows from results/bacher-farey.md §4.2)
BACHER_HUGE_ROWS = [
    dict(name="bacher_huge_h16_l10", m=105046700315, c=1890840605670, q=18, rho=0,
         n=10, e=105044657350, ell=3363140, d_q=2042975, p_q=105044657340,
         W0=-3142150, W=353277998079473330),
    dict(name="bacher_huge_h73_l5", m=29181738, c=2276175564, q=78, rho=0,
         n=5, e=27828468, ell=20777601, d_q=1353275, p_q=27828463,
         W0=-1667445, W=578206528369704),
]

def check_family_ranges(stats):
    """Exact large-genus family checks for class_record."""
    fam = {}
    # A: boundary a_e=2m-1, m=2..80
    cnt = 0
    for m in range(2, 81):
        S = NS(gens=list(range(m, 2 * m)))
        assert S.P[-1] == 2 * S.g + 1 and S.P[-1] == 2 * m - 1
        class_record(S, stats, verify_raw=False)
        cnt += 1
    fam["A_boundary_interval_m2_80"] = cnt
    # B: source Remark 2.8 family <m,m+2,...,2m+1>, m=3..60
    cnt = 0
    for m in range(3, 61):
        S = NS(gens=[m] + list(range(m + 2, 2 * m + 2)))
        assert S.P[-1] == 2 * m + 1 and S.P[-1] == 2 * S.g + 1
        class_record(S, stats, verify_raw=False)
        cnt += 1
    fam["B_remark28_family_m3_60"] = cnt
    # C: two-generated S=<2,2q+1>, q=1..200
    cnt = 0
    for q in range(1, 201):
        S = NS(gens=[2, 2 * q + 1])
        assert S.P[-1] == 2 * q + 1 == 2 * S.g + 1
        class_record(S, stats, verify_raw=False)
        cnt += 1
    fam["C_two_gen_m2_q1_200"] = cnt
    # D: symmetric partner <m,b>, gcd=1, grid
    def gcd(a, b):
        while b:
            a, b = b, a % b
        return a
    cnt = 0
    for m in range(3, 26):
        for b in range(m + 1, 3 * m + 6):
            if gcd(m, b) != 1:
                continue
            Fp = m * b - m - b
            if Fp <= 0:
                continue
            S = NS(gens=[m, b, Fp])
            assert S.P[-1] == Fp == 2 * S.g + 1, (m, b, S.P, S.g)
            class_record(S, stats, verify_raw=False)
            cnt += 1
    fam["D_two_gen_partner_grid"] = cnt
    # E: paper equality family S=<m> union [4m,inf), m=2..40
    # only m=2 is class; check nonclass obstruction for all m
    obs = 0
    for m in range(2, 41):
        S = ns_gens_conductor([m], 4 * m)
        info = nonclass_info(S)
        if info["in_class"]:
            class_record(S, stats, verify_raw=False)
            assert m == 2
        else:
            assert not info["class_identity_2ell_eq_c_minus_m_plus_2"]
            obs += 1
    fam["E_equality_family_m2_40_class_m2_only"] = obs
    return fam

def verify_double_enumeration(genus=12):
    kk = enum_kunz(genus)
    kunz_sets = set()
    for m, x in kk:
        S = ns_from_kunz(m, x)
        gaps = tuple(v for v in range(1, S.c) if not S.mem(v))
        assert gaps not in kunz_sets
        kunz_sets.add(gaps)
    tree, counts = enum_tree(genus)
    # exclude N from tree
    tree_sets = set()
    for S in tree:
        if S.m == 1:
            continue
        gaps = tuple(v for v in range(1, S.c) if not S.mem(v))
        tree_sets.add(gaps)
    assert kunz_sets == tree_sets, "Kunz and tree enumeration differ"
    return counts, len(kunz_sets)

def class_m_range(q, ell):
    """All m>=2 satisfying (q-2)m < 2(ell-1) <= (q-1)m."""
    rhs = 2 * (ell - 1)
    out = []
    for m in range(2, rhs + 10):
        if (q - 2) * m < rhs <= (q - 1) * m:
            out.append(m)
    return out

def main():
    stats = {k: 0 for k in [
        "class_semigroups", "boundary_gt", "boundary_lt", "boundary_eq",
        "prop22_bijection", "prop23_partner", "class_identities",
        "transfer_sym_partner", "transfer_T_gt", "transfer_T_lt",
        "thm53_D_distinguished", "remark54_D_eq_PF"]}
    stats["w0_lt_rho_witnesses"] = []
    locs = check_locators()

    # ---------- positive controls (exact expected invariants) ----------
    controls = {}
    def ctrl(name, S, expect):
        inv = S.invariants(verify_raw=True)
        for k, v in expect.items():
            assert inv[k] == v, (name, k, inv[k], v)
        controls[name] = {k: inv[k] for k in ("m","F","c","g","e","ell","n","q","rho","p_q","d_q","W0","W")}
        controls[name]["P"] = inv["P"]
    ctrl("N", NS(gens=[1]), dict(m=1, F=-1, c=0, g=0, e=1, ell=0, q=0, rho=0, W0=0, W=0))
    ctrl("class_23_boundary", NS(gens=[2,3]), dict(m=2, g=1, c=2, q=1, rho=0, ell=1, n=0, e=2, p_q=2, d_q=0, W0=0, W=0))
    ctrl("class_25_boundary", NS(gens=[2,5]), dict(m=2, g=2, c=4, q=2, rho=0, ell=2, n=1, e=2, p_q=1, d_q=1, W0=0, W=0))
    ctrl("class_345_boundary", NS(gens=[3,4,5]), dict(m=3, g=2, c=3, q=1, rho=0, ell=1, n=0, e=3, p_q=3, d_q=0, W0=0, W=0))
    ctrl("class_357", NS(gens=[3,5,7]), dict(m=3, g=3, c=5, q=2, rho=1, ell=2, n=1, e=3, p_q=2, d_q=1, W0=1, W=1))
    ctrl("class_4679", NS(gens=[4,6,7,9]), dict(m=4, g=4, c=6, q=2, rho=2, ell=2, n=1, e=4, p_q=3, d_q=1, W0=2, W=2))
    ctrl("class_4511", NS(gens=[4,5,11]), dict(m=4, g=5, c=8, q=2, rho=0, ell=3, n=2, e=3, p_q=1, d_q=3, W0=0, W=1))
    ctrl("class_29", NS(gens=[2,9]), dict(m=2, g=4, c=8, q=4, rho=0, ell=4, n=1, e=2, p_q=1, d_q=1, W0=0, W=0))
    ctrl("nonclass_14_22_23_56", ns_gens_conductor([14,22,23],56),
         dict(m=14, g=43, c=56, q=4, rho=0, ell=13, n=3, e=7, p_q=4, d_q=10, W0=-1, W=35))
    ctrl("nonclass_19_26_27_90", ns_gens_conductor([19,26,27],90),
         dict(m=19, g=67, c=90, q=5, rho=5, ell=23, n=3, e=7, p_q=4, d_q=15, W0=-1, W=71))
    ctrl("nonclass_5_7", NS(gens=[5,7]),
         dict(m=5, g=12, c=24, q=5, rho=1, ell=12, n=2, e=2, p_q=0, d_q=5, W0=0, W=0))

    # ---------- independent double enumeration (tree vs Kunz, genus<=12) ----------
    tree_counts, n_kunz12 = verify_double_enumeration(12)
    expected_tree = [1,1,2,4,7,12,23,39,67,118,204,343,592]
    assert tree_counts == expected_tree and n_kunz12 == 1413 - 1

    # ---------- exhaustive enum and statement checks genus <= 18 ----------
    GENUS = 18
    ks = enum_kunz(GENUS)
    genus_counts = {}
    class_records = []
    proper_genus_zero = 0
    lemma21_checked = 0
    prop22_checked = 0
    prop23_checked = 0
    a_e_2m_found = 0
    nonclass_count = 0
    for m, x in ks:
        S = ns_from_kunz(m, x)
        genus_counts[S.g] = genus_counts.get(S.g, 0) + 1
        a = S.P[-1]
        assert a <= 2 * S.g + 1
        lemma21_checked += 1
        cls = (a == 2 * S.g + 1)
        if 2 * m in S.P:
            a_e_2m_found += 1
        b22 = prop22_bijective(S)
        assert b22 == cls
        prop22_checked += 1
        if S.g <= 12:
            # Prop 2.3 both directions on all genus<=12 semigroups
            Sp = NS(mem=lambda v, S=S, a=a: S.mem(v) and v != a)
            assert Sp.is_symmetric() == cls
            prop23_checked += 1
        if cls:
            class_record(S, stats, certify_records=class_records,
                         verify_raw=(S.g <= 12))
        else:
            nonclass_count += 1
    total_proper = len(ks)
    assert a_e_2m_found == 0
    # expected genus counts for proper semigroups genus<=18
    expected_proper = [1,2,4,7,12,23,39,67,118,204,343,592,1001,1693,2857,4806,8045,13467]
    for g in range(1, 19):
        assert genus_counts[g] == expected_proper[g - 1], (g, genus_counts[g])
    # canonical record hash
    CERTDIR.mkdir(parents=True, exist_ok=True)
    rec_path = CERTDIR.joinpath("class_records_genus18.jsonl")
    with open(rec_path, "w") as f:
        for r in class_records:
            f.write(canon(r) + "\n")
    records_sha = sha256_file(rec_path)

    # ---------- large-genus family ranges ----------
    fam_stats = {k: 0 for k in stats}
    fam_stats["w0_lt_rho_witnesses"] = []
    fam = check_family_ranges(fam_stats)

    # ---------- named MEMORY/paper families ----------
    named_stats = {k: 0 for k in stats}
    named_stats["w0_lt_rho_witnesses"] = []
    named_rows = []
    for name, gens, T in NAMED_FAMILIES:
        S = ns_gens_conductor(gens, T)
        info = nonclass_info(S)
        row = dict(name=name, gens=gens, T=T)
        row.update({k: info[k] for k in ("m","g","c","F","q","rho","ell","n","e",
                                          "p_q","d_q","W0","W","a_e","two_g_plus_1",
                                          "in_class")})
        if info["in_class"]:
            class_record(S, named_stats, verify_raw=False)
        assert info["in_class"] == info["class_identity_2ell_eq_c_minus_m_plus_2"] or info["in_class"] == False
        if not info["in_class"]:
            # the class identities are obstructions; record which fail
            row["fail_2ell_eq_c_m_plus_2"] = not info["class_identity_2ell_eq_c_minus_m_plus_2"]
            row["fail_defect_eq_m_minus_2"] = not info["class_identity_defect_eq_m_minus_2"]
        named_rows.append(row)
    # Bacher huge recorded rows: class identity obstruction exact
    for r in BACHER_HUGE_ROWS:
        lhs = 2 * r["ell"]
        rhs = r["c"] - r["m"] + 2
        assert lhs != rhs, "huge Bacher row unexpectedly satisfies class identity"
        r2 = dict(r)
        r2["fail_2ell_eq_c_m_plus_2"] = True
        r2["W_check"] = (r["W0"] + r["p_q"] * (r["ell"] - r["q"]) == r["W"])
        assert r2["W_check"]
        named_rows.append(r2)
    # class intersects paper equality family only at m=2,z=0 (<2,9>)
    assert any(r["name"] == "paper_equality_family_m2_z0_class" and r["in_class"] for r in named_rows)
    assert all(not r["in_class"] for r in named_rows if r["name"] == "paper_equality_family_m6_z0")

    # ---------- W0 bounds / sign transfer statistics ----------
    all_records = []
    # class_records already list dicts with W0/W etc; recompute mins
    minW0 = min(r["W0"] for r in class_records)
    minW = min(r["W"] for r in class_records)
    minW0_sp = min(r["Sp"]["W0"] for r in class_records)
    minW_sp = min(r["Sp"]["W"] for r in class_records)
    minW0_T = min(r["T"]["W0"] for r in class_records if r["T"]["m"] > 1)
    minW_T = min(r["T"]["W"] for r in class_records if r["T"]["m"] > 1)
    minW0_minus_rho = min(r["W0"] - r["rho"] for r in class_records)
    min_W0_minus_T = min(r["T"]["W0"] - r["W0"] for r in class_records if r["T"]["m"] > 1)
    max_W0_minus_T = max(r["T"]["W0"] - r["W0"] for r in class_records if r["T"]["m"] > 1)
    # equality cases W0=0 with rho>0 etc
    w0zero = sum(1 for r in class_records if r["W0"] == 0)
    w0rho = sum(1 for r in class_records if r["W0"] == r["rho"])
    # m8 equality classifications (exhaustive genus <=18):
    # W=0 iff S={0} U [m,inf) or S=<2,2g+1>;
    # W0=0 iff one of those two or S=<m,m+1,m^2-m-1> (m>=4).
    Wzero = sum(1 for r in class_records if r["W"] == 0)
    zero_ok = 0
    for r in class_records:
        is_boundary = (r["q"] == 1 and r["ell"] == 1 and r["n"] == 0 and r["P"] == list(range(r["m"], 2 * r["m"])))
        is_m2 = (r["m"] == 2)
        is_third = (r["e"] == 3 and r["n"] == 2 and r["p_q"] == 1 and r["m"] >= 4 and
                    r["P"] == [r["m"], r["m"] + 1, r["m"] * r["m"] - r["m"] - 1] and
                    r["g"] == r["m"] * (r["m"] - 1) // 2 - 1)
        if r["W"] == 0:
            assert is_boundary or is_m2, ("W=0 classification", r)
        if r["W0"] == 0:
            assert is_boundary or is_m2 or is_third, ("W0=0 classification", r)
            zero_ok += 1
    assert zero_ok == w0zero
    # duality defect identity and open-node d<=2ell test on class e<m
    max_defect_minus_2ell_em = None
    max_defect_witness = None
    for r in class_records:
        defect = r["c"] - 2 * r["ell"]
        assert defect == r["m"] - 2
        if r["e"] < r["m"]:
            val = defect - 2 * r["ell"]
            if max_defect_minus_2ell_em is None or val > max_defect_minus_2ell_em:
                max_defect_minus_2ell_em = val
                max_defect_witness = dict(m=r["m"], g=r["g"], e=r["e"], ell=r["ell"],
                                          q=r["q"], rho=r["rho"], defect=defect,
                                          W0=r["W0"], W=r["W"], P=r["P"],
                                          d_minus_2ell=val)

    assert w0zero == 38 and Wzero == 35, (w0zero, Wzero)
    assert max_defect_minus_2ell_em == 9, max_defect_minus_2ell_em
    assert max_defect_witness["m"] == 17 and max_defect_witness["e"] == 16
    assert max_defect_witness["ell"] == 3 and max_defect_witness["defect"] == 15
    assert max_defect_witness["P"] == [17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37]

    # ---------- axiom-path open-node and residual-cell checks (read current JSON) ----------
    ap_path = ROOT.joinpath("axiom-path", "axiom-path.json")
    ap = json.loads(ap_path.read_text())
    from collections import Counter
    status_counts = Counter(n["status"] for n in ap["nodes"])
    required_open = [
        "m8_miss_general_concentrated_completion",
        "cand_d7_W0_ge_minus_pq",
        "conj_stg_open_d_le_2ell_plus_c1",
        "open_tb7_k9_p4zero_residual",
        "open_tb9_K11_residual",
        "open_tb9_q5_L38_residual",
        "open_tb9_m37_q10_residual",
        "conj_wilf",
    ]
    ap_by_id = {n["id"]: n for n in ap["nodes"]}
    for rid in required_open:
        assert rid in ap_by_id, ("missing open node", rid)
    relevant_open_status = {rid: ap_by_id[rid]["status"] for rid in required_open}
    assert all(v in ("open", "missing") for v in relevant_open_status.values()), relevant_open_status
    cell_ranges = {
        "(q=5,|L|=38)": class_m_range(5, 38),
        "(q=4,|L|=30)": class_m_range(4, 30),
        "(q=6,|L|=35)": class_m_range(6, 35),
    }
    # verify parameter ranges exact
    assert cell_ranges["(q=5,|L|=38)"] == [19,20,21,22,23,24]
    assert cell_ranges["(q=4,|L|=30)"] == [20,21,22,23,24,25,26,27,28]
    assert cell_ranges["(q=6,|L|=35)"] == [14,15,16]
    # exhaustive class q/ell counts
    class_by_q = Counter(r["q"] for r in class_records)
    class_by_q_ell_frontier = {}
    for r in class_records:
        if (r["q"] == 5 and r["ell"] == 38) or (r["q"] == 4 and r["ell"] >= 30) or (r["q"] == 6 and r["ell"] >= 35):
            key = "%d-%d" % (r["q"], r["ell"])
            class_by_q_ell_frontier[key] = class_by_q_ell_frontier.get(key, 0) + 1

    cert = {
        "schema": "ae-2g-plus-1-certificate-v1",
        "source": {
            "path": "sources/ae-2g-plus-1-2026.txt",
            "sha256": sha256_file(SRC),
            "locators_ok": len(locs), "locators_total": len(LOCATORS),
            "locators": locs,
        },
        "controls": controls,
        "double_enumeration_genus12": {
            "tree_counts": tree_counts,
            "n_kunz_nonN": n_kunz12,
            "sets_equal": True,
        },
        "exhaustive_genus18": {
            "proper_semigroups": total_proper,
            "counts_by_genus_proper": {str(g): genus_counts[g] for g in range(1, 19)},
            "class_semigroups": stats["class_semigroups"],
            "boundary_gt": stats["boundary_gt"],
            "boundary_lt": stats["boundary_lt"],
            "boundary_eq_2m": stats["boundary_eq"],
            "nonclass_semigroups": nonclass_count,
            "lemma21_checked": lemma21_checked,
            "prop22_equivalence_checked": prop22_checked,
            "prop23_equivalence_checked_genus_le12": prop23_checked,
            "a_e_2m_in_primitive_set_count": a_e_2m_found,
            "class_records_sha256": records_sha,
        },
        "statement_checks": {
            "prop22_bijection": stats["prop22_bijection"],
            "prop23_partner": stats["prop23_partner"],
            "class_identities": stats["class_identities"],
            "transfer_sym_partner": stats["transfer_sym_partner"],
            "transfer_T_gt": stats["transfer_T_gt"],
            "transfer_T_lt": stats["transfer_T_lt"],
            "thm53_D_distinguished": stats["thm53_D_distinguished"],
            "remark54_D_eq_PF": stats["remark54_D_eq_PF"],
        },
        "families": {
            "counts": fam,
            "checks": {k: fam_stats[k] for k in stats if k != "w0_lt_rho_witnesses"},
            "w0_lt_rho_witnesses": fam_stats["w0_lt_rho_witnesses"],
        },
        "named_family_rows": named_rows,
        "W0_sign_transfers": {
            "min_W0_S_genus18": minW0,
            "min_W_S_genus18": minW,
            "min_W0_Sp_genus18": minW0_sp,
            "min_W_Sp_genus18": minW_sp,
            "min_W0_T_genus18": minW0_T,
            "min_W_T_genus18": minW_T,
            "min_W0_minus_rho_genus18": minW0_minus_rho,
            "min_W0T_minus_W0S_genus18": min_W0_minus_T,
            "max_W0T_minus_W0S_genus18": max_W0_minus_T,
            "W0_zero_genus18": w0zero,
            "W_zero_genus18": Wzero,
            "W0_eq_rho_genus18": w0rho,
            "m8_equality_classification_checked": True,
            "w0_lt_rho_witnesses_genus18": stats["w0_lt_rho_witnesses"],
            "duality_defect_identity_c_minus_2ell_eq_m_minus_2": True,
            "max_defect_minus_2ell_class_e_lt_m": max_defect_minus_2ell_em,
            "max_defect_witness_e_lt_m": max_defect_witness,
        },
        "frontier_open_nodes": {
            "relevant_open_node_status": relevant_open_status,
            "class_m_ranges_for_residual_cells": cell_ranges,
            "class_counts_in_frontier_q_ell_genus18": class_by_q_ell_frontier,
            "class_by_q_genus18": {str(k): v for k, v in sorted(class_by_q.items())},
        },
        "verifier_sha256": sha256_file(Path(__file__).resolve()),
    }
    cert_path = CERTDIR.joinpath("certificate.json")
    cert_path.write_text(json.dumps(cert, indent=1, sort_keys=True) + "\n")
    print("AE2G_VERIFY_OK")
    print("locators=%d/%d" % (len(locs), len(LOCATORS)))
    print("exhaustive_genus18 proper=%d class=%d gt=%d lt=%d eq=%d records_sha256=%s" % (
        total_proper, stats["class_semigroups"], stats["boundary_gt"],
        stats["boundary_lt"], stats["boundary_eq"], records_sha))
    print("statement_checks=" + str({k: stats[k] for k in stats if k != "w0_lt_rho_witnesses"}))
    print("families=" + str(fam))
    print("W0_stats minW0=%s minW0_sp=%s minW0_T=%s minW0-rho=%s W0=0:%d W=0:%d W0=rho:%d" % (
        minW0, minW0_sp, minW0_T, minW0_minus_rho, w0zero, Wzero, w0rho))
    print("relevant_open_nodes=%d all_open_or_missing=True" % len(required_open))
    print("verifier_sha256=" + sha256_file(Path(__file__).resolve()))
    print("certificate_sha256=" + sha256_file(cert_path))

if __name__ == "__main__":
    main()
