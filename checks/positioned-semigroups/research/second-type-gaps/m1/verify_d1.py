#!/usr/bin/env python3
"""Independent exact verifier for D1 (second-type-gaps / almost-positioned dictionary).

Everything is exact integer arithmetic; no floating point occurs in any
assertion or certificate.  Run from the repository root:
    python3 research/second-type-gaps/m1/verify_d1.py
"""
import hashlib
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))
import ns_core as ns  # noqa: E402

SRC = ROOT / "sources" / "almost-positioned-2026.txt"
CERTDIR = HERE / "certificates"
CERTDIR.mkdir(exist_ok=True)


def sha256(path):
    h = hashlib.sha256()
    h.update(Path(path).read_bytes())
    return h.hexdigest()


def norm(s):
    return "".join(s.split())


# ---------------------------------------------------------------------------
# Source locator audit (verbatim fragments, after whitespace normalisation)
# ---------------------------------------------------------------------------
LOCATORS = [
    ("N is AP", 106, 107, "Note that N is an AP-semigroup and F(N) = −1"),
    ("Definition 1", 37, 38, "almost-positioned numerical semigroup (AP-semigroup, for short) if S is F(S) + m(S) + 1-positioned"),
    ("Lemma 2", 108, 110, "If S is an AP-semigroup then m(S) + 1"),
    ("Proposition 3", 112, 119, "N is the only AP-semigroup with multiplicity equal to 1"),
    ("Proposition 5", 130, 133, "is an elementary AP-semigroup if and only"),
    ("Lemma 9", 184, 187, "Then S is irreducible if and"),
    ("Lemma 10", 189, 194, "then S ∪ {α(S)} is an irre-"),
    ("Proposition 11", 197, 198, "If S is an irreducible numerical semigroup and m(S)+1"),
    ("Proposition 12", 212, 216, "is an irreducible numerical semi-"),
    ("Proposition 14", 225, 228, "Then T = S ∪ {α(S)} is an AP-semigroup"),
    ("Proposition 17", 260, 262, "The quotient set"),
    ("Proposition 18", 278, 281, "is the unique element in S"),
    ("Proposition 21", 309, 312, "then T ="),
    ("Lemma 24", 359, 362, "S\\{x} ∪ {F − x} is irreducible numerical semigroup"),
    ("Proposition 25", 373, 379, "the set of sons of vertex S are"),
    ("Lemma 29", 432, 433, "T \\{x} ∈ A (m, F) if and only if F + m + 1 − x ∈ T \\{x}"),
    ("Proposition 30", 449, 457, "Then the sons"),
    ("second-type gaps definition", 508, 513, "gaps of the second type"),
    ("Apery definition", 520, 522, "Ap(S, n) := {s ∈ S | s − n"),
    ("Algorithm 7", 159, 167, "Output: The set {S | S is an AP-semigroup, m(S) = m and F(S) = F }"),
    ("Example 8", 168, 176, "{0, 6, 7, 8, 11, →} , {0, 6, 7, 9, 11, →} , {0, 6, 7, 8, 9, 11, →}"),
    ("Algorithm 26", 394, 404, "Output: The set I (⟨m, m + 1⟩, F )"),
    ("Example 27", 405, 414, "return (I (⟨10, 11⟩, 59) = {⟨10, 11, 34, 35, 36⟩, ⟨10, 11, 25⟩}"),
    ("Example 32", 497, 505, "return [△] = {⟨5, 6, 9⟩, ⟨5, 6, 14⟩}"),
    ("Lemma 33", 523, 528, "Ap(S, n) = {w(0), w(1), . . . , w(n − 1)}"),
    ("Lemma 34", 530, 531, "If S is a numerical semigroup, then g(S) ="),
    ("Lemma 35", 536, 537, "If S is an AP-semigroup, then g(S) ≤"),
    ("Proposition 36", 548, 548, "then l(S) ≤ m(S) − 1"),
    ("Proposition 37", 551, 552, "x ∈ L(S)"),
    ("Lemma 38", 560, 564, "If S is an elementary numerical semigroup then S verifies the Wilf"),
    ("Theorem 39", 565, 566, "If S is an AP-semigroup then S verifies the Wilf"),
]


def check_locators():
    lines = SRC.read_text(encoding="utf-8", errors="replace").split("\n")
    ok = 0
    bad = []
    for label, a, b, quote in LOCATORS:
        block = "\n".join(lines[a - 1:b])
        if norm(quote) in norm(block):
            ok += 1
        else:
            bad.append([label, a, b, quote])
    return {"checked": ok, "total": len(LOCATORS), "failures": bad}


# ---------------------------------------------------------------------------
# Exact invariants and dictionary
# ---------------------------------------------------------------------------
def inv(gaps):
    F = ns.F_of(gaps)
    g = len(gaps)
    c = F + 1
    ell = c - g  # |S ∩ [0,c)| = c - g (valid also for N: c=0,g=0)
    m = ns.multiplicity(gaps)
    P = ns.primitives(gaps)
    e = len(P)
    L = [s for s in range(0, c) if ns.inS(gaps, s)]
    Lset = set(L)
    N_src = set(s for s in range(0, F) if ns.inS(gaps, s)) if F >= 0 else set()
    # gaps of first type = {F-s : s in N(S)}; second type = Dset
    gaps_set = set(gaps)
    first_gaps = set(F - s for s in N_src) if F >= 0 else set()
    Dset = set(x for x in gaps_set if not ns.inS(gaps, F - x)) if F >= 0 else set()
    l = len(Dset)
    d = c - 2 * ell
    W = e * ell - c
    ap = True if F < 0 else all(ns.inS(gaps, F + m + 1 - x) for x in gaps_set)
    assert len(L) == ell
    return {
        "F": F, "g": g, "c": c, "m": m, "e": e, "P": P,
        "ell": ell, "d": d, "l_source": l, "W": W, "ap": ap,
        "L": L, "N_src": sorted(N_src), "Dset": sorted(Dset),
        "first_gaps": sorted(first_gaps),
        "gaps": sorted(gaps_set),
    }


def lemma9_set(inv_dict):
    """{x in N\\S : F-x notin S, x != F/2} as in source Lemma 9."""
    F = inv_dict["F"]
    if F < 0:
        return []
    gaps = set(inv_dict["gaps"])
    out = []
    for x in gaps:
        if x == F - x:  # x == F/2
            continue
        if (F - x) in gaps:
            out.append(x)
    return sorted(out)


def check_dictionary_and_support(gaps):
    """Return dict of all exact assertions for one semigroup.  Any failure raises."""
    I = inv(gaps)
    F, g, c, m, e, ell = I["F"], I["g"], I["c"], I["m"], I["e"], I["ell"]
    # Dictionary: source N(S) = programme L
    assert I["N_src"] == I["L"], ("N(S) != L", gaps)
    assert len(I["N_src"]) == ell
    # first-type and second-type gaps partition all gaps
    assert set(I["first_gaps"]).isdisjoint(I["Dset"])
    assert set(I["first_gaps"]) | set(I["Dset"]) == set(I["gaps"])
    assert len(I["first_gaps"]) == ell and len(I["Dset"]) == g - ell
    # source l(S) = d = c - 2*ell
    assert I["l_source"] == I["d"] == c - 2 * ell == 2 * g - c
    # Lemma 34: g = (F+1+l)/2 ; programme g = c-ell
    assert 2 * g == F + 1 + I["l_source"]
    assert g == c - ell
    # W identities
    assert I["W"] == e * ell - c == (e - 2) * ell - I["d"]
    # Lemma 2
    if I["ap"]:
        assert ns.inS(gaps, m + 1)
    # Lemma 33 / Apery when m+1 in S
    ap_size = None
    ap_set = None
    if ns.inS(gaps, m + 1):
        ap_d = ns.apery_dijkstra(gaps, m + 1)
        ap_direct = ns.apery_direct(gaps, m + 1)
        assert ap_d == ap_direct, ("Apery mismatch", gaps)
        assert len(ap_d) == m + 1 and len(set(v % (m + 1) for v in ap_d)) == m + 1
        ap_size = len(ap_d)
        ap_set = set(ap_d)
    # Lemma 9 irreducible criterion set
    irr_set = lemma9_set(I)
    I["irr9_empty"] = (len(irr_set) == 0)
    I["irr9_set_size"] = len(irr_set)
    # Lemma 35 / Proposition 36
    if I["ap"]:
        assert 2 * g <= F + m, ("Lemma35", gaps)
        assert I["l_source"] <= m - 1, ("Prop36", gaps)
    # Proposition 37 and its two directions
    prop37_checked = 0
    prop37_fail = 0
    if I["ap"]:
        Ap = ap_set if ap_set is not None else set(ns.apery_dijkstra(gaps, m + 1))
        rng = range(0, F + 1) if F >= 0 else range(0, 2)
        for x in rng:
            truthL = (not ns.inS(gaps, x)) and (not ns.inS(gaps, F - x))
            truthR = ((x + m + 1) in Ap) and ((F - x + m + 1) in Ap)
            assert truthL == truthR, ("Prop37", gaps, x, truthL, truthR)
            prop37_checked += 1
        # sufficiency direction holds for every x >= 0 when m+1 in S
        if F >= 0:
            for x in range(0, F + m + 2):
                truthL = (not ns.inS(gaps, x)) and (not ns.inS(gaps, F - x))
                truthR = ((x + m + 1) in Ap) and ((F - x + m + 1) in Ap)
                if truthR:
                    assert truthL, ("Prop37 suff", gaps, x)
    else:
        # non-AP: test sufficiency when Ap is defined; count necessity failures
        if ap_set is not None and F >= 0:
            for x in range(0, F + m + 2):
                truthL = (not ns.inS(gaps, x)) and (not ns.inS(gaps, F - x))
                truthR = ((x + m + 1) in ap_set) and ((F - x + m + 1) in ap_set)
                if truthR:
                    assert truthL, ("Prop37 suff nonAP", gaps, x)
                if truthL and not truthR:
                    prop37_fail += 1
    I["prop37_fail_nonap"] = prop37_fail
    I["prop37_checked"] = prop37_checked
    # Lemma 38 triggers and Wilf
    elementary = F < 2 * m
    e_le_3 = e in (2, 3)
    I["elementary"] = elementary
    I["e_le_3"] = e_le_3
    if elementary or e_le_3:
        assert I["W"] >= 0, ("Lemma38", gaps)
    # Theorem 39 statement: AP => W >= 0
    if I["ap"]:
        assert I["W"] >= 0, ("Thm39", gaps)
        assert I["d"] <= (e - 2) * ell, ("Thm39 d", gaps)
    # Theorem 39 map for all non-elementary AP (F > 2m); the e>=4 split is
    # used only to compare 2n with (e-2)n in Theorem 39.
    fibre = None
    if I["ap"] and F > 2 * m:
        assert F >= 2 * m + 3, ("F>=2m+3", gaps)
        Ap = ap_set if ap_set is not None else set(ns.apery_dijkstra(gaps, m + 1))
        pre = {}
        for x in I["Dset"]:
            y1 = x + m + 1
            y2 = F - x + m + 1
            assert y1 in Ap and y2 in Ap, ("Thm39 Apery", gaps, x)
            assert y1 + y2 == F + 2 * m + 2
            s = min(y1, y2)
            assert s < F, ("Thm39 min<S F", gaps, x, s)
            assert ns.inS(gaps, s), ("Thm39 min in S", gaps, x)
            assert 0 <= s < F, ("Thm39 min in N(S)", gaps, x, s)
            pre.setdefault(s, []).append(x)
        assert len(pre) <= ell
        maxf = max((len(v) for v in pre.values()), default=0)
        assert maxf <= 2, ("fibre<=2", gaps)
        for s, xs in pre.items():
            assert len(set(xs)) == len(xs)
            if len(xs) == 2:
                assert xs[0] + xs[1] == F, ("fibre pair sums to F", gaps, s, xs)
        assert I["l_source"] <= 2 * ell, ("l<=2ell", gaps)
        assert I["l_source"] <= (e - 2) * ell
        fibre = {"image_size": len(pre), "max_fibre": maxf, "ell": ell,
                 "l": I["l_source"], "d": I["d"], "W": I["W"],
                 "equality_l_eq_2ell": (I["l_source"] == 2 * ell)}
        I["fibre"] = fibre
    return I


# ---------------------------------------------------------------------------
# Elementary AP semigroups by Proposition 5 / Algorithm 7
# ---------------------------------------------------------------------------
def elementary_gaps(m, F, A):
    vals = list(range(m + 2, F))
    A = set(A)
    return frozenset(list(range(1, m)) + [x for x in vals if x not in A] + [F])


def check_elementary_ap(max_m=14):
    failures = []
    count_all = 0
    count_ap = 0
    per_mF = []
    l_gt_2ell = []
    example8_expected = None
    for m in range(4, max_m + 1):
        for F in range(m + 3, 2 * m):
            vals = list(range(m + 2, F))
            alg7_c = []
            for bits in range(1 << len(vals)):
                A = {vals[i] for i in range(len(vals)) if (bits >> i) & 1}
                gaps = elementary_gaps(m, F, A)
                # closure check exact
                if not is_closed(gaps):
                    failures.append(["not_closed", m, F, sorted(A)])
                    continue
                I = inv(gaps)
                if I["m"] != m or I["F"] != F:
                    failures.append(["bad mF", m, F, sorted(A)])
                # Proposition 5 condition
                cond = all((F + m + 1 - x) in A for x in vals if x not in A)
                if cond != I["ap"]:
                    failures.append(["Prop5", m, F, sorted(A), cond, I["ap"]])
                if I["ap"]:
                    count_ap += 1
                    alg7_c.append(sorted(A))
                    if not (2 * len(A) >= F - m - 2):  # Lemma 6
                        failures.append(["Lemma6", m, F, sorted(A)])
                    # All source statements and dictionary checks
                    I2 = check_dictionary_and_support(gaps)
                    if I2["l_source"] > 2 * I2["ell"]:
                        l_gt_2ell.append({"m": m, "F": F, "g": I2["g"], "c": I2["c"],
                                          "ell": I2["ell"], "d": I2["d"], "e": I2["e"],
                                          "A": sorted(A)})
                count_all += 1
            per_mF.append({"m": m, "F": F, "subsets": 1 << len(vals),
                           "alg7_count": len(alg7_c)})
            if (m, F) == (6, 10):
                example8_expected = sorted(alg7_c)
    ex8_ok = example8_expected == [[8], [8, 9], [9]]
    if not ex8_ok:
        failures.append(["Example8", example8_expected])
    return {
        "max_m": max_m, "subsets_checked": count_all, "AP_count": count_ap,
        "per_mF": per_mF, "Example8_Alg7_output": example8_expected,
        "Example8_ok": ex8_ok, "failures": failures,
        "elementary_AP_with_l_gt_2ell": l_gt_2ell,
    }


def is_closed(gaps):
    """Check N\\gaps is additively closed up to F (all larger are in S)."""
    F = ns.F_of(gaps)
    if F < 0:
        return True
    elems = [x for x in range(1, F + 1) if x not in gaps]
    # sums > F are automatically in S
    for a in elems:
        for b in elems:
            if a + b <= F and (a + b) in gaps:
                return False
    return True


# ---------------------------------------------------------------------------
# Non-elementary AP semigroups via source Algorithms 26 and 31
# ---------------------------------------------------------------------------
def root_C(m, F):
    """C(<m,m+1>,F) = triangle(<m,m+1> U {F+1,->})."""
    # gaps of <m,m+1> up to F: x not representable as a*m+b*(m+1)
    gaps_base = set()
    for x in range(1, F + 1):
        rep = False
        for a in range(0, x // m + 1):
            if (x - a * m) % (m + 1) == 0 and x - a * m >= 0:
                rep = True
                break
        if not rep:
            gaps_base.add(x)
    # triangle adds x in gaps_base with F-x gap_base and x > F/2
    gaps = set(x for x in gaps_base
               if not (2 * x > F and (F - x) in gaps_base))
    return frozenset(gaps)


def beta_of(gaps, m, F):
    vals = [x for x in ns.primitives(gaps) if x not in (m, m + 1) and 2 * x < F]
    return min(vals) if vals else None


def alpha_of(gaps, F):
    vals = [x for x in gaps if (not ns.inS(gaps, F - x)) and 2 * x != F]
    return max(vals) if vals else None


def enumerate_I_alg26(m, F):
    """Algorithm 26 via Proposition 25; returns (set of gap frozensets, edges)."""
    root = root_C(m, F)
    # root checks: m(S)=m, F(S)=F, m+1 in S, irreducible by Lemma 9
    assert is_closed(root)
    assert ns.multiplicity(root) == m and ns.F_of(root) == F
    assert ns.inS(root, m + 1)
    Ir = check_dictionary_and_support(root)
    assert Ir["irr9_empty"]
    seen = {root}
    level = [root]
    edges = []
    while level:
        new = []
        for S in level:
            beta = beta_of(S, m, F)
            for x in ns.primitives(S):
                if x in (m, m + 1):
                    continue
                if not (2 * x > F and x < F):
                    continue
                if ns.inS(S, 2 * x - F):
                    continue
                if 3 * x == 2 * F or 4 * x == 3 * F:
                    continue
                if not (m + 1 < F - x):
                    continue
                if beta is not None and not (F - x < beta):
                    continue
                assert (F - x) in S, ("F-x not gap", m, F, x)
                T = frozenset((set(S) - {F - x}) | {x})
                assert is_closed(T)
                assert ns.multiplicity(T) == m and ns.F_of(T) == F and ns.inS(T, m + 1)
                IT = check_dictionary_and_support(T)
                assert IT["irr9_empty"], ("son not irreducible", m, F, sorted(T))
                assert T not in seen, ("duplicate in Alg26 tree", m, F)
                seen.add(T)
                new.append(T)
                edges.append((S, T))
        level = new
    return seen, edges


def enumerate_class_alg31(m, F, Delta):
    """Algorithm 31 / Proposition 30 class [Delta]; returns set and verification data."""
    assert Delta in enumerate_I_alg26(m, F)[0]
    I_D = check_dictionary_and_support(Delta)
    assert I_D["ap"] and I_D["irr9_empty"]
    seen = {Delta}
    level = [Delta]
    edges = []
    prop14_links = 0
    while level:
        new = []
        for T in level:
            gapsT = T
            if T == Delta:
                for x in ns.primitives(T):
                    if x not in (m, m + 1) and 2 * x > F and x < F:
                        if 2 * x == F + 2 * m + 2 or 2 * x == F + m + 1:
                            continue
                        y = F + m + 1 - x
                        assert y != x and ns.inS(T, y), ("root class cond", m, F, x, y)
                        S = frozenset(set(T) | {x})
                        assert is_closed(S)
                        IS = check_dictionary_and_support(S)
                        assert IS["m"] == m and IS["F"] == F and IS["ap"]
                        assert alpha_of(S, F) == x, ("alpha", m, F, x, alpha_of(S, F))
                        assert S not in seen
                        seen.add(S)
                        new.append(S)
                        edges.append((T, S, x))
            else:
                aT = alpha_of(T, F)
                assert aT is not None
                for x in ns.primitives(T):
                    if x in (m, m + 1) or not (aT < x < F):
                        continue
                    y = F + m + 1 - x
                    if y == x or not ns.inS(T, y):
                        continue
                    S = frozenset(set(T) | {x})
                    assert is_closed(S)
                    IS = check_dictionary_and_support(S)
                    assert IS["m"] == m and IS["F"] == F and IS["ap"]
                    assert alpha_of(S, F) == x, ("alpha son", m, F, x, alpha_of(S, F))
                    assert S not in seen
                    seen.add(S)
                    new.append(S)
                    edges.append((T, S, x))
        level = new
    # Verify Prop 14 parent link: for every non-root S, Tparent = S U {alpha(S)} is in class
    by_gaps = seen
    for S in seen:
        if S == Delta:
            continue
        aS = alpha_of(S, F)
        assert aS is not None
        T = frozenset(set(S) - {aS})
        assert T in by_gaps and ns.inS(T, m + 1), ("Prop14 parent", m, F, aS)
        IT = check_dictionary_and_support(T)
        assert IT["ap"] and IT["m"] == m and IT["F"] == F
        prop14_links += 1
    return seen, prop14_links


def brute_force_mF(m, F):
    """All semigroups with multiplicity m and Frobenius F by subsets of gaps."""
    vals = list(range(m + 1, F))
    out = []
    base = list(range(1, m))
    for bits in range(1 << len(vals)):
        gaps = frozenset(base + [vals[i] for i in range(len(vals)) if (bits >> i) & 1] + [F])
        if not is_closed(gaps):
            continue
        if ns.multiplicity(gaps) != m or ns.F_of(gaps) != F:
            continue
        out.append(gaps)
    return out


def check_algorithms(mF_list):
    results = []
    failures = []
    example27 = None
    example32 = None
    for (m, F) in mF_list:
        if 2 * m >= F:
            continue
        I_set, edgesI = enumerate_I_alg26(m, F)
        # all I are irreducible, m+1 in S, and AP (Prop 11)
        for S in I_set:
            IS = check_dictionary_and_support(S)
            if not (IS["irr9_empty"] and IS["m"] == m and IS["F"] == F and IS["ap"]):
                failures.append(["I member", m, F, sorted(S)])
        # Every irreducible with m+1 in S should be AP (Prop 11) and in I.
        # classes
        classes = []
        A_all = set()
        prop14_total = 0
        for D in sorted(I_set, key=lambda g: sorted(g)):
            cls, p14 = enumerate_class_alg31(m, F, D)
            assert cls.isdisjoint(A_all)
            A_all |= cls
            prop14_total += p14
            classes.append((D, cls))
        # Brute force comparison when feasible
        brute = None
        brute_count = None
        brute_equal = None
        if (F - m - 1) <= 14:
            all_sg = brute_force_mF(m, F)
            brute = set(S for S in all_sg if inv(S)["ap"])
            brute_count = len(brute)
            brute_equal = (brute == A_all)
            if not brute_equal:
                failures.append(["brute != Alg26/31", m, F,
                                 len(brute), len(A_all),
                                 [sorted(x) for x in (brute - A_all)][:2],
                                 [sorted(x) for x in (A_all - brute)][:2]])
        # check all A members
        for S in A_all:
            IS = check_dictionary_and_support(S)
            if not (IS["ap"] and IS["m"] == m and IS["F"] == F and IS["l_source"] <= m - 1):
                failures.append(["A member", m, F, sorted(S)])
        # example anchors
        if (m, F) == (10, 59):
            msgs = sorted(tuple(ns.primitives(S)) for S in I_set)
            source_msgs = [(10, 11, 25), (10, 11, 34, 35, 36)]
            extra = [S for S in I_set if tuple(ns.primitives(S)) not in source_msgs]
            extra_info = []
            for T in extra:
                IT = check_dictionary_and_support(T)
                extra_info.append({
                    "gaps": sorted(T), "msg": ns.primitives(T),
                    "closed": is_closed(T),
                    "m": IT["m"], "F": IT["F"], "g": IT["g"],
                    "irreducible_lemma9_empty": IT["irr9_empty"],
                    "ap": IT["ap"], "m_plus_1_in_S": ns.inS(T, m + 1),
                    "beta": beta_of(T, m, F),
                    "parent_gaps": sorted((set(T) | {beta_of(T, m, F)}) - {F - beta_of(T, m, F)}),
                    "parent_is_root": (frozenset((set(T) | {beta_of(T, m, F)}) - {F - beta_of(T, m, F)}) == root_C(m, F)),
                })
            root = root_C(m, F)
            x = 36
            son_x36 = {
                "x": x,
                "in_msg_root": x in ns.primitives(root),
                "x_gt_F_over_2": 2 * x > F,
                "x_lt_F": x < F,
                "2x_minus_F_is_gap": (not ns.inS(root, 2 * x - F)),
                "3x_neq_2F": 3 * x != 2 * F,
                "4x_neq_3F": 4 * x != 3 * F,
                "m_plus_1_lt_F_minus_x": m + 1 < F - x,
                "all_Prop25_conditions_hold": (
                    x in ns.primitives(root) and 2 * x > F and x < F
                    and (not ns.inS(root, 2 * x - F))
                    and 3 * x != 2 * F and 4 * x != 3 * F
                    and m + 1 < F - x
                ),
            }
            example27 = {"m": m, "F": F, "I_count": len(I_set), "I_msgs": msgs,
                         "source_lists": source_msgs,
                         "matches_source": msgs == source_msgs,
                         "extra_member_verified": extra_info,
                         "source_missed_son_x36": son_x36}
        if (m, F) == (5, 13):
            # root <5,6,9>
            root = root_C(m, F)
            msgs = sorted(tuple(ns.primitives(S)) for S in A_all)
            example32 = {"m": m, "F": F, "root_msg": sorted(ns.primitives(root)),
                         "A_count": len(A_all), "A_msgs": msgs,
                         "matches_source": (sorted(ns.primitives(root)) == [5, 6, 9]
                                            and msgs == [(5, 6, 9), (5, 6, 14)])}
        results.append({
            "m": m, "F": F, "I_count": len(I_set),
            "class_count": len(classes),
            "class_sizes": sorted(len(c) for _, c in classes),
            "A_count": len(A_all), "brute_count": brute_count,
            "brute_equal": brute_equal, "prop14_links": prop14_total,
        })
    return {"cases": results, "failures": failures,
            "Example27": example27, "Example32": example32}


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    report = {}
    report["source_sha256"] = sha256(SRC)
    report["locators"] = check_locators()
    errors = []
    if report["locators"]["failures"]:
        errors.append("source locator failures")

    # 1. Exact enumeration genus <= 15 by independent Frobenius tree
    levels = ns.enumerate_tree(15)
    gen_counts = [len(L) for L in levels]
    expected_0_8 = [1, 1, 2, 4, 7, 12, 23, 39, 67]
    if gen_counts[:9] != expected_0_8:
        errors.append(("genus counts 0..8", gen_counts[:9]))
    if gen_counts != [1, 1, 2, 4, 7, 12, 23, 39, 67, 118, 204, 343, 592, 1001, 1693, 2857]:
        errors.append(("genus counts 0..15", gen_counts))

    # 2. Independent mask enumeration through genus 8, exact set comparison
    mask_g = ns.enumerate_mask_genus_le_8(8)
    tree_g8 = set(sum(levels[:9], []))
    mask_equal = (set(mask_g) == tree_g8)
    if not mask_equal:
        errors.append(("mask vs tree genus<=8 mismatch", len(mask_g), len(tree_g8)))
    report["enumeration"] = {
        "method_tree": "children S\\{x} for x in msg(S), x > F(S)",
        "genus_counts_0_15": gen_counts,
        "total_genus_le_8": len(tree_g8),
        "total_genus_le_15": sum(gen_counts),
        "mask_enumeration_genus_le_8": len(mask_g),
        "mask_equals_tree": mask_equal,
    }

    # 3. Genus<=8: full per-semigroup certificate (all 156, including N)
    g8_records = []
    g8_failures = []
    for gaps in sorted(tree_g8, key=lambda g: (len(g), sorted(g))):
        try:
            I = check_dictionary_and_support(gaps)
        except AssertionError as ex:
            g8_failures.append(["assert", sorted(gaps), str(ex)])
            continue
        g8_records.append({
            "gaps": I["gaps"], "F": I["F"], "g": I["g"], "c": I["c"],
            "m": I["m"], "e": I["e"], "P": I["P"],
            "ell": I["ell"], "d": I["d"], "l_source": I["l_source"],
            "W": I["W"], "ap": I["ap"], "elementary": I["elementary"],
            "irr9_empty": I["irr9_empty"],
            "prop37_fail_nonap": I["prop37_fail_nonap"],
        })
    if g8_failures:
        errors.append(("g8 failures", g8_failures[:5]))
    ap8 = [r for r in g8_records if r["ap"]]
    nonap8 = [r for r in g8_records if not r["ap"]]
    ap8_nonelem = [r for r in ap8 if r["F"] > 2 * r["m"]]
    ap8_nonelem_e4 = [r for r in ap8_nonelem if r["e"] >= 4]
    ap8_by_genus = [sum(1 for r in ap8 if r["g"] == g) for g in range(9)]
    fail_d2ell_8 = [r for r in g8_records if r["d"] > 2 * r["ell"]]
    fail_W_8 = [r for r in g8_records if r["W"] < 0]
    prop37_nonap8 = [r for r in nonap8 if r["prop37_fail_nonap"] > 0]
    prop37_nonap8_sorted = sorted(prop37_nonap8, key=lambda r: (r["g"], r["c"]))
    first_prop37_nonap = None
    if prop37_nonap8_sorted:
        r0 = prop37_nonap8_sorted[0]
        gaps0 = frozenset(r0["gaps"])
        m0, F0 = r0["m"], r0["F"]
        # compute exact failing x values
        if ns.inS(gaps0, m0 + 1):
            Ap0 = set(ns.apery_dijkstra(gaps0, m0 + 1))
            fails_x = []
            for x in range(0, F0 + 1):
                truthL = (not ns.inS(gaps0, x)) and (not ns.inS(gaps0, F0 - x))
                truthR = ((x + m0 + 1) in Ap0) and ((F0 - x + m0 + 1) in Ap0)
                if truthL and not truthR:
                    fails_x.append(x)
        else:
            fails_x = []
        first_prop37_nonap = {"gaps": r0["gaps"], "g": r0["g"], "c": r0["c"],
                              "m": m0, "F": F0, "e": r0["e"],
                              "prop37_necessity_fail_x": fails_x}
    report["genus_le_8"] = {
        "count": len(g8_records),
        "AP_count": len(ap8),
        "AP_by_genus": ap8_by_genus,
        "nonAP_count": len(nonap8),
        "AP_non_elementary_count": len(ap8_nonelem),
        "AP_non_elementary_e_ge_4_count": len(ap8_nonelem_e4),
        "AP_non_elementary_examples": [{"gaps": r["gaps"], "g": r["g"], "c": r["c"],
                                        "m": r["m"], "F": r["F"], "e": r["e"],
                                        "ell": r["ell"], "d": r["d"], "W": r["W"]}
                                       for r in ap8_nonelem],
        "AP_examples": [{"gaps": r["gaps"], "m": r["m"], "F": r["F"], "e": r["e"],
                         "ell": r["ell"], "d": r["d"], "W": r["W"],
                         "elementary": r["elementary"]} for r in ap8],
        "d_gt_2ell_list": [{"gaps": r["gaps"], "g": r["g"], "c": r["c"], "m": r["m"],
                            "e": r["e"], "ell": r["ell"], "d": r["d"], "ap": r["ap"],
                            "elementary": r["elementary"]} for r in fail_d2ell_8],
        "W_negative_count": len(fail_W_8),
        "Prop37_nonAP_necessity_fail_count": len(prop37_nonap8),
        "Prop37_nonAP_nonAP_total": len(nonap8),
        "Prop37_nonAP_first_failure": first_prop37_nonap,
        "all_records": g8_records,
    }

    # 4. Extended genus<=15 checks (all statements, AP counts, fibre map)
    all_sem = sum(levels, [])
    total = len(all_sem)
    ap_count = 0
    ap_by_genus = [0] * 16
    nonelem_ap_by_genus = [0] * 16
    ap_nonelem_fibre_checked = 0
    ap_e4_fibre_checked = 0
    ap_e3_fibre_checked = 0
    ap_fibre_eq = 0
    ap_fibre_max = 0
    ap_fibre_eq_examples = []
    d_gt_2ell = []
    W_neg = []
    d_gt_2ell_ap = []
    irr_ap_checked = 0
    irr_plus_m1_implies_ap_fail = 0
    prop14_checked = 0
    prop14_fail = 0
    for gaps in all_sem:
        g = len(gaps)
        try:
            I = check_dictionary_and_support(gaps)
        except AssertionError as ex:
            errors.append(("g15 assertion", sorted(gaps), str(ex)))
            continue
        if I["ap"]:
            ap_count += 1
            ap_by_genus[g] += 1
            if I["F"] > 2 * I["m"]:
                nonelem_ap_by_genus[g] += 1
                ap_nonelem_fibre_checked += 1
                fb = I.get("fibre")
                if fb is None:
                    errors.append(("missing fibre", sorted(gaps)))
                else:
                    if fb["max_fibre"] > ap_fibre_max:
                        ap_fibre_max = fb["max_fibre"]
                    if I["e"] >= 4:
                        ap_e4_fibre_checked += 1
                    else:
                        ap_e3_fibre_checked += 1
                    if fb["equality_l_eq_2ell"]:
                        ap_fibre_eq += 1
                        if len(ap_fibre_eq_examples) < 10:
                            ap_fibre_eq_examples.append({"gaps": I["gaps"], "m": I["m"],
                                                         "F": I["F"], "e": I["e"],
                                                         "ell": I["ell"], "d": I["d"],
                                                         "W": I["W"]})
            if I["d"] > 2 * I["ell"]:
                d_gt_2ell_ap.append({"gaps": I["gaps"], "g": g, "c": I["c"],
                                     "m": I["m"], "e": I["e"], "ell": I["ell"],
                                     "d": I["d"], "ap": True,
                                     "elementary": I["elementary"]})
        if I["W"] < 0:
            W_neg.append(sorted(gaps))
        if I["d"] > 2 * I["ell"]:
            d_gt_2ell.append({"gaps": I["gaps"], "g": g, "c": I["c"], "m": I["m"],
                              "e": I["e"], "ell": I["ell"], "d": I["d"],
                              "ap": I["ap"], "elementary": I["elementary"]})
        # Prop 11 check: irreducible (Lemma 9 empty) and m+1 in S => AP
        if I["irr9_empty"] and ns.inS(gaps, I["m"] + 1):
            irr_ap_checked += 1
            if not I["ap"]:
                irr_plus_m1_implies_ap_fail += 1
        # Prop 14 check
        if I["ap"] and not I["irr9_empty"] and 2 * I["m"] < I["F"]:
            aS = alpha_of(gaps, I["F"])
            if aS is None:
                prop14_fail += 1
            else:
                prop14_checked += 1
                T = frozenset(set(gaps) - {aS})
                IT = inv(T)
                if not (IT["ap"] and IT["m"] == I["m"] and IT["F"] == I["F"]):
                    prop14_fail += 1
    if prop14_fail or irr_plus_m1_implies_ap_fail:
        errors.append(("Prop14/Prop11 fails", prop14_fail, irr_plus_m1_implies_ap_fail))
    if W_neg:
        errors.append(("Wilf negative in genus<=15", W_neg[:3]))
    d_gt_sorted = sorted(d_gt_2ell, key=lambda r: (r["g"], r["c"], r["m"], r["d"]))
    d_gt_class = {}
    for r in d_gt_2ell:
        key = ("ap" if r["ap"] else "nonap") + "_" + ("elementary" if r["elementary"] else "nonelem")
        d_gt_class[key] = d_gt_class.get(key, 0) + 1
    report["genus_le_15"] = {
        "total": total,
        "AP_count": ap_count,
        "AP_by_genus": ap_by_genus,
        "AP_non_elementary_by_genus": nonelem_ap_by_genus,
        "AP_non_elementary_count": sum(nonelem_ap_by_genus),
        "AP_non_elementary_fibre_checked": ap_nonelem_fibre_checked,
        "AP_e_ge_4_fibre_checked": ap_e4_fibre_checked,
        "AP_e_le_3_fibre_checked": ap_e3_fibre_checked,
        "AP_fibre_max": ap_fibre_max,
        "AP_l_eq_2ell_count": ap_fibre_eq,
        "AP_l_eq_2ell_examples": ap_fibre_eq_examples,
        "d_gt_2ell_count": len(d_gt_2ell),
        "d_gt_2ell_class_counts": d_gt_class,
        "d_gt_2ell_first_by_genus_c": d_gt_sorted[:20],
        "d_gt_2ell_AP_count": len(d_gt_2ell_ap),
        "d_gt_2ell_AP_all": sorted(d_gt_2ell_ap, key=lambda r: (r["g"], r["c"], r["m"])),
        "W_negative_count": len(W_neg),
        "Prop11_checked": irr_ap_checked,
        "Prop11_failures": irr_plus_m1_implies_ap_fail,
        "Prop14_checked": prop14_checked,
        "Prop14_failures": prop14_fail,
    }

    # 4b. Fast AP scan through genus 18 (levels 16..18 are new; levels <=15 already checked)
    levels18 = ns.enumerate_tree(18)
    gen_counts18 = [len(L) for L in levels18]
    expected_0_18 = [1, 1, 2, 4, 7, 12, 23, 39, 67, 118, 204, 343, 592, 1001,
                     1693, 2857, 4806, 8045, 13467]
    if gen_counts18 != expected_0_18:
        errors.append(("genus counts 0..18", gen_counts18))
    if levels18[:16] != levels:
        errors.append("tree prefix mismatch")
    ext_ap_by_genus = [0] * 19
    ext_ap_count = 0
    ext_nonelem = 0
    ext_e4 = 0
    ext_eq = 0
    ext_d_gt_2ell = 0
    ext_viol = []
    ext_best = None  # (d, ell, witness dict) compare d*best_ell > best_d*ell
    ext_best_d = -1
    ext_best_ell = 1
    ext_best_witness = None
    for gaps in sum(levels18[16:19], []):
        F = ns.F_of(gaps)
        if F < 0:
            continue
        g = len(gaps)
        c = F + 1
        ell = c - g
        m = ns.multiplicity(gaps)
        if not ns.inS(gaps, m + 1):
            continue
        if not all(ns.inS(gaps, F + m + 1 - x) for x in gaps):
            continue
        ext_ap_count += 1
        ext_ap_by_genus[g] += 1
        if F > 2 * m:
            ext_nonelem += 1
            P = ns.primitives(gaps)
            e = len(P)
            if e >= 4:
                ext_e4 += 1
            d = c - 2 * ell
            if d > 2 * ell:
                ext_d_gt_2ell += 1
                ext_viol.append(sorted(gaps))
            if d == 2 * ell:
                ext_eq += 1
            if d * ext_best_ell > ext_best_d * ell:
                ext_best_d = d
                ext_best_ell = ell
                ext_best_witness = {"gaps": sorted(gaps), "m": m, "F": F,
                                    "e": e, "ell": ell, "d": d}
    report["genus_16_18_AP_scan"] = {
        "genus_counts_0_18": gen_counts18,
        "total_genus_le_18": sum(gen_counts18),
        "AP_count_genus_16_18": ext_ap_count,
        "AP_by_genus_16_18": ext_ap_by_genus[16:19],
        "AP_count_genus_le_18": ap_count + ext_ap_count,
        "AP_non_elementary_count_genus_16_18": ext_nonelem,
        "AP_non_elementary_e_ge_4_count_genus_16_18": ext_e4,
        "AP_l_eq_2ell_count_genus_16_18": ext_eq,
        "AP_d_gt_2ell_count_genus_16_18": ext_d_gt_2ell,
        "AP_d_gt_2ell_violations": ext_viol[:5],
        "AP_max_ratio_witness": ext_best_witness,
    }

    # 5. Elementary AP full enumeration m<=10, all F in [m+3,2m-1]
    elem = check_elementary_ap(14)
    if elem["failures"]:
        errors.append(("elementary failures", elem["failures"][:3]))
    if not elem["Example8_ok"]:
        errors.append("Example 8 mismatch")
    sorted_elem_fails = sorted(elem["elementary_AP_with_l_gt_2ell"],
                               key=lambda r: (r["g"], r["c"], r["m"], r["F"], r["A"]))
    elem["smallest_l_gt_2ell_by_genus_c"] = sorted_elem_fails[:5]
    elem["l_gt_2ell_count"] = len(elem["elementary_AP_with_l_gt_2ell"])
    elem["l_gt_2ell_all"] = sorted_elem_fails
    report["elementary_AP"] = elem

    # Cross-check elementary AP from Prop5 vs tree genus<=15 for m<=8 all F
    # (all elementary semigroups with these m have genus <= 2m-3 <= 13 <= 15)
    tree_elem = {}
    for gaps in all_sem:
        I = inv(gaps)
        if I["F"] < 2 * I["m"] and I["ap"] and 4 <= I["m"] <= 8 and I["m"] + 3 <= I["F"] <= 2 * I["m"] - 1:
            tree_elem.setdefault((I["m"], I["F"]), set()).add(gaps)
    cross_fail = []
    for m in range(4, 9):
        for F in range(m + 3, 2 * m):
            vals = list(range(m + 2, F))
            prop5 = set()
            for bits in range(1 << len(vals)):
                A = {vals[i] for i in range(len(vals)) if (bits >> i) & 1}
                gset = elementary_gaps(m, F, A)
                if inv(gset)["ap"]:
                    prop5.add(gset)
            if prop5 != tree_elem.get((m, F), set()):
                cross_fail.append([m, F, len(prop5), len(tree_elem.get((m, F), set()))])
    report["elementary_AP"]["cross_check_tree_m4_8_FAILURES"] = cross_fail
    if cross_fail:
        errors.append(("elementary cross tree", cross_fail[:3]))

    # 6. Algorithms 26 / 31 on selected non-elementary (m,F)
    alg = check_algorithms([(4, 11), (5, 13), (5, 14), (5, 19),
                            (6, 15), (6, 17), (7, 17), (7, 19),
                            (8, 19), (10, 59)])
    if alg["failures"]:
        errors.append(("alg26/31 failures", alg["failures"][:3]))
    # Example 27 of the source is an erratum: our exact computation gives 3 elements.
    ex27 = alg["Example27"]
    if not ex27 or ex27["I_count"] != 3 or ex27["matches_source"]:
        errors.append(("Example27 unexpected", ex27))
    if not ex27["extra_member_verified"]:
        errors.append(("Example27 extra missing", ex27))
    else:
        for w in ex27["extra_member_verified"]:
            if not (w["closed"] and w["irreducible_lemma9_empty"] and w["ap"] and w["m_plus_1_in_S"]
                    and w["parent_is_root"] and w["m"] == 10 and w["F"] == 59):
                errors.append(("Example27 extra check", w))
    if not (alg["Example32"] and alg["Example32"]["matches_source"]):
        errors.append(("Example32", alg["Example32"]))
    report["algorithms_26_31"] = alg

    # 7. Positive controls / boundary examples
    ordinary = {}
    for m in range(3, 13):
        gaps = frozenset(range(1, m))
        I = check_dictionary_and_support(gaps)
        ordinary[m] = {"gaps": sorted(gaps), "c": I["c"], "e": I["e"],
                       "ell": I["ell"], "d": I["d"], "W": I["W"],
                       "ap": I["ap"], "elementary": I["elementary"],
                       "l_le_2ell": I["l_source"] <= 2 * I["ell"]}
    # smallest d>2ell among genus<=8
    first_fail = min(fail_d2ell_8, key=lambda r: (r["g"], r["c"])) if fail_d2ell_8 else None
    # Hypothesis-independence witnesses
    root_q5 = root_C(10, 45)
    Iq5 = check_dictionary_and_support(root_q5)
    q_q5 = (Iq5["c"] + Iq5["m"] - 1) // Iq5["m"]
    n_q5 = sum(1 for p in Iq5["P"] if p < Iq5["c"])
    assert Iq5["ap"] and Iq5["irr9_empty"] and q_q5 == 5 and Iq5["e"] == 6 and n_q5 == 6
    gaps_nonirr = frozenset([1, 2, 3, 4, 7, 8, 9, 13])
    Inonirr = check_dictionary_and_support(gaps_nonirr)
    Pn = ns.primitives(gaps_nonirr)
    PFn = [x for x in sorted(gaps_nonirr) if all(ns.inS(gaps_nonirr, x + p) for p in Pn)]
    assert Inonirr["ap"] and not Inonirr["irr9_empty"]
    not_almost_symmetric = (2 * Inonirr["g"] != Inonirr["F"] + len(PFn))
    assert not_almost_symmetric
    # ordinary m=5 explicit map failure
    gaps_o5 = frozenset([1, 2, 3, 4])
    Io5 = check_dictionary_and_support(gaps_o5)
    Ap6 = ns.apery_dijkstra(gaps_o5, 6)
    L_o5 = [x for x in range(0, Io5["F"] + 1)
            if (not ns.inS(gaps_o5, x)) and (not ns.inS(gaps_o5, Io5["F"] - x))]
    map_rows = []
    for x in L_o5:
        y1 = x + 5 + 1
        y2 = Io5["F"] - x + 5 + 1
        map_rows.append({"x": x, "x+m+1": y1, "F-x+m+1": y2,
                         "y1_in_Ap": y1 in Ap6, "y2_in_Ap": y2 in Ap6,
                         "min": min(y1, y2), "min_lt_F": min(y1, y2) < Io5["F"]})
        assert y1 in Ap6 and y2 in Ap6
        assert not (min(y1, y2) < Io5["F"])
    assert L_o5 == [1, 2, 3]
    assert Io5["l_source"] == 3 and Io5["ell"] == 1 and Io5["l_source"] > 2 * Io5["ell"]
    report["positive_controls"] = {
        "ordinary_family_m3_12": ordinary,
        "smallest_d_gt_2ell_genus_le_8": first_fail,
        "N_special": {"F": -1, "g": 0, "c": 0, "m": 1, "e": 1, "ell": 0, "d": 0, "W": 0,
                      "ap": True},
        "source_Example8_semigroups": [
            {"A": [8], "gaps": sorted(elementary_gaps(6, 10, {8}))},
            {"A": [9], "gaps": sorted(elementary_gaps(6, 10, {9}))},
            {"A": [8, 9], "gaps": sorted(elementary_gaps(6, 10, {8, 9}))},
        ],
        "hypothesis_independence": {
            "AP_non_elementary_q5_e6_n6": {
                "m": 10, "F": 45, "c": Iq5["c"], "q": q_q5, "e": Iq5["e"],
                "n_P_cap_L": n_q5, "ell": Iq5["ell"], "d": Iq5["d"],
                "W": Iq5["W"], "ap": Iq5["ap"], "irreducible": Iq5["irr9_empty"],
                "P": Iq5["P"], "gaps": Iq5["gaps"],
                "fibre": Iq5.get("fibre"),
            },
            "AP_non_irreducible_not_almost_symmetric": {
                "gaps": Inonirr["gaps"], "m": Inonirr["m"], "F": Inonirr["F"],
                "e": Inonirr["e"], "ell": Inonirr["ell"], "d": Inonirr["d"],
                "W": Inonirr["W"], "ap": Inonirr["ap"],
                "irreducible": Inonirr["irr9_empty"],
                "PF": PFn, "t": len(PFn),
                "almost_symmetric_identity_2g_eq_F_plus_t": (2 * Inonirr["g"] == Inonirr["F"] + len(PFn)),
            },
            "ordinary_m5_fibre_map_failure": {
                "m": 5, "F": 4, "c": 5, "e": 5, "ell": 1, "d": 3, "W": 0,
                "ap": Io5["ap"], "elementary": Io5["elementary"],
                "Ap(S,6)": Ap6, "L_source": L_o5, "map_rows": map_rows,
                "l_gt_2ell": True,
            },
            "ordinary_m4_equality_d_eq_2ell": ordinary[4],
            "elementary_Prop5_first_l_gt_2ell": sorted_elem_fails[0] if sorted_elem_fails else None,
        },
    }

    report["errors"] = errors
    # write certificates
    cert_main = CERTDIR / "dictionary_genus_le_8.json"
    cert_main.write_text(json.dumps(report["genus_le_8"], indent=1, sort_keys=True) + "\n", encoding="utf-8")
    cert_g15 = CERTDIR / "genus_le_15_summary.json"
    cert_g15.write_text(json.dumps(report["genus_le_15"], indent=1, sort_keys=True) + "\n", encoding="utf-8")
    cert_elem = CERTDIR / "elementary_AP.json"
    cert_elem.write_text(json.dumps(report["elementary_AP"], indent=1, sort_keys=True) + "\n", encoding="utf-8")
    cert_alg = CERTDIR / "algorithms_26_31.json"
    cert_alg.write_text(json.dumps(report["algorithms_26_31"], indent=1, sort_keys=True) + "\n", encoding="utf-8")
    cert_g18 = CERTDIR / "genus_16_18_AP_scan.json"
    cert_g18.write_text(json.dumps(report["genus_16_18_AP_scan"], indent=1, sort_keys=True) + "\n", encoding="utf-8")
    cert_full = CERTDIR / "d1_report.json"
    cert_full.write_text(json.dumps(report, indent=1, sort_keys=True, default=str) + "\n", encoding="utf-8")
    # hashes
    hashes = {}
    for f in sorted(CERTDIR.glob("*.json")):
        hashes[f.name] = sha256(f)
    hashes["verify_d1.py"] = sha256(HERE / "verify_d1.py")
    hashes["ns_core.py"] = sha256(HERE / "ns_core.py")
    hashes["sources/almost-positioned-2026.txt"] = report["source_sha256"]
    (HERE / "SHA256SUMS.json").write_text(json.dumps(hashes, indent=1, sort_keys=True) + "\n", encoding="utf-8")

    # console summary (ASCII only, exact ints)
    print("D1_VERIFY_START")
    print("source_sha256", report["source_sha256"])
    print("locators", report["locators"]["checked"], "/", report["locators"]["total"])
    print("genus_counts_0_15", gen_counts)
    print("mask_genus_le_8", len(mask_g), "equals_tree", mask_equal)
    print("genus_le_8 total", len(g8_records), "AP", len(ap8),
          "AP_non_elementary", len(ap8_nonelem),
          "AP_non_elementary_e_ge_4", len(ap8_nonelem_e4),
          "d_gt_2ell", len(fail_d2ell_8), "W_neg", len(fail_W_8))
    print("genus_le_15 total", total, "AP", ap_count,
          "AP_by_genus", ap_by_genus)
    print("genus_le_15 AP_non_elementary_by_genus", nonelem_ap_by_genus)
    print("genus_le_15 fibre_nonelem_checked", ap_nonelem_fibre_checked,
          "e_ge_4", ap_e4_fibre_checked, "e_le_3", ap_e3_fibre_checked,
          "max_fibre", ap_fibre_max, "l_eq_2ell_count", ap_fibre_eq)
    print("genus_le_15 d_gt_2ell", len(d_gt_2ell), "class", d_gt_class,
          "AP_d_gt_2ell", len(d_gt_2ell_ap), "W_neg", len(W_neg))
    g18 = report["genus_16_18_AP_scan"]
    print("genus_16_18 AP_count", g18["AP_count_genus_16_18"],
          "nonelem", g18["AP_non_elementary_count_genus_16_18"],
          "nonelem_e_ge_4", g18["AP_non_elementary_e_ge_4_count_genus_16_18"],
          "l_eq_2ell", g18["AP_l_eq_2ell_count_genus_16_18"],
          "d_gt_2ell", g18["AP_d_gt_2ell_count_genus_16_18"])
    print("genus_le_18 AP_total", g18["AP_count_genus_le_18"],
          "max_ratio_witness", g18["AP_max_ratio_witness"])
    if d_gt_2ell:
        print("first_d_gt_2ell", report["genus_le_15"]["d_gt_2ell_first_by_genus_c"][0])
    if first_fail:
        print("smallest_g8_d_gt_2ell", first_fail)
    print("Prop11_checked", irr_ap_checked, "fail", irr_plus_m1_implies_ap_fail,
          "Prop14_checked", prop14_checked, "fail", prop14_fail)
    print("elementary_AP subsets", elem["subsets_checked"], "AP", elem["AP_count"],
          "Example8_ok", elem["Example8_ok"],
          "l_gt_2ell_cases", len(elem["elementary_AP_with_l_gt_2ell"]))
    print("algorithms_26_31 cases", len(alg["cases"]),
          "failures", len(alg["failures"]),
          "Ex27_ok", alg["Example27"] and alg["Example27"]["matches_source"],
          "Ex32_ok", alg["Example32"] and alg["Example32"]["matches_source"])
    print("ordinary_m5", ordinary[5])
    print("errors", report["errors"])
    if errors:
        print("D1_VERIFY_FAIL")
        return 1
    print("D1_VERIFY_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
