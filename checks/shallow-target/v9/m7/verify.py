#!/usr/bin/env python3
"""Exact verifier for swarm smxyums1w member m7 (direction d5).

All arithmetic is exact Python integer arithmetic (no floating point in any
assertion or certificate).  The script compiles the two C++ exact integer
enumerators, reruns all finite boxes, cross-checks them against an independent
direct-from-definition Python analyzer, verifies the infinite h=5 slack-3
near-miss family, writes certificate.json, and prints PASS.
"""
from __future__ import annotations
import hashlib
import itertools
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BUILD = os.path.join(HERE, "build")
os.makedirs(BUILD, exist_ok=True)


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def compile_cpp(src: str, exe: str) -> None:
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-o", exe, os.path.join(HERE, src)],
        check=True,
    )


def run_proc(argv):
    p = subprocess.run(argv, cwd=HERE, check=True, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.stderr.strip():
        raise AssertionError("unexpected stderr from %r:\n%s" % (argv, p.stderr))
    return p.stdout


# ---------------------------------------------------------------------------
# Independent direct-from-definition analyzer
# ---------------------------------------------------------------------------
def kunz_valid(m: int, k) -> bool:
    # k is a list with dummy index 0; validates 1 <= k_r and Kunz inequalities.
    for r in range(1, m):
        if k[r] < 1:
            return False
    for r in range(1, m):
        for i in range(1, m):
            j = (r - i) % m
            if j == 0:
                continue
            carry = 1 if i + j >= m else 0
            if k[r] > k[i] + k[j] + carry:
                return False
    return True


def analyze_from_k(m: int, k_in):
    """Reconstruct every invariant directly from the Apery set / membership.

    No recalled identity is assumed except the definitions of the semigroup
    induced by the Apéry set; the three exact identities are checked afterwards.
    """
    k = [0] + list(k_in)
    if not kunz_valid(m, k):
        return None
    w = [0] * m
    for r in range(1, m):
        w[r] = r + m * k[r]
    maxw = max(w[1:])
    c = maxw - m + 1
    q = (c + m - 1) // m
    rho = q * m - c

    def in_S(x: int) -> bool:
        if x < 0:
            return False
        if x == 0:
            return True
        r = x % m
        if r == 0:
            return x >= m
        return x >= w[r]

    # Minimal generators directly: primitive = in S and not sum of two positive S elements.
    # Incrementally, x is decomposable iff x-p in S for some previously found primitive p.
    prim = []
    for x in range(1, c + m):
        if in_S(x):
            dec = False
            for p in prim:
                if x - p > 0 and in_S(x - p):
                    dec = True
                    break
            if not dec:
                prim.append(x)
    P = prim
    e = len(P)
    L = [x for x in range(c) if in_S(x)]
    ell = len(L)
    n = sum(1 for p in P if p < c)
    p_q = sum(1 for p in P if c <= p < c + m)
    if e != n + p_q:
        raise AssertionError("e != n + p_q")
    # Decomposable nonzero Apery elements directly from sums of two nonzero Apery elements.
    dec = [False] * m
    for i in range(1, m):
        for j in range(1, m):
            r = (w[i] + w[j]) % m
            if r != 0 and w[i] + w[j] == w[r]:
                dec[r] = True
    M0 = m - 1 - rho
    d = [0] * m
    for r in range(1, m):
        b = q if r <= M0 else q - 1
        d[r] = b - k[r]
        if d[r] < 0:
            raise AssertionError("negative deficit")
    T = sum(1 for r in range(1, m) if dec[r] and d[r] > 0)
    alpha_q = sum(1 for r in range(1, m) if dec[r] and d[r] == 0)
    s = m - e
    h = sum(1 for r in range(1, m) if d[r] > 0)
    Delta = ell - q
    W0 = n * ell - q * (m - p_q) + rho
    W = e * ell - c
    F = W0 + p_q
    # Exact recalled identities, checked independently.
    assert s == T + alpha_q
    assert n == 1 + h - T
    assert m == 1 + h + p_q + alpha_q
    assert Delta == sum(d)
    assert W0 == n * Delta - q * s + rho
    assert W == W0 + p_q * Delta
    return dict(m=m, q=q, rho=rho, k=k[1:], e=e, ell=ell, n=n, p_q=p_q,
                T=T, alpha_q=alpha_q, s=s, h=h, Delta=Delta,
                W0=W0, W=W, F=F, d=d[1:])


def python_small_box(maxm=7, maxq=5):
    total = region = viol = eq_open = eq_total = eq_std = 0
    minF = None
    minFreg = None
    byTreg = {}
    for m in range(3, maxm + 1):
        for q in range(2, maxq + 1):
            for vals in itertools.product(range(1, q + 1), repeat=m - 1):
                if max(vals) != q:
                    continue
                a = analyze_from_k(m, vals)
                if a is None:
                    continue
                total += 1
                F = a["F"]
                minF = F if minF is None else min(minF, F)
                if F == 0:
                    eq_total += 1
                    if a["e"] == 2 and a["p_q"] == 0 and m >= 3:
                        eq_std += 1
                if q >= 4 and a["n"] >= 3 and a["s"] >= 2 and a["n"] < a["s"]:
                    region += 1
                    minFreg = F if minFreg is None else min(minFreg, F)
                    if F < 0:
                        viol += 1
                    if F == 0:
                        eq_open += 1
                    byTreg[a["T"]] = byTreg.get(a["T"], 0) + 1
    assert eq_total == eq_std
    return dict(total=total, region=region, viol=viol, eq_open=eq_open,
                eq_total=eq_total, eq_standard=eq_std, minF=minF,
                minFreg=minFreg, byTreg={str(k): byTreg[k] for k in sorted(byTreg)})


# ---------------------------------------------------------------------------
# Output parsers
# ---------------------------------------------------------------------------
def parse_allkunz(out: str):
    lines = out.strip().splitlines()
    m = re.match(
        r"^ALLKUNZ m<=(\d+) q<=(\d+) total=(\d+) region=(\d+) viol=(\d+) "
        r"eq=(\d+) minF=(-?\d+) minFreg=(-?\d+) eqCount=(\d+)$", lines[0])
    if not m:
        raise AssertionError("bad ALLKUNZ line: " + lines[0])
    keys = ["maxm", "maxq", "total", "region", "viol", "eq", "minF",
            "minFreg", "eqCount"]
    d = {k: int(m.group(i + 1)) for i, k in enumerate(keys)}
    for pref in ("byT", "byTreg"):
        s = [ln for ln in lines if ln.startswith(pref + ":")][0][len(pref) + 1:]
        dd = {}
        for tok in s.split():
            mm = re.match(r"T(\d+):(\d+)/min(-?\d+)$", tok)
            if not mm:
                raise AssertionError("bad token " + tok)
            dd[mm.group(1)] = [int(mm.group(2)), int(mm.group(3))]
        d[pref] = dd
    return d


def parse_hbox(out: str):
    lines = out.strip().splitlines()
    m = re.match(
        r"^h=(\d+) m<=(\d+) q<=(\d+) leaves=(\d+) valid=(\d+) region=(\d+) "
        r"neg=(\d+) eq=(\d+) F<=(-?\d+):(\d+) minF=(-?\d+)$", lines[0])
    if not m:
        raise AssertionError("bad HBOX line: " + lines[0])
    keys = ["h", "maxm", "maxq", "leaves", "valid", "region", "neg", "eq",
            "thresh", "low", "minF"]
    d = {k: int(m.group(i + 1)) for i, k in enumerate(keys)}
    rows = []
    for ln in lines[1:]:
        mm = re.match(
            r"^ROW m=(\d+) q=(\d+) rho=(\d+) H/d=(\S+) T=(\d+) al=(\d+) "
            r"n=(\d+) s=(\d+) pq=(\d+) F=(-?\d+)$", ln)
        if not mm:
            raise AssertionError("bad ROW line: " + ln)
        hd = []
        for tok in mm.group(4).split(","):
            if tok:
                r, v = tok.split(":")
                hd.append([int(r), int(v)])
        rows.append(dict(m=int(mm.group(1)), q=int(mm.group(2)),
                         rho=int(mm.group(3)), Hd=hd, T=int(mm.group(5)),
                         al=int(mm.group(6)), n=int(mm.group(7)),
                         s=int(mm.group(8)), pq=int(mm.group(9)),
                         F=int(mm.group(10))))
    d["rows"] = rows
    return d


def main():
    print("Compiling exact C++ enumerators ...")
    allk_exe = os.path.join(BUILD, "allkunz")
    hbox_exe = os.path.join(BUILD, "hbox")
    compile_cpp("allkunz.cpp", allk_exe)
    compile_cpp("hbox.cpp", hbox_exe)
    cert = {}

    # 1. Fully independent Python direct-from-definition brute force on a small box.
    print("Running independent Python direct-from-definition box m<=7,q<=5 ...")
    pybox = python_small_box(7, 5)
    cert["python_box_7_5"] = pybox
    assert pybox["total"] == 6153
    assert pybox["region"] == 36
    assert pybox["viol"] == 0 and pybox["eq_open"] == 0
    assert pybox["minF"] == 0 and pybox["minFreg"] == 5
    assert pybox["eq_total"] == 9 and pybox["eq_standard"] == 9

    # 2. C++ exhaustive box m<=7,q<=5 must match Python exactly.
    ak75 = parse_allkunz(run_proc([allk_exe, "7", "5"]))
    cert["allkunz_7_5"] = ak75
    assert ak75["total"] == pybox["total"]
    assert ak75["region"] == pybox["region"]
    assert ak75["viol"] == pybox["viol"] == 0
    assert ak75["eq"] == pybox["eq_open"] == 0
    assert ak75["minF"] == pybox["minF"]
    assert ak75["minFreg"] == pybox["minFreg"]
    assert ak75["eqCount"] == pybox["eq_total"]

    # 3. Box m<=10,q<=8 matches the accepted m6 box A count modulo explained rows.
    print("Running exhaustive box m<=10,q<=8 and m<=12,q<=8 ...")
    ak108 = parse_allkunz(run_proc([allk_exe, "10", "8"]))
    cert["allkunz_10_8"] = ak108
    assert ak108["total"] == 9_791_843
    assert ak108["region"] == 14_887
    assert ak108["viol"] == 0 and ak108["eq"] == 0
    assert ak108["minFreg"] == 4
    # m6 box A (2<=m<=10, 1<=k_r<=8) reports 9,791,859.  Our box is
    # 3<=m<=10, 2<=q<=8.  The difference is exactly 8 rows with m=2 (q=1..8)
    # plus 8 rows with m=3..10 and q=1 (ordinary semigroups): total 16.
    assert 9_791_859 - 16 == ak108["total"]
    cert["m6_boxA_crosscheck"] = {
        "m6_reported_total": 9_791_859,
        "explained_rows_outside_our_box": 16,
        "our_total": ak108["total"],
        "match": True,
    }

    # 4. Full exhaustive box m<=12,q<=8 (all h simultaneously).
    ak128 = parse_allkunz(run_proc([allk_exe, "12", "8"]))
    cert["allkunz_12_8"] = ak128
    assert ak128["total"] == 290_445_823
    assert ak128["region"] == 318_495
    assert ak128["viol"] == 0 and ak128["eq"] == 0
    assert ak128["minF"] == 0 and ak128["minFreg"] == 4
    assert ak128["eqCount"] == 22
    expected_byTreg = {
        "0": [1681, 4], "1": [2047, 6], "2": [19629, 5],
        "3": [78056, 4], "4": [109188, 6], "5": [80137, 10],
        "6": [26048, 12], "7": [1653, 15], "8": [56, 26],
    }
    assert ak128["byTreg"] == expected_byTreg
    assert sum(v[0] for v in expected_byTreg.values()) == 318_495

    # 5. Cross-check the profile enumerator hbox against allkunz on m<=9,q<=6.
    print("Cross-checking profile enumerator on m<=9,q<=6 ...")
    ak96 = parse_allkunz(run_proc([allk_exe, "9", "6"]))
    assert ak96["total"] == 274_192 and ak96["region"] == 1547
    assert ak96["minFreg"] == 4 and ak96["viol"] == 0
    hb_sum = 0
    hb_min = None
    hb_each = {}
    for h in range(2, 9):
        d = parse_hbox(run_proc([hbox_exe, str(h), "9", "6", "0"]))
        hb_each[str(h)] = d["region"]
        hb_sum += d["region"]
        assert d["neg"] == 0 and d["eq"] == 0
        if d["minF"] < 10**17:
            hb_min = d["minF"] if hb_min is None else min(hb_min, d["minF"])
    assert hb_sum == ak96["region"] == 1547
    assert hb_min == ak96["minFreg"] == 4
    cert["hbox_allkunz_crosscheck_9_6"] = {
        "allkunz_region": ak96["region"], "hbox_region_sum": hb_sum,
        "per_h_region": hb_each, "minFreg": hb_min, "match": True,
    }

    # 6. Main profile boxes at larger m,q for fixed h.
    print("Running profile boxes: h=4,m<=17,q<=10; h=5,m<=17,q<=10; h=6,m<=15,q<=8 ...")
    h4 = parse_hbox(run_proc([hbox_exe, "4", "17", "10", "3"]))
    assert h4["region"] == 152_802 and h4["neg"] == 0 and h4["eq"] == 0
    assert h4["minF"] == 5 and h4["low"] == 0
    cert["hbox_h4_17_10"] = h4

    h5 = parse_hbox(run_proc([hbox_exe, "5", "17", "10", "3"]))
    assert h5["region"] == 872_740 and h5["neg"] == 0 and h5["eq"] == 0
    assert h5["minF"] == 3 and h5["low"] == 12 and len(h5["rows"]) == 12
    for row in h5["rows"]:
        assert row["F"] == 3 and row["T"] == 3 and row["al"] == 4
        assert row["n"] == 3 and row["s"] == 7 and row["pq"] == row["m"] - 10
    # one certified row is the infinite-family member at q=6
    fam6 = [r for r in h5["rows"] if r["m"] == 13 and r["q"] == 6 and r["rho"] == 0
            and r["Hd"] == [[1, 4], [2, 2], [4, 4], [5, 2], [8, 2]]]
    assert len(fam6) == 1
    cert["hbox_h5_17_10"] = h5

    h6 = parse_hbox(run_proc([hbox_exe, "6", "15", "8", "2"]))
    assert h6["region"] == 437_059 and h6["neg"] == 0 and h6["eq"] == 0
    assert h6["minF"] == 6 and h6["low"] == 0
    cert["hbox_h6_15_8"] = h6

    # 7. Infinite h=5 slack-3 family, verified from the Apery definition.
    print("Verifying infinite h=5 near-miss family for t=1..30 ...")
    cvec = [1, 2, 3, 1, 2, 3, 3, 2, 3, 3, 3, 3]
    fam_rows = []
    for t in range(1, 31):
        m = 13
        q = 3 * t
        k = [t * cvec[r - 1] for r in range(1, 13)]
        a = analyze_from_k(m, k)
        assert a is not None
        assert a["rho"] == 0 and a["q"] == q
        assert a["T"] == 3 and a["alpha_q"] == 4 and a["s"] == 7
        assert a["n"] == 3 and a["h"] == 5 and a["p_q"] == 3
        assert a["Delta"] == 7 * t and a["W0"] == 0 and a["F"] == 3
        if t >= 2:
            assert q >= 4 and a["n"] >= 3 and a["s"] >= 2 and a["n"] < a["s"]
        fam_rows.append(dict(t=t, q=q, Delta=a["Delta"], W0=a["W0"],
                             p_q=a["p_q"], F=a["F"], T=a["T"],
                             alpha_q=a["alpha_q"], n=a["n"], s=a["s"]))
    cert["near_miss_family"] = {"t_range": "1..30", "rows": fam_rows}

    # 8. Source hashes and final certificate.
    cert["sources_sha256"] = {
        "allkunz.cpp": sha256_file(os.path.join(HERE, "allkunz.cpp")),
        "hbox.cpp": sha256_file(os.path.join(HERE, "hbox.cpp")),
        "verify.py": sha256_file(os.path.join(HERE, "verify.py")),
    }
    cert["all_assertions_passed"] = True
    with open(os.path.join(HERE, "certificate.json"), "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
        f.write("\n")
    print("Box m<=12,q<=8: total=%d region=%d viol=%d eq_open=%d minFreg=%d eqCount=%d (all equality rows standard e=2,p_q=0)"
          % (ak128["total"], ak128["region"], ak128["viol"], ak128["eq"],
             ak128["minFreg"], ak128["eqCount"]))
    print("Box h=4,m<=17,q<=10: region=%d minF=%d neg=%d eq=%d"
          % (h4["region"], h4["minF"], h4["neg"], h4["eq"]))
    print("Box h=5,m<=17,q<=10: region=%d minF=%d rows_with_F<=3=%d"
          % (h5["region"], h5["minF"], h5["low"]))
    print("Box h=6,m<=15,q<=8: region=%d minF=%d neg=%d eq=%d"
          % (h6["region"], h6["minF"], h6["neg"], h6["eq"]))
    print("Near-miss family: t=1..30 verified from Apery definition; t>=2 open region, W0=0, p_q=3, W0+p_q=3")
    print("PASS: all exact assertions passed; certificate.json written")


if __name__ == "__main__":
    main()
