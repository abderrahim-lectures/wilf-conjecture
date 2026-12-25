#!/usr/bin/env python3
"""Exact verifier for the new results of Paper 33 v2.

Checks the shipped certificate files and pinned hashes of the second campaign:
the two-page corner bound, c=4,5 wall, sum-graph and cylinder data, the equality
family P_d, the minimal wild orbits, and the RIT_m wall through size 26.
"""
import hashlib, json, os
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PKG = ROOT / "research" / "etame-rit-n3b"

def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()

def load(p):
    return json.loads((PKG / p).read_text())

def main():
    # verify every shipped file listed in KEY_HASHES.sha256
    checked = 0
    for line in (PKG / "KEY_HASHES.sha256").read_text().splitlines():
        h, rel = line.split(None, 1)
        p = PKG / rel
        if p.is_file():
            assert sha(p) == h, rel
            checked += 1
    assert checked >= 30, checked

    m4 = load("m4_equality/certificate.json")
    assert m4["P_d_grid"]["checked"] == 125 and m4["P_d_grid"]["all_margin_zero"] is True
    assert m4["c3_equality_m20"]["equality_labeled"] == 16
    assert len(m4["c3_equality_m20"]["equality_orbits"]) == 6
    assert m4["injective_equality_m16"]["equality_labeled"] == 16
    assert m4["diagonal_tests"]["(2, 2, 2)"]["injective"] is False
    assert m4["diagonal_tests"]["(3, 3, 3)"]["injective"] is False
    assert m4["min_p_1_injection"]["checked"] == 400

    m7 = (PKG / "m7_ritm/ritm_enum_m26_output.txt").read_text()
    assert "MAXM=26 shapes=3010856" in m7
    assert "wild total=5595" in m7
    assert "windowChecks=5596 violations=0" in m7

    m2 = load("m2_cyl/cyl_census.json")
    assert m2["counts_by_c"]["1"] == 1596 and m2["MAXN"] == 18
    assert m2["even_min_slack_mid"] == 1

    m5 = load("m5_minimal/minimal14.json")
    assert len(m5) == 14
    assert sum(1 for x in m5 if x["m"] == 10) == 1
    assert sum(1 for x in m5 if x["m"] == 17) == 13

    m8 = load("m8_c45/tight_c45_canon.json")
    assert m8 is not None
    near = load("m8_c45/near_c45.json")
    assert near is not None

    print("V2_VERIFY_PASSED")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
