#!/usr/bin/env python3
"""Exact verifier for the new results of Paper 33 v4.

The paper's fourth campaign is checked from the accepted packages:
  * m7_l2: the row-reflection Lemma L2 and its exact certificates;
  * m3_box_engine: the sequential multi-box matching engine, the box-matching
    sufficiency checks and the improved m=107 certificate;
  * m5_target4: the coprime-pair injection theorem, the refuted injection test
    and the independent equality wall through size 80;
  * m2_corner: the moment formulas, the corner-bound wall through size 40 and
    the exact simplex-boundary records for 2 <= d <= 13;
  * m1_lean_partial: the salvaged partial Lean layer for LB2 and the
    minimal-wild deletion lemma, plus its finite cross-check.

All arithmetic in the certificate assertions is exact integer arithmetic.
The default run verifies the shipped hashes and the saved certificates.
Set RUN_M2_FULL=1 to rebuild and rerun the C++ corner wall and simplex
boundary scans, RUN_M5_FULL=1 to recompile search_P3 and rerun the full
injection search (about four minutes), and RUN_M1_LEAN=1 to rebuild the
partial Lean layer with the system Lean.
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PKG = ROOT / "research" / "etame-rit-n3c"


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def check_sums():
    checked = 0
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        if not line.strip():
            continue
        digest, rel = line.split(None, 1)
        path = ROOT / rel.lstrip("./")
        assert path.is_file(), rel
        assert sha256(path) == digest, rel
        checked += 1
    assert checked >= 25, checked
    print("SHA256SUMS checked:", checked)


def run(cmd, cwd, env=None):
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, env=env)
    if res.returncode != 0:
        sys.stderr.write(res.stdout)
        sys.stderr.write(res.stderr)
        raise AssertionError("command failed: %s" % " ".join(cmd))
    return res.stdout


def check_m7():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "m7"
        shutil.copytree(PKG / "m7_l2", work)
        out = run([sys.executable, "verify_l2.py"], work)
        assert "LEMMA L2 EXACT VERIFICATION PASSED" in out
        cert = json.loads((work / "certificate.json").read_text())
        shipped = json.loads((PKG / "m7_l2" / "certificate.json").read_text())
        assert cert == shipped
        row = cert["row_matching_exhaustive"]
        assert row["total_downsets"] == 4507 and row["max_n"] == 22
        assert row["min_2S_minus_n"] == 0
        assert cert["even_cylinder_certificates"]["count"] == 357
    print("m7 row-reflection Lemma L2: PASS")


def check_m3():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "m3"
        shutil.copytree(PKG / "m3_box_engine", work)
        out = run(["python3", "verify.py"], work)
        assert "ALL M3 BOX-MATCHING CHECKS PASSED" in out
        cert = json.loads((work / "certificate.json").read_text())
        shipped = json.loads((PKG / "m3_box_engine" / "certificate.json").read_text())
        assert cert == shipped
        assert cert["bms_3d_shapes"] == 16992 and cert["bms_2d_shapes"] == 1596
        assert cert["c45_structural_checks"]["shapes"] == 9814
        assert cert["lb2_refutation_witness"]["sequential_certificate_coverage"] == 64
        assert cert["lb2_refutation_witness"]["certified_RIT_margin"] == 50
    print("m3 sequential box matching and BMS checks: PASS")


def check_m5():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "m5"
        shutil.copytree(PKG / "m5_target4", work)
        out = run(["python3", "verify_c3_wall.py", "c3_unresolved80.txt", "80"], work)
        assert "unresolved parsed 162" in out
        assert "all equality shapes are labelled P_d: 152 matches 152" in out
        cert = json.loads((work / "certificate_c3.json").read_text())
        shipped = json.loads((PKG / "m5_target4" / "certificate_c3.json").read_text())
        assert cert == shipped
        assert cert["unresolved_parsed"] == 162
        assert cert["equality_Pd_count"] == 152
        assert cert["strict_matching_certificates"] == 10
        certp = json.loads((PKG / "m5_target4" / "certificate_P.json").read_text())
        assert certp["refutation_m4_conjecture"]["witness"] == [3, 3, 6]
        assert certp["refutation_m4_conjecture"]["result"] == "NONE"
        assert len(certp["exact_negatives"]) == 7
        assert certp["exact_grid_sorted_2_to_6"]["count"] == 35
        if os.environ.get("RUN_M5_FULL") == "1":
            run(["g++", "-O3", "-std=c++17", "search_P3.cpp", "-o", "search_P3"], work)
            out = run(["python3", "verify_P_injection.py"], work)
            assert "ALL P-INJECTION CHECKS PASSED" in out
            assert json.loads((work / "certificate_P.json").read_text()) == certp
            print("m5 full P-injection search: PASS")
    print("m5 coprime-pair injection and equality wall 80: PASS")


def check_m2():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "m2"
        shutil.copytree(PKG / "m2_corner", work)
        out = run([sys.executable, "verify_moment_boundary.py"], work)
        assert "ALL MOMENT BOUNDARY CHECKS PASSED" in out
        assert "solutions [(0, 1), (1, 4), (2, 10), (6, 64)]" in out
        assert sha256(PKG / "m2_corner" / "corner_m40.txt") == \
            "19ecb9797759476fd51dd5c8bee4102f91cd88ede06cc009646396af5185ecc5"
        assert sha256(PKG / "m2_corner" / "simplex_boundary_d13.txt") == \
            "7a1081577e745a89229a913dc0dec915568f6753a33ba0c257808e4fbd1e65ce"
        corner = (PKG / "m2_corner" / "corner_m40.txt").read_text()
        assert "MacMahon_ok=1 total_high=3833050 total_high_inj=0" in corner
        assert "ALL CORNER BOUND CHECKS m<=40 PASSED" in corner
        boundary = (PKG / "m2_corner" / "simplex_boundary_d13.txt").read_text()
        recs = [l for l in boundary.splitlines() if l.startswith("REC ")]
        assert len(recs) == 1013
        assert "ALL SIMPLEX BOUNDARY CHECKS PASSED" in boundary
        if os.environ.get("RUN_M2_FULL") == "1":
            run(["g++", "-O2", "-fopenmp", "-std=c++17", "verify_corner_m40.cpp", "-o", "verify_corner_m40"], work)
            out = run(["./verify_corner_m40", "40"], work)
            assert out == corner
            run(["g++", "-O2", "-std=c++17", "verify_simplex_boundary.cpp", "-o", "verify_simplex_boundary"], work)
            out = run(["./verify_simplex_boundary", "2", "10"], work)
            assert "ALL SIMPLEX BOUNDARY CHECKS PASSED" in out
            print("m2 full C++ corner wall and boundary checks: PASS")
    print("m2 moment boundary, corner wall 40 and simplex boundary: PASS")


def check_m1(lean):
    work = PKG / "m1_lean_partial"
    for f in ("work/RITBase.lean", "work/LB2.lean", "work/Wild.lean"):
        s = (work / f).read_text()
        s = re.sub(r"/-.*?-/", "", s, flags=re.S)
        s = re.sub(r"--[^\n]*", "", s)
        assert not re.search(r"\b(sorry|admit)\b", s), f
        assert "native_decide" not in s, f
    out = run(["python3", "check_lb2_instances.py"], work)
    assert "LB2 INSTANCE CHECKS PASSED" in out
    assert "shapes=360 pairs=2418 ok=2418" in out
    if lean:
        tmp = Path(tempfile.mkdtemp())
        try:
            env = dict(os.environ)
            env["LEAN_PATH"] = env.get("LEAN_PATH", "") + ":" + str(tmp)
            run(["lean", "-o", str(tmp / "RITBase.olean"), "work/RITBase.lean"], work, env)
            env["LEAN_PATH"] = env.get("LEAN_PATH", "") + ":" + str(work / "work")
            run(["lean", "-o", str(tmp / "LB2.olean"), "work/LB2.lean"], work, env)
            run(["lean", "-o", str(tmp / "Wild.olean"), "work/Wild.lean"], work, env)
            print("m1 partial Lean build: PASS")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    print("m1 partial Lean layer and LB2 cross-check: PASS")


def main():
    check_sums()
    check_m7()
    check_m3()
    check_m5()
    check_m2()
    check_m1(os.environ.get("RUN_M1_LEAN") == "1")
    print("V4_VERIFY_PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
