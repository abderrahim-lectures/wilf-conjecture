#!/usr/bin/env python3
"""Exact verifier for the new results of Paper 33 v3.

The paper's third campaign is checked from the three accepted packages:
  * m8_lb2_refutation: the m=107 counterexample to LB2-geo and the exact
    even-dilation polynomial family;
  * m6_2d_matching: the 2D sum-graph matching theorem, the strong middle-layer
    bound and the even-cylinder data;
  * m4_wall32: the exhaustive RIT/RIT_m wall through size 32 and the
    containment of every wild shape in one of the 14 minimal wild patterns.

All arithmetic in the certificate assertions is exact integer arithmetic.
The default run verifies the shipped hashes and the saved certificates.
Set RUN_M4_SCAN=1 (or pass --scan) to recompile rit_scan.cpp and rerun the
full exact scan of all 37,801,061 downsets, which takes about three minutes.
"""
import hashlib
import json
import os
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
    assert checked >= 15, checked
    print("SHA256SUMS checked:", checked)


def run(cmd, cwd):
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if res.returncode != 0:
        sys.stderr.write(res.stdout)
        sys.stderr.write(res.stderr)
        raise AssertionError("command failed: %s" % " ".join(cmd))
    return res.stdout


def check_m8():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "m8"
        shutil.copytree(PKG / "m8_lb2_refutation", work)
        out = run([sys.executable, "verify_refutation.py"], work)
        assert "ALL REFUTATION CHECKS PASSED" in out
        out = run([sys.executable, "verify_scaling_family.py"], work)
        assert "ALL SCALING-FAMILY CHECKS PASSED" in out
        cert = json.loads((work / "certificate.json").read_text())
        assert cert["certified_coverage"] == 57
        assert cert["certified_margin_lower_bound"] >= 22
        assert cert["max_LB2"] == 51
        assert cert["need_ceil_m_minus_4_over_2"] == 52
        shipped = json.loads((PKG / "m8_lb2_refutation" / "certificate.json").read_text())
        assert cert == shipped
        fam = json.loads((work / "scaling_family.json").read_text())
        assert fam["all_deficits_negative_for_s_ge_2"] is True
        assert fam["s2_max_LB2"] == 17158 and fam["s2_m"] == 34537 and fam["s2_deficit"] == -217
        shipped_fam = json.loads((PKG / "m8_lb2_refutation" / "scaling_family.json").read_text())
        assert fam == shipped_fam
    print("m8 LB2-geo refutation: PASS")


def check_m6():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "m6"
        shutil.copytree(PKG / "m6_2d_matching", work)
        out = run([sys.executable, "verify_all.py"], work)
        assert "ALL CHECKS PASSED" in out
        cert = json.loads((work / "certificate.json").read_text())
        shipped = json.loads((PKG / "m6_2d_matching" / "certificate.json").read_text())
        cert.pop("runtime_seconds", None)
        shipped.pop("runtime_seconds", None)
        assert cert == shipped
        assert cert["A_theorem_T_constructed"]["num_downsets"] == 11731
        assert cert["A_theorem_T_constructed"]["min_slack_coverage_minus_floor_m2_minus1"] == 0
        assert cert["B_exact_vm"]["num_downsets"] == 1596
        assert cert["C_exact_gamma_L2"]["num_downsets"] == 1596
        assert cert["C_exact_gamma_L2"]["min_2gamma_minus_n"] == 1
        assert cert["D_dilation_lift"]["num_Y"] == 913
        assert cert["E_t_dilation"]["num_certificates"] == 260
        assert cert["F_even_cylinders"]["num_examples"] == 13
        assert cert["G_exactness_control"]["vm_exact"] == 36
    print("m6 2D sum-graph matching and strong L2: PASS")


def check_m4(scan):
    work = PKG / "m4_wall32"
    out = run([sys.executable, "verify_scan.py"], work)
    assert "EXTENDED RIT/RIT_m SCAN VERIFIED (sizes <= 32)" in out
    assert "wild shapes: 111314" in out
    assert "minimal14 containment: 111314 / 111314 T3-free: 684" in out
    cert = json.loads((work / "certificate.json").read_text())
    assert cert["total_nonempty_3var_downsets"] == 37801061
    assert cert["n1_eq_3_total"] == 37669699
    assert cert["wild_total"] == 111314
    assert cert["windowChecks"] == 111315 and cert["violations"] == 0
    if scan:
        with tempfile.TemporaryDirectory() as tmp:
            copy = Path(tmp) / "m4"
            shutil.copytree(work, copy)
            run(["g++", "-O2", "-std=c++17", "-DMEMBITS=28", "-o", "rit_scan", "rit_scan.cpp"], copy)
            with open(copy / "scan32_dump_check.txt", "w") as f:
                res = subprocess.run([str(copy / "rit_scan"), "32", "--dump"], cwd=copy, stdout=f, check=True)
            assert (copy / "scan32_dump_check.txt").read_bytes() == (copy / "scan32_dump.txt").read_bytes()
            print("m4 full C++ rescan: PASS (output matched byte-for-byte)")
    print("m4 size-32 wall and minimal-wild containment: PASS")


def main():
    check_sums()
    check_m8()
    check_m6()
    check_m4(("--scan" in sys.argv) or os.environ.get("RUN_M4_SCAN") == "1")
    print("V3_VERIFY_PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
