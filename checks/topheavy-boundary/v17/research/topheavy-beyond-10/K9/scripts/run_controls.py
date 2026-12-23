#!/usr/bin/env python3
"""Exact positive controls for the K=9 residual fixed driver (beyond-10/K9).

No floating point; exact strings/int/SHA-256 only.  Controls:
 (1) source/data SHA checks and exact two-line pristine->resume diff;
 (2) deterministic recompilation of both binaries from the accepted sources
     with the mandated flags, byte-compared by SHA-256 to saved binaries;
 (3) resume control: two completed nodes=1 canonical keys; fixed binary on a
     fresh mini input reproduces the exact saved CASE9 lines; rerunning fixed
     is byte-idempotent (processed=0 skipped=2); pristine binary re-appends
     duplicate lines (processed=2), proving the parser fix is active;
 (4) sample rerun control: five completed keys from shards 0,6,8,11,12
     (one per canonical destination D1/D2/D3) rerun fresh with fixed and
     pristine binaries, reproducing the saved canonical CASE9 lines exactly.
"""
import os, re, sys, json, hashlib, subprocess, shutil, time

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
DATA = os.path.join(REPO, "research/topheavy-beyond-8/D5_k9_p4zero/data")
CASES = os.path.join(DATA, "cases_p4zero.txt")
ALLOW = os.path.join(DATA, "allowed_genD3R.txt")
SRC_RESUME = os.path.join(REPO, "research/topheavy-beyond-9/D1/scripts/search_k9_gen_resume.cpp")
SRC_PRISTINE = os.path.join(REPO, "research/topheavy-beyond-9/D1/scripts/search_k9_gen.cpp")
BIN_RESUME = os.path.join(PKG, "bin", "search_k9_gen_resume")
BIN_PRISTINE = os.path.join(PKG, "bin", "search_k9_gen_pristine")
TMP = os.path.join(PKG, "tmp", "controls")
LOGS = os.path.join(PKG, "logs")
CERTS = os.path.join(PKG, "certs")

CASES_SHA = "35e2e9e64b506a6cd36c59d9d8c5888dc20f2db3a7d6648473f1a0aa5986a48f"
ALLOW_SHA = "f959195c8b9f3fa469de58f5395d8e66b30302b1771c771cd641a38849a59b6e"
RESUME_SRC_SHA = "9ad9c5b102d9805e9eb5d44b1a7a94a31ea67a5781a0f49963851e920604b6a7"
PRISTINE_SRC_SHA = "0dc48b901638de3a05dccf0d9bffb3d16aaf0a27ee1407a27ed154581adfa322"

LINE_RE = re.compile(
    r"^CASE9 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$"
)

def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for c in iter(lambda: f.read(1 << 20), b""):
            h.update(c)
    return h.hexdigest()

def canon_dir(s):
    d = "D1" if s <= 5 else ("D2" if s <= 10 else "D3")
    return os.path.join(REPO, "research/topheavy-beyond-9", d, "outputs", "shards")

def canon_path(s):
    return os.path.join(canon_dir(s), "shard_%02d_of_16.txt" % s)

def key_of_line(line):
    m = LINE_RE.match(line)
    assert m, "bad line: %r" % line[:120]
    a2, a3, a4, de, rho, p4 = map(int, m.groups()[:6])
    return (a2, a3, a4, rho, p4), int(m.group(8))

def load_case_lines():
    d = {}
    with open(CASES) as f:
        for line in f:
            if not line.strip():
                continue
            p = line.split()
            key = tuple(map(int, [p[1], p[2], p[3], p[5], p[6]]))
            assert key not in d
            d[key] = line.rstrip("\n")
    return d

def load_allow_lines():
    d = {}
    with open(ALLOW) as f:
        for line in f:
            if not line.strip():
                continue
            q = line.split()
            key = tuple(map(int, q[:5]))
            d.setdefault(key, []).append(line.rstrip("\n"))
    return d

def write_mini(keys, case_lines, allow_lines, tag):
    cpath = os.path.join(TMP, tag + "_cases.txt")
    apath = os.path.join(TMP, tag + "_allowed.txt")
    with open(cpath, "w") as f:
        for k in keys:
            f.write(case_lines[k] + "\n")
    with open(apath, "w") as f:
        for k in keys:
            for ln in allow_lines[k]:
                f.write(ln + "\n")
    return cpath, apath

def run_driver(binary, cpath, apath, outpath, expect_rc=0):
    p = subprocess.run([binary, "--batch", cpath, apath, outpath, "0", "1"],
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=600)
    if p.returncode != expect_rc:
        raise AssertionError("driver rc=%d stderr=%s" % (p.returncode, p.stderr[-500:]))
    return p.stderr

def lines_of(path):
    return [l.rstrip("\n") for l in open(path) if l.strip()]

def select_keys():
    # deterministic selection from saved canonical prefix lines
    resume_keys = []
    for s in (0, 6):
        found = None
        for line in lines_of(canon_path(s)):
            key, nodes = key_of_line(line)
            if nodes == 1:
                found = (s, key, line); break
        assert found, "no nodes=1 line in shard %d" % s
        resume_keys.append(found)
    sample = []
    for s in (0, 6, 8, 11, 12):
        found = None
        for line in lines_of(canon_path(s)):
            key, nodes = key_of_line(line)
            if 1000 <= nodes <= 300000:
                found = (s, key, line, nodes); break
        assert found, "no sample line in shard %d" % s
        sample.append(found)
    return resume_keys, sample

def main():
    os.makedirs(TMP, exist_ok=True)
    os.makedirs(CERTS, exist_ok=True)
    shutil.rmtree(TMP, ignore_errors=True)
    os.makedirs(TMP, exist_ok=True)
    cert = {}
    # (1) source/data SHA and exact diff
    assert sha_file(CASES) == CASES_SHA
    assert sha_file(ALLOW) == ALLOW_SHA
    assert sha_file(SRC_RESUME) == RESUME_SRC_SHA
    assert sha_file(SRC_PRISTINE) == PRISTINE_SRC_SHA
    a = open(SRC_PRISTINE).read().splitlines()
    b = open(SRC_RESUME).read().splitlines()
    assert len(a) == len(b)
    diffs = [(i + 1, x, y) for i, (x, y) in enumerate(zip(a, b)) if x != y]
    exp_diffs = [
        (559, "                    istringstream iss(line); string tag; int aa,bb,cc,rr,dd;",
              "                    istringstream iss(line); string tag; int aa,bb,cc,de,rr,dd;"),
        (560, "                    iss>>tag>>aa>>bb>>cc>>rr>>dd;",
              "                    if(!(iss>>tag>>aa>>bb>>cc>>de>>rr>>dd)) continue;"),
    ]
    assert diffs == exp_diffs, diffs
    cert["source_sha"] = {"pristine": PRISTINE_SRC_SHA, "resume": RESUME_SRC_SHA,
                          "data_cases": CASES_SHA, "data_allowed": ALLOW_SHA,
                          "diff_exact_two_lines": True}
    # (2) deterministic recompilation byte control
    rr = os.path.join(TMP, "rebuild_resume")
    rp = os.path.join(TMP, "rebuild_pristine")
    subprocess.run(["g++", "-O3", "-march=native", "-funroll-loops", "-std=c++17",
                    "-o", rr, SRC_RESUME], check=True)
    subprocess.run(["g++", "-O3", "-std=c++17", "-o", rp, SRC_PRISTINE], check=True)
    assert sha_file(rr) == sha_file(BIN_RESUME), "resume rebuild SHA differs"
    assert sha_file(rp) == sha_file(BIN_PRISTINE), "pristine rebuild SHA differs"
    cert["compile_control"] = {"resume_binary_sha256": sha_file(BIN_RESUME),
                               "pristine_binary_sha256": sha_file(BIN_PRISTINE),
                               "rebuild_byte_identical": True,
                               "cxx_flags_resume": "-O3 -march=native -funroll-loops -std=c++17"}
    # (3) resume control
    case_lines = load_case_lines()
    allow_lines = load_allow_lines()
    resume_keys, sample = select_keys()
    keys = [item[1] for item in resume_keys]
    expected = [item[2] for item in resume_keys]
    cpath, apath = write_mini(keys, case_lines, allow_lines, "resume")
    out_fixed = os.path.join(TMP, "resume_out_fixed.txt")
    err1 = run_driver(BIN_RESUME, cpath, apath, out_fixed)
    got = lines_of(out_fixed)
    assert got == expected, ("fixed fresh lines differ from saved canonical", got, expected)
    sha_after_first = sha_file(out_fixed)
    err2 = run_driver(BIN_RESUME, cpath, apath, out_fixed)
    assert sha_file(out_fixed) == sha_after_first, "fixed rerun changed file"
    assert "processed=0 skipped=2" in err2, err2
    assert len(lines_of(out_fixed)) == 2
    out_pristine = os.path.join(TMP, "resume_out_pristine.txt")
    shutil.copyfile(out_fixed, out_pristine)
    errp = run_driver(BIN_PRISTINE, cpath, apath, out_pristine)
    assert "processed=2 skipped=0" in errp, errp
    plines = lines_of(out_pristine)
    assert plines == expected + expected, "pristine did not append duplicates as expected"
    cert["resume_control"] = {
        "keys": [list(k) for k in keys],
        "saved_lines_exactly_reproduced": True,
        "fixed_first_run_processed": 2,
        "fixed_rerun_processed_0_skipped_2_sha_unchanged": True,
        "fixed_rerun_sha256": sha_after_first,
        "pristine_rerun_raw_lines": len(plines),
        "pristine_duplicates_created": len(plines) - 2,
        "pristine_rerun_processed": 2,
    }
    # (4) sample rerun control
    samples = []
    for s, key, line, nodes in sample:
        cp, ap = write_mini([key], case_lines, allow_lines, "sample_%02d" % s)
        of = os.path.join(TMP, "sample_%02d_fixed.txt" % s)
        e1 = run_driver(BIN_RESUME, cp, ap, of)
        g = lines_of(of)
        assert g == [line], ("sample fixed line mismatch", s, key)
        sha1 = sha_file(of)
        e2 = run_driver(BIN_RESUME, cp, ap, of)
        assert sha_file(of) == sha1 and "processed=0 skipped=1" in e2
        op = os.path.join(TMP, "sample_%02d_pristine.txt" % s)
        ep = run_driver(BIN_PRISTINE, cp, ap, op)
        gp = lines_of(op)
        assert gp == [line], ("sample pristine line mismatch", s, key)
        samples.append({"shard": s, "key": list(key), "nodes": nodes,
                        "fixed_fresh_matches_saved": True,
                        "fixed_rerun_skipped": True,
                        "pristine_fresh_matches_saved": True})
    cert["sample_rerun_control"] = samples
    cert["all_controls_passed"] = True
    data = (json.dumps(cert, indent=2, sort_keys=True) + "\n").encode()
    with open(os.path.join(CERTS, "controls.json"), "wb") as f:
        f.write(data)
    shutil.rmtree(TMP, ignore_errors=True)
    print("K9_CONTROLS_PASSED resume_keys=%d samples=%d binary_sha=%s" %
          (len(keys), len(samples), cert["compile_control"]["resume_binary_sha256"]))

if __name__ == "__main__":
    main()
