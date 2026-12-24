#!/usr/bin/env python3
"""D8 verification of the fresh K=12 raw-stream reproduction (D5 item).

Saved-only mode checks:
  * source SHAs of D10 enum_abstract_stream.cpp / analyze_k.cpp and binaries
    (D8 bin and D10 outputs/bin byte-identical: 132faad6... / 47efc42a...);
  * logs/k12_stream.sha256 equals 70dd041b8436d0120351eac5b22d20458894e18f4088234b058bfe7e0d616b79;
  * logs/k12_analyze.log exact validated/forced/boundA/D3 lines and empty stderr;
  * all six generated files under work/k12_stream byte-identical to the D10
    saved canonical files (and pinned SHAs).
With --rerun (full mode), repeats the 59 s pipeline into a fresh directory
using the D8 binaries and rechecks everything byte-identically.
Prints K12_FRESH_STREAM_VERIFIED.
"""
import hashlib
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
LOGDIR = os.path.join(PKG, "logs")
BIN = os.path.join(PKG, "bin")
WORK = os.path.join(PKG, "work", "k12_stream")

STREAM_SHA = "70dd041b8436d0120351eac5b22d20458894e18f4088234b058bfe7e0d616b79"
SRC_SHA = {
    "enum_abstract_stream.cpp": "c5b18a0fb3ae858a835b5efb55ecbf795c05c5e890eef2c8f71cfe7e9b578dd9",
    "analyze_k.cpp": "0b7e50345331495895ed66f67dd3c1718ea97102c2555d0887b259a3362d1bdc",
}
BIN_SHA = {
    "enum_abstract_stream": "132faad60237066d2e80805d74a9e71da51bf1141aba1c9efc9428afd3e2b166",
    "analyze_k": "47efc42a0a1eb3c963dd1ebb714aa35dad205a446758a794dd9e28fed6c1e06f",
}
FILE_SHA = {
    "k12_all_tuples.txt": "ad39b64826c44632914ef90bda837e1a0f57e72f9edca34bab5d133510c54373",
    "k12_signatures_all.txt": "51c5c2836c19fd9b0acc72024d9d50b8500ce96bc6af7cf144ba6ec565d55efd",
    "k12_forced.txt": "efa61ea044d542d388243994d2829c18aac2d6b3fc453d729629b0e59b6e16ee",
    "k12_survD3.txt": "6c062bd3a8be21b25182432c4895fab6d4a2297a2f218d214c46f3d21549377d",
    "k12_cases_full.txt": "ef53e0ad9191f9b1e929d598df5f9a3753f41fa01dd3f7764cc75a42f6c49580",
    "k12_allowed_full.txt": "3501a883d7d86175b428e1704eef96c817f6a546631089a4887ffd63ba23227d",
}
ANALYZE_LINES = [
    "VALIDATED nsol=234358112 signatures=7824",
    "FORCED 2247 NONFORCED 5577",
    "BOUNDA kills=195 leaves=2052",
    "D3 kills=15 leaves_sigs=2037 cases_p4zero=116345 total_cases=116858 pmax1_sigs=436",
]
ERR_LINES = ["SUMMARY_LINE K=12 auxsols=234358112 signatures=7824"]


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def check_dir(stream_sha_path, analyze_log, analyze_err, outdir):
    for s in SRC_SHA:
        assert sha(os.path.join(D10, "scripts", s)) == SRC_SHA[s], s
    for b, h in BIN_SHA.items():
        assert sha(os.path.join(BIN, b)) == h, b
        assert sha(os.path.join(D10, "outputs", "bin", b)) == h, b
    assert open(stream_sha_path).read().split()[0] == STREAM_SHA
    log = open(analyze_log).read()
    for ln in ANALYZE_LINES:
        assert ln in log, (ln, log[:500])
    err = open(analyze_err).read()
    for ln in ERR_LINES:
        assert ln in err, (ln, err[:500])
    assert err.strip() == "\n".join(ERR_LINES), err
    for fn, h in FILE_SHA.items():
        a = os.path.join(outdir, fn)
        b = os.path.join(D10, "data", fn)
        assert sha(a) == h, (fn, sha(a))
        assert open(a, "rb").read() == open(b, "rb").read(), fn
    print("stream sha=%s; 6 files byte-identical to D10; analyze log exact" % STREAM_SHA)


def main():
    rerun = "--rerun" in sys.argv
    check_dir(os.path.join(LOGDIR, "k12_stream.sha256"),
              os.path.join(LOGDIR, "k12_analyze.log"),
              os.path.join(LOGDIR, "k12_analyze.err"), WORK)
    if rerun:
        rdir = os.path.join(PKG, "work", "k12_stream_rerun")
        shutil.rmtree(rdir, ignore_errors=True)
        os.makedirs(rdir)
        shutil.copytree(os.path.join(D10, "data", "d3"), os.path.join(rdir, "d3"))
        shpath = os.path.join(rdir, "stream.sha256")
        logp = os.path.join(rdir, "analyze.log")
        errp = os.path.join(rdir, "analyze.err")
        cmd = ("set -o pipefail; %s 12 1 | tee >(sha256sum > %s) | %s 12 %s --all > %s 2> %s" %
               (os.path.join(BIN, "enum_abstract_stream"), shpath,
                os.path.join(BIN, "analyze_k"), rdir, logp, errp))
        r = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True)
        assert r.returncode == 0, r.stderr[-1000:]
        check_dir(shpath, logp, errp, rdir)
        shutil.rmtree(rdir)
    print("K12_FRESH_STREAM_VERIFIED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
