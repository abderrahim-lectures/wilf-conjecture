#!/usr/bin/env python3
"""Restore canonical K=12 inputs byte-identically if externally removed.

Checks pinned SHA-256 of D10 K=12 data files, D6 search-ready forced data,
and D7 reduced nonforced data; if a target is missing or differs and a
verified copy exists under D8_audit/work/ (k12_stream or k12_prereduced),
copies it atomically only after checking its SHA. Prints RESTORE_OK or
warnings; exits 0 unless a restore was attempted and failed.
"""
import hashlib
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10", "data")
D6 = os.path.join(REPO, "research", "topheavy-beyond-11", "K12_forced", "data")
D7 = os.path.join(REPO, "research", "topheavy-beyond-11", "K12_nonforced", "data")
WORK = os.path.join(PKG, "work")

D10_SHA = {
    "k12_all_tuples.txt": "ad39b64826c44632914ef90bda837e1a0f57e72f9edca34bab5d133510c54373",
    "k12_signatures_all.txt": "51c5c2836c19fd9b0acc72024d9d50b8500ce96bc6af7cf144ba6ec565d55efd",
    "k12_forced.txt": "efa61ea044d542d388243994d2829c18aac2d6b3fc453d729629b0e59b6e16ee",
    "k12_survD3.txt": "6c062bd3a8be21b25182432c4895fab6d4a2297a2f218d214c46f3d21549377d",
    "k12_cases_full.txt": "ef53e0ad9191f9b1e929d598df5f9a3753f41fa01dd3f7764cc75a42f6c49580",
    "k12_allowed_full.txt": "3501a883d7d86175b428e1704eef96c817f6a546631089a4887ffd63ba23227d",
}
D6_SHA = {
    "k12_forced_cases_search.txt": ("3b3f951bdd8b32686fe6439b4d1ed3c6bca33a035fd4b5f1bfe6920a644e5e18",
                                    "k12_prereduced/forced_cases_search.txt"),
    "k12_allowed_full.txt": ("3501a883d7d86175b428e1704eef96c817f6a546631089a4887ffd63ba23227d",
                             "k12_stream/k12_allowed_full.txt"),
    "k12_cases_full.txt": ("ef53e0ad9191f9b1e929d598df5f9a3753f41fa01dd3f7764cc75a42f6c49580",
                           "k12_stream/k12_cases_full.txt"),
    "k12_survD3.txt": ("6c062bd3a8be21b25182432c4895fab6d4a2297a2f218d214c46f3d21549377d",
                       "k12_stream/k12_survD3.txt"),
    "k12_all_tuples.txt": ("ad39b64826c44632914ef90bda837e1a0f57e72f9edca34bab5d133510c54373",
                           "k12_stream/k12_all_tuples.txt"),
    "k12_signatures_all.txt": ("51c5c2836c19fd9b0acc72024d9d50b8500ce96bc6af7cf144ba6ec565d55efd",
                               "k12_stream/k12_signatures_all.txt"),
    "k12_forced.txt": ("efa61ea044d542d388243994d2829c18aac2d6b3fc453d729629b0e59b6e16ee",
                       "k12_stream/k12_forced.txt"),
}
D7_SHA = {
    "k12_nonforced_cases.txt": ("e91c5770ccd2b78acce2ae4486ac9a73c302aa39ca5a68c5eb373e2ca442e516",
                                "k12_prereduced/nonforced_cases.txt"),
    "k12_nonforced_allowed.txt": ("36c5fcb3f42354f76a093b051c85bf808dc28a8a1f4c8726088e41950848bb2c",
                                  "k12_prereduced/nonforced_allowed.txt"),
}


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def restore(target, expected, src):
    if os.path.exists(target) and sha(target) == expected:
        return "OK"
    srcp = os.path.join(WORK, src)
    if not os.path.exists(srcp) or sha(srcp) != expected:
        return "MISSING_NO_VERIFIED_COPY"
    os.makedirs(os.path.dirname(target), exist_ok=True)
    tmp = target + ".restore.tmp"
    shutil.copyfile(srcp, tmp)
    assert sha(tmp) == expected
    os.replace(tmp, target)
    return "RESTORED"


def restore_backups():
    """Restore missing files from work/backups/MANIFEST.sha256 only (never
    overwrite an existing file, so active package edits are untouched)."""
    bdir = os.path.join(WORK, "backups")
    man = os.path.join(bdir, "MANIFEST.sha256")
    top = os.path.dirname(PKG)
    counts = {}
    if not os.path.exists(man):
        return counts
    for ln in open(man):
        ln = ln.strip()
        if not ln:
            continue
        h, rel = ln.split(None, 1)
        target = os.path.join(top, rel)
        if os.path.exists(target):
            counts["PRESENT"] = counts.get("PRESENT", 0) + 1
            continue
        srcp = os.path.join(bdir, rel)
        if not os.path.exists(srcp) or sha(srcp) != h:
            counts["BACKUP_MISSING"] = counts.get("BACKUP_MISSING", 0) + 1
            continue
        os.makedirs(os.path.dirname(target), exist_ok=True)
        tmp = target + ".restore.tmp"
        shutil.copyfile(srcp, tmp)
        assert sha(tmp) == h
        os.replace(tmp, target)
        print("RESTORED_BACKUP", rel, h[:12])
        counts["RESTORED_BACKUP"] = counts.get("RESTORED_BACKUP", 0) + 1
    return counts


def main():
    counts = {}
    jobs = []
    for fn, h in D10_SHA.items():
        jobs.append((os.path.join(D10, fn), h, "k12_stream/" + fn))
    for fn, (h, src) in D6_SHA.items():
        jobs.append((os.path.join(D6, fn), h, src))
    for fn, (h, src) in D7_SHA.items():
        jobs.append((os.path.join(D7, fn), h, src))
    bad = 0
    for target, h, src in jobs:
        st = restore(target, h, src)
        counts[st] = counts.get(st, 0) + 1
        if st == "MISSING_NO_VERIFIED_COPY":
            print("WARN cannot restore", target, "(no verified copy)")
            bad += 1
        elif st == "RESTORED":
            print("RESTORED", os.path.relpath(target, REPO), h[:12])
    bcounts = restore_backups()
    print("restore_inputs:", counts, "backups:", bcounts, "bad=%d" % bad)
    print("RESTORE_OK" if bad == 0 else "RESTORE_WARNINGS")
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
