#!/usr/bin/env python3
"""Regenerate the top-level research/topheavy-beyond-10/SHA256SUMS manifest.

Includes every regular file under research/topheavy-beyond-10 except:
  * SHA256SUMS itself;
  * anything under directories named work, tmp, .scratch, __pycache__;
  * *.pyc, *.tmp and *.out.tmp* fragments;
and includes the final report ../../results/topheavy-beyond-10.md when present.
Deterministic order; all paths relative to research/topheavy-beyond-10.
"""
import hashlib
import os

ROOT = os.path.abspath(os.path.dirname(os.path.abspath(__file__)) + "/..")
REPO = os.path.abspath(os.path.join(ROOT, "..", ".."))
EXCLUDE_DIRS = {"work", "tmp", ".scratch", "__pycache__"}

out = []
for dirpath, dirnames, filenames in os.walk(ROOT):
    dirnames[:] = sorted(d for d in dirnames if d not in EXCLUDE_DIRS)
    for fn in sorted(filenames):
        if fn == "SHA256SUMS" and os.path.abspath(dirpath) == ROOT:
            continue
        if fn.endswith(".pyc") or fn.endswith(".tmp") or ".tmp." in fn:
            continue
        p = os.path.join(dirpath, fn)
        if not os.path.isfile(p) or os.path.islink(p):
            continue
        rel = os.path.relpath(p, ROOT)
        h = hashlib.sha256()
        with open(p, "rb") as f:
            for b in iter(lambda: f.read(1 << 20), b""):
                h.update(b)
        out.append((rel, h.hexdigest()))
res = os.path.join(REPO, "results", "topheavy-beyond-10.md")
if os.path.exists(res):
    h = hashlib.sha256()
    with open(res, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    out.append((os.path.relpath(res, ROOT), h.hexdigest()))
out.sort()
with open(os.path.join(ROOT, "SHA256SUMS"), "w") as f:
    for rel, h in out:
        f.write("%s  %s\n" % (h, rel))
print("top_manifest entries=%d" % len(out))
