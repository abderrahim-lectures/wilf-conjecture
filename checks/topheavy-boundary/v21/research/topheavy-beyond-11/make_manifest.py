#!/usr/bin/env python3
"""Deterministic SHA256SUMS manifest generator for beyond-11 (D8).

Usage: make_manifest.py [--root DIR] [--out FILE]
Includes every regular file under ROOT except:
  * the top-level SHA256SUMS itself;
  * anything under directories named work, tmp, .scratch, __pycache__;
  * *.pyc, *.tmp, restore tmp fragments;
  * run_all*.log self-referential logs;
and includes ../../results/topheavy-beyond-11.md (relative to ROOT) when
present (for the top-level manifest). D8 package runs use --root D8_audit
and the results file does not exist relative there, so it is skipped.
Prints entries count and manifest SHA-256.
"""
import argparse
import hashlib
import os
import sys

EXCLUDE_DIRS = {"work", "tmp", ".scratch", "__pycache__", "build2"}


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=here)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    root = os.path.abspath(args.root)
    out = os.path.abspath(args.out) if args.out else os.path.join(root, "SHA256SUMS")
    entries = []
    for dp, dns, fns in os.walk(root):
        dns[:] = sorted(d for d in dns if d not in EXCLUDE_DIRS)
        for fn in sorted(fns):
            p = os.path.join(dp, fn)
            if os.path.abspath(p) == out:
                continue
            if not os.path.isfile(p) or os.path.islink(p):
                continue
            if fn.endswith(".pyc") or fn.endswith(".tmp") or ".tmp." in fn or ".restore.tmp" in fn:
                continue
            if fn.startswith("run_all") and (fn.endswith(".log") or fn.endswith(".out")):
                continue
            entries.append((os.path.relpath(p, root), p))
    res = os.path.join(root, "..", "..", "results", "topheavy-beyond-11.md")
    res = os.path.abspath(res)
    if os.path.exists(res) and os.path.isfile(res):
        entries.append((os.path.relpath(res, root), res))
    entries.sort()
    tmp = out + ".tmp"
    with open(tmp, "w") as f:
        for rel, p in entries:
            f.write("%s  %s\n" % (sha(p), rel))
    os.replace(tmp, out)
    print("top_manifest entries=%d manifest_sha256=%s" %
          (len(entries), sha(out)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
