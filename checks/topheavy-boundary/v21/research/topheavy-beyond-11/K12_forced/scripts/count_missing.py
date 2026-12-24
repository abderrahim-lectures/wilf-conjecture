#!/usr/bin/env python3
"""Count keys in a filtered cases file not yet present in a shard output file."""
import sys

def main():
    cases, out = sys.argv[1], sys.argv[2]
    cases, out = sys.argv[1], sys.argv[2]
    want = []
    with open(cases) as f:
        for ln in f:
            p = ln.split()
            if not p: continue
            want.append((int(p[1]), int(p[2]), int(p[3]), int(p[4]), int(p[5]), int(p[6])))
    done = set()
    try:
        with open(out) as f:
            for ln in f:
                if not ln.startswith("CASE12 "):
                    continue
                p = ln.split()
                if len(p) < 7:
                    continue
                done.add((int(p[1]), int(p[2]), int(p[3]), int(p[4]), int(p[5]), int(p[6])))
    except FileNotFoundError:
        pass
    missing = sum(1 for k in want if k not in done)
    print(missing)
    return 0

if __name__ == "__main__":
    sys.exit(main())
