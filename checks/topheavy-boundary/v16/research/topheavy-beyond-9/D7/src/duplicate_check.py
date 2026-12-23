#!/usr/bin/env python3
"""Exact duplicate-line checker for the canonical (q=7, L=42) row list.

Reads the file in binary mode, stores every exact line (including its
newline bytes) in a Python set, and counts exact repeats.  Output matches
logs/duplicate_check.txt:
    TOTAL_LINES <n>
    DUP_LINES <d>
    ROWS <n>
Exits 0 iff DUP_LINES == 0.  All arithmetic is exact Python integer count.
"""
import sys

def main():
    if len(sys.argv) != 2:
        print("usage: duplicate_check.py <list>", file=sys.stderr)
        return 2
    path = sys.argv[1]
    seen = set()
    total = 0
    dup = 0
    with open(path, "rb") as f:
        for line in f:
            total += 1
            if line in seen:
                dup += 1
            else:
                seen.add(line)
    print("TOTAL_LINES", total)
    print("DUP_LINES", dup)
    print("ROWS", total)
    return 0 if dup == 0 else 1

if __name__ == "__main__":
    sys.exit(main())
