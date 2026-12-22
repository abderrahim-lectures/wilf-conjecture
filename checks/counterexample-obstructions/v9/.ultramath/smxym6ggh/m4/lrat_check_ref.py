#!/usr/bin/env python3
"""Independent pure-Python RUP LRAT checker (reference implementation).

This intentionally shares no code with lrat_check.cpp.  It supports clause
additions with positive RUP hints and deletion lines, and rejects negative
(RAT) hints.  Every CaDiCaL 2.1.2 LRAT proof produced by this package has zero
RAT steps, so this reference checker independently validates the same proof
files and serves as a cross-check on the C++ checker.
"""
from __future__ import annotations

import sys
from pathlib import Path


def read_dimacs(path):
    nv = 0
    nc = 0
    clauses = {}
    cur = []
    cid = 0
    with open(path, "r", encoding="ascii") as f:
        for raw in f:
            s = raw.strip()
            if not s or s.startswith("c"):
                continue
            if s.startswith("p"):
                _, fmt, nv_s, nc_s = s.split()
                assert fmt == "cnf"
                nv = int(nv_s)
                nc = int(nc_s)
                continue
            for tok in s.split():
                x = int(tok)
                if x == 0:
                    cid += 1
                    clauses[cid] = tuple(cur)
                    cur = []
                else:
                    cur.append(x)
    assert not cur, "unterminated clause"
    assert cid == nc, (cid, nc)
    return nv, nc, clauses


def rup_check(clause, hints, db, active):
    # assignment maps var -> True/False (literal value via sign)
    val = {}

    def lit_true(lit):
        v = abs(lit)
        if v not in val:
            return None
        return val[v] if lit > 0 else (not val[v])

    def assign(lit):
        v = abs(lit)
        want = lit > 0
        if v in val:
            return val[v] == want
        val[v] = want
        return True

    # Set negation of all literals in clause true.
    for lit in clause:
        if not assign(-lit):
            return True  # tautological clause
    for hid in hints:
        assert hid > 0, f"negative/RAT hint {hid} unsupported in reference checker"
        assert hid in db and hid in active, f"hint {hid} missing/inactive"
        d = db[hid]
        # Evaluate clause; duplicates don't change logical status.
        seen_lits = set()
        sat = False
        unassigned = []
        for lit in d:
            if lit in seen_lits:
                continue
            seen_lits.add(lit)
            tv = lit_true(lit)
            if tv is True:
                sat = True
                break
            if tv is None:
                unassigned.append(lit)
        assert not sat, f"hint {hid} is satisfied"
        if len(unassigned) == 0:
            return True
        assert len(unassigned) == 1, f"hint {hid} not unit ({len(unassigned)} unassigned)"
        assert assign(unassigned[0]), f"hint {hid} unit assignment conflicts"
    return False


def verify(cnf_path, proof_path):
    nv, nc, db = read_dimacs(cnf_path)
    active = set(db)
    used = set(db)
    derived_empty = False
    additions = 0
    deletions = 0
    with open(proof_path, "r", encoding="ascii") as f:
        for lineno, raw in enumerate(f, 1):
            s = raw.strip()
            if not s or s.startswith("c"):
                continue
            toks = s.split()
            cid = int(toks[0])
            if len(toks) > 1 and toks[1] == "d":
                assert cid >= 0
                for t in toks[2:]:
                    x = int(t)
                    if x == 0:
                        break
                    assert x in active, f"line {lineno}: delete inactive {x}"
                    active.remove(x)
                deletions += 1
                continue
            assert cid > nc, f"line {lineno}: proof id {cid} overlaps input"
            assert cid not in used, f"line {lineno}: reused id {cid}"
            vals = list(map(int, toks[1:]))
            assert vals and vals[-1] == 0, f"line {lineno}: missing final 0"
            vals = vals[:-1]
            zi = vals.index(0)
            clause = tuple(vals[:zi])
            hints = tuple(vals[zi + 1:])
            assert all(h > 0 for h in hints), f"line {lineno}: negative hint"
            assert rup_check(clause, hints, db, active), f"line {lineno}: RUP failed"
            db[cid] = clause
            used.add(cid)
            active.add(cid)
            additions += 1
            if not clause:
                derived_empty = True
    assert derived_empty, "no empty clause derived"
    # Require final addition (ignoring deletions) to be empty.
    last_add = max((cid for cid in used if cid > nc), default=0)
    assert last_add > nc and db[last_add] == (), "empty clause not final addition"
    return dict(additions=additions, deletions=deletions)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print("usage: lrat_check_ref.py <cnf> <proof>", file=sys.stderr)
        sys.exit(2)
    stats = verify(sys.argv[1], sys.argv[2])
    print("VERIFIED_UNSAT_REF", " ".join(f"{k}={v}" for k, v in stats.items()))
