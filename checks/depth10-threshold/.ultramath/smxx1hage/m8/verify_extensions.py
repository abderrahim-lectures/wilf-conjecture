#!/usr/bin/env python3
"""Certify C=33,34,35: enumeration + closure/large-part obstruction +
exact SAT D-bound (cadical).  Exact integer/boolean arithmetic; no floats.

Requires cadical on PATH (available at /opt/lean/bin/cadical in the VM).
"""
import sys, json, time
from pipeline_C import run

EXPECTED = {
    33: {"nA": 20751, "nB": 728288, "nbad": 16},
    34: {"nA": 30137, "nB": 959192, "nbad": 42},
    35: {"nA": 43216, "nB": 1256086, "nbad": 72},
}

def main():
    Cs = [int(x) for x in sys.argv[1:]] or [33, 34, 35]
    t0 = time.time()
    from verify_boundary import check_analytic
    na = check_analytic(35)
    print("PASS analytic regime q>=2C+4 for C=26..35: %d candidate shapes" % na, flush=True)
    for C in Cs:
        out = run(C, verbose=False)
        exp = EXPECTED.get(C)
        if exp:
            assert out["nA"] == exp["nA"] and out["nB"] == exp["nB"] and out["nbad"] == exp["nbad"], (
                C, out["nA"], out["nB"], out["nbad"], exp)
        assert not out["unresolved"], out["unresolved"]
        sat_cases = sum(len(r["sat_killed"]) for r in out["results"])
        clo_cases = sum(len(r["closure_killed"]) for r in out["results"])
        print("PASS C=%d: nA=%d nB=%d nbad=%d closure_kills=%d sat_kills=%d unresolved=0"
              % (C, out["nA"], out["nB"], out["nbad"], clo_cases, sat_cases), flush=True)
    print("=== ALL EXTENSION CHECKS PASSED (%.1fs) ===" % (time.time() - t0), flush=True)

if __name__ == '__main__':
    main()
