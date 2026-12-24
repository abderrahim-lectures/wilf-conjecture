#!/usr/bin/env python3
"""Exact checker for Paper 31, the universal genus bound g >= 2m-e-1.

Runs the exact component checkers and the saved-log checks on the inputs
published in this directory. The four full signature lists of the cells
(4,40), (5,39), (6,42) and (7,43) and the accepted full lists of (4,39),
(5,38), (6,41) and (7,42) are bulk inputs kept in the Open Math OS project;
their SHA-256 values are pinned in the component logs and certificates. The
component code also verifies every row of the four new lists when those lists
are present (see research/universal-genus-bound/run_all.sh --full).

All arithmetic is exact: Python integers, C++ integers and SHA-256.
"""
import importlib.util
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.join(HERE, "research", "universal-genus-bound")
spec = importlib.util.spec_from_file_location("verify_ugb", os.path.join(PKG, "verify_ugb.py"))
vu = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vu)

EXPECT = {
    "prune_q4_L39_full.log": "q=4 L=39 rows=10209541 bad_rows=0 eq_rows=0 keys=83931 bad_keys=0 min_slack=35 max_slack=347 m=[49,242] e=[5,21] rho=[0,237]",
    "prune_q4_L40_full.log": "q=4 L=40 rows=13221060 bad_rows=0 eq_rows=0 keys=99576 bad_keys=0 min_slack=35 max_slack=366 m=[51,254] e=[5,22] rho=[0,251]",
    "prune_q5_L38_full.log": "q=5 L=38 rows=13310588 bad_rows=0 eq_rows=0 keys=167939 bad_keys=0 min_slack=65 max_slack=327 m=[39,154] e=[5,17] rho=[0,151]",
    "prune_q5_L39_full.log": "q=5 L=39 rows=17931541 bad_rows=0 eq_rows=0 keys=209522 bad_keys=0 min_slack=67 max_slack=342 m=[40,156] e=[5,17] rho=[0,150]",
    "prune_q6_L42_full.log": "q=6 L=42 rows=20073441 bad_rows=0 eq_rows=0 keys=339768 bad_keys=0 min_slack=92 max_slack=332 m=[36,108] e=[5,13] rho=[0,93]",
    "prune_q7_L43_full.log": "q=7 L=43 rows=14104928 bad_rows=0 eq_rows=0 keys=341239 bad_keys=0 min_slack=109 max_slack=316 m=[31,79] e=[5,11] rho=[0,73]",
}


def main():
    print("== source lines ==")
    src = vu.check_source()
    print(src)
    print("== genus at most 13 ==")
    g13 = vu.check_genus13()
    print(g13)
    print("== component checks ==")
    for name in ["named_families_check.py", "analytic_ug.py", "completion_ug_check.py",
                 "k12_ug_check.py", "lp_ug_integration.py", "ilp_ug_integration.py",
                 "witness_check.py", "controls_ug.py", "negative_locus_ug.py"]:
        vu.run_script(name)
        print(name, "OK")
    k12 = json.load(open(os.path.join(PKG, "certificates", "k12_ug.json")))
    assert k12["pruned_rows"] == 0 and k12["forced"]["bad_rows"] == 0 and k12["nonforced"]["bad_rows"] == 0
    comp = json.load(open(os.path.join(PKG, "certificates", "completion_ug.json")))
    assert comp["open_lines"] == 40930 and comp["min_worst_slack"] == 356 and comp["frontier_worst_slack"] == 404
    lp = json.load(open(os.path.join(PKG, "certificates", "lp_integration_ug.json")))
    assert lp["summary"]["total_pruned_rows"] == 0 and lp["summary"]["total_pruned_keys"] == 0
    print("== saved pruning log summaries ==")
    for name, expect in EXPECT.items():
        path = os.path.join(PKG, "logs", name)
        txt = open(path).read().strip()
        assert txt == expect, (name, txt)
    print("6 pruning logs OK")
    print("== row verification logs ==")
    vlogs = vu.check_verify_logs(full=False)
    print({k: v["rows"] for k, v in vlogs.items()})
    print("WILF_UNIVERSAL_GENUS_V1_VERIFY_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
