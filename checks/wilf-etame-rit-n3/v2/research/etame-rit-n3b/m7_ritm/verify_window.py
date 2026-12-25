#!/usr/bin/env python3
"""Exact verification of the RIT_m forbidden-window reduction on all 320 wild
3-variable downsets of size <= 20 (canonical data file with asserted SHA-256).

For every wild record we:
  * rebuild X from its slice sequence and recompute m, |X_1|, D, V, loops,
    edges, exact vm (subset DP), margin, corners;
  * compute t = min{s>=0 : (4+s)*vm >= 2D} (since |X_1|=3);
  * assert that no linear injection exists at any modulus m,...,m+t-1;
  * assert that the recorded minimal injective modulus m0 >= m is indeed the
    first modulus with an injection (exact search for every modulus in
    [m, m0-1] and an explicit witness at m0), and that the RIT_m margin at m0
    is nonnegative.
Since the coefficient 4+(M-m) only grows with M, this verifies RIT_m at
every modulus M >= m for all 320 wild shapes.  Shapes with margin >= 0
satisfy RIT_m automatically (coefficient >=4 already suffices).
"""
import sys, json, hashlib, time
from collections import Counter
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ritm_lib as L
R = L.R

DATA = L.RITDIR / "data" / "wild_m20.json"
DATA_SHA = "82d93c703763584b73eecd3d1ac8e268acf68e94da2441d5ec1c7f709c24ff63"


def main():
    t0 = time.time()
    blob = DATA.read_bytes()
    assert hashlib.sha256(blob).hexdigest() == DATA_SHA
    recs = json.loads(blob.decode())
    assert len(recs) == 320
    t_hist = Counter(); mods_checked = 0
    delta_hist = Counter(); min_ritm_margin = 10**9
    t2_shapes = []
    for rec in recs:
        X, inv = L.check_shape_record(rec["seq"])
        for key in ("m", "n1", "D", "V", "loops", "edges", "vm", "margin", "corners"):
            assert inv[key] == rec[key], (key, inv[key], rec[key], rec)
        assert inv["n1"] == 3 and inv["margin"] < 0
        m, D, vm = inv["m"], inv["D"], inv["vm"]
        assert m == len(X) and D == m - 4
        t = L.window_length(3, D, vm)
        t_hist[t] += 1
        if t == 2:
            t2_shapes.append(rec["seq"])
        # no injection in the forbidden window
        diffs = R.diffs_of(X)
        for mod in range(m, m + t):
            mods_checked += 1
            assert not R.has_inj3(X, mod, diffs), ("RIT_m counterexample", m, mod, rec)
        # recorded minimal injective modulus m0: verify minimality and witness
        m0 = rec["m0"]
        assert m0 >= m
        for mod in range(m, m0):
            assert not R.has_inj3(X, mod, diffs), ("m0 not minimal", m, m0, mod, rec)
        w = R.has_inj3(X, m0, diffs, want_map=True)
        assert w is not None and R.verify_map3(X, m0, *w)
        delta_hist[m0 - m] += 1
        ritm = (4 + (m0 - m)) * vm - 2 * D
        assert ritm >= 0 and ritm == rec["ritm_margin"]
        min_ritm_margin = min(min_ritm_margin, ritm)
    # exact expected structure
    assert t_hist == Counter({1: 319, 2: 1}), t_hist
    assert len(t2_shapes) == 1
    delta_by_m = {}
    for rec in recs:
        delta_by_m.setdefault(rec["m"], Counter())[rec["m0"] - rec["m"]] += 1
    assert {k: dict(v) for k, v in delta_by_m.items()} == {
        13: {2: 3},
        17: {2: 24, 3: 54, 4: 18, 5: 27, 7: 3},
        18: {2: 6, 4: 18, 6: 21},
        19: {1: 18, 3: 24, 4: 12, 5: 33, 6: 12, 7: 15, 9: 3, 11: 1},
        20: {4: 6, 5: 6, 6: 6, 8: 6, 10: 4},
    }
    # the unique t=2 shape is the degree<=3 simplex
    X2, inv2 = L.check_shape_record(t2_shapes[0])
    assert X2 == L.simplex(3)
    assert inv2["m"] == 20 and inv2["D"] == 16 and inv2["vm"] == 6
    print("WINDOW REDUCTION CHECK PASSED")
    print("  320 wild shapes size<=20 recomputed exactly from canonical records")
    print("  forbidden-window length histogram t:", dict(sorted(t_hist.items())))
    print("  unique t=2 shape: degree<=3 simplex Delta_3 (m=20,D=16,vm=6)")
    print("  window moduli checked (no injection):", mods_checked)
    print("  minimal-injective-modulus checks: all 320 m0 minimal, witnesses verified")
    print("  min RIT_m margin at m0:", min_ritm_margin)
    print("  elapsed %.2fs" % (time.time() - t0))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
