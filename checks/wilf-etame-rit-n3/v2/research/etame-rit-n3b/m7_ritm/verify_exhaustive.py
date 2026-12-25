#!/usr/bin/env python3
"""Validate the saved exhaustive RIT/RIT_m output (size <= 26) and cross-check
the size<=20 wild records against the published canonical data file.

Inputs (in this directory):
  ritm_enum_m26_output.txt : stdout of ./ritm_enum 26
  ritm_enum_m26_dump.txt   : stdout of ./ritm_enum 26 --dump
The C++ program enumerates every nonempty 3-variable downset of size<=26
exactly once (MacMahon coefficients asserted), computes exact vm (certified
greedy lower bound; exact subset DP for borderline/wild shapes), and for every
wild |X_1|=3 shape performs an exact bitmask search for a linear injection at
every modulus in the forbidden RIT_m window.
"""
import sys, json, hashlib, re
from collections import Counter
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ritm_lib as L

HERE = Path(__file__).resolve().parent
OUT = HERE / "ritm_enum_m26_output.txt"
DUMP = HERE / "ritm_enum_m26_dump.txt"
JSON_DATA = L.RITDIR / "data" / "wild_m20.json"
JSON_SHA = "82d93c703763584b73eecd3d1ac8e268acf68e94da2441d5ec1c7f709c24ff63"

EXPECTED_WILD_BY_M = {13:3, 17:126, 18:45, 19:118, 20:28, 21:525, 22:153,
                      23:775, 24:171, 25:2853, 26:798}
EXPECTED_MARGIN = {2:4339, 4:1191, 6:61, 8:4}  # abs(margin)
EXPECTED_T = {1:5594, 2:1}
MACMAHON = [0,1,3,6,13,24,48,86,160,282,500,859,1479,2485,4167,6879,
            11297,18334,29601,47330,75278,118794,186475,290783,451194,
            696033,1068745]


def parse_seq(s):
    return tuple(tuple(int(x) for x in part.split(',')) for part in s.split(';'))


def main():
    out_text = OUT.read_text()
    dump_text = DUMP.read_text()
    assert "MacMahon counts match: YES" in out_text
    assert "violations=0" in out_text
    assert "MAXM=26 shapes=3010856" in out_text
    # parse summary lines
    m_wild = re.search(r"wild total=(\d+) by m:(.*)", out_text)
    assert m_wild and int(m_wild.group(1)) == 5595
    got_by_m = {}
    for tok in m_wild.group(2).split():
        m, c = tok.split(':'); got_by_m[int(m)] = int(c)
    assert got_by_m == EXPECTED_WILD_BY_M
    # parse W records from dump
    recs = []
    for line in dump_text.splitlines():
        if not line.startswith("W "):
            continue
        toks = line.split()
        m, D, vm, marg, t = map(int, toks[1:6])
        seq = parse_seq(toks[6])
        recs.append((m, D, vm, marg, t, seq))
    assert len(recs) == 5595
    by_m = Counter(r[0] for r in recs)
    assert dict(by_m) == EXPECTED_WILD_BY_M
    marg_hist = Counter(-r[3] for r in recs)
    assert dict(marg_hist) == EXPECTED_MARGIN
    t_hist = Counter(r[4] for r in recs)
    assert dict(t_hist) == EXPECTED_T
    # recompute invariants from each stored shape (exact, self-contained)
    for (m, D, vm, marg, t, seq) in recs:
        assert D == m - 4 and m == sum(sum(p) for p in seq)
        # exact window length from definitions
        tt = 0
        while (4 + tt) * vm < 2 * D:
            tt += 1
        assert tt == t, (m, D, vm, t, tt)
        assert marg == 4 * vm - 2 * D < 0
        # the unique t=2 shape is Delta_3
        if t == 2:
            assert (m, D, vm, marg) == (20, 16, 6, -8)
            assert L.simplex(3) == L.R.shape_from_slices([list(p) for p in seq])
    # cross-check all 320 size<=20 wild records against published JSON
    blob = JSON_DATA.read_bytes()
    assert hashlib.sha256(blob).hexdigest() == JSON_SHA
    recs20 = json.loads(blob.decode())
    def seqstr(seq):
        return ';'.join(','.join(str(x) for x in part) for part in seq)
    exp20 = sorted((r['m'], r['D'], r['vm'], r['margin'], seqstr(r['seq'])) for r in recs20)
    ours20 = sorted((m, D, vm, marg, seqstr(seq)) for (m, D, vm, marg, t, seq) in recs if m <= 20)
    assert len(ours20) == 320 and ours20 == exp20
    # summary line parser sanity (dpCalls etc)
    assert "maxVdp=21" in out_text
    print("EXHAUSTIVE RIT/RIT_m CHECK PASSED (sizes <= 26)")
    print("  total nonempty 3-var downsets:", sum(MACMAHON[1:27]))
    print("  wild by m:", EXPECTED_WILD_BY_M)
    print("  wild |M| histogram:", EXPECTED_MARGIN)
    print("  forbidden-window t histogram:", EXPECTED_T)
    print("  all 320 wild size<=20 records match published canonical JSON exactly")
    print("  dump sha256:", hashlib.sha256(dump_text.encode()).hexdigest())
    print("  output sha256:", hashlib.sha256(out_text.encode()).hexdigest())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
