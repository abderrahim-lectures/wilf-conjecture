#!/usr/bin/env python3
"""Verify the 16 p1-partitioned n=16 screen outputs, aggregate exact counts,
and check the canonical merged survivor file (numeric part order K=0..15,
where part K means p1 mod 16 = K; part 0 is p1=16)."""
import os, sys, hashlib, glob

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
PARTS = os.path.join(ROOT, 'data', 'screen_parts')
MERGED = os.path.join(ROOT, 'data', 'survivors_n16_merged.txt')
EXPECTED_SHA = '03b8ab758f8162fdcecb04924628f9dba32b829bfd07fffa66bff919e2a35c22'
EXPECTED = {
    'orig': 495300413, 'strict': 490091427, 'stage': 110622626,
    'a2': 110622626, 'Rside': 110413667, 'profile': 11021089,
    'pre': 5406746, 'survivors': 15668, 'alpha2_timeouts': 0,
}
EXPECTED_FAILS = {
    'N5ref': 12685632, 'N5ref_R': 8539, 'central_infeas': 5614343,
    'conc_gapk13': 772705, 'kneser': 1, 'p3_U': 4618373,
    'prof_R': 5845, 'prof_S': 99386733, 'rho_R': 1665,
    'sharp': 366783168, 'sharp_R': 198755,
}
EXPECTED_PER_PART = [1878,0,0,0,0,0,0,0,0,0,1,265,1358,3688,5002,3476]
HEADER = 'n p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4'

def main():
    tot = {'n': 16}
    fail = {}
    part_rows = []
    for K in range(16):
        sf = os.path.join(PARTS, f'summary_part{K:02d}.out')
        lines = open(sf).read().splitlines()
        summaries = [l for l in lines if l.startswith('SUMMARY')]
        assert len(summaries) == 1, (K, summaries)
        seen_n = False
        for tok in summaries[0].split()[1:]:
            k, v = tok.split('=')
            if k == 'n':
                assert int(v) == 16
                seen_n = True
            else:
                tot[k] = tot.get(k, 0) + int(v)
        assert seen_n
        for l in lines:
            if l.startswith('FAIL '):
                _, name, val = l.split()
                fail[name] = fail.get(name, 0) + int(val)
        pf = os.path.join(PARTS, f'survivors_part{K:02d}.txt')
        ls = open(pf).read().splitlines()
        assert ls and ls[0].strip() == HEADER, (K, ls[:1])
        rows = ls[1:]
        assert len(rows) == EXPECTED_PER_PART[K], (K, len(rows), EXPECTED_PER_PART[K])
        for r in rows:
            p1 = int(r.split()[1])
            assert p1 % 16 == K, (K, p1)
        part_rows.append(rows)
        # verify this part's survivor count in its own summary equals file count
        ps = None
        for tok in summaries[0].split()[1:]:
            k, v = tok.split('=')
            if k == 'survivors': ps = int(v)
        assert ps == len(rows), (K, ps, len(rows))
    for k, v in EXPECTED.items():
        assert tot.get(k) == v, (k, tot.get(k), v)
    assert fail == EXPECTED_FAILS, (fail, EXPECTED_FAILS)
    merged_lines = []
    for K in range(16):
        merged_lines.extend(part_rows[K])
    assert len(merged_lines) == tot['survivors']
    # Compare with canonical merged file
    data = open(MERGED, 'rb').read()
    sha = hashlib.sha256(data).hexdigest()
    assert sha == EXPECTED_SHA, sha
    mls = data.decode().splitlines()
    assert mls[0].strip() == HEADER
    assert mls[1:] == merged_lines, 'merged file order/content mismatch'
    # Print aggregated summary deterministically
    print('MERGE_SCREEN n=16 parts=16 rows=' + str(tot['survivors']))
    print('SCREEN_TOTALS ' + ' '.join(f'{k}={tot[k]}' for k in
          ['orig','strict','stage','a2','Rside','profile','pre','survivors','alpha2_timeouts']))
    print('SCREEN_FAILS ' + ' '.join(f'{k}={fail[k]}' for k in sorted(fail)))
    print('PER_PART_SURVIVORS ' + ' '.join(map(str, EXPECTED_PER_PART)))
    print('MERGED_SHA256 ' + sha)
    print('MERGE_SCREEN PASSED')

if __name__ == '__main__':
    main()
