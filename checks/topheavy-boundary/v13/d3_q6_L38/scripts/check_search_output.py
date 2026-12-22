#!/usr/bin/env python3
"""Check a rerun of search_v7: every ROW has leaves=valid=found=0, the DONE
totals match expected (rows,nodes), and the canonical ROW projection matches
the saved canonical file byte-for-byte via SHA-256."""
import hashlib, re, sys
q = int(sys.argv[1]); exp_rows = int(sys.argv[2]); exp_nodes = int(sys.argv[3])
canon_path = sys.argv[4]; log_path = sys.argv[5]
exp_canon_sha = sys.argv[6]
row_re = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
done_re = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
seen = set(); nodes = 0; canon = []
done = None
with open(log_path) as f:
    for line in f:
        s = line.strip()
        m = row_re.match(s)
        if m:
            idx, nn, ll, vv, ff = (int(m.group(i)) for i in range(1, 6))
            assert 0 <= idx < exp_rows and idx not in seen
            seen.add(idx); assert ll == vv == ff == 0
            nodes += nn; canon.append(f'{idx} {nn} {ll} {vv} {ff}\n')
            continue
        m = done_re.match(s)
        if m:
            done = tuple(int(m.group(i)) for i in range(1, 7))
assert len(seen) == exp_rows, (len(seen), exp_rows)
assert nodes == exp_nodes, (nodes, exp_nodes)
assert done == (q, exp_rows, exp_nodes, 0, 0, 0), done
csha = hashlib.sha256(''.join(canon).encode()).hexdigest()
assert csha == exp_canon_sha, (csha, exp_canon_sha)
assert hashlib.sha256(open(canon_path, 'rb').read()).hexdigest() == exp_canon_sha
print(f'SEARCH_RERUN_PASSED q={q} rows={exp_rows} nodes={exp_nodes} canonical_sha256={csha}')
