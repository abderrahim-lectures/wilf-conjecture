#!/usr/bin/env python3
"""Independent snapshot aggregation and exact verification of the K=9
nonforced p4=0 residual shard outputs under research/topheavy-beyond-9/D1..D3.

Read-only: never writes into D1..D3. Uses exact Python integers only.

Checks per CASE9 line:
  * 10-entry depth array D, D[0] == 1, sum(D) == nodes;
  * leaves == 0, found == 0, no CAPPED marker;
  * the key (a2,a3,a4,rho,p4) belongs to the case set of the shard implied by
    the file name (curidx % 16, curidx = 0-based nonempty line index in
    research/topheavy-beyond-8/D5_k9_p4zero/data/cases_p4zero.txt);
  * the key has at least one allowed (U,V,W) tuple in
    research/topheavy-beyond-8/D5_k9_p4zero/data/allowed_genD3R.txt;
  * duplicate keys inside a file are counted (raw lines vs unique keys).

A file that is still being appended to by another process is handled: a
trailing fragment without a final newline is reported as an in-progress
fragment and excluded from the verified-assertion totals (the file SHA-256 is
computed over the bytes read at snapshot time).
"""
import hashlib
import os
import re
import sys
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, '..', '..', '..'))
DATA8 = os.path.join(REPO, 'research', 'topheavy-beyond-8', 'D5_k9_p4zero', 'data')
CASES = os.path.join(DATA8, 'cases_p4zero.txt')
ALLOW = os.path.join(DATA8, 'allowed_genD3R.txt')
ROOT9 = os.path.join(REPO, 'research', 'topheavy-beyond-9')

EXPECT_CASES_SHA = '35e2e9e64b506a6cd36c59d9d8c5888dc20f2db3a7d6648473f1a0aa5986a48f'
EXPECT_ALLOW_SHA = 'f959195c8b9f3fa469de58f5395d8e66b30302b1771c771cd641a38849a59b6e'
NSHARDS = 16


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def load_cases():
    per_shard = defaultdict(set)
    key_shard = {}
    idx = 0
    dups = 0
    with open(CASES) as f:
        for line in f:
            if not line.strip():
                continue
            t = line.split()
            a2, a3, a4, def_, rho, p4 = (int(t[1]), int(t[2]), int(t[3]),
                                         int(t[4]), int(t[5]), int(t[6]))
            key = (a2, a3, a4, rho, p4)
            if key in key_shard:
                dups += 1
            key_shard[key] = idx % NSHARDS
            per_shard[idx % NSHARDS].add(key)
            idx += 1
    return per_shard, key_shard, idx, dups


def load_allow():
    keys = set()
    with open(ALLOW) as f:
        for line in f:
            t = line.split()
            if len(t) != 9:
                continue
            a2, a3, a4, rho, p4 = (int(t[0]), int(t[1]), int(t[2]),
                                   int(t[3]), int(t[4]))
            keys.add((a2, a3, a4, rho, p4))
    return keys


ROW_RE = re.compile(
    r'^CASE9 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) '
    r'dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$')


def parse_output(path):
    res = dict(raw=0, entries=[], bad=[], fragment=None, capped=0)
    with open(path, 'rb') as f:
        data = f.read()
    text = data.decode('utf-8', errors='replace')
    lines = text.split('\n')
    if lines and lines[-1] != '':
        res['fragment'] = lines[-1][:120]
        lines = lines[:-1]
    for li, ln in enumerate(lines):
        if not ln.strip():
            continue
        res['raw'] += 1
        m = ROW_RE.match(ln)
        if not m:
            res['bad'].append((li, ln[:120]))
            continue
        a2, a3, a4, de, rho, p4, dmax, nodes, leaves, found = (
            int(m.group(i)) for i in range(1, 11))
        D = [int(x) for x in m.group(11).split(',')]
        tail = m.group(12).strip()
        if tail:
            if tail == 'CAPPED':
                res['capped'] += 1
            else:
                res['bad'].append((li, 'tail=' + tail[:80]))
                continue
        if len(D) != 10:
            res['bad'].append((li, 'D len %d' % len(D)))
            continue
        if D[0] != 1:
            res['bad'].append((li, 'D0 != 1'))
            continue
        if sum(D) != nodes:
            res['bad'].append((li, 'sum(D)=%d != nodes=%d' % (sum(D), nodes)))
            continue
        if leaves != 0 or found != 0:
            res['bad'].append((li, 'leaves=%d found=%d' % (leaves, found)))
            continue
        res['entries'].append(((a2, a3, a4, rho, p4), nodes, dmax, de))
    return res


def main():
    out = []
    P = out.append
    P('K9_SHARDS_SNAPSHOT (read-only independent aggregation; exact integer checks)')
    P('cases_sha256=%s allowed_sha256=%s' % (sha256_file(CASES), sha256_file(ALLOW)))
    assert sha256_file(CASES) == EXPECT_CASES_SHA, 'cases SHA mismatch'
    assert sha256_file(ALLOW) == EXPECT_ALLOW_SHA, 'allowed SHA mismatch'
    P('CASES_AND_ALLOWED_SHA_OK')
    per_shard, key_shard, ncases, cdups = load_cases()
    allow_keys = load_allow()
    P('cases_total=%d distinct=%d duplicate_case_keys=%d allowed_keys=%d' % (
        ncases, len(key_shard), cdups, len(allow_keys)))
    P('shard_sizes=' + ','.join('%d:%d' % (s, len(per_shard[s])) for s in range(NSHARDS)))

    targets = []
    for member in ('D1', 'D2', 'D3'):
        for sub in ('outputs/shards', 'prior_D5A_raw', 'prior_raw', 'adopted_prior'):
            d = os.path.join(ROOT9, member, sub)
            if not os.path.isdir(d):
                continue
            for fn in sorted(os.listdir(d)):
                if re.match(r'^shard_\d+_of_16\.txt$', fn):
                    targets.append((member, sub, os.path.join(d, fn), fn))

    member_keys = defaultdict(set)
    all_keys = {}
    total_raw = 0
    total_dups = 0
    ok_files = 0
    for member, sub, path, fn in sorted(targets):
        shard = int(re.match(r'^shard_(\d+)_of_16\.txt$', fn).group(1))
        sz = os.path.getsize(path)
        h = sha256_file(path)
        pr = parse_output(path)
        keys = {}
        dup_lines = 0
        for key, nodes, dmax, de in pr['entries']:
            if key in keys:
                dup_lines += 1
                if keys[key] != nodes:
                    P('DUP_DIFF %s/%s lines=%s key=%s nodes=%d vs %d' % (
                        member, fn, sub, key, keys[key], nodes))
            else:
                keys[key] = nodes
        bad_shape = len(pr['bad'])
        not_in_shard = [k for k in keys if k not in per_shard[shard]]
        not_in_allow = [k for k in keys if k not in allow_keys]
        status = 'OK' if (bad_shape == 0 and not not_in_shard and not not_in_allow and pr['capped'] == 0 and dup_lines == 0) else 'ISSUES'
        P('FILE %s/%s file=%s bytes=%d sha256=%s raw_lines=%d unique_keys=%d dup_lines=%d '
          'bad=%d capped=%d not_in_shard=%d not_in_allow=%d fragment=%s status=%s' % (
              member, sub, fn, sz, h, pr['raw'], len(keys), dup_lines, bad_shape,
              pr['capped'], len(not_in_shard), len(not_in_allow),
              'yes' if pr['fragment'] is not None else 'no', status))
        if pr['fragment'] is not None:
            P('  FRAGMENT %r' % (pr['fragment'],))
        total_raw += pr['raw']
        total_dups += dup_lines
        if status == 'OK':
            ok_files += 1
        if sub == 'outputs/shards':
            member_keys[member].update(keys)
            for k, n in keys.items():
                if k in all_keys and all_keys[k] != n:
                    P('CROSS_DIFF key=%s nodes %d vs %d' % (k, all_keys[k], n))
                all_keys[k] = n

    P('MEMBER_KEYS ' + ' '.join('%s=%d' % (m, len(member_keys[m])) for m in ('D1', 'D2', 'D3')))
    P('TOTAL raw_lines=%d duplicate_lines=%d unique_keys=%d total_nodes=%d ok_files=%d/%d' % (
        total_raw, total_dups, len(all_keys), sum(all_keys.values()), ok_files, len(targets)))
    cov = defaultdict(int)
    for k in all_keys:
        cov[key_shard[k]] += 1
    P('COVERAGE ' + ' '.join('%d:%d/%d' % (s, cov[s], len(per_shard[s])) for s in range(NSHARDS)))
    complete = [s for s in range(NSHARDS) if cov[s] == len(per_shard[s]) and len(per_shard[s]) > 0]
    P('COMPLETE_SHARDS ' + ','.join(map(str, complete)))
    P('GLOBAL_COMPLETE %d' % (1 if len(all_keys) == ncases else 0))
    P('RESIDUAL_OPEN_KEYS %d' % (ncases - len(all_keys)))
    txt = '\n'.join(out) + '\n'
    dst = os.path.join(HERE, 'k9_snapshot.txt')
    with open(dst, 'w') as f:
        f.write(txt)
    print(txt, end='')
    return 0


if __name__ == '__main__':
    sys.exit(main())
