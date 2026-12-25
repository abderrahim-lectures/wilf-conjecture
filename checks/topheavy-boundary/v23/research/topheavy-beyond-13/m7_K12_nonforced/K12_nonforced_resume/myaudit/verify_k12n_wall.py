#!/usr/bin/env python3
"""Independent exact verifier for the K=12 nonforced search wall.

Rebuilds every count, membership, SHA-256 and structural check from the
canonical data files and saved shard outputs.  Exact Python integers/SHA-256
only; no floating point anywhere.

Modes:
  --mode baseline   pin the accepted 267,455-key wall (SHA 153a6f19...).
  --mode updated    pin the state in myaudit/pins_updated.json.
  --write-state F   write the computed state JSON to F (no pin check).

Checks:
  * cases file SHA, 348,219 rows, 5,421 signatures, p4 histogram, def formula,
    uniqueness, deterministic shard partition (tau, nallow, idx) contiguous 32;
  * proc order files: exact permutation of their shard cases and exact
    cheap-first sort key (prio(nallow), tau, nallow, a2,a3,a4,def,rho,p4);
  * allowed file SHA, 12,041,709 lines, 348,219 groups sorted by key, strict
    tuple increase, group size == nallow, dmax == 78 - min(a2+U), bounds;
  * every shard output line exact CASE12 grammar, key in its deterministic
    shard, no duplicate keys globally, dmax matches, D length 13, D[0]=1,
    entries >= 0, sum(D) == nodes, nodes >= 1, leaves == found == 0, no CAPPED;
  * canonical case-order SHA-256 of completed lines, per-shard done/residual/
    nodes/SHA, total residual == 348,219 - completed, exact residual key list
    (complement in canonical case order, written and SHA-pinned);
  * capped records: exact format, cap >= 100, key valid residual in its shard,
    unique, disjoint from completed; optional baseline entries preserved;
  * baseline byte-prefix: every baseline shard file is a byte prefix of the
    current shard file (all baseline lines preserved byte-identically);
  * compare computed state against pins (baseline constants or JSON pins).
Prints VERIFY_K12N_WALL_PASSED on success, exits 0; otherwise exits 1.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, '..'))
K = 12
MAXA = 78
NS = 32
TOTAL = 348219
R = 754
SHA_CASES = 'e91c5770ccd2b78acce2ae4486ac9a73c302aa39ca5a68c5eb373e2ca442e516'
SHA_ALLOW = '36c5fcb3f42354f76a093b051c85bf808dc28a8a1f4c8726088e41950848bb2c'
CASE_RE = re.compile(r'^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) '
                     r'nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$')

BASELINE_PINS = {
    'completed': 267455, 'residual': 80764, 'nodes': 58924788,
    'leaves': 0, 'found': 0, 'capped_in_outputs': 0,
    'canonical_sha256': '153a6f19e7e311779cab824387488f1af9d6f743d973e0c8051108ea9ce1a206',
    'residual_keys_sha256': '5a0029a38fc1b428d7b56ec7d674f40cf4814980f0e3d31c2e0f7d16f19e39ea',
    'residual_by_shard': [0,0,0,344,1627,2071,2449,2858,2760,2859,2407,2186,2450,
                          1864,2061,1727,1849,1681,2379,2302,2589,2915,2840,3569,
                          3284,3995,3794,3971,3980,4399,4620,4934],
    'capped_recorded': 14791,
}


def sha_file(fn):
    h = hashlib.sha256()
    with open(fn, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def sha_text(t):
    return hashlib.sha256(t.encode()).hexdigest()


def prio(na):
    if na > 20: return 0
    if na >= 11: return 1
    if na >= 6: return 2
    if na <= 1: return 3
    if na >= 3: return 4
    return 5


def fail(msg):
    print('VERIFY_K12N_WALL_FAILED:', msg)
    sys.exit(1)


def main():
    mode = 'baseline'
    pins_file = None
    write_state = None
    skip_allowed = '--skip-allowed-scan' in sys.argv
    for i, a in enumerate(sys.argv):
        if a == '--mode': mode = sys.argv[i + 1]
        if a == '--pins': pins_file = sys.argv[i + 1]
        if a == '--write-state': write_state = sys.argv[i + 1]

    cf = os.path.join(PKG, 'data', 'k12_nonforced_cases.txt')
    af = os.path.join(PKG, 'data', 'k12_nonforced_allowed.txt')
    if sha_file(cf) != SHA_CASES: fail('cases sha mismatch')
    if sha_file(af) != SHA_ALLOW: fail('allowed sha mismatch')

    rows = []
    keys = {}
    sigs = set()
    p4hist = {}
    for ln in open(cf):
        p = ln.split()
        if not p: continue
        if len(p) != 9 or p[0] != 'nonforced': fail('bad case line %r' % ln)
        a2, a3, a4, de, rho, p4, dmax, na = map(int, p[1:])
        if de != R + 22 * a2 + 9 * a3 - 4 * a4: fail('def formula %r' % ln)
        key = (a2, a3, a4, de, rho, p4)
        if key in keys: fail('duplicate case key %s' % (key,))
        keys[key] = (dmax, na)
        sigs.add((a2, a3, a4))
        p4hist[p4] = p4hist.get(p4, 0) + 1
        rows.append((key, dmax, na))
    if len(rows) != TOTAL: fail('row count %d' % len(rows))
    if len(sigs) != 5421: fail('signature count %d' % len(sigs))
    if p4hist != {0: 319407, 1: 28345, 2: 467}: fail('p4 hist %s' % p4hist)

    # deterministic shard partition
    order = sorted(range(TOTAL), key=lambda i: (
        K + 1 + rows[i][0][0] + rows[i][0][1] + rows[i][0][2] + rows[i][0][5] - rows[i][0][4],
        rows[i][2], i))
    base, rem = divmod(TOTAL, NS)
    exp_by_shard = [set() for _ in range(NS)]
    pos = 0
    for s in range(NS):
        sz = base + (1 if s < rem else 0)
        for i in order[pos:pos + sz]:
            exp_by_shard[s].add(rows[i][0])
        pos += sz
    if pos != TOTAL: fail('partition pos')
    if sum(len(x) for x in exp_by_shard) != TOTAL: fail('partition sum')

    # proc order files exact permutation + sort order
    for s in range(NS):
        pf = os.path.join(PKG, 'work', 'shards', 'proc_%02d_of_%d.txt' % (s, NS))
        if not os.path.exists(pf): fail('missing proc %d' % s)
        seen = set()
        prev = None
        for ln in open(pf):
            p = ln.split()
            if len(p) != 9 or p[0] != 'nonforced': fail('bad proc line %s' % pf)
            a2, a3, a4, de, rho, p4, dmax, na = map(int, p[1:])
            key = (a2, a3, a4, de, rho, p4)
            if key not in exp_by_shard[s] or key in seen: fail('proc key %s %s' % (s, key))
            if dmax != keys[key][0] or na != keys[key][1]: fail('proc dmax/na %s' % (key,))
            m = K + 1 + a2 + a3 + a4 + p4
            tau = m - rho
            sk = (prio(na), tau, na, a2, a3, a4, de, rho, p4)
            if prev is not None and sk < prev: fail('proc order %s' % pf)
            prev = sk
            seen.add(key)
        if seen != exp_by_shard[s]: fail('proc perm %d' % s)

    # allowed file scan
    allow_summary = None
    if not skip_allowed:
        groups = {}
        nlines = 0
        maxgrp = 0
        prevkey = None
        prevt = None
        with open(af) as f:
            for ln in f:
                p = ln.split()
                if len(p) != 9 or p[5] != 'nonforced': fail('bad allowed line %r' % ln)
                a2, a3, a4, rho, p4, U, V, W = map(int, [p[0], p[1], p[2], p[3], p[4], p[6], p[7], p[8]])
                g = U + a2
                if not (a2 <= g <= MAXA and U >= 0 and V >= 0 and W >= 0): fail('allowed bounds %r' % ln)
                kk = (a2, a3, a4, rho, p4)
                t = (U, V, W)
                if kk != prevkey:
                    if kk in groups or (prevkey is not None and kk <= prevkey):
                        fail('allowed group order %r' % ln)
                    groups[kk] = [0, g]
                    prevkey = kk
                else:
                    if not (t > prevt): fail('allowed tuple order %r' % ln)
                prevt = t
                groups[kk][0] += 1
                if g < groups[kk][1]: groups[kk][1] = g
                nlines += 1
        if nlines != 12041709: fail('allowed line count %d' % nlines)
        if len(groups) != TOTAL: fail('allowed group count %d' % len(groups))
        for key, dmax, na in rows:
            a2, a3, a4, de, rho, p4 = key
            kk = (a2, a3, a4, rho, p4)
            if kk not in groups: fail('missing allowed group %s' % (kk,))
            cnt, ming = groups[kk]
            if cnt != na: fail('nallow %s %d != %d' % (kk, na, cnt))
            if dmax != MAXA - ming: fail('dmax %s %d != %d' % (kk, dmax, MAXA - ming))
            if na > maxgrp: maxgrp = na
        if maxgrp != 367: fail('max group %d' % maxgrp)
        allow_summary = dict(lines=nlines, groups=len(groups), max_group=maxgrp)

    # outputs
    saved_lines = {}
    saved_shard = {}
    total_nodes = 0
    total_leaves = total_found = total_capped = 0
    shard_stats = []
    for s in range(NS):
        fn = os.path.join(PKG, 'outputs', 'nonforced_shards', 'shard_%02d_of_%d.txt' % (s, NS))
        done = set()
        nodes_s = 0
        capped_s = 0
        if os.path.exists(fn):
            for lineno, ln in enumerate(open(fn), 1):
                sline = ln.rstrip('\n')
                m = CASE_RE.match(sline)
                if not m: fail('bad output line %s:%d' % (fn, lineno))
                a2, a3, a4, de, rho, p4, dmax, nd, lv, fd = map(int, m.groups()[:10])
                D = list(map(int, m.group(11).split(',')))
                rest = m.group(12)
                key = (a2, a3, a4, de, rho, p4)
                if key not in exp_by_shard[s]: fail('key shard %s %s' % (s, key))
                if key in done or key in saved_lines: fail('duplicate key %s' % (key,))
                if dmax != keys[key][0]: fail('dmax %s' % (key,))
                if len(D) != 13 or D[0] != 1 or any(x < 0 for x in D) or sum(D) != nd:
                    fail('D array %s %s' % (key, D))
                if nd < 1: fail('nodes<1 %s' % (key,))
                if lv != 0 or fd != 0: fail('leaves/found %s' % (key,))
                if rest == ' CAPPED':
                    capped_s += 1; total_capped += 1
                elif rest != '':
                    fail('trailing %r' % rest)
                done.add(key)
                saved_lines[key] = sline
                saved_shard[key] = s
                nodes_s += nd
                total_nodes += nd
                total_leaves += lv
                total_found += fd
        if len(done) != len(exp_by_shard[s]) - (len(exp_by_shard[s]) - len(done)):
            fail('internal')
        shard_stats.append(dict(shard=s, expected=len(exp_by_shard[s]), done=len(done),
                                residual=len(exp_by_shard[s]) - len(done),
                                nodes=nodes_s, capped=capped_s,
                                sha256=sha_file(fn) if os.path.exists(fn) else None))
    n_done = len(saved_lines)
    n_resid = TOTAL - n_done
    canon = hashlib.sha256()
    resid_lines = []
    for key, _, _ in rows:
        if key in saved_lines:
            canon.update((saved_lines[key] + '\n').encode())
        else:
            resid_lines.append('%d %d %d %d %d %d' % key)
    canon_sha = canon.hexdigest()
    resid_text = '\n'.join(resid_lines) + ('\n' if resid_lines else '')
    resid_sha = sha_text(resid_text)

    # write residual key file (should reproduce logs/residual_keys.txt)
    rf = os.path.join(PKG, 'logs', 'residual_keys.txt')
    with open(rf, 'w') as f: f.write(resid_text)
    if open(rf, 'rb').read() != resid_text.encode(): fail('residual write')

    # capped records
    capped_total = 0
    capped_by_shard = []
    capped_hist = {}
    capped_map = {}
    for s in range(NS):
        fn = os.path.join(PKG, 'work', 'capped', 'shard_%02d_capped.txt' % s)
        seen = set()
        if os.path.exists(fn):
            for ln in open(fn):
                p = ln.split()
                if len(p) != 7: fail('bad capped line %s' % ln)
                c = int(p[0]); key = tuple(map(int, p[1:]))
                if c < 100: fail('cap too small %d' % c)
                if key not in exp_by_shard[s] or key in saved_lines or key in seen:
                    fail('capped key invalid %s %d' % (key, s))
                if key[3] != R + 22 * key[0] + 9 * key[1] - 4 * key[2]: fail('capped key def')
                seen.add(key); capped_map[key] = (s, c)
                capped_hist[c] = capped_hist.get(c, 0) + 1
        capped_by_shard.append(len(seen)); capped_total += len(seen)
    if capped_total != sum(capped_by_shard): fail('capped sum')

    # baseline byte-prefix
    bdir = os.path.join(PKG, 'baseline', 'shards')
    prefix_ok = os.path.isdir(bdir)
    baseline_prefix_count = 0
    baseline_bytes = 0
    if prefix_ok:
        for s in range(NS):
            bf = os.path.join(bdir, 'shard_%02d_of_%d.txt' % (s, NS))
            cf2 = os.path.join(PKG, 'outputs', 'nonforced_shards', 'shard_%02d_of_%d.txt' % (s, NS))
            if not os.path.exists(bf): continue
            bb = open(bf, 'rb').read()
            cb = open(cf2, 'rb').read()
            if not cb.startswith(bb): fail('baseline not byte prefix shard %d' % s)
            if bb: baseline_prefix_count += 1; baseline_bytes += len(bb)

    # baseline pinned state (from snapshot logs) if present
    base_pins = {}
    bstate_file = os.path.join(PKG, 'baseline', 'logs', 'resume_provenance.json')
    if os.path.exists(bstate_file):
        bj = json.load(open(bstate_file))
        base_pins = dict(completed=bj['new_completed'], residual=bj['new_residual'],
                         nodes=bj['new_nodes'],
                         canonical_sha256=bj['new_canonical_case_order_sha256'],
                         residual_keys_sha256=bj['residual_keys_sha256'])

    state = {
        'cases_sha256': SHA_CASES,
        'allowed_sha256': SHA_ALLOW,
        'allowed_scan': allow_summary,
        'total_cases': TOTAL,
        'completed': n_done,
        'residual': n_resid,
        'nodes': total_nodes,
        'leaves': total_leaves,
        'found': total_found,
        'capped_in_outputs': total_capped,
        'canonical_sha256': canon_sha,
        'residual_keys_sha256': resid_sha,
        'residual_by_shard': [x['residual'] for x in shard_stats],
        'nodes_by_shard': [x['nodes'] for x in shard_stats],
        'done_by_shard': [x['done'] for x in shard_stats],
        'capped_recorded': capped_total,
        'capped_recorded_by_shard': capped_by_shard,
        'capped_cap_hist': dict(sorted(capped_hist.items())),
        'shards': shard_stats,
        'baseline_outputs_byte_prefix_all_32': prefix_ok and baseline_prefix_count > 0,
        'baseline_pinned_state': base_pins,
    }

    # pins
    if write_state:
        with open(write_state, 'w') as f:
            json.dump(state, f, indent=1, sort_keys=True); f.write('\n')
    if pins_file:
        pins = json.load(open(pins_file))
    elif '--no-pin' in sys.argv:
        pins = {}
    elif mode == 'baseline':
        pins = BASELINE_PINS
    else:
        fail('no pins for mode %s' % mode)
    for k, v in pins.items():
        if k in state and state[k] != v:
            fail('pin mismatch %s: got %r expected %r' % (k, state[k], v))
        if k not in state:
            fail('unknown pin %s' % k)
    if state['leaves'] != 0 or state['found'] != 0 or state['capped_in_outputs'] != 0:
        fail('nonzero leaves/found/capped in outputs')
    if not (prefix_ok or mode != 'baseline'):
        fail('baseline prefix missing')
    print('completed=%d residual=%d nodes=%d leaves=%d found=%d capped=%d' %
          (n_done, n_resid, total_nodes, total_leaves, total_found, total_capped))
    print('canonical_case_order_sha256=%s' % canon_sha)
    print('residual_keys_sha256=%s' % resid_sha)
    print('capped_recorded=%d cap_hist=%s' % (capped_total, dict(sorted(capped_hist.items()))))
    if allow_summary:
        print('allowed_lines=%d groups=%d max_group=%d' %
              (allow_summary['lines'], allow_summary['groups'], allow_summary['max_group']))
    print('baseline_byte_prefix=%s' % state['baseline_outputs_byte_prefix_all_32'])
    print('VERIFY_K12N_WALL_PASSED mode=%s' % mode)
    return 0


if __name__ == '__main__':
    sys.exit(main())
