#!/usr/bin/env python3
"""Exact resumable node-cap pass over a selected residual key list.

Usage:
  resume_select.py --cap CAP --budget SECONDS --list FILE --tag TAG [--jobs J]

* FILE contains search-ready case lines ("nonforced a2 a3 a4 def rho p4 dmax nallow")
  in exact intended processing order.  Every key must be a canonical residual
  case (not completed) and distinct.
* Runs the audited engine bin/search_k12_gen with per-case node cap CAP (J
  disjoint slices in parallel if --jobs J) for at most BUDGET seconds per slice.
* Parses only complete newline-terminated CASE12 lines; validates grammar,
  key membership, dmax, D length 13, D[0]=1, sum(D)==nodes, leaves=found=0,
  nodes>=1; completed lines must have nodes<=CAP and no CAPPED suffix.
* Appends exact completed lines atomically to the key's canonical shard output
  (preserving existing bytes as a byte prefix), and updates work/capped/:
  a key completed now is removed from capped records; a CAPPED key is recorded
  with cap=max(old_cap, CAP).  No CAPPED line is ever written to shard outputs.
* Writes exact integer run log myaudit/runs/TAG.json (+ copy of out lines).
Exact Python integers/SHA-256 only; no floating point in any assertion.
"""
import hashlib, json, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, '..'))
K = 12
NS = 32
CASE_RE = re.compile(r'^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) '
                     r'nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$')


def sha_file(fn):
    h = hashlib.sha256()
    with open(fn, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def fail(msg):
    print('RESUME_SELECT_FAILED:', msg)
    sys.exit(1)


def main():
    args = sys.argv[1:]
    opt = {'--cap': None, '--budget': None, '--list': None, '--tag': None, '--jobs': '1'}
    i = 0
    while i < len(args):
        if args[i] in opt:
            opt[args[i]] = args[i + 1]; i += 2
        else:
            fail('unknown arg %s' % args[i])
    if any(v is None for k, v in opt.items() if k != '--jobs'): fail('missing args')
    cap = int(opt['--cap']); budget = int(opt['--budget']); jobs = int(opt['--jobs'])
    tag = opt['--tag']; lf = opt['--list']
    if cap < 100 or budget < 1 or jobs < 1 or jobs > 2: fail('bad params')

    # canonical case map and key->shard map from proc files
    cases = {}
    for ln in open(os.path.join(PKG, 'data', 'k12_nonforced_cases.txt')):
        p = ln.split()
        if not p: continue
        a2, a3, a4, de, rho, p4, dmax, na = map(int, p[1:])
        key = (a2, a3, a4, de, rho, p4)
        cases[key] = (dmax, na, dmax and 0)
    shard_of = {}
    for s in range(NS):
        pf = os.path.join(PKG, 'work', 'shards', 'proc_%02d_of_%d.txt' % (s, NS))
        for ln in open(pf):
            p = ln.split()
            if p: shard_of[tuple(map(int, p[1:7]))] = s
    if len(cases) != 348219 or len(shard_of) != 348219: fail('canonical map')

    # current completed keys and capped records
    done = set()
    out_files = {}
    for s in range(NS):
        fn = os.path.join(PKG, 'outputs', 'nonforced_shards', 'shard_%02d_of_%d.txt' % (s, NS))
        out_files[s] = fn
        if os.path.exists(fn):
            for ln in open(fn):
                m = CASE_RE.match(ln.rstrip('\n'))
                if not m: fail('bad existing line %s' % fn)
                k = tuple(map(int, m.groups()[:6]))
                if k in done: fail('dup existing key %s' % (k,))
                done.add(k)
    capped = {}
    for s in range(NS):
        fn = os.path.join(PKG, 'work', 'capped', 'shard_%02d_capped.txt' % s)
        if os.path.exists(fn):
            for ln in open(fn):
                p = ln.split()
                if len(p) != 7: fail('bad capped line %s' % ln)
                capped[tuple(map(int, p[1:]))] = int(p[0])

    # input list
    inputs = []
    seen = set()
    for ln in open(lf):
        s = ln.strip()
        if not s: continue
        p = s.split()
        if len(p) != 9 or p[0] != 'nonforced': fail('bad input line %r' % s)
        a2, a3, a4, de, rho, p4, dmax, na = map(int, p[1:])
        key = (a2, a3, a4, de, rho, p4)
        if key not in cases: fail('input key not canonical %s' % (key,))
        if key in seen: fail('dup input key %s' % (key,))
        if key in done: fail('input key already done %s' % (key,))
        if dmax != cases[key][0] or na != cases[key][1]: fail('input dmax/na %s' % (key,))
        seen.add(key); inputs.append(s)
    if not inputs: fail('empty input')

    tmpdir = os.path.join(PKG, 'work', 'tmp')
    os.makedirs(tmpdir, exist_ok=True)
    allow = os.path.join(PKG, 'data', 'k12_nonforced_allowed.txt')
    binp = os.path.join(PKG, 'bin', 'search_k12_gen')
    t_start = time.monotonic()
    procs = []
    slices = []
    for j in range(jobs):
        sub = inputs[j::jobs]
        if not sub:
            slices.append(None); continue
        inf = os.path.join(tmpdir, 'sel_%s_%d.in' % (tag, j))
        outf = os.path.join(tmpdir, 'sel_%s_%d.out' % (tag, j))
        with open(inf, 'w') as f: f.write('\n'.join(sub) + '\n')
        try: os.remove(outf)
        except OSError: pass
        slices.append((j, sub, inf, outf, len(sub)))
    for sl in slices:
        if sl is None: continue
        j, sub, inf, outf, nsub = sl
        p = subprocess.Popen([binp, '--batch', inf, allow, outf, '0', '1', str(cap)],
                             stdout=subprocess.DEVNULL, stderr=open(outf + '.stderr', 'w'))
        procs.append((p, sl, time.monotonic()))
    # wait with remaining budget (each slice gets full budget from its start)
    results = []
    for p, sl, t0 in procs:
        j, sub, inf, outf, nsub = sl
        try:
            rc = p.wait(timeout=max(1, budget - int(time.monotonic() - t0)))
        except subprocess.TimeoutExpired:
            p.kill(); p.wait(); rc = 124
        wall_ms = int(round((time.monotonic() - t0) * 1000))
        results.append((sl, rc, wall_ms))

    added = 0; newly_capped = 0; nodes_done = 0; nodes_capped = 0
    processed = 0; out_lines = []
    added_by_shard = {}
    cap_by_shard = {}
    for sl, rc, wall_ms in results:
        j, sub, inf, outf, nsub = sl
        if not os.path.exists(outf):
            continue
        raw = open(outf, 'rb').read()
        parts = raw.split(b'\n')
        # ignore an incomplete final line without newline
        for b in parts[:-1]:
            ln = b.decode('utf-8')
            m = CASE_RE.match(ln)
            if not m: fail('bad engine line %r' % ln[:120])
            a2, a3, a4, de, rho, p4, dmax, nd, lv, fd = map(int, m.groups()[:10])
            D = list(map(int, m.group(11).split(',')))
            rest = m.group(12)
            key = (a2, a3, a4, de, rho, p4)
            if key not in seen: fail('engine returned foreign key %s' % (key,))
            if rest not in ('', ' CAPPED'): fail('bad tail %r' % rest)
            if dmax != cases[key][0]: fail('engine dmax %s' % (key,))
            if len(D) != 13 or D[0] != 1 or any(x < 0 for x in D) or sum(D) != nd:
                fail('engine D %s %s' % (key, D))
            if nd < 1 or lv != 0 or fd != 0: fail('engine counts %s %d %d %d' % (key, nd, lv, fd))
            processed += 1
            if rest == ' CAPPED':
                if nd != cap: fail('capped nodes != cap %s %d' % (key, nd))
                newly_capped += 1; nodes_capped += nd
                capped[key] = max(capped.get(key, 0), cap)
                s = shard_of[key]; cap_by_shard[s] = cap_by_shard.get(s, 0) + 1
            else:
                if nd > cap: fail('completed nodes > cap %s %d' % (key, nd))
                if key in done: fail('engine duplicate done %s' % (key,))
                done.add(key); added += 1; nodes_done += nd
                if key in capped: del capped[key]
                s = shard_of[key]; added_by_shard[s] = added_by_shard.get(s, 0) + 1
                out_lines.append((s, ln))
    # merge atomically: shard outputs old bytes + added lines
    by_shard = {}
    for s, ln in out_lines: by_shard.setdefault(s, []).append(ln)
    for s, lines in by_shard.items():
        fn = out_files[s]
        old = open(fn, 'rb').read() if os.path.exists(fn) else b''
        if old and not old.endswith(b'\n'): fail('existing output not newline terminated')
        new = old + b''.join((x + '\n').encode() for x in lines)
        tmp = fn + '.tmp.%s' % tag
        with open(tmp, 'wb') as f: f.write(new)
        os.replace(tmp, fn)
    # rewrite all capped files (deterministic sorted) only if capped changed
    if added or newly_capped:
        for s in range(NS):
            fn = os.path.join(PKG, 'work', 'capped', 'shard_%02d_capped.txt' % s)
            lines = []
            for k in sorted(capped):
                if shard_of[k] == s:
                    lines.append('%d %d %d %d %d %d %d\n' % (capped[k], *k))
            tmp = fn + '.tmp.%s' % tag
            with open(tmp, 'w') as f: f.writelines(lines)
            os.replace(tmp, fn)
    # clean temp
    for sl in slices:
        if sl is None: continue
        j, sub, inf, outf, nsub = sl
        for f in (inf, outf, outf + '.stderr'):
            try: os.remove(f)
            except OSError: pass
    logd = os.path.join(HERE, 'runs'); os.makedirs(logd, exist_ok=True)
    rec = {
        'tag': tag, 'cap': cap, 'budget_s': budget, 'jobs': jobs,
        'input_count': len(inputs), 'input_list_sha256': sha_file(lf),
        'processed': processed, 'added': added, 'newly_capped': newly_capped,
        'nodes_added': nodes_done, 'nodes_capped': nodes_capped,
        'added_by_shard': {str(k): v for k, v in sorted(added_by_shard.items())},
        'capped_by_shard': {str(k): v for k, v in sorted(cap_by_shard.items())},
        'slices': [{'job': sl[0], 'input': sl[4], 'rc': rc, 'wall_ms': wall_ms} for sl, rc, wall_ms in results],
        'total_elapsed_ms': int(round((time.monotonic() - t_start) * 1000)),
        'engine_sha256': sha_file(binp), 'allowed_sha256': sha_file(allow),
        'completed_after': len(done), 'capped_after': len(capped),
    }
    with open(os.path.join(logd, tag + '.json'), 'w') as f:
        json.dump(rec, f, indent=1, sort_keys=True); f.write('\n')
    print('RESUME_SELECT tag=%s cap=%d input=%d processed=%d added=%d newly_capped=%d '
          'nodes_added=%d nodes_capped=%d elapsed_ms=%d' %
          (tag, cap, len(inputs), processed, added, newly_capped, nodes_done, nodes_capped, rec['total_elapsed_ms']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
