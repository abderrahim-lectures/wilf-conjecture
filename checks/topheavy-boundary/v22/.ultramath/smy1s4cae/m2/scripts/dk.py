#!/usr/bin/env python3
"""Exact direct-Kunz package driver for m=39 at q=7,8,9.

All arithmetic is exact Python integer arithmetic and SHA-256; the only
non-integer tokens are the `time=<...>s` timing fields produced by the
accepted C++ search binaries, which are -- where present -- matched
syntactically and never parsed or used as numbers.
"""
import hashlib, os, re, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
BIN = HERE / "bin"
SRC = HERE / "src"
WORK = HERE / "work"

Q_MINL = {7: 21, 8: 24, 9: 27}
CHUNK = 500000

BIN_HASHES = {
    'fast_search': '72f4d068f54381e6eeae7d8fb9f928259b66527d0128f2005c751618319d52bb',
    'gen_rows': '64ebeda73e1ec9a0c00b71b406302ffe817017eb6c5858ffaea48d2de307ebba',
    'gen_rows_stream': 'e85f5562d5a4247d0c5fec70f9b893b7068dfb905e4160b6eb336e68bb6af0e8',
    'fast_search_noblev': 'e827a893aeec8e516e9dd26805f46f006d27aa2ab45187139451c625a49ed894',
    'verify_rows': 'ce7c4463a8c6d2311898a01f4b93aafe3f513a9ad187c09e5bdaaf49aa96e7fc',
    'compare_multiset': '97b91647690c029c66e2b2db703c163f0f2d9639b1a2e7b526790f688354b7fc',
}
SRC_HASHES = {
    'gen_rows.cpp': '8fda92d61cf9738e4650836f102f69d32a41e051df7760202fa465b33d1d8378',
    'gen_rows_stream.cpp': 'bc9152f1f3e7cecaab810439f519c00ef92d70bcd2ea7cd7f9246bc33185c14a',
    'fast_search.cpp': '3ae1605fecdc36c863966b286081335f56fd64b1303c8fea5eedd165f7aa4f3a',
    'fast_search_noblev.cpp': '773a0506c02f6633e5a10d29e2faff2aa6ba6b8796d6e0044570f49976129143',
    'verify_rows.cpp': '28444c869e4faab6dddc575d424e4bbe48da8d138715500944300e18fc96853b',
    'compare_multiset.cpp': '1356e5f8af4904431c1718ef4dfaba151d5bb2c2f7e2abed6c09b57ea38dacb4',
    'gen_positive2.py': '399b5d8873b66adb0f0f4b9932baa55ee50e57ab6c7e6139252cd33da874dbec',
    'gen_positive_highq.py': '601f405f003cefde9adab33d41f5b8c89d0ecc6b2a19419a3865210aee843eaf',
    'compare_pos.py': '14c00f2054909f3eb42a87547210c7916272a8133d879c3366b6929379577f44',
}

DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=(\S+)$')
TIME_RE = re.compile(r'^[0-9]+\.[0-9]+s$')
ROW_RE = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')

POS2_VALID = {2: 89, 3: 410, 4: 1502, 5: 3715, 6: 8534}
POS2_ROWS = {2: 57, 3: 202, 4: 488, 5: 977, 6: 1766}
HIGHQ_VALID = {7: 58, 8: 83, 9: 82, 10: 61}


def die(msg):
    raise AssertionError(msg)


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def check_tools():
    for name, h in BIN_HASHES.items():
        p = BIN / name
        if not p.exists():
            die(f'missing binary {p}')
        got = sha256_file(p)
        if got != h:
            die(f'binary {name} sha {got}!={h}')
    for name, h in SRC_HASHES.items():
        p = SRC / name
        if not p.exists():
            die(f'missing source {p}')
        got = sha256_file(p)
        if got != h:
            die(f'source {name} sha {got}!={h}')


def qdir(Q):
    return WORK / f'q{Q}'


def shard_names(Q, meta):
    return [f's_{i:04d}.txt' for i in range(meta['shards'])]


def read_meta(Q):
    p = qdir(Q) / 'meta.txt'
    lines = p.read_text().splitlines()
    hdr = lines[0].split()
    if hdr[0] != f'q={Q}' or not hdr[1].startswith('m='):
        die(f'bad meta header {lines[0]!r}')
    M = int(hdr[1].split('=')[1])
    minL = int(hdr[2].split('=')[1])
    kv = {}
    for ln in lines[1:7]:
        k, v = ln.split('=', 1)
        kv[k] = v
    meta = dict(Q=Q, M=M, minL=minL, rows=int(kv['rows']), bytes=int(kv['bytes']),
                sha256=kv['sha256'], shards=int(kv['shards']),
                chunk=int(kv['chunk']), last_shard_rows=int(kv['last_shard_rows']))
    per = {}
    for ln in lines[7:]:
        name, sz, nr, h = ln.split()
        per[name] = (int(sz), int(nr), h)
    if len(per) != meta['shards']:
        die(f'meta per-shard entries {len(per)}!={meta["shards"]}')
    meta['per'] = per
    meta['meta_sha'] = sha256_file(p)
    return meta


def cmd_gen(Q, M, MINL, ROWS):
    check_tools()
    if Q not in Q_MINL or MINL != Q_MINL[Q]:
        die(f'bad Q/minL {Q}/{MINL}')
    d = qdir(Q)
    sh = d / 'shards'
    logs = d / 'logs'
    sh.mkdir(parents=True, exist_ok=True)
    logs.mkdir(parents=True, exist_ok=True)
    done = sh / '.gen_done'
    meta_p = d / 'meta.txt'
    if done.exists() and meta_p.exists():
        meta = read_meta(Q)
        if meta['M'] == M and meta['rows'] == ROWS:
            print(f'GEN_ALREADY_DONE q={Q} m={M} rows={ROWS} shards={meta["shards"]} sha={meta["sha256"]}')
            return
        die('existing meta does not match requested cell')
    for f in sh.glob('s_*.txt'):
        f.unlink()
    if done.exists():
        done.unlink()
    pipe = d / '.rows.pipe'
    if pipe.exists():
        pipe.unlink()
    os.mkfifo(pipe)
    gen_out = logs / f'gen_rows_q{Q}_m{M}.out'
    t0 = int(time.time())
    with open(gen_out, 'wb') as go:
        gen = subprocess.Popen([str(BIN / 'gen_rows_stream'), str(Q), str(M), str(MINL), str(pipe)], stdout=go)
        spl = subprocess.Popen(['split', '-l', str(CHUNK), '-d', '-a', '4', '--additional-suffix=.txt', str(pipe), str(sh / 's_')])
        rc_g = gen.wait()
        rc_s = spl.wait()
    t1 = int(time.time())
    if pipe.exists():
        pipe.unlink()
    if rc_g != 0 or rc_s != 0:
        die(f'generation failed gen_rc={rc_g} split_rc={rc_s}')
    gout = gen_out.read_text().strip()
    exp_g = f'q={Q} m={M} minL={MINL} rows={ROWS}'
    if gout != exp_g:
        die(f'gen output {gout!r}!={exp_g!r}')
    # compute exact shard meta and global hash
    files = sorted(sh.glob('s_*.txt'))
    nsh = (ROWS + CHUNK - 1) // CHUNK
    if len(files) != nsh:
        die(f'shards {len(files)}!={nsh}')
    if [f.name for f in files] != [f's_{i:04d}.txt' for i in range(nsh)]:
        die('noncontiguous shard names')
    g = hashlib.sha256()
    tot_lines = tot_bytes = 0
    rows_meta = []
    man = []
    for i, f in enumerate(files):
        h = hashlib.sha256()
        ln_ct = sz = 0
        with open(f, 'rb') as fh:
            while True:
                b = fh.read(1 << 20)
                if not b:
                    break
                h.update(b)
                g.update(b)
                sz += len(b)
                ln_ct += b.count(b'\n')
        exp = CHUNK if i < nsh - 1 else ROWS - (nsh - 1) * CHUNK
        if ln_ct != exp:
            die(f'shard {f.name} rows {ln_ct}!={exp}')
        hh = h.hexdigest()
        rows_meta.append(f'{f.name} {sz} {ln_ct} {hh}\n')
        man.append(f'{hh}  {f.name}\n')
        tot_lines += ln_ct
        tot_bytes += sz
    if tot_lines != ROWS:
        die(f'total rows {tot_lines}!={ROWS}')
    row_sha = g.hexdigest()
    with open(sh / 'SHA256SUMS', 'w') as f:
        f.writelines(man)
    last = ROWS - (nsh - 1) * CHUNK
    with open(meta_p, 'w') as f:
        f.write(f'q={Q} m={M} minL={MINL}\n')
        f.write(f'rows={tot_lines}\n')
        f.write(f'bytes={tot_bytes}\n')
        f.write(f'sha256={row_sha}\n')
        f.write(f'shards={nsh}\n')
        f.write(f'chunk={CHUNK}\n')
        f.write(f'last_shard_rows={last}\n')
        f.writelines(rows_meta)
    done.write_text(f'rows={ROWS}\nshards={nsh}\nsha256={row_sha}\n')
    t2 = int(time.time())
    print(f'GEN_DONE q={Q} m={M} minL={MINL} rows={tot_lines} bytes={tot_bytes} shards={nsh} last={last} sha256={row_sha} gen_wall={t1-t0}s hash_wall={t2-t1}s')


def cmd_verify_rows(Q):
    check_tools()
    meta = read_meta(Q)
    sh = qdir(Q) / 'shards'
    logp = qdir(Q) / 'logs' / 'verify_rows_all.log'
    t0 = int(time.time())
    total = 0
    lines = []
    for i, name in enumerate(shard_names(Q, meta)):
        exp = meta['per'][name][1]
        out = subprocess.run([str(BIN / 'verify_rows'), str(Q), str(sh / name)],
                             capture_output=True, text=True, check=True).stdout.strip()
        want = f'VERIFY_ROWS PASS q={Q} rows={exp}'
        if out != want:
            die(f'verify_rows {name}: {out!r}!={want!r}')
        lines.append(f'{name} {out}\n')
        total += exp
    if total != meta['rows']:
        die(f'verify total {total}!={meta["rows"]}')
    lines.append(f'VERIFY_ROWS_ALL_PASS q={Q} rows={total} shards={meta["shards"]}\n')
    logp.write_text(''.join(lines))
    t1 = int(time.time())
    print(f'VERIFY_ROWS_ALL_PASS q={Q} rows={total} shards={meta["shards"]} wall={t1-t0}s log_sha={sha256_file(logp)}')


def parse_done_raw(raw, Q, exp_rows):
    txt = raw.decode()
    lines = txt.rstrip('\n').split('\n')
    rows_out = []
    done = None
    for ln in lines:
        if ln.startswith('ROW '):
            m = ROW_RE.match(ln)
            if not m:
                die(f'malformed ROW line {ln!r}')
            rows_out.append(tuple(map(int, m.groups())))
        elif ln.startswith('DONE '):
            if done is not None:
                die('multiple DONE lines')
            m = DONE_RE.match(ln)
            if not m:
                die(f'malformed DONE line {ln!r}')
            q, rows, nodes, leaves, valid, found = map(int, m.groups()[:6])
            t = m.group(7)
            if not (TIME_RE.match(t) or t == 'sharded'):
                die(f'bad time token {t!r}')
            if q != Q or rows != exp_rows:
                die(f'DONE q/rows mismatch {q}/{rows} vs {Q}/{exp_rows}')
            done = dict(q=q, rows=rows, nodes=nodes, leaves=leaves, valid=valid, found=found, time_token=t)
        else:
            die(f'unexpected output line {ln!r}')
    if done is None:
        die('missing DONE line')
    return rows_out, done


def validate_log_file(p, Q, exp_rows):
    raw = p.read_bytes()
    rows_out, done = parse_done_raw(raw, Q, exp_rows)
    return raw, rows_out, done


def cmd_search(Q, BUDGET, MAX_SHARDS, WORKERS):
    check_tools()
    meta = read_meta(Q)
    sh = qdir(Q) / 'shards'
    dst = qdir(Q) / 'logs'
    dst.mkdir(parents=True, exist_ok=True)
    if not (sh / '.gen_done').exists():
        die('shards not generated')
    names = shard_names(Q, meta)
    pending = []
    for name in names:
        bn = name[:-4]
        log = dst / f'{bn}.out'
        exp = meta['per'][name][1]
        if log.exists():
            _, _, d = validate_log_file(log, Q, exp)
            if d['leaves'] != 0 or d['valid'] != 0 or d['found'] != 0:
                print(f'NOTE existing log {log.name} nonzero leaves={d["leaves"]} valid={d["valid"]} found={d["found"]}')
            continue
        pending.append((name, exp, log))
    t0 = int(time.time())
    started = 0
    if WORKERS < 1 or WORKERS > 2:
        die('workers must be 1 or 2')
    running = []  # (Popen, name, exp, log, tmp, t_start)
    idx = 0
    completed_now = 0
    def launch(item):
        name, exp, log = item
        tmp = dst / f'.{name[:-4]}.tmp'
        env = dict(os.environ, OMP_NUM_THREADS='1')
        fh = open(tmp, 'wb')
        p = subprocess.Popen([str(BIN / 'fast_search'), str(Q), str(sh / name), '1'],
                             stdout=fh, stderr=subprocess.PIPE, env=env)
        return [p, name, exp, log, tmp, int(time.time()), fh]
    while idx < len(pending) or running:
        while len(running) < WORKERS and idx < len(pending):
            now = int(time.time())
            if BUDGET > 0 and (now - t0) >= BUDGET:
                break
            if MAX_SHARDS > 0 and started >= MAX_SHARDS:
                break
            item = pending[idx]; idx += 1; started += 1
            running.append(launch(item))
        if not running:
            break
        # wait for any process to finish (at most 2)
        finished = None
        while finished is None:
            for r in running:
                rc = r[0].poll()
                if rc is not None:
                    finished = r
                    break
            if finished is None:
                time.sleep(0.2)
        r = finished
        running.remove(r)
        p, name, exp, log, tmp, ts, fh = r
        rc = p.wait()
        err = p.stderr.read().decode()
        fh.close()
        t1 = int(time.time())
        if rc != 0:
            if tmp.exists():
                tmp.unlink()
            die(f'fast_search failed {name} rc={rc} err={err[:500]}')
        _, rows_out, d = validate_log_file(tmp, Q, exp)
        os.replace(tmp, log)
        completed_now += 1
        print(f'shard {name[:-4]} done wall={t1-ts}s rows={d["rows"]} nodes={d["nodes"]} leaves={d["leaves"]} valid={d["valid"]} found={d["found"]}', flush=True)
        if d['leaves'] != 0 or d['valid'] != 0 or d['found'] != 0:
            print(f'WARNING NONZERO leaves/valid/found in {name}: {d}', flush=True)
    t1 = int(time.time())
    done_now = sum(1 for name in names if (dst / f'{name[:-4]}.out').exists())
    print(f'SEARCH_PROGRESS completed={done_now}/{len(names)} newly_completed={completed_now} started={started} elapsed={t1-t0}s budget={BUDGET}s workers={WORKERS}')


def cmd_aggregate(Q):
    meta = read_meta(Q)
    dst = qdir(Q) / 'logs'
    names = shard_names(Q, meta)
    logs = sorted(dst.glob('s_*.out'))
    K = len(logs)
    for idx, p in enumerate(logs):
        if p.name != f's_{idx:04d}.out':
            die(f'noncontiguous logs: expected s_{idx:04d}.out got {p.name}')
    tot_rows = tot_nodes = tot_leaves = tot_valid = tot_found = 0
    canon = hashlib.sha256()
    norm = hashlib.sha256()
    man_bytes = []
    for i, p in enumerate(logs):
        name = names[i]
        exp = meta['per'][name][1]
        raw, rows_out, d = validate_log_file(p, Q, exp)
        canon.update(raw)
        norm.update(f'DONE q={d["q"]} rows={d["rows"]} nodes={d["nodes"]} leaves={d["leaves"]} valid={d["valid"]} found={d["found"]}\n'.encode())
        man_bytes.append(f'{hashlib.sha256(raw).hexdigest()}  {p.name}\n'.encode())
        tot_rows += d['rows']; tot_nodes += d['nodes']
        tot_leaves += d['leaves']; tot_valid += d['valid']; tot_found += d['found']
    (dst / 'SHA256SUMS_logs').write_bytes(b''.join(man_bytes))
    canon_hex = canon.hexdigest()
    norm_hex = norm.hexdigest()
    man_hex = sha256_file(dst / 'SHA256SUMS_logs')
    # completed row prefix SHA over row shard files 0..K-1
    rp = hashlib.sha256()
    sh = qdir(Q) / 'shards'
    for i in range(K):
        with open(sh / names[i], 'rb') as f:
            while True:
                b = f.read(1 << 20)
                if not b:
                    break
                rp.update(b)
    rowprefix_hex = rp.hexdigest()
    nsh = meta['shards']
    complete = (K == nsh)
    d = qdir(Q)
    if complete:
        if tot_rows != meta['rows']:
            die(f'rows {tot_rows}!={meta["rows"]}')
        summ = d / f'search_q{Q}_m{meta["M"]}.out'
        summ.write_text(f'DONE q={Q} rows={tot_rows} nodes={tot_nodes} leaves={tot_leaves} valid={tot_valid} found={tot_found} time=sharded\n')
        st = d / 'status.txt'
        if st.exists():
            st.unlink()
        print(f'AGGREGATE_COMPLETE shards={K}/{nsh} rows={tot_rows} nodes={tot_nodes} leaves={tot_leaves} valid={tot_valid} found={tot_found}')
        print(f'CANONICAL_LOG_SHA={canon_hex}')
        print(f'CANONICAL_NORM_SHA={norm_hex}')
        print(f'LOG_MANIFEST_SHA={man_hex}')
        print(f'COMPLETED_ROWS_SHA={rowprefix_hex}')
        print(f'SUMMARY_SHA={sha256_file(summ)}')
    else:
        res_shards = nsh - K
        res_rows = meta['rows'] - tot_rows
        res_first = K
        if K < nsh:
            res_last_rows = meta['per'][names[-1]][1]
        st = d / 'status.txt'
        st.write_text(
            f'shards_done={K}\nshards_total={nsh}\nrows={tot_rows}\nnodes={tot_nodes}\n'
            f'leaves={tot_leaves}\nvalid={tot_valid}\nfound={tot_found}\n'
            f'residual_shards={res_shards}\nresidual_rows={res_rows}\n'
            f'residual_first_shard={res_first}\nresidual_last_shard={nsh-1}\n'
            f'canonical_log_sha={canon_hex}\ncanonical_norm_sha={norm_hex}\n'
            f'log_manifest_sha={man_hex}\ncompleted_rows_sha={rowprefix_hex}\n')
        print(f'AGGREGATE_PARTIAL shards={K}/{nsh} rows={tot_rows} nodes={tot_nodes} leaves={tot_leaves} valid={tot_valid} found={tot_found}')
        print(f'RESIDUAL shards={res_shards} rows={res_rows}')
        print(f'CANONICAL_LOG_SHA={canon_hex}')
        print(f'CANONICAL_NORM_SHA={norm_hex}')
        print(f'LOG_MANIFEST_SHA={man_hex}')
        print(f'COMPLETED_ROWS_SHA={rowprefix_hex}')


def parse_control_file(p):
    rows = {}
    done = None
    for ln in p.read_text().splitlines():
        if ln.startswith('ROW '):
            m = ROW_RE.match(ln)
            if not m:
                die(f'bad ROW line {ln!r}')
            g = tuple(map(int, m.groups()))
            if g[0] in rows:
                die(f'duplicate ROW index {g[0]} in {p}')
            rows[g[0]] = g
        elif ln.startswith('DONE '):
            m = DONE_RE.match(ln)
            if not m:
                die(f'bad DONE line {ln!r}')
            q, nr, nodes, leaves, valid, found = map(int, m.groups()[:6])
            if not (TIME_RE.match(m.group(7)) or m.group(7) == 'sharded'):
                die('bad time token in control')
            done = dict(q=q, rows=nr, nodes=nodes, leaves=leaves, valid=valid, found=found)
    if done is None:
        die(f'no DONE in {p}')
    return rows, done


def check_control_group(prefix, expected_rows, expected_valid, qs):
    for q in qs:
        base = Path(str(prefix).replace('{q}', str(q)))
        modes = {}
        for mode in ('mode0', 'mode1', 'noblev'):
            p = Path(f'{base}_{mode}.txt')
            if not p.exists():
                die(f'missing control output {p}')
            modes[mode] = parse_control_file(p)
        rows1, d1 = modes['mode1']
        if d1['q'] != q or d1['rows'] != expected_rows[q]:
            die(f'control q/rows mismatch {base}: {d1}')
        if d1['valid'] != expected_valid[q] or d1['found'] != 0:
            die(f'control valid/found mismatch {base}: {d1}')
        if len(rows1) != expected_rows[q]:
            die(f'not all control rows realized {base}: {len(rows1)}')
        for mode in ('mode0', 'noblev'):
            rowsx, dx = modes[mode]
            if dx['valid'] != d1['valid'] or dx['found'] != d1['found'] or dx['rows'] != d1['rows']:
                die(f'control aggregate mismatch {base} {mode}: {dx} vs {d1}')
            if set(rowsx) != set(rows1):
                die(f'control row set mismatch {base} {mode}')
            for idx in rows1:
                if rowsx[idx][4:6] != rows1[idx][4:6]:
                    die(f'control per-row valid/found mismatch {base} {mode} row {idx}')
        for idx, v in rows1.items():
            if v[5] <= 0:
                die(f'control row {idx} not realized in {base}')


def control_paths():
    return [(WORK / 'positive2_recheck' / 'rows_q{q}', POS2_ROWS, POS2_VALID, [2, 3, 4, 5, 6]),
            (WORK / 'positive_highq_recheck' / 'rows_q{q}', {7: 25, 8: 25, 9: 25, 10: 25}, HIGHQ_VALID, [7, 8, 9, 10])]


def cmd_controls(run=True):
    check_tools()
    if run:
        # generate fresh genuine controls in our own work dirs
        p2 = WORK / 'positive2_recheck'
        ph = WORK / 'positive_highq_recheck'
        p2.mkdir(parents=True, exist_ok=True)
        ph.mkdir(parents=True, exist_ok=True)
        subprocess.run([sys.executable, str(SRC / 'gen_positive2.py'), str(p2), '6', '6'], check=True, cwd=str(HERE))
        # gen_positive_highq.py writes to relative work/positive_highq; run from HERE and copy to recheck
        subprocess.run([sys.executable, str(SRC / 'gen_positive_highq.py')], check=True, cwd=str(HERE))
        src_h = WORK / 'positive_highq'
        for f in sorted(src_h.glob('rows_q*.txt')):
            (ph / f.name).write_bytes(f.read_bytes())
        for base_dir, rowsmap, validmap, qs in control_paths():
            for q in qs:
                rowfile = Path(str(base_dir).replace('{q}', str(q)) + '.txt')
                if not rowfile.exists():
                    die(f'missing control rows {rowfile}')
                for mode, bname, extra in ((0, 'fast_search', ['0']), (1, 'fast_search', ['1']), ('noblev', 'fast_search_noblev', [])):
                    tag = 'mode0' if mode == 0 else ('mode1' if mode == 1 else 'noblev')
                    outp = Path(str(base_dir).replace('{q}', str(q)) + f'_{tag}.txt')
                    args = [str(BIN / bname), str(q), str(rowfile)] + extra
                    with open(outp, 'wb') as fh:
                        subprocess.run(args, stdout=fh, check=True, cwd=str(HERE))
    for base_dir, rowsmap, validmap, qs in control_paths():
        check_control_group(base_dir, rowsmap, validmap, qs)
    print('POSITIVE_CONTROLS_OK rows=3490+100 all_realized found=0 modes_agree=1')


def cmd_verify(Q, deep=False):
    check_tools()
    meta = read_meta(Q)
    d = qdir(Q)
    sh = d / 'shards'
    # shard manifest
    sm = sh / 'SHA256SUMS'
    if not sm.exists():
        die(f'missing {sm}')
    man = {}
    for ln in sm.read_text().splitlines():
        h, name = ln.split()
        man[name] = h
    if len(man) != meta['shards']:
        die('manifest entries mismatch')
    missing = 0
    for i, name in enumerate(shard_names(Q, meta)):
        sz, nr, h = meta['per'][name]
        if man.get(name) != h:
            die(f'manifest/meta mismatch {name}')
        p = sh / name
        if not p.exists():
            missing += 1
            continue
        if p.stat().st_size != sz:
            die(f'shard size mismatch {name}')
        if deep:
            if sha256_file(p) != h:
                die(f'shard sha mismatch {name}')
    if deep:
        if missing:
            die(f'deep requested but {missing} shards missing')
        print(f'ROW_SHARDS_DEEP_OK q={Q} rows={meta["rows"]} bytes={meta["bytes"]} shards={meta["shards"]} sha={meta["sha256"]}')
    else:
        print(f'ROW_SHARDS_META_OK q={Q} rows={meta["rows"]} bytes={meta["bytes"]} shards={meta["shards"]} present={meta["shards"]-missing} sha={meta["sha256"]}')
    # verify_rows full log
    vl = d / 'logs' / 'verify_rows_all.log'
    if not vl.exists():
        die('missing verify_rows log')
    lines = vl.read_text().splitlines()
    if len(lines) != meta['shards'] + 1:
        die('verify_rows log line count mismatch')
    tot = 0
    for i, name in enumerate(shard_names(Q, meta)):
        exp = meta['per'][name][1]
        want = f'{name} VERIFY_ROWS PASS q={Q} rows={exp}'
        if lines[i] != want:
            die(f'verify_rows log line mismatch: {lines[i]!r}!={want!r}')
        tot += exp
    if lines[-1] != f'VERIFY_ROWS_ALL_PASS q={Q} rows={tot} shards={meta["shards"]}':
        die('verify_rows summary mismatch')
    print(f'VERIFY_ROWS_LOG_OK q={Q} rows={tot} shards={meta["shards"]} log_sha={sha256_file(vl)}')
    # search logs
    dst = d / 'logs'
    logs = sorted(dst.glob('s_*.out'))
    K = len(logs)
    if K == 0:
        die('no search logs')
    for idx, p in enumerate(logs):
        if p.name != f's_{idx:04d}.out':
            die(f'noncontiguous logs: {p.name}')
    tot_rows = tot_nodes = tot_leaves = tot_valid = tot_found = 0
    canon = hashlib.sha256()
    norm = hashlib.sha256()
    for i, p in enumerate(logs):
        name = shard_names(Q, meta)[i]
        exp = meta['per'][name][1]
        raw, rows_out, dd = validate_log_file(p, Q, exp)
        if dd['leaves'] != 0 or dd['valid'] != 0 or dd['found'] != 0:
            die(f'nonzero leaves/valid/found in {p}: {dd}')
        if rows_out:
            die(f'ROW lines present in {p}')
        canon.update(raw)
        norm.update(f'DONE q={dd["q"]} rows={dd["rows"]} nodes={dd["nodes"]} leaves={dd["leaves"]} valid={dd["valid"]} found={dd["found"]}\n'.encode())
        tot_rows += dd['rows']; tot_nodes += dd['nodes']
    nsh = meta['shards']
    complete = (K == nsh)
    # manifest check if present
    lm = dst / 'SHA256SUMS_logs'
    man_hex = None
    if lm.exists():
        for ln in lm.read_text().splitlines():
            h, name = ln.split()
            if sha256_file(dst / name) != h:
                die(f'log manifest mismatch {name}')
        man_hex = sha256_file(lm)
    # completed rows prefix sha
    rp = hashlib.sha256()
    for i in range(K):
        with open(sh / shard_names(Q, meta)[i], 'rb') as f:
            while True:
                b = f.read(1 << 20)
                if not b:
                    break
                rp.update(b)
    rowprefix_hex = rp.hexdigest()
    canon_hex = canon.hexdigest()
    norm_hex = norm.hexdigest()
    if complete:
        if tot_rows != meta['rows']:
            die('complete rows mismatch')
        summ = d / f'search_q{Q}_m{meta["M"]}.out'
        if not summ.exists():
            die('missing final summary')
        want = f'DONE q={Q} rows={tot_rows} nodes={tot_nodes} leaves=0 valid=0 found=0 time=sharded'
        if summ.read_text().strip() != want:
            die(f'summary mismatch {summ.read_text()!r}')
        print(f'SEARCH_LOGS_COMPLETE q={Q} shards={K}/{nsh} rows={tot_rows} nodes={tot_nodes} leaves=valid=found=0')
        print(f'CANONICAL_LOG_SHA={canon_hex}')
        print(f'CANONICAL_NORM_SHA={norm_hex}')
        print(f'LOG_MANIFEST_SHA={man_hex}')
        print(f'COMPLETED_ROWS_SHA={rowprefix_hex}')
        print(f'SUMMARY_SHA={sha256_file(summ)}')
    else:
        stp = d / 'status.txt'
        if not stp.exists():
            die('missing status.txt for partial state')
        st = dict(line.split('=', 1) for line in stp.read_text().splitlines() if '=' in line)
        res_rows = meta['rows'] - tot_rows
        checks = {
            'shards_done': K, 'shards_total': nsh, 'rows': tot_rows, 'nodes': tot_nodes,
            'leaves': 0, 'valid': 0, 'found': 0, 'residual_shards': nsh - K,
            'residual_rows': res_rows, 'residual_first_shard': K,
            'residual_last_shard': nsh - 1, 'canonical_log_sha': canon_hex,
            'canonical_norm_sha': norm_hex, 'log_manifest_sha': man_hex,
            'completed_rows_sha': rowprefix_hex,
        }
        for k, v in checks.items():
            if k not in st or str(v) != st[k]:
                die(f'status mismatch {k}: {st.get(k)!r} vs {v!r}')
        print(f'SEARCH_LOGS_PARTIAL q={Q} shards={K}/{nsh} rows={tot_rows} nodes={tot_nodes} leaves=valid=found=0')
        print(f'RESIDUAL shards={nsh-K} rows={res_rows}')
        print(f'CANONICAL_LOG_SHA={canon_hex}')
        print(f'CANONICAL_NORM_SHA={norm_hex}')
        print(f'LOG_MANIFEST_SHA={man_hex}')
        print(f'COMPLETED_ROWS_SHA={rowprefix_hex}')
    # positive controls saved outputs
    for base_dir, rowsmap, validmap, qs in control_paths():
        for q in qs:
            for tag in ('mode0', 'mode1', 'noblev'):
                p = Path(str(base_dir).replace('{q}', str(q)) + f'_{tag}.txt')
                if not p.exists():
                    die(f'missing saved control {p}')
    check_control_group(WORK / 'positive2_recheck' / 'rows_q{q}', POS2_ROWS, POS2_VALID, [2, 3, 4, 5, 6])
    check_control_group(WORK / 'positive_highq_recheck' / 'rows_q{q}', {7: 25, 8: 25, 9: 25, 10: 25}, HIGHQ_VALID, [7, 8, 9, 10])
    print(f'POSITIVE_CONTROLS_OK q={Q}')
    if complete:
        print(f'DK_Q{Q}_M{meta["M"]}_VERIFY_PASSED COMPLETE')
    else:
        print(f'DK_Q{Q}_M{meta["M"]}_VERIFY_PASSED PARTIAL shards={K}/{nsh} (NOT an exclusion claim)')


def main():
    argv = sys.argv[1:]
    cmd = argv[0]
    if cmd == 'gen':
        cmd_gen(int(argv[1]), int(argv[2]), int(argv[3]), int(argv[4]))
    elif cmd == 'verify-rows':
        cmd_verify_rows(int(argv[1]))
    elif cmd == 'search':
        Q = int(argv[1]); budget = int(argv[2]) if len(argv) > 2 else 3000
        maxsh = int(argv[3]) if len(argv) > 3 else 0
        workers = int(argv[4]) if len(argv) > 4 else 1
        cmd_search(Q, budget, maxsh, workers)
    elif cmd == 'aggregate':
        cmd_aggregate(int(argv[1]))
    elif cmd == 'controls':
        cmd_controls()
    elif cmd == 'verify':
        Q = int(argv[1]); deep = '--deep' in argv
        cmd_verify(Q, deep=deep)
    else:
        die(f'unknown command {cmd}')

if __name__ == '__main__':
    main()
