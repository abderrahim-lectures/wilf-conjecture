#!/usr/bin/env python3
"""Exact re-runnable verifier for the D2 direct-Kunz m=39 (q=7,8,9) package.

All assertions use exact Python integers and SHA-256.  The only non-integer
tokens are the timing fields of the accepted fast_search logs, which are
matched syntactically and never parsed or used as numbers in any claim.

Checks:
  * hashes of audited prior binaries/sources and our byte-identical copies;
  * row-list metadata, per-shard manifests, deep row SHA-256 (q7,q8,q9);
  * independent row checker (C++) on every row of all three lists;
  * prior verify_rows_all.log contents;
  * complete exact search logs for q7 and q8 (canonical/normalised/manifest
    SHA, node totals, zero leaves/valid/found, summaries);
  * q9 prior snapshot status (53/155) and current contiguous exact wall
    (prior logs plus our extension logs), with all pins recomputed;
  * live positive controls (3,490 + 100 genuine semigroups, three modes).

Optional flags:
  --prior DIR      path to .ultramath/smy1s4cae/m2 (default: auto-detected)
  --skip-deep      skip re-hashing all 5.7 GB of row shards
  --skip-rowcheck  skip the C++ independent row checker
  --enum           also run the full independent enumerator byte-comparison
                   (slow: q9 is ~77.3M generated rows)
  --no-live-controls  skip live fast_search control reruns
"""
import argparse, hashlib, json, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent

def find_repo_root(start):
    p = start
    while True:
        if (p / 'SYSTEM.md').exists():
            return p
        if p == p.parent:
            return None
        p = p.parent

# ---------------- pinned constants (exact SHA-256 / integers) ----------------
PRIOR_BIN_HASHES = {
    'fast_search': '72f4d068f54381e6eeae7d8fb9f928259b66527d0128f2005c751618319d52bb',
    'fast_search_noblev': 'e827a893aeec8e516e9dd26805f46f006d27aa2ab45187139451c625a49ed894',
    'verify_rows': 'ce7c4463a8c6d2311898a01f4b93aafe3f513a9ad187c09e5bdaaf49aa96e7fc',
    'gen_rows_stream': 'e85f5562d5a4247d0c5fec70f9b893b7068dfb905e4160b6eb336e68bb6af0e8',
}
PRIOR_SRC_HASHES = {
    'fast_search.cpp': '3ae1605fecdc36c863966b286081335f56fd64b1303c8fea5eedd165f7aa4f3a',
    'fast_search_noblev.cpp': '773a0506c02f6633e5a10d29e2faff2aa6ba6b8796d6e0044570f49976129143',
    'verify_rows.cpp': '28444c869e4faab6dddc575d424e4bbe48da8d138715500944300e18fc96853b',
    'gen_rows_stream.cpp': 'bc9152f1f3e7cecaab810439f519c00ef92d70bcd2ea7cd7f9246bc33185c14a',
    'gen_positive2.py': '399b5d8873b66adb0f0f4b9932baa55ee50e57ab6c7e6139252cd33da874dbec',
    'gen_positive_highq.py': '601f405f003cefde9adab33d41f5b8c89d0ecc6b2a19419a3865210aee843eaf',
}
OUR_BIN_HASHES = {
    'bin/fast_search': '72f4d068f54381e6eeae7d8fb9f928259b66527d0128f2005c751618319d52bb',
    'bin/fast_search_noblev': 'e827a893aeec8e516e9dd26805f46f006d27aa2ab45187139451c625a49ed894',
    'bin/indep_check_rows': '42e86beccdf0832af8f2fb3f95e2a21098567288044a563c5357ed066761c3fd',
    'bin/indep_enum': '1ccd9eecbe4f09bd8e31b4028c909f45ec5c1f5cfac660a7d014b87386784c2a',
    'src/controls/gen_positive2.py': '399b5d8873b66adb0f0f4b9932baa55ee50e57ab6c7e6139252cd33da874dbec',
    'src/controls/gen_positive_highq.py': '601f405f003cefde9adab33d41f5b8c89d0ecc6b2a19419a3865210aee843eaf',
}

CELL_PINS = {
    7: dict(m=39, minL=21, rows=4361364, bytes=215742260,
            row_sha='86c36c9a3559ff51073dfda1dd9a2cf3e19eb49966b10ca9cb14040013ad00da',
            shards=9, last=361364, chunk=500000,
            meta_sha='df6d4b9949ce47c2f50a846eafe139fb5f5b8732026367aaec14404d63cd60b0',
            verify_log_sha='b909648ac6cd0c4750fa90b7df3c056e058cb759cbc5f01d3dc46d9df9624696',
            complete=True, nodes=2123649935, canon='343791616a040e67f8c68ff111438a9805d18e229dae7cb05fef48a0f3987c7b',
            norm='e61933226da3fc01ad9847eb11cbb1c2133bd2854a011549ac4a6508a81c7871',
            manifest='0a580267cbad03a75028d2e6636ea02c17ce422cf988ae9fa28fd9743f8452da',
            summary_sha='e17edef51503d55dd2aad6851a66da3a519d8903b500c3cc0a08a46f1a0184eb'),
    8: dict(m=39, minL=24, rows=18686322, bytes=1002897411,
            row_sha='7cc3ca72a8b6464fd451f7c72c304e8314acb9cf53fde09d51ccd9547c6a0f8a',
            shards=38, last=186322, chunk=500000,
            meta_sha='e20c4baf52cbe8abea9ac9cf77b386946722f884373272c9352a188aeb606819',
            verify_log_sha='711986ad1fb291f9b20c2a07a573281defafc1f1385a14e2a6751aa5e6f75747',
            complete=True, nodes=6235129936, canon='11312ac85d5943404d3a5119a791d5505b86423fb6c69ef1adbb08d8116ca453',
            norm='2bd53fe667d6ba01c0ea39ab95acfbaed762c8686ba7e7b8c09738140aa547e5',
            manifest='017083eaa7250baeeea4f5731362764e47f7a7d4a7d27d096384e0b8c6a72dc4',
            summary_sha='effad18b324907ca55861ffd066df21ecc9bb8a74fb222aa41f45ef95704946e'),
    9: dict(m=39, minL=27, rows=77300080, bytes=4463507532,
            row_sha='bec96e8e7146454894daf8f759188094b865922091da2db8fcfbc6b04b1ff643',
            shards=155, last=300080, chunk=500000,
            meta_sha='02c8ea2afb81b6820a4b698e083e434b12fd06a22e26f3435b0c44307b68a3f8',
            verify_log_sha='dfc0feaee52858869a193fa5fe3c0db9cbe1678d3b0e564198b3eb89576cd8aa'),
}

Q9_SNAPSHOT_PINS = dict(
    status_sha='3a2c18d4386bc60621a95ea92a234cd4fb9728bb7144afe51137b2a8c454dca7',
    shards_done=53, rows=26500000, nodes=3133606402,
    leaves=0, valid=0, found=0,
    residual_shards=102, residual_rows=50800080,
    residual_first_shard=53, residual_last_shard=154,
    canonical='ba32c06c8b0b3cd758d88ca6487ffae3ffd460fc33206639456206ecd94d5919',
    norm='fc9f48a5d83636ede2f9c8681fe932e5029a16e83386eac5efb0a52f95e1b6b1',
    manifest='b97bcc160beeb1e378fd5bde55f2d08775e0c9472d589d87dd96e1c3186ed79a',
    rowprefix='729a253914075a23fd7574da3090b58d6ea722dc9c5ee57fc208bc63dd242094',
)

# Final q=9 exact wall after extension: filled after running the extension.
# K = number of contiguous completed shards 0..K-1.
Q9_FINAL_PINS = dict(
    K=79, rows=39500000, nodes=5208416373,
    canon='0d30f64141492d8f048ae4655609ea28ca8c2d14105aa074a890700597f0e5ee',
    norm='c0a42ab7dcc54f390c05f204d11f5641543cd8e5a6aecc082abe2851f7bfe761',
    manifest='3a2c0f668230c806c4ecee3c29ef27c816279c5fb2af7819a4733c4f643b5a91',
    rowprefix='1ecfac9e1a8bbf23ff7b94007ff56a73fe9d183f0de42b1c2e426869e6a3a58c',
    residual_shards=76, residual_rows=37800080,
    ext={
        68: (111206369, 'c7ec6588642553b998507a5ad3ee02eb4cc787719bef53cafaeed4499f47c6a1'),
        70: (30484277, '7c6350f932268ff55149e4c5c42253d76389a6a300e8d7d85b3e90dc2ecd3700'),
        71: (153462502, 'a81916c89b69dcb1ea7b6f51fad759ca4ea4f99a632fb5db7626df4f7e581368'),
        72: (225764661, 'be3490c249c37c27ec368bdc6fc5ed9f5127ccf6ac003c7ed15e424bbe9be415'),
        73: (105151146, 'ff8d6d1310365e068fab3a83fb7c2dbb2a49abc8be023a0bd725498cd29cc85a'),
        74: (34649258, '546908ba1bf56df6e8c8961c648f2cb63b3117bf0f39eb01789ed7a4209b05a6'),
        75: (36338051, '682e41192979f515f272fa32d2558d86d37a155684f159b558b2f6cebd928c03'),
        76: (36923362, '5a2aa61184baa55697cd83a82dc4151b53f860c92f1595a0cee1adf4592aed4a'),
        77: (99605612, 'd103d457257f14489e6182c98508368bab6d5724bf21fd6a565ea387b6056b95'),
        78: (120197528, '0f65019d5f491e1f87f70f44d19faafd239822f9af8225958163e41c8b6f0b5e'),
    })

CONTROL_ROW_PINS = {
    'positive2/rows_q2.txt': '36c6b5a6f9ea8e28718e708aff9c10a604da149ee5294e9617a371a3062aac06',
    'positive2/rows_q3.txt': '7ea2db87a1f9e134b288f2aa7fa8835c916e000775c63b64cceb47d46b1abc71',
    'positive2/rows_q4.txt': '78a7d8bc2e0ca93b2e7f8bb43380460f259ab836481eb29f4dd9cf1615a16679',
    'positive2/rows_q5.txt': '3fbcd3c83be8e69045829ac9ab21fd097740279754669acb95530e009dbd3399',
    'positive2/rows_q6.txt': 'd0f1d6c674527383a0ca66d547b3adff78b17aa50e938084eb026eedae564796',
    'highq/rows_q7.txt': 'd9497330eb78c471dda9ba59315177ad0a3213b9ecf3c85fe6d236483ac8ebf0',
    'highq/rows_q8.txt': '28c5bc33cced58a23fe5c8c03097a4336ebecc1777b6ce039b89e78933b0fb69',
    'highq/rows_q9.txt': 'd13aab9dd288c1b46da42943211bb1b03e5eb9c2dc147812275e349cb58131da',
    'highq/rows_q10.txt': '099d53dd81e2d895b3fa08843f91e93da8466cf305e8f384e5bd2acd98482c8f',
}
POS2_ROWS = {2: 57, 3: 202, 4: 488, 5: 977, 6: 1766}
POS2_VALID = {2: 89, 3: 410, 4: 1502, 5: 3715, 6: 8534}
HIGHQ_VALID = {7: 58, 8: 83, 9: 82, 10: 61}

DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9]+\.[0-9]+s)$')
DONE_SHARDED_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=sharded$')
ROW_RE = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')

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

def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()

def parse_meta_cell(q, prior, pins, deep):
    d = prior / 'work' / f'q{q}'
    mp = d / 'meta.txt'
    if sha256_file(mp) != pins['meta_sha']:
        die(f'q{q} meta SHA mismatch')
    lines = mp.read_text().splitlines()
    hdr = lines[0].split()
    if hdr != [f'q={q}', f'm={pins["m"]}', f'minL={pins["minL"]}']:
        die(f'q{q} meta header mismatch: {hdr}')
    kv = {}
    for ln in lines[1:7]:
        k, v = ln.split('=', 1)
        kv[k] = v
    if int(kv['rows']) != pins['rows'] or int(kv['bytes']) != pins['bytes']:
        die(f'q{q} meta rows/bytes mismatch')
    if kv['sha256'] != pins['row_sha']:
        die(f'q{q} meta row sha mismatch')
    if int(kv['shards']) != pins['shards'] or int(kv['chunk']) != pins['chunk']:
        die(f'q{q} meta shards/chunk mismatch')
    if int(kv['last_shard_rows']) != pins['last']:
        die(f'q{q} meta last_shard_rows mismatch')
    per = {}
    for ln in lines[7:]:
        name, sz, nr, h = ln.split()
        per[name] = (int(sz), int(nr), h)
    if len(per) != pins['shards']:
        die(f'q{q} per-shard count mismatch')
    exp_names = [f's_{i:04d}.txt' for i in range(pins['shards'])]
    if sorted(per) != exp_names:
        die(f'q{q} per-shard names mismatch')
    tot_rows = tot_bytes = 0
    for i, name in enumerate(exp_names):
        sz, nr, h = per[name]
        exp_nr = pins['chunk'] if i < pins['shards'] - 1 else pins['last']
        if nr != exp_nr:
            die(f'q{q} {name} row count in meta != expected')
        tot_rows += nr
        tot_bytes += sz
    if tot_rows != pins['rows'] or tot_bytes != pins['bytes']:
        die(f'q{q} meta sums mismatch')
    # row SHA256SUMS manifest agrees with meta per-shard hashes
    sm = d / 'shards' / 'SHA256SUMS'
    man = {}
    for ln in sm.read_text().splitlines():
        h, name = ln.split()
        if name in man:
            die(f'q{q} duplicate manifest entry {name}')
        man[name] = h
    if sorted(man) != exp_names:
        die(f'q{q} shard SHA256SUMS names mismatch')
    for name in exp_names:
        if man[name] != per[name][2]:
            die(f'q{q} shard SHA256SUMS hash mismatch {name}')
    # presence/size/rows and optional deep hash
    global_h = hashlib.sha256()
    for i, name in enumerate(exp_names):
        p = d / 'shards' / name
        if not p.exists():
            die(f'q{q} missing row shard {name}')
        sz, nr, h = per[name]
        if p.stat().st_size != sz:
            die(f'q{q} row shard size mismatch {name}')
        if deep:
            hh = hashlib.sha256()
            bcount = lcount = 0
            with open(p, 'rb') as f:
                while True:
                    b = f.read(1 << 20)
                    if not b:
                        break
                    hh.update(b)
                    global_h.update(b)
                    bcount += len(b)
                    lcount += b.count(b'\n')
            if bcount != sz or lcount != nr or hh.hexdigest() != h:
                die(f'q{q} deep row shard mismatch {name}')
    if deep:
        g = global_h.hexdigest()
        if g != pins['row_sha']:
            die(f'q{q} deep global row SHA mismatch {g}')
    # prior verify_rows_all.log
    vl = d / 'logs' / 'verify_rows_all.log'
    if sha256_file(vl) != pins['verify_log_sha']:
        die(f'q{q} verify_rows_all.log SHA mismatch')
    vlines = vl.read_text().splitlines()
    if len(vlines) != pins['shards'] + 1:
        die(f'q{q} verify_rows log line count mismatch')
    for i, name in enumerate(exp_names):
        exp_nr = pins['chunk'] if i < pins['shards'] - 1 else pins['last']
        want = f'{name} VERIFY_ROWS PASS q={q} rows={exp_nr}'
        if vlines[i] != want:
            die(f'q{q} verify_rows log line mismatch {i}')
    if vlines[-1] != f'VERIFY_ROWS_ALL_PASS q={q} rows={pins["rows"]} shards={pins["shards"]}':
        die(f'q{q} verify_rows summary mismatch')
    gen = d / 'logs' / f'gen_rows_q{q}_m39.out'
    if gen.read_text().strip() != f'q={q} m={pins["m"]} minL={pins["minL"]} rows={pins["rows"]}':
        die(f'q{q} gen output mismatch')
    print(f'META_ROWS_OK q={q} m={pins["m"]} minL={pins["minL"]} rows={pins["rows"]} bytes={pins["bytes"]} shards={pins["shards"]} meta_sha={pins["meta_sha"]} deep={deep}')
    return d, exp_names

def check_rows_independent(q, m, minL, d, names):
    cmd = [str(HERE / 'bin' / 'indep_check_rows'), str(q), str(m), str(minL)] + [str(d / 'shards' / n) for n in names]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        die(f'q{q} indep_check_rows failed: {res.stderr[:1000]}')
    want_prefix = f'INDEP_CHECK_ROWS PASS q={q} m={m} minL={minL} rows='
    out = res.stdout.strip()
    if not out.startswith(want_prefix):
        die(f'q{q} indep_check_rows unexpected output {out!r}')
    print(f'INDEP_CHECK_ROWS_OK {out}')

def parse_shard_log(raw, q, exp_rows):
    try:
        txt = raw.decode('ascii')
    except Exception:
        die('non-ascii log')
    if not txt.endswith('\n'):
        die('log not newline-terminated')
    lines = txt[:-1].split('\n')
    if len(lines) != 1:
        die(f'log has {len(lines)} lines, expected 1')
    m = DONE_RE.match(lines[0])
    if not m:
        die(f'bad DONE line: {lines[0]!r}')
    qq, nr, nodes, leaves, valid, found = map(int, m.groups()[:6])
    if qq != q or nr != exp_rows:
        die(f'DONE q/rows mismatch q={qq} rows={nr}')
    if leaves != 0 or valid != 0 or found != 0:
        die(f'nonzero leaves/valid/found in complete shard log: {lines[0]!r}')
    return dict(q=qq, rows=nr, nodes=nodes, leaves=leaves, valid=valid, found=found)

def aggregate_logs(raw_by_index, q, exp_rows_by_index):
    canon = hashlib.sha256()
    norm = hashlib.sha256()
    man_lines = []
    tot_rows = tot_nodes = 0
    for i in sorted(raw_by_index):
        raw = raw_by_index[i]
        d = parse_shard_log(raw, q, exp_rows_by_index[i])
        canon.update(raw)
        norm.update(f'DONE q={d["q"]} rows={d["rows"]} nodes={d["nodes"]} leaves={d["leaves"]} valid={d["valid"]} found={d["found"]}\n'.encode())
        man_lines.append(f'{sha256_bytes(raw)}  s_{i:04d}.out\n')
        tot_rows += d['rows']
        tot_nodes += d['nodes']
    man_bytes = ''.join(man_lines).encode()
    return dict(rows=tot_rows, nodes=tot_nodes, canon=canon.hexdigest(),
                norm=norm.hexdigest(), manifest=sha256_bytes(man_bytes),
                manifest_bytes=man_bytes)

def rowprefix_sha(d, names, K):
    h = hashlib.sha256()
    for i in range(K):
        p = d / 'shards' / names[i]
        with open(p, 'rb') as f:
            while True:
                b = f.read(1 << 20)
                if not b:
                    break
                h.update(b)
    return h.hexdigest()

def check_complete_search(q, d, names, pins):
    logs_dir = d / 'logs'
    rawmap = {}
    for i, name in enumerate(names):
        p = logs_dir / f's_{i:04d}.out'
        if not p.exists():
            die(f'q{q} missing search log {p.name}')
        rawmap[i] = p.read_bytes()
    # no extra s_*.out logs
    existing = sorted(logs_dir.glob('s_*.out'))
    if [p.name for p in existing] != [f's_{i:04d}.out' for i in range(len(names))]:
        die(f'q{q} search log file set mismatch')
    exp_rows = {}
    for i, name in enumerate(names):
        exp_rows[i] = pins['chunk'] if i < pins['shards'] - 1 else pins['last']
    agg = aggregate_logs(rawmap, q, exp_rows)
    for key, pin_key in [('rows','rows'), ('nodes','nodes'), ('canon','canon'), ('norm','norm'), ('manifest','manifest')]:
        if agg[key] != pins[pin_key]:
            die(f'q{q} aggregate {key} mismatch {agg[key]} != {pins[pin_key]}')
    # saved log manifest agrees byte-for-byte
    lm = logs_dir / 'SHA256SUMS_logs'
    if lm.read_bytes() != agg['manifest_bytes']:
        die(f'q{q} saved SHA256SUMS_logs does not match recomputed manifest')
    # final summary
    summ = d / f'search_q{q}_m{pins["m"]}.out'
    if sha256_file(summ) != pins['summary_sha']:
        die(f'q{q} summary SHA mismatch')
    want = f'DONE q={q} rows={pins["rows"]} nodes={pins["nodes"]} leaves=0 valid=0 found=0 time=sharded'
    if summ.read_text().strip() != want:
        die(f'q{q} summary content mismatch')
    # completed row prefix SHA == full row SHA
    rp = rowprefix_sha(d, names, len(names))
    if rp != pins['row_sha']:
        die(f'q{q} completed row SHA mismatch')
    print(f'SEARCH_COMPLETE q={q} shards={len(names)}/{pins["shards"]} rows={agg["rows"]} nodes={agg["nodes"]} leaves=valid=found=0 canon={agg["canon"]} norm={agg["norm"]} manifest={agg["manifest"]} summary_sha={pins["summary_sha"]}')

def check_q9(prior, deep_skip, names9):
    d = prior / 'work' / 'q9'
    exp_rows = [500000] * 155
    exp_rows[154] = 300080
    # --- prior snapshot (53/155) ---
    stp = d / 'status.txt'
    if sha256_file(stp) != Q9_SNAPSHOT_PINS['status_sha']:
        die('q9 status.txt SHA mismatch')
    st = dict(line.split('=', 1) for line in stp.read_text().splitlines() if '=' in line)
    checks = {
        'shards_done': Q9_SNAPSHOT_PINS['shards_done'],
        'shards_total': 155,
        'rows': Q9_SNAPSHOT_PINS['rows'],
        'nodes': Q9_SNAPSHOT_PINS['nodes'],
        'leaves': 0, 'valid': 0, 'found': 0,
        'residual_shards': Q9_SNAPSHOT_PINS['residual_shards'],
        'residual_rows': Q9_SNAPSHOT_PINS['residual_rows'],
        'residual_first_shard': Q9_SNAPSHOT_PINS['residual_first_shard'],
        'residual_last_shard': Q9_SNAPSHOT_PINS['residual_last_shard'],
        'canonical_log_sha': Q9_SNAPSHOT_PINS['canonical'],
        'canonical_norm_sha': Q9_SNAPSHOT_PINS['norm'],
        'log_manifest_sha': Q9_SNAPSHOT_PINS['manifest'],
        'completed_rows_sha': Q9_SNAPSHOT_PINS['rowprefix'],
    }
    for k, v in checks.items():
        if st.get(k) != str(v):
            die(f'q9 snapshot status mismatch {k}: {st.get(k)!r} != {v!r}')
    snap_logs = {}
    for i in range(53):
        p = d / 'logs' / f's_{i:04d}.out'
        if not p.exists():
            die(f'q9 snapshot missing log {i}')
        snap_logs[i] = p.read_bytes()
    agg53 = aggregate_logs(snap_logs, 9, {i: exp_rows[i] for i in range(53)})
    if agg53['rows'] != Q9_SNAPSHOT_PINS['rows'] or agg53['nodes'] != Q9_SNAPSHOT_PINS['nodes'] or agg53['canon'] != Q9_SNAPSHOT_PINS['canonical'] or agg53['norm'] != Q9_SNAPSHOT_PINS['norm'] or agg53['manifest'] != Q9_SNAPSHOT_PINS['manifest']:
        die('q9 snapshot log aggregate mismatch')
    lm = d / 'logs' / 'SHA256SUMS_logs'
    if lm.read_bytes() != agg53['manifest_bytes']:
        die('q9 prior SHA256SUMS_logs does not match 53-shard snapshot manifest')
    rp53 = rowprefix_sha(d, names9, 53)
    if rp53 != Q9_SNAPSHOT_PINS['rowprefix']:
        die('q9 snapshot completed_rows_sha mismatch')
    print(f'Q9_SNAPSHOT_OK shards=53/155 rows={agg53["rows"]} nodes={agg53["nodes"]} canon={agg53["canon"]} norm={agg53["norm"]} manifest={agg53["manifest"]} rowprefix={rp53}')
    # --- prior observed state (stale status.txt audit) ---
    # The saved prior status.txt records 53/155, but the prior directory at
    # handoff actually contained 69 completed logs: contiguous s_0000..s_0067
    # plus the isolated s_0069 (s_0068 and s_0070 were killed, zero-byte tmp).
    prior_obs_logs = {}
    prior_obs_idxs = []
    for p in sorted((d / 'logs').glob('s_*.out')):
        m = re.match(r'^s_(\d{4})\.out$', p.name)
        if not m:
            continue
        i = int(m.group(1))
        raw = p.read_bytes()
        parse_shard_log(raw, 9, exp_rows[i])
        prior_obs_logs[i] = raw
        prior_obs_idxs.append(i)
    if prior_obs_idxs != list(range(68)) + [69]:
        die(f'prior q9 observed log index set mismatch: {prior_obs_idxs[-5:]} count={len(prior_obs_idxs)}')
    agg68 = aggregate_logs({i: prior_obs_logs[i] for i in range(68)}, 9, {i: exp_rows[i] for i in range(68)})
    exp68 = dict(rows=34000000, nodes=4191919112,
                 canon='5b8af2a0e078248e06f41cd92a93e038eb90ae7bd643c7f9ed69c44314564c9b',
                 norm='52fa8fd35e72ba3b5614518f3052fba95cb9f86c050d6b446cb262bf143b5a1b',
                 manifest='a705ce9d9f961e308ba95b7b762dac92da40bb8e47a9d3c10d0569afb39051a2',
                 rowprefix='b9bd3c69cf363c9a6a45549e66e20a89ce568180aad2255d1776def54c24a673')
    if agg68['rows'] != exp68['rows'] or agg68['nodes'] != exp68['nodes'] or agg68['canon'] != exp68['canon'] or agg68['norm'] != exp68['norm'] or agg68['manifest'] != exp68['manifest']:
        die('prior q9 observed 68-prefix aggregate mismatch')
    if rowprefix_sha(d, names9, 68) != exp68['rowprefix']:
        die('prior q9 observed 68-prefix row SHA mismatch')
    if sha256_bytes(prior_obs_logs[69]) != 'c2f9244a42f9789ad3f0189fc03bacff9303c90cf2f42d0b789ae349f1c05881':
        die('prior q9 s_0069 raw SHA mismatch')
    agg69 = aggregate_logs(prior_obs_logs, 9, {i: exp_rows[i] for i in prior_obs_idxs})
    if agg69['rows'] != 34500000 or agg69['nodes'] != 4254633607 or agg69['canon'] != '51db428aef2dd387cc284c1e0d633e4a3e703b0ba1559b082ce77f9e9a43b7fb' or agg69['norm'] != '9363f571836c98ebd99913afecce618ea2a175942e9bfe260f1d9d5d90499610' or agg69['manifest'] != '7823dd53272b077f15a9750d99f9215e03c43cfd44d508f3f98a363388ab37de':
        die('prior q9 observed all-69-logs aggregate mismatch')
    print(f'Q9_PRIOR_OBSERVED_OK logs=69 contiguous=68/155 rows68={agg68["rows"]} nodes68={agg68["nodes"]} canon68={agg68["canon"]} isolated_s0069_nodes=62714495 all69_rows={agg69["rows"]} all69_nodes={agg69["nodes"]} all69_canon={agg69["canon"]}')
    # --- current/combined wall: prior logs + our extension logs ---
    ext = HERE / 'data' / 'search_extension' / 'q9'
    combined = {}
    sources = {}
    prior_logs = sorted((d / 'logs').glob('s_*.out'))
    for p in prior_logs:
        m = re.match(r'^s_(\d{4})\.out$', p.name)
        if not m:
            continue
        i = int(m.group(1))
        if i < 0 or i >= 155:
            die(f'prior log out of range {p.name}')
        raw = p.read_bytes()
        parse_shard_log(raw, 9, exp_rows[i])
        combined[i] = raw
        sources[i] = 'prior'
    if ext.exists():
        for p in sorted(ext.glob('s_*.out')):
            m = re.match(r'^s_(\d{4})\.out$', p.name)
            if not m:
                die(f'unexpected extension log name {p.name}')
            i = int(m.group(1))
            if i < 0 or i >= 155:
                die(f'extension log out of range {p.name}')
            raw = p.read_bytes()
            parse_shard_log(raw, 9, exp_rows[i])
            if i in combined:
                if combined[i] != raw:
                    die(f'conflicting duplicate log for shard {i}')
            else:
                combined[i] = raw
                sources[i] = 'extension'
    K = 0
    while K in combined:
        K += 1
    extras = sorted(i for i in combined if i >= K)
    aggK = aggregate_logs({i: combined[i] for i in range(K)}, 9, {i: exp_rows[i] for i in range(K)})
    rpK = rowprefix_sha(d, names9, K)
    print(f'Q9_CURRENT_WALL contiguous_shards={K}/155 rows={aggK["rows"]} nodes={aggK["nodes"]} leaves=valid=found=0 canon={aggK["canon"]} norm={aggK["norm"]} manifest={aggK["manifest"]} rowprefix={rpK} extra_shards={extras}')
    if Q9_FINAL_PINS is not None:
        if extras:
            die(f'unexpected noncontiguous extra q9 logs beyond contiguous prefix {K}: {extras}')
        if K != Q9_FINAL_PINS['K']:
            die(f'q9 K mismatch {K} != {Q9_FINAL_PINS["K"]}')
        exp = Q9_FINAL_PINS
        if aggK['rows'] != exp['rows'] or aggK['nodes'] != exp['nodes'] or aggK['canon'] != exp['canon'] or aggK['norm'] != exp['norm'] or aggK['manifest'] != exp['manifest'] or rpK != exp['rowprefix']:
            die('q9 final wall pins mismatch')
        if 155 - K != exp['residual_shards'] or 77300080 - aggK['rows'] != exp['residual_rows']:
            die('q9 residual counts mismatch')
        for i, (enodes, esha) in exp['ext'].items():
            p = ext / f's_{i:04d}.out'
            if not p.exists():
                die(f'missing extension shard log {i}')
            raw = p.read_bytes()
            if sha256_bytes(raw) != esha:
                die(f'extension shard {i} raw SHA mismatch')
            dlog = parse_shard_log(raw, 9, exp_rows[i])
            if dlog['nodes'] != enodes:
                die(f'extension shard {i} nodes mismatch')
        print(f'Q9_FINAL_WALL_VERIFIED K={K} residual_shards={155-K} residual_rows={77300080-aggK["rows"]} (NOT an exclusion; exact partial wall)')
    return d

def check_controls(prior, live):
    # generator hashes and row-file pins
    for key, h in OUR_BIN_HASHES.items():
        p = HERE / key
        if sha256_file(p) != h:
            die(f'our binary/script hash mismatch {key}')
    for key, h in CONTROL_ROW_PINS.items():
        if key.startswith('positive2/'):
            p = HERE / 'data' / 'controls' / key
        else:
            p = HERE / 'data' / 'controls' / 'highq_run' / 'work' / 'positive_highq' / key.split('/')[-1]
        if sha256_file(p) != h:
            die(f'control row file SHA mismatch {key}')
    # our control rows byte-identical to prior saved recheck rows when prior exists
    prior_ok = (prior / 'work' / 'positive2_recheck' / 'rows_q2.txt').exists()
    groups = [];
    for q in range(2, 7):
        groups.append((q, 'positive2', HERE / 'data' / 'controls' / 'positive2' / f'rows_q{q}.txt', POS2_ROWS[q], POS2_VALID[q]))
    for q in range(7, 11):
        groups.append((q, 'highq', HERE / 'data' / 'controls' / 'highq_run' / 'work' / 'positive_highq' / f'rows_q{q}.txt', 25, HIGHQ_VALID[q]))
    for q, grp, rowfile, exp_rows, exp_valid in groups:
        if prior_ok:
            if grp == 'positive2':
                pp = prior / 'work' / 'positive2_recheck' / f'rows_q{q}.txt'
            else:
                pp = prior / 'work' / 'positive_highq_recheck' / f'rows_q{q}.txt'
            if sha256_file(pp) != sha256_file(rowfile):
                die(f'control rows differ from prior recheck {grp} q={q}')
        # parse saved control outputs
        saved = {}
        for tag in ('mode0', 'mode1', 'noblev'):
            outp = HERE / 'data' / 'controls' / 'out' / grp / f'rows_q{q}_{tag}.txt'
            rows = {}
            done = None
            for ln in outp.read_text().splitlines():
                m = ROW_RE.match(ln)
                if m:
                    g = tuple(map(int, m.groups()))
                    if g[0] in rows:
                        die(f'duplicate ROW idx in control {outp}')
                    rows[g[0]] = g
                    continue
                m = DONE_RE.match(ln)
                if not m:
                    die(f'bad control output line {outp}: {ln!r}')
                if done is not None:
                    die(f'multiple DONE lines in {outp}')
                done = tuple(map(int, m.groups()[:6]))
            if done is None:
                die(f'missing DONE in {outp}')
            if done[0] != q or done[1] != exp_rows or done[4] != exp_valid or done[5] != 0:
                die(f'control aggregate mismatch {outp}: {done}')
            if len(rows) != exp_rows:
                die(f'control row count mismatch {outp}: {len(rows)} != {exp_rows}')
            for idx in range(exp_rows):
                if idx not in rows:
                    die(f'control missing realized row idx {idx} in {outp}')
                g = rows[idx]
                if g[5] < 1 or g[6] != 0:
                    die(f'control row not realized/found in {outp}: {g}')
                if grp == 'positive2' and q == 2:
                    pass
            # exact aggregate sums over all printed rows
            for col, name in [(3,'nodes'),(4,'leaves'),(5,'valid'),(6,'found')]:
                if sum(v[col] for v in rows.values()) != done[col-1]:
                    die(f'control sum mismatch {outp} {name}')
            saved[tag] = (rows, done)
        r1, d1 = saved['mode1']
        for tag in ('mode0', 'noblev'):
            rx, dx = saved[tag]
            if set(rx) != set(r1):
                die(f'control row set mismatch {grp} q={q} {tag}')
            if dx[3] != d1[3] or dx[4] != d1[4] or dx[5] != d1[5]:
                die(f'control aggregate leaves/valid/found mismatch {grp} q={q} {tag}')
            for idx in r1:
                if rx[idx][4:7] != r1[idx][4:7]:
                    die(f'control per-row leaves/valid/found mismatch {grp} q={q} {tag} row {idx}')
        # live rerun
        if live:
            for tag in ('mode0', 'mode1', 'noblev'):
                if tag == 'noblev':
                    cmd = [str(HERE / 'bin' / 'fast_search_noblev'), str(q), str(rowfile)]
                else:
                    cmd = [str(HERE / 'bin' / 'fast_search'), str(q), str(rowfile), '0' if tag == 'mode0' else '1']
                res = subprocess.run(cmd, capture_output=True, text=True)
                if res.returncode != 0:
                    die(f'live control run failed {grp} q={q} {tag}: {res.stderr[:500]}')
                rows = {}
                done = None
                for ln in res.stdout.splitlines():
                    m = ROW_RE.match(ln)
                    if m:
                        g = tuple(map(int, m.groups()))
                        rows[g[0]] = g
                        continue
                    m = DONE_RE.match(ln)
                    if not m:
                        die(f'live control bad line {grp} q={q} {tag}: {ln!r}')
                    done = tuple(map(int, m.groups()[:6]))
                if done != saved[tag][1]:
                    # time token ignored, all integer fields must match exactly
                    die(f'live control aggregate differs {grp} q={q} {tag}: {done} != {saved[tag][1]}')
                if rows != saved[tag][0]:
                    die(f'live control rows differ {grp} q={q} {tag}')
    print('POSITIVE_CONTROLS_OK rows=3490+100 all_realized found=0 modes_agree=1 live=' + str(live))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--prior', default=None)
    ap.add_argument('--skip-deep', action='store_true')
    ap.add_argument('--skip-rowcheck', action='store_true')
    ap.add_argument('--enum', action='store_true')
    ap.add_argument('--no-live-controls', action='store_true')
    args = ap.parse_args()
    root = find_repo_root(HERE)
    if args.prior:
        prior = Path(args.prior).resolve()
    elif root is not None:
        prior = root / '.ultramath' / 'smy1s4cae' / 'm2'
    else:
        die('cannot locate repo root; pass --prior')
    if not (prior / 'work' / 'q7').exists():
        die(f'prior package not found at {prior}')
    # prior binary/source hashes and our copies
    for name, h in PRIOR_BIN_HASHES.items():
        p = prior / 'bin' / name
        if not p.exists() or sha256_file(p) != h:
            die(f'prior binary hash mismatch {name}')
    for name, h in PRIOR_SRC_HASHES.items():
        p = prior / 'src' / name
        if not p.exists() or sha256_file(p) != h:
            die(f'prior source hash mismatch {name}')
    for key, h in OUR_BIN_HASHES.items():
        p = HERE / key
        if not p.exists() or sha256_file(p) != h:
            die(f'our artifact hash mismatch {key}')
    print('ARTIFACT_HASHES_OK prior_bins=4 prior_srcs=6 own=6')
    # row lists
    names_by_q = {}
    dirs = {}
    for q in (7, 8, 9):
        d, names = parse_meta_cell(q, prior, CELL_PINS[q], deep=not args.skip_deep)
        dirs[q] = d; names_by_q[q] = names
        if not args.skip_rowcheck:
            # Sample rerun of the audited prior verify_rows binary on shard 0
            res = subprocess.run([str(HERE / 'bin' / 'prior_verify_rows_for_audit'), str(q), str(d / 'shards' / names[0])], capture_output=True, text=True)
            if res.returncode != 0 or res.stdout.strip() != f'VERIFY_ROWS PASS q={q} rows=500000':
                die(f'q{q} prior verify_rows sample mismatch: rc={res.returncode} out={res.stdout!r} err={res.stderr[:300]!r}')
            print(f'PRIOR_VERIFY_ROWS_SAMPLE_OK q={q} shard=s_0000 rows=500000')
            check_rows_independent(q, CELL_PINS[q]['m'], CELL_PINS[q]['minL'], d, names)
        if args.enum:
            cmd = [str(HERE / 'bin' / 'indep_enum'), str(q), str(CELL_PINS[q]['m']), str(CELL_PINS[q]['minL']), '--compare', str(d / 'shards'), str(CELL_PINS[q]['shards'])]
            res = subprocess.run(cmd, capture_output=True, text=True)
            if res.returncode != 0:
                die(f'q{q} independent enumerator compare failed: {res.stderr[:1000]}')
            want = f'INDEP_ENUM_MATCH q={q} m={CELL_PINS[q]["m"]} minL={CELL_PINS[q]["minL"]} rows={CELL_PINS[q]["rows"]} files={CELL_PINS[q]["shards"]}'
            if res.stdout.strip() != want:
                die(f'q{q} independent enumerator output mismatch: {res.stdout!r}')
            print(f'INDEP_ENUM_OK {res.stdout.strip()}')
    # complete q7/q8 searches
    for q in (7, 8):
        check_complete_search(q, dirs[q], names_by_q[q], CELL_PINS[q])
    # q9 snapshot + current/final wall
    check_q9(prior, args.skip_deep, names_by_q[9])
    # controls
    check_controls(prior, live=not args.no_live_controls)
    print('D2_M39_Q789_VERIFY_ALL_PASS')

if __name__ == '__main__':
    main()
