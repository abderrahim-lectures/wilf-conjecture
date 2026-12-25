#!/usr/bin/env python3
"""Exact re-runnable verifier for the D3 package: top-heavy cell (q,|L|)=(5,39).

Audits the read-only prior package
  .ultramath/smy1s4cae/m3/D5_q5_L39/
and optionally the exact search extension produced in this directory
  .ultramath/smy29yzus/m3/search_extension/.

All assertions use exact Python integers, sets, hashlib/sha256 and
fractions.Fraction (delegated to the copied exact certificate verifiers
scripts/verify_farkas.py and scripts/verify_sharp.py).  Timing fields are
matched syntactically and never used as numbers.  No floating point is used
in any assertion.

Stages checked:
  1. provenance/source pins, full enumeration hash/count (optionally recomputed);
  2. coarse LP: 205,271 exact Farkas certificates, 4,251 survivor keys,
     209,522 distinct keys, 71,262 survivor rows exact filter;
  3. sharpened-window stage: 8 chunks, 23,238 certificates, 48,024 feasible rows;
  4. width stage: 20 chunks, 8,812 certificates, 39,212 width-feasible rows,
     exact identities and W<0 on every search row;
  5. search chunk manifest (26,372 inputs) and byte identity with the 39,212 rows;
  6. exact current partial search wall in the prior package (629 completed
     chunks / 13,469 rows / 6,505,200,560 nodes, canonical partial SHA
     214b2db5...), plus exact reconstruction of the saved historical 615-chunk
     snapshot (13,455 rows, 6,172,392,091 nodes, SHA f2ead4c1...);
  7. positive controls (v7 vs unpruned on 3 accepted control sets, actual
     50-row sample, live chunk_0000 rerun; skipped with --saved-only);
  8. optional exact extension wall from search_extension/ (disjoint chunks,
     recomputed canonical SHA and residual counts).
"""
import argparse, gzip, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.abspath(os.path.join(HERE, '..'))
REPO = os.path.abspath(os.path.join(MY, '..', '..', '..'))
PRIOR = os.path.join(REPO, '.ultramath', 'smy1s4cae', 'm3', 'D5_q5_L39')
ACCEPTED = os.path.join(REPO, 'research', 'topheavy-beyond-9', 'D5_q5_L38')
CELL = os.path.join(PRIOR, 'cells', 'q5_L39')
CH = os.path.join(CELL, 'search_chunks')
LOGS = os.path.join(MY, 'logs')
SCRATCH = os.path.join(MY, '.scratch')
EXT = os.path.join(MY, 'search_extension')
os.makedirs(LOGS, exist_ok=True)
os.makedirs(EXT, exist_ok=True)

# ---------------------------------------------------------------------------
# Pins
# ---------------------------------------------------------------------------
# 13 core sources byte-identical to the accepted (5,38) package; SHA-256
# values are the same pins used by the prior package's verify_all.py.
SRC_PINS = {
 'enum_q5_fast.cpp': '44cad0500871fea7654761c516509e9d183cd3b17c1647443f308f931c4d153e',
 'search_v7.cpp': '6face1e528084f1cf3a7689f0187c4bf077db344d4bf138a70cb16831892269c',
 'unpruned_search.cpp': 'fc2ec80b3267a50e2b59cafee96dc2ee77461fbbb15a3e90cf2e141b6cb93cb5',
 'gen_farkas.py': '39811fd9387b65149080f318d46c79e00f34fc5751d50fe6b0a2bd3b14d093ea',
 'verify_farkas.py': '77a546c95ac1dfb92a633c8713966893fd3c1d59d657082ec8574a4771a07346',
 'analytic_core.py': '4eece7741f7f962f3b1ecd46809c7c71ac3594aa8a48c6fceb1233f34524cbec',
 'sharp_lp.py': '733432b8a8512bbe75fa5a3423016668f12fba219b71b180c3ac34c8f0b27a36',
 'sharp_filter_cell.py': 'afc005ab6307f3794acc4fab5f87c9ff12f032d7f23c87f2a82035ea24f3b4e5',
 'width_lp.py': 'ff9ded4db1befd3a2acdef9bca4901c4ad721df1ff48268ca74c29947d9731d3',
 'verify_sharp.py': 'e6b2350754cfcf1c5ce02ae1164d65d4bc9fe65dbd0c7aedd7f30727d0e8d92b',
 'check_positive.py': 'a055d62fc2b2f4c3dbe15fcf453ec85c53c57d82014210aca2422081cb7c9396',
 'filter_surv.py': '499932123b48c1c271961d50f7595aab0bacf1e2586578f6325b213c80c25240',
 'shard_by_key.py': '35cb4ce0e902b589ae247a1ebb0ec78e6dff20ff4324c98651d64341f4f0df30',
}
BIN_PINS = {
 'enum_q5_fast': 'b63473e33cbb1842f10a901a9bb922470e6f049285f2e18e1f7a413cc13a2c61',
 'search_v7': '43448e5ea26be3eb0c46191fcdc5af39a8439af674fe5fc820dbb38b272eeeed',
 'unpruned_search': 'b8d23c23b34fa2ff4c5e7be00d205335a63df68fae6b68c7ac0db08169a1a09f',
 'audit_keys': 'e22630693e5acc481b2a08a7f00e8506341ae1742acb121210243f23b1f85ca9',
}
# Adapted prior-package scripts (their outputs are verified directly below).
ADAPTED_PINS = {
 'apply_rechunk.py': '63b630c37f1826adedca61ffa0a18d6452901869283b1d4275da443bd32032fb',
 'audit_q5_L39.py': '6bd491eb47c8fd5a7b6bcc3d1e697f361f61dc51a304673d640af055e0cc40bf',
 'make_search_chunks.py': '8f54e923f420dd65cf84590cc1c28c198de15d36906817890608e4ec9fc7c4de',
 'make_sharp_chunks.py': 'b778d8dec9d53bf18a849c52513b8a7e36c3026d2cf220aef5a8451bc9507ad4',
 'make_width_input.py': 'e04647f84759623dded312a886914218416718cdea410dc38934a0540b01c486',
 'merge_farkas.py': 'b14a62b38fe1526843a3b5388444bccf318fff5900c2ea0c65e27301dd821ce4',
 'merge_search.py': '19c1744c6df46209b57c24f2fb4cb31dc5b83fe29c41a2de1841cd1f5e07d2f3',
 'merge_width.py': 'd63492412980cdf21dcc70bf04c0144b42fe4247ba6a49fa566315e85faefecd',
 'run_sharp_chunks.sh': 'd12b97ecdc426d7ad557b8fcc6392910d0405525264d2e8a18968776d5ed3bd8',
 'run_width_chunks.sh': '862e4c3847e75829e6018a707ea91fdb79b94b851d7c096cba336510c48869ba',
 'verify_all.py': '0c969f3d2eb60ea9fc843179d1fb336ae63066f8d2bc3441dd54465f779ae7de',
}
# Copied local exact verifiers (only verify_sharp.py's input root was redirected).
LOCAL_PINS = {
 'verify_farkas.py': '77a546c95ac1dfb92a633c8713966893fd3c1d59d657082ec8574a4771a07346',
 'verify_sharp.py': '59012501c77c16b9c19a65ca9bfdcb276bec92b5ee12e0a5adcd0f1f167c7712',
 'check_positive.py': 'a055d62fc2b2f4c3dbe15fcf453ec85c53c57d82014210aca2422081cb7c9396',
}

DATA_PINS = {
 'sigs_q5_L39.txt': ('7734698c0db893452f20e4cffe2eb43e98af8c3be47f1fcb8931412c818bee75', 17931541),
 'sigs_q5_L39_lp_surv.txt': ('4050c7da105c06e0a65c8b66215dc6a2b9107048e84913876e3b7aba73495c88', 71262),
 'farkas_q5_L39.jsonl.gz': ('15f3d0f08bf85b89d9d81343b63356fb81580507505868cbb6773fd708b7152d', 205271),
 'survkeys_q5_L39.jsonl': ('2ba52f25f50fd6776f4690de3501f8ebd8a70013158e05750968ad7a67abb5fc', 4251),
 'sharp_feasible_q5_L39.txt': ('e79d09a038b6ea920a7d70927de6c50113ef7799841cd00fe92687decec07c93', 48024),
 'width_feasible_q5_L39.txt': ('f3092cae0a27e5785c7a23f34bcd99381bb7048b7da433c553422ae96319bcbe', 39212),
 'width_farkas_q5_L39.jsonl.gz': ('a3294777178631241e9bc047553f8da3ac3d0adb10f3fbe7b0e613bd76b8d9ac', 8812),
 'width_fail_q5_L39.txt': ('e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855', 0),
 'sample_q5_L39_50.txt': ('39f185e2d35ca8176f92f30ff10187213981fc2fcd82e3470f0944eb41bc5dcb', 50),
 'sharp_chunks/chunks_manifest.txt': ('2b1defd827a44aa27fb4cfb7fdf29ae89e722a9066b28d32834e42b7118b7e25', 8),
 'width_chunks/chunks_manifest.txt': ('d3da1c6aebd721e2836d382e93998f1cdefd4e0dc35b913af24e06a126242f61', 20),
 'search_chunks/chunks_manifest.txt': ('e5613290a0e279b4122991d56073d7b7b979f7919d84052ff77e1a1c7d0d6ed8', 26372),
 'search_partial_canonical.txt': ('f2ead4c1512d6429e443f710de4a35463dda63c04e67d4f9d81e44c9d3fe995c', 13455),
 'search_partial_summary.json': ('bdadc81864ff331658c2256806d9eb0ee63678c9756022a919215ad9058a7f1f', None),
 'search_residual_chunks.txt': ('5281176c0a6b8705739350eb625878183f24247c7d706a14a8555a069f341087', None),
 'search_chunk_stats.txt': ('443f7e98cc8313fee2872c18c66b1604503408677336de325ab07d2fbb29b3a2', None),
 'width_lp_summary.json': ('9de050f0de76ad15da561cdff51725bcd7ed4a931b7333c9852072a48a0e861d', None),
}
SHARP_CHUNK_CERTS = [3725, 4947, 2293, 3521, 4204, 1577, 1948, 1023]
SHARP_CHUNK_FEAS = [5183, 3961, 6615, 5387, 4704, 7331, 6959, 7884]

# Baseline (prior package, at the moment of this audit) exact search wall.
BASE_COMPLETED = list(range(621)) + [622, 624, 626, 628, 630, 632, 634, 636]
BASE_COMPLETED_CHUNKS = 629
BASE_COMPLETED_ROWS = 13469
BASE_NODES = 6505200560
BASE_CANON_SHA = '214b2db535b08146f2cabc1811fa0f697b19cf44319563cd475d38ecf717682a'
BASE_RESIDUAL_CHUNKS = 25743
BASE_RESIDUAL_ROWS = 25743
# Exact historical snapshot saved by run6 in search_partial_summary.json.
SNAP_COMPLETED = sorted(set(range(605)) | set(range(606, 625, 2)))
SNAP_COMPLETED_CHUNKS = 615
SNAP_COMPLETED_ROWS = 13455
SNAP_NODES = 6172392091
SNAP_CANON_SHA = 'f2ead4c1512d6429e443f710de4a35463dda63c04e67d4f9d81e44c9d3fe995c'
SNAP_RESIDUAL_CHUNKS = 25757
SNAP_RESIDUAL_ROWS = 25757

ROW_RE = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9]+(?:\.[0-9]+)?)$')
DONE_RE = re.compile(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9]+(?:\.[0-9]+)?)s$')
DONE_PREFIX_RE = re.compile(r'^DONE ')


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def sha256_text(t):
    return hashlib.sha256(t.encode()).hexdigest()


def count_lines(path):
    n = 0
    with open(path, 'rb') as f:
        for _ in f:
            n += 1
    return n


def parse_row(line):
    t = tuple(map(int, line.split()))
    assert len(t) == 18, ('row shape', len(t), line[:120])
    return t


def row_key(t):
    # q=5 row layout: L, a1..a4, p2..p4, n,D,delta, aq,pq,m,e,rho,0,0
    a = tuple(t[1:5])
    ps = tuple(t[5:8])
    p = (a[0] + 1,) + ps
    return (a, p, t[11], t[13], t[15])


def key_lp(t):
    a = tuple(t[1:5])
    ps = tuple(t[5:8])
    p = (a[0] + 1,) + ps
    return (a, p, t[11])


def pack_key_lp(k):
    a, p, aq = k
    vals = [a[0], a[1], a[2], a[3], p[1], p[2], p[3], aq]
    assert all(0 <= v < 256 for v in vals), vals
    x = 0
    for i, v in enumerate(vals):
        x |= v << (8 * i)
    return x


def run(cmd, logpath=None, env_extra=None, timeout=None):
    env = os.environ.copy()
    env.update({'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1',
                'MKL_NUM_THREADS': '1', 'NUMEXPR_NUM_THREADS': '1',
                'PYTHONDONTWRITEBYTECODE': '1'})
    if env_extra:
        env.update(env_extra)
    if logpath:
        with open(logpath, 'w') as lf:
            p = subprocess.run(cmd, cwd=MY, env=env, stdout=lf,
                               stderr=subprocess.STDOUT, text=True, timeout=timeout)
        out = open(logpath).read()
    else:
        p = subprocess.run(cmd, cwd=MY, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, timeout=timeout)
        out = p.stdout
    if p.returncode != 0:
        print(out[-4000:])
        raise RuntimeError(f'command failed rc={p.returncode}: {cmd}')
    return out


def parse_chunk_out(path, st, nr, label):
    """Strict parse of one search_v7 chunk output.  Returns dict."""
    lines = open(path).read().splitlines()
    seen = 0
    cn = cl = cv = cf = 0
    done = None
    for line in lines:
        if done is not None:
            raise AssertionError(f'{label}: line after DONE: {line!r}')
        mm = ROW_RE.match(line)
        if mm:
            local = int(mm.group(1))
            nn, ll, vv, ff = (int(mm.group(j)) for j in range(2, 6))
            assert local == seen, (label, 'local index', local, seen)
            seen += 1
            cn += nn; cl += ll; cv += vv; cf += ff
            continue
        md = DONE_RE.match(line)
        if md:
            done = tuple(int(md.group(j)) for j in range(1, 6))
            continue
        raise AssertionError(f'{label}: bad output line {line!r}')
    assert done is not None, (label, 'missing DONE')
    assert seen == nr, (label, 'row count', seen, nr)
    assert done == (nr, cn, cl, cv, cf), (label, 'DONE mismatch', done, (nr, cn, cl, cv, cf))
    assert cl == 0 and cv == 0 and cf == 0, (label, 'nonzero leaves/valid/found', cl, cv, cf)
    return dict(nodes=cn, leaves=cl, valid=cv, found=cf,
                canonical=''.join([]))  # placeholder


def chunk_canonical_lines(path, st, nr, label):
    """Parse strictly and return (nodes, lines list, counts)."""
    lines = open(path).read().splitlines()
    seen = 0
    cn = cl = cv = cf = 0
    done = None
    canon = []
    for line in lines:
        if done is not None:
            raise AssertionError(f'{label}: line after DONE: {line!r}')
        mm = ROW_RE.match(line)
        if mm:
            local = int(mm.group(1))
            nn, ll, vv, ff = (int(mm.group(j)) for j in range(2, 6))
            assert local == seen, (label, 'local index', local, seen)
            seen += 1
            cn += nn; cl += ll; cv += vv; cf += ff
            canon.append(f'{st + local} {nn} {ll} {vv} {ff}\n')
            continue
        md = DONE_RE.match(line)
        if md:
            done = tuple(int(md.group(j)) for j in range(1, 6))
            continue
        raise AssertionError(f'{label}: bad output line {line!r}')
    assert done is not None, (label, 'missing DONE')
    assert seen == nr, (label, 'row count', seen, nr)
    assert done == (nr, cn, cl, cv, cf), (label, 'DONE mismatch', done, (nr, cn, cl, cv, cf))
    assert cl == 0 and cv == 0 and cf == 0, (label, 'nonzero leaves/valid/found', cl, cv, cf)
    return cn, canon


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--saved-only', action='store_true',
                    help='skip enumeration recomputation and live positive controls')
    ap.add_argument('--no-certs', action='store_true',
                    help='skip exact Fraction certificate verification (NOT a full verification)')
    ap.add_argument('--enum-all', action='store_true',
                    help='also recompute accepted L=35..38 enumerations')
    args = ap.parse_args()
    os.makedirs(SCRATCH, exist_ok=True)
    tmpdir = tempfile.mkdtemp(dir=SCRATCH)
    checks = []

    # ---------------- 0. Provenance pins ----------------
    for fn, exp in SRC_PINS.items():
        h = sha256_file(os.path.join(PRIOR, 'scripts', fn))
        assert h == exp, ('prior source pin', fn, h, exp)
        acc = os.path.join(ACCEPTED, 'scripts', fn)
        if os.path.exists(acc):
            ha = sha256_file(acc)
            assert ha == exp, ('accepted source differs', fn, ha, exp)
    for fn, exp in BIN_PINS.items():
        h = sha256_file(os.path.join(PRIOR, 'scripts', fn))
        assert h == exp, ('prior binary pin', fn, h, exp)
        acc = os.path.join(ACCEPTED, 'scripts', fn)
        if os.path.exists(acc):
            assert sha256_file(acc) == exp, ('accepted binary differs', fn)
    for fn, exp in ADAPTED_PINS.items():
        h = sha256_file(os.path.join(PRIOR, 'scripts', fn))
        assert h == exp, ('prior adapted script pin', fn, h, exp)
    for fn, exp in LOCAL_PINS.items():
        h = sha256_file(os.path.join(HERE, fn))
        assert h == exp, ('local verifier script pin', fn, h, exp)
    print('VERIFY provenance: 13 core sources + 4 binaries + 11 adapted scripts + 3 local verifiers pinned')
    checks.append('provenance pins ok')

    # ---------------- 1. Data file pins/counts ----------------
    for rel, (exp_sha, exp_rows) in DATA_PINS.items():
        p = os.path.join(CELL, rel)
        assert os.path.exists(p), ('missing data', rel)
        h = sha256_file(p)
        assert h == exp_sha, ('data sha', rel, h, exp_sha)
        if exp_rows is not None and not rel.endswith('chunks_manifest.txt') and not rel.endswith('.gz'):
            n = count_lines(p)
            assert n == exp_rows, ('data rows', rel, n, exp_rows)
    # manifests line counts
    for rel, n in (('sharp_chunks/chunks_manifest.txt', 8),
                   ('width_chunks/chunks_manifest.txt', 20),
                   ('search_chunks/chunks_manifest.txt', 26372)):
        assert count_lines(os.path.join(CELL, rel)) == n
    print('VERIFY data pins: full 17,931,541 rows + LP/sharp/width/search files sha256 ok')

    # ---------------- 1b. optional full enumeration recomputation ----------------
    if not args.saved_only:
        cmd = [os.path.join(PRIOR, 'scripts', 'enum_q5_fast'), '5', '39']
        env = os.environ.copy(); env['OMP_NUM_THREADS'] = '1'
        p = subprocess.Popen(cmd, cwd=PRIOR, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE)
        h = hashlib.sha256(); n = 0
        for b in iter(lambda: p.stdout.read(1 << 20), b''):
            h.update(b); n += b.count(b'\n')
        err = p.stderr.read().decode()
        rc = p.wait()
        assert rc == 0, ('enum recompute failed', rc, err[-500:])
        assert h.hexdigest() == DATA_PINS['sigs_q5_L39.txt'][0], ('enum sha', h.hexdigest())
        assert n == 17931541, ('enum rows', n)
        print('VERIFY fresh enum_q5_fast 5 39 recomputation: 17,931,541 rows sha256=7734698c...')
        if args.enum_all:
            for L, exp in ((38, '47fdf4772d3af4123d35e6c2b594cc1743ed12f5046d54b005cc2e6f841053ce'),
                           (37, '6137969dc6912c3242bef9f3c6434403714b24ebb8a8e63b2b497885da823a50'),
                           (36, 'd7f143e7d51c64a4d3aef89eb220e0c92cce828b1cac4ba95fefdde082859d39'),
                           (35, '03fa5912704a248240c5a9aa29c6dcf253414f55affaf31d1e7accfbb3e63400')):
                q = subprocess.Popen([os.path.join(PRIOR, 'scripts', 'enum_q5_fast'), '5', str(L)],
                                     cwd=PRIOR, env=env, stdout=subprocess.PIPE)
                hh = hashlib.sha256()
                for b in iter(lambda: q.stdout.read(1 << 20), b''):
                    hh.update(b)
                assert q.wait() == 0 and hh.hexdigest() == exp, (L, hh.hexdigest(), exp)
            print('VERIFY accepted L=38..35 enumerations byte-identical')

    # ---------------- 2. Stage 1: LP certificates and survivor filter ----------------
    full_path = os.path.join(CELL, 'sigs_q5_L39.txt')
    lp_path = os.path.join(CELL, 'sigs_q5_L39_lp_surv.txt')
    surv_path = os.path.join(CELL, 'survkeys_q5_L39.jsonl')
    farkas_path = os.path.join(CELL, 'farkas_q5_L39.jsonl.gz')

    surv_keys = set()
    surv_n = 0
    for line in open(surv_path):
        if not line.strip():
            continue
        r = json.loads(line)
        assert 'fail' not in r, ('LP generator failed key', r)
        k = (tuple(r['alpha']), tuple(r['p']), r['aq'])
        assert k not in surv_keys, ('duplicate surv key', k)
        surv_keys.add(k); surv_n += 1
    assert surv_n == len(surv_keys) == 4251, (surv_n, len(surv_keys))
    cert_keys = set()
    cert_n = 0
    with gzip.open(farkas_path, 'rt') as f:
        for line in f:
            if not line.strip():
                continue
            r = json.loads(line)
            assert r['q'] == 5, r['q']
            a = tuple(r['alpha']); p = tuple(r['p'])
            assert len(a) == 4 and len(p) == 4
            k = (a, p, r['aq'])
            assert k not in cert_keys, ('duplicate cert key', k)
            cert_keys.add(k); cert_n += 1
    assert cert_n == len(cert_keys) == 205271, (cert_n, len(cert_keys))
    assert cert_keys.isdisjoint(surv_keys)
    assert len(cert_keys) + len(surv_keys) == 209522
    print(f'VERIFY LP key partition: certs={cert_n} surv={surv_n} total={cert_n+surv_n}')
    checks.append(f'LP key partition certs={cert_n} surv={surv_n}')

    if not args.no_certs:
        out = run([sys.executable, os.path.join(HERE, 'verify_farkas.py'), farkas_path],
                  logpath=os.path.join(LOGS, 'verify_farkas.out'))
        assert 'DONE checked=205271 bad=0' in out, out[-1000:]
        print('VERIFY exact Fraction LP Farkas certificates: checked=205271 bad=0')
        checks.append('LP Farkas exact checked=205271 bad=0')

    # C++ audit_keys: full distinct keys, exact survivor filter line match.
    packed_path = os.path.join(tmpdir, 'survkeys_packed.txt')
    with open(packed_path, 'w') as f:
        for k in sorted(surv_keys):
            f.write(str(pack_key_lp(k)) + '\n')
    unique_out = os.path.join(tmpdir, 'unique_keys.txt')
    out = run([os.path.join(PRIOR, 'scripts', 'audit_keys'), full_path, lp_path,
               packed_path, unique_out])
    kv = {}
    for line in out.strip().splitlines():
        k, v = line.split(); kv[k] = int(v)
    assert kv['FULL_ROWS'] == 17931541, kv
    assert kv['FULL_DISTINCT_KEYS'] == 209522, kv
    assert kv['SURV_KEYS'] == 4251, kv
    assert kv['LP_KEPT'] == 71262, kv
    assert kv['LP_FILTER_EXACT'] == 1, kv
    full_unique = set(int(l) for l in open(unique_out) if l.strip())
    assert len(full_unique) == 209522
    assert full_unique == {pack_key_lp(k) for k in cert_keys} | {pack_key_lp(k) for k in surv_keys}
    # parse all LP survivor rows: 18 ints, unique full keys, keys all survivors
    lp_lines = open(lp_path).readlines()
    assert len(lp_lines) == 71262
    lp_keys = set(); lp_lp_keys = set()
    for line in lp_lines:
        t = parse_row(line)
        k5 = row_key(t)
        assert k5 not in lp_keys, ('dup lp full key', k5)
        lp_keys.add(k5)
        kl = key_lp(t)
        assert kl in surv_keys, ('lp row key not survivor', kl)
        lp_lp_keys.add(kl)
    assert len(lp_keys) == 71262 and lp_lp_keys == surv_keys
    print('VERIFY LP survivor filter exact: full_rows=17931541 distinct_keys=209522 lp_rows=71262')
    checks.append('LP filter exact full_keys=209522 lp_rows=71262')

    # ---------------- 3. Sharp stage (8 chunks) ----------------
    sch = os.path.join(CELL, 'sharp_chunks')
    sman = {}
    for ln in open(os.path.join(sch, 'chunks_manifest.txt')):
        tok = ln.split(); i = int(tok[0]); vals = dict(x.split('=') for x in tok[1:])
        sman[i] = (int(vals['start']), int(vals['end']), int(vals['rows']), vals['sha256'])
    assert sorted(sman) == list(range(8))
    sharp_cert_keys = set(); sharp_feas_keys = set(); sharp_lines = []
    c_tot_cert = c_tot_feas = 0
    for c in range(8):
        st, en, nr, h = sman[c]
        cpath = os.path.join(sch, f'chunk_{c:02d}.txt')
        assert sha256_file(cpath) == h, ('sharp chunk sha', c)
        clines = open(cpath).readlines()
        assert len(clines) == nr
        chunk_keys = set(row_key(parse_row(l)) for l in clines)
        assert len(chunk_keys) == nr
        fpath = os.path.join(sch, f'q5_L39_c{c:02d}_sharp_feasible.txt')
        certpath = os.path.join(sch, f'q5_L39_c{c:02d}_sharp_farkas.jsonl.gz')
        flines = [l for l in open(fpath) if l.strip()]
        fkeys = set(row_key(parse_row(l)) for l in flines)
        assert len(flines) == len(fkeys) == SHARP_CHUNK_FEAS[c], (c, len(flines), len(fkeys))
        recs = [json.loads(l) for l in gzip.open(certpath, 'rt') if l.strip()]
        ckeys = set((tuple(r['alpha']), tuple(r['p']), r['aq'], r['m'], r['rho']) for r in recs)
        assert len(recs) == len(ckeys) == SHARP_CHUNK_CERTS[c], (c, len(recs), len(ckeys))
        assert all(r['q'] == 5 for r in recs)
        assert fkeys.isdisjoint(ckeys)
        assert fkeys | ckeys == chunk_keys, ('sharp chunk partition', c)
        sharp_cert_keys |= ckeys; sharp_feas_keys |= fkeys
        sharp_lines.extend(flines)
        c_tot_cert += len(recs); c_tot_feas += len(flines)
    assert sharp_lines == open(os.path.join(CELL, 'sharp_feasible_q5_L39.txt')).readlines()
    assert len(sharp_cert_keys) == 23238 and len(sharp_feas_keys) == 48024
    assert c_tot_cert == 23238 and c_tot_feas == 48024
    assert sharp_cert_keys | sharp_feas_keys == lp_keys
    assert sharp_cert_keys.isdisjoint(sharp_feas_keys)
    print('VERIFY sharp stage: 8 chunks, 23,238 certs + 48,024 feasible = 71,262 LP rows')
    checks.append('sharp partition 23238+48024=71262')

    # ---------------- 4. Width stage (20 chunks) ----------------
    wdir = os.path.join(CELL, 'width_chunks')
    wman = []
    for ln in open(os.path.join(wdir, 'chunks_manifest.txt')):
        tok = ln.split(); tag = tok[0]; vals = dict(x.split('=') for x in tok[1:])
        wman.append((tag, int(vals['start']), int(vals['end']), int(vals['rows']), vals['sha256']))
    assert [x[0] for x in wman] == [f'c{c:02d}' for c in range(20)]
    w_in_lines = []; w_feas_lines = []; w_cert_lines = []; w_fail_lines = []
    pos = 0; wsum = dict(rows=0, feasible=0, certified=0, failed=0)
    for tag, st, en, nr, h in wman:
        assert st == pos and en == st + nr
        pos = en
        cd = os.path.join(wdir, tag)
        inp = os.path.join(cd, 'sharp_feasible_q5_L39.txt')
        assert sha256_file(inp) == h, ('width chunk input sha', tag)
        ilines = open(inp).readlines()
        assert len(ilines) == nr
        w_in_lines.extend(ilines)
        assert open(os.path.join(cd, 'status')).read().strip() == '0', ('width status', tag)
        summ = json.load(open(os.path.join(cd, 'width_lp_summary.json')))['q5_L39']
        flines = [l for l in open(os.path.join(cd, 'width_feasible_q5_L39.txt')) if l.strip()]
        xlines = [l for l in open(os.path.join(cd, 'width_fail_q5_L39.txt')) if l.strip()]
        with gzip.open(os.path.join(cd, 'width_farkas_q5_L39.jsonl.gz'), 'rt') as f:
            clines = [l for l in f if l.strip()]
        assert summ['rows'] == nr and summ['failed'] == 0, (tag, summ)
        assert summ['feasible'] == len(flines) and summ['certified'] == len(clines), (tag, summ)
        assert not xlines and len(flines) + len(clines) == nr, (tag, len(flines), len(clines))
        assert 'DONE q=5 L=39 rows=' in open(os.path.join(cd, 'width.log')).read()
        w_feas_lines.extend(flines); w_cert_lines.extend(clines); w_fail_lines.extend(xlines)
        wsum['rows'] += nr; wsum['feasible'] += len(flines)
        wsum['certified'] += len(clines); wsum['failed'] += len(xlines)
    assert pos == 48024
    assert w_in_lines == open(os.path.join(CELL, 'sharp_feasible_q5_L39.txt')).readlines()
    assert w_feas_lines == open(os.path.join(CELL, 'width_feasible_q5_L39.txt')).readlines()
    assert w_cert_lines == [l for l in gzip.open(os.path.join(CELL, 'width_farkas_q5_L39.jsonl.gz'), 'rt') if l.strip()]
    assert not w_fail_lines
    wm = json.load(open(os.path.join(CELL, 'width_lp_summary.json')))
    assert wm['total'] == wsum, (wm['total'], wsum)
    wcert_recs = [json.loads(l) for l in w_cert_lines]
    wcert_keys = set((tuple(r['alpha']), tuple(r['p']), r['aq'], r['m'], r['rho']) for r in wcert_recs)
    assert len(wcert_recs) == len(wcert_keys) == 8812
    assert all(r['q'] == 5 for r in wcert_recs)
    wfeas_rows = [parse_row(l) for l in w_feas_lines]
    wfeas_keys = set(row_key(t) for t in wfeas_rows)
    assert len(wfeas_rows) == len(wfeas_keys) == 39212
    assert wcert_keys.isdisjoint(wfeas_keys)
    assert wcert_keys | wfeas_keys == sharp_feas_keys
    print('VERIFY width stage: 20 chunks, 8,812 certs + 39,212 feasible = 48,024 sharp rows')
    checks.append('width partition 8812+39212=48024')

    if not args.no_certs:
        ttmp = tempfile.mkdtemp(dir=tmpdir)
        files = []
        for c in range(8):
            link = os.path.join(ttmp, f'sharp_farkas_q5_L39_c{c:02d}.jsonl.gz')
            os.symlink(os.path.join(sch, f'q5_L39_c{c:02d}_sharp_farkas.jsonl.gz'), link)
            files.append(link)
        wlink = os.path.join(ttmp, 'width_farkas_q5_L39.jsonl.gz')
        os.symlink(os.path.join(CELL, 'width_farkas_q5_L39.jsonl.gz'), wlink)
        files.append(wlink)
        out = run([sys.executable, os.path.join(HERE, 'verify_sharp.py')] + files,
                  logpath=os.path.join(LOGS, 'verify_sharp.out'))
        for c in range(8):
            needle = f'sharp_farkas_q5_L39_c{c:02d}.jsonl.gz: certs={SHARP_CHUNK_CERTS[c]} bad=0'
            assert needle in out, (needle, out[-1500:])
        assert 'width_farkas_q5_L39.jsonl.gz: certs=8812 bad=0' in out
        assert 'ALL SHARP CERTS: total=32050 bad=0' in out
        print('VERIFY exact Fraction sharp+width certificates: 23,238+8,812=32,050 bad=0')
        checks.append('sharp+width certs exact total=32050 bad=0')

    # exact identities and W<0 on all 39,212 width-feasible rows
    Wvals = []; pqcnt = Counter()
    for t in wfeas_rows:
        L, a, p = t[0], t[1:5], (t[1] + 1, t[5], t[6], t[7])
        ps = t[5:8]
        n, D, delta, aq, pq, m, e, rho = t[8], t[9], t[10], t[11], t[12], t[13], t[14], t[15]
        H = 1 + sum(a)
        assert t[16] == 0 and t[17] == 0
        assert L == 39
        assert L == 5 + 4 * a[0] + 3 * a[1] + 2 * a[2] + a[3]
        assert delta == 3 * a[0] + 2 * a[1] + a[2]
        assert m == H + aq + pq
        assert e == n + pq
        assert n == sum(p)
        assert D == (a[1] - ps[0]) + (a[2] - ps[1]) + (a[3] - ps[2])
        rstar = m - 1 - rho
        assert a[0] <= rstar
        assert 0 <= rho <= m - 2
        dq = m - pq
        W0 = n * L - 5 * dq + rho
        W = W0 + pq * (L - 5)
        assert W < 0, (t, W)
        Wvals.append(W); pqcnt[pq] += 1
    print(f'VERIFY row identities on 39,212 width-feasible rows: W in [{min(Wvals)},{max(Wvals)}], pq counts {dict(pqcnt)}')
    checks.append(f'identities ok W range [{min(Wvals)},{max(Wvals)}] pq={dict(pqcnt)}')

    # ---------------- 5. Search chunk manifest ----------------
    manifest = {}
    for ln in open(os.path.join(CH, 'chunks_manifest.txt')):
        tok = ln.split(); i = int(tok[0]); vals = dict(x.split('=') for x in tok[1:])
        manifest[i] = (int(vals['start']), int(vals['end']), int(vals['rows']), vals['sha256'])
    nch = len(manifest)
    assert nch == 26372 and sorted(manifest) == list(range(nch))
    all_rows = []
    for i in range(nch):
        st, en, nr, h = manifest[i]
        p = os.path.join(CH, f'chunk_{i:04d}.txt')
        assert sha256_file(p) == h, ('search chunk sha', i)
        lines = open(p).readlines()
        assert len(lines) == nr
        if i < 535:
            assert nr == 25, (i, nr)
        else:
            assert nr == 1, (i, nr)
        all_rows.extend(lines)
    assert all_rows == w_feas_lines
    print('VERIFY search chunk manifest: 26,372 chunks (535x25 + 25,837x1) = 39,212 rows byte-identical')
    checks.append('search chunks 26372 = 39212 rows')

    # ---------------- 6. Baseline search outputs (prior package) ----------------
    out_re = re.compile(r'^chunk_(\d+)\.out$')
    outs = {}
    stray = []
    for fn in os.listdir(CH):
        m = out_re.match(fn)
        if m:
            i = int(m.group(1))
            assert fn == f'chunk_{i:04d}.out', ('unexpected out filename', fn)
            assert i in manifest
            outs[i] = os.path.join(CH, fn)
        elif fn.endswith('.tmp') or '.out.tmp' in fn or '.tmp.' in fn:
            stray.append((fn, os.path.getsize(os.path.join(CH, fn))))
    stray.sort()
    # parse all baseline completed outputs
    parsed = {}
    for i in sorted(outs):
        st, en, nr, h = manifest[i]
        nodes, canon = chunk_canonical_lines(outs[i], st, nr, f'baseline chunk {i}')
        assert len(canon) == nr
        parsed[i] = (nodes, canon)
    completed_ids = sorted(parsed)
    assert completed_ids == BASE_COMPLETED, ('completed set', len(completed_ids),
                                             completed_ids[:10], completed_ids[-10:])
    base_rows = sum(manifest[i][2] for i in completed_ids)
    base_nodes = sum(parsed[i][0] for i in completed_ids)
    base_canon = ''.join(''.join(parsed[i][1]) for i in completed_ids)
    base_sha = sha256_text(base_canon)
    residual_ids = [i for i in range(nch) if i not in parsed]
    residual_rows = sum(manifest[i][2] for i in residual_ids)
    assert len(completed_ids) == BASE_COMPLETED_CHUNKS
    assert base_rows == BASE_COMPLETED_ROWS
    assert base_nodes == BASE_NODES, (base_nodes, BASE_NODES)
    assert base_sha == BASE_CANON_SHA, (base_sha, BASE_CANON_SHA)
    assert len(residual_ids) == BASE_RESIDUAL_CHUNKS
    assert residual_rows == BASE_RESIDUAL_ROWS
    assert base_rows + residual_rows == 39212
    print(f'VERIFY current baseline search wall: {len(completed_ids)}/26372 chunks, '
          f'{base_rows} rows, {base_nodes} nodes, leaves=valid=found=0, '
          f'residual {len(residual_ids)} chunks/{residual_rows} rows, sha256={base_sha}')
    checks.append(f'baseline wall chunks={len(completed_ids)} rows={base_rows} nodes={base_nodes} sha={base_sha}')
    checks.append(f'baseline residual chunks={len(residual_ids)} rows={residual_rows}')

    # exact reconstruction of saved historical 615-chunk snapshot
    snap_set = set(SNAP_COMPLETED)
    assert len(snap_set) == SNAP_COMPLETED_CHUNKS
    assert snap_set <= set(parsed)
    snap_canon = ''.join(''.join(parsed[i][1]) for i in SNAP_COMPLETED)
    snap_sha = sha256_text(snap_canon)
    snap_rows = sum(manifest[i][2] for i in SNAP_COMPLETED)
    snap_nodes = sum(parsed[i][0] for i in SNAP_COMPLETED)
    assert snap_rows == SNAP_COMPLETED_ROWS and snap_nodes == SNAP_NODES, (snap_rows, snap_nodes)
    assert snap_sha == SNAP_CANON_SHA, (snap_sha, SNAP_CANON_SHA)
    assert snap_canon == open(os.path.join(CELL, 'search_partial_canonical.txt')).read()
    snap_resid = [i for i in range(nch) if i not in snap_set]
    assert len(snap_resid) == SNAP_RESIDUAL_CHUNKS
    assert sum(manifest[i][2] for i in snap_resid) == SNAP_RESIDUAL_ROWS
    saved_resid = [int(x) for x in open(os.path.join(CELL, 'search_residual_chunks.txt')).read().strip().split(',') if x]
    assert saved_resid == snap_resid, 'saved residual list vs snapshot'
    saved_summary = json.load(open(os.path.join(CELL, 'search_partial_summary.json')))
    exp_summary = dict(total_chunks=nch, completed_chunks=SNAP_COMPLETED_CHUNKS,
                       completed_rows=SNAP_COMPLETED_ROWS,
                       residual_chunks=SNAP_RESIDUAL_CHUNKS,
                       residual_rows=SNAP_RESIDUAL_ROWS, nodes=SNAP_NODES,
                       leaves=0, valid=0, found=0,
                       canonical_partial_sha256=SNAP_CANON_SHA,
                       total_width_feasible_rows=39212)
    assert saved_summary == exp_summary, ('saved summary mismatch', saved_summary, exp_summary)
    # reconstruct search_chunk_stats.txt for snapshot
    stats_lines = []
    for i in range(nch):
        nr = manifest[i][2]
        if i in snap_set:
            cn = parsed[i][0]
            stats_lines.append(f'chunk={i:03d} rows={nr} nodes={cn} leaves=0 valid=0 found=0\n')
        else:
            stats_lines.append(f'chunk={i:03d} rows={nr} status=OPEN\n')
    stats_lines.append(f'TOTAL completed_chunks={SNAP_COMPLETED_CHUNKS}/{nch} rows={SNAP_COMPLETED_ROWS} '
                       f'nodes={SNAP_NODES} leaves=0 valid=0 found=0 residual_chunks={SNAP_RESIDUAL_CHUNKS} '
                       f'residual_rows={SNAP_RESIDUAL_ROWS}\n')
    assert ''.join(stats_lines) == open(os.path.join(CELL, 'search_chunk_stats.txt')).read()
    print('VERIFY saved prior summary is the exact 615-chunk historical snapshot '
          '(13,455 rows, 6,172,392,091 nodes, sha256=f2ead4c1...)')
    checks.append('historical snapshot 615 chunks exact')
    # extension relative to snapshot
    added = sorted(set(completed_ids) - snap_set)
    assert added == [605, 607, 609, 611, 613, 615, 617, 619, 626, 628, 630, 632, 634, 636], added
    assert base_rows - snap_rows == 14 and base_nodes - snap_nodes == 332808469
    print(f'VERIFY baseline extends snapshot by 14 chunks {added}: +14 rows, +{base_nodes-snap_nodes} nodes')
    checks.append(f'baseline adds 14 chunks nodes=+{base_nodes-snap_nodes}')
    if stray:
        print('NOTE ignored non-.out temp files in prior search_chunks: ' +
              ', '.join(f'{n}({sz}B)' for n, sz in stray))

    # ---------------- 7. Positive controls ----------------
    if not args.saved_only:
        controls = [
            ('pos_rows', 5, os.path.join(REPO, '.ultramath', 'smxy17cya', 'm1', 'cells', 'positive_rows.txt'),
             (1109, 47360, 11774, 3771, 0), (1109, 44775, 11774, 3771, 0)),
            ('pos_random', 5, os.path.join(REPO, '.ultramath', 'smxy17cya', 'm1', 'cells', 'positive_random.txt'),
             (2000, 6323910, 69648, 17493, 0), (2000, 6037327, 69648, 17493, 0)),
            ('pos_random_q6', 6, os.path.join(REPO, '.ultramath', 'smxy17cya', 'm1', 'cells', 'positive_random_q6.txt'),
             (2000, 18039055, 104653, 19610, 0), (2000, 16953367, 104653, 19610, 0)),
        ]
        for name, q, path, exp_u, exp_v in controls:
            assert os.path.exists(path), ('missing control file', path)
            lu = os.path.join(LOGS, f'control_{name}_unpruned.out')
            lv = os.path.join(LOGS, f'control_{name}_v7.out')
            out_u = run([os.path.join(PRIOR, 'scripts', 'unpruned_search'), str(q), path], logpath=lu)
            out_v = run([os.path.join(PRIOR, 'scripts', 'search_v7'), str(q), path], logpath=lv)
            def done_tuple(out):
                m = re.search(r'^DONE q=\d+ rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)', out, re.M)
                assert m, out[-500:]
                return tuple(int(m.group(j)) for j in range(1, 6))
            tu = done_tuple(out_u); tv = done_tuple(out_v)
            assert tu == exp_u, (name, 'unpruned', tu, exp_u)
            assert tv == exp_v, (name, 'v7', tv, exp_v)
            outc = run([sys.executable, os.path.join(HERE, 'check_positive.py'), lu, lv])
            assert 'CHECK_POSITIVE_PASSED' in outc, outc
            print(f'VERIFY control {name}: unpruned={tu} v7={tv} CHECK_POSITIVE_PASSED')
            checks.append(f'control {name} ok')
        # actual 50-row sample
        samp = os.path.join(CELL, 'sample_q5_L39_50.txt')
        out_s = run([os.path.join(PRIOR, 'scripts', 'search_v7'), '5', samp],
                    logpath=os.path.join(LOGS, 'sample50_v7.out'))
        ms = re.search(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)', out_s, re.M)
        assert ms and tuple(int(ms.group(j)) for j in range(1, 6)) == (50, 60685, 0, 0, 0), out_s[-500:]
        print('VERIFY live actual 50-row sample: (50, 60685, 0,0,0)')
        checks.append('sample50 ok')
        # live rerun of chunk_0000 (25 rows): compare exact (rows,nodes,0,0,0) to saved .out
        out_c0 = run([os.path.join(PRIOR, 'scripts', 'search_v7'), '5',
                      os.path.join(CH, 'chunk_0000.txt')],
                     logpath=os.path.join(LOGS, 'chunk0000_v7.out'))
        mc = re.search(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)', out_c0, re.M)
        assert mc, out_c0[-500:]
        live_tuple = tuple(int(mc.group(j)) for j in range(1, 6))
        saved_txt = open(os.path.join(CH, 'chunk_0000.out')).read()
        saved_done = [l for l in saved_txt.splitlines() if DONE_PREFIX_RE.match(l)]
        assert len(saved_done) == 1, saved_done
        md = DONE_RE.match(saved_done[0])
        assert md is not None, saved_done
        saved_tuple = tuple(int(md.group(j)) for j in range(1, 6))
        assert live_tuple == saved_tuple == (25, 27535, 0, 0, 0), (live_tuple, saved_tuple)
        print(f'VERIFY live chunk_0000 rerun matches saved exactly: {live_tuple}')
        checks.append('chunk0000 live ok')

    # ---------------- 8. Extension wall (own directory) ----------------
    ext_outs = {}
    for fn in os.listdir(EXT):
        m = out_re.match(fn)
        if m:
            i = int(m.group(1))
            assert fn == f'chunk_{i:04d}.out', ('bad ext filename', fn)
            assert i in manifest
            assert i not in parsed, ('extension duplicates prior completed chunk', i)
            ext_outs[i] = os.path.join(EXT, fn)
    ext_parsed = {}
    for i in sorted(ext_outs):
        st, en, nr, h = manifest[i]
        nodes, canon = chunk_canonical_lines(ext_outs[i], st, nr, f'extension chunk {i}')
        assert len(canon) == nr
        ext_parsed[i] = (nodes, canon)
    if ext_parsed:
        ext_ids = sorted(ext_parsed)
        ext_rows = sum(manifest[i][2] for i in ext_ids)
        ext_nodes = sum(ext_parsed[i][0] for i in ext_ids)
        comb_ids = sorted(set(completed_ids) | set(ext_ids))
        comb_canon = ''.join(''.join((parsed.get(i) or ext_parsed.get(i))[1]) for i in comb_ids)
        comb_sha = sha256_text(comb_canon)
        comb_rows = sum(manifest[i][2] for i in comb_ids)
        comb_nodes = sum(parsed[i][0] if i in parsed else ext_parsed[i][0] for i in comb_ids)
        comb_resid = [i for i in range(nch) if i not in set(comb_ids)]
        comb_resid_rows = sum(manifest[i][2] for i in comb_resid)
        print(f'VERIFY extension: {len(ext_ids)} chunks, {ext_rows} rows, {ext_nodes} nodes, '
              f'leaves=valid=found=0')
        print(f'VERIFY combined exact wall: {len(comb_ids)}/26372 chunks, {comb_rows} rows, '
              f'{comb_nodes} nodes, residual {len(comb_resid)} chunks/{comb_resid_rows} rows, '
              f'canonical_sha256={comb_sha}')
        cpath = os.path.join(EXT, 'combined_canonical_partial.txt')
        if os.path.exists(cpath):
            assert open(cpath).read() == comb_canon, 'combined_canonical_partial.txt mismatch'
            print('VERIFY combined_canonical_partial.txt matches recomputed canonical lines')
        if not comb_resid:
            assert len(comb_ids) == 26372 and comb_rows == 39212
            print(f'VERIFY SEARCH COMPLETE: all 26,372 chunks / 39,212 rows, {comb_nodes} nodes, '
                  f'leaves=valid=found=0, complete canonical SHA-256={comb_sha}')
            checks.append('SEARCH_COMPLETE all 26372 chunks / 39212 rows / leaves=valid=found=0')
        checks.append(f'extension chunks={len(ext_ids)} rows={ext_rows} nodes={ext_nodes}')
        checks.append(f'combined wall chunks={len(comb_ids)} rows={comb_rows} nodes={comb_nodes} '
                      f'residual_chunks={len(comb_resid)} residual_rows={comb_resid_rows} sha={comb_sha}')
        wj = os.path.join(EXT, 'extension_wall.json')
        if os.path.exists(wj):
            saved = json.load(open(wj))
            exp = dict(extension_chunks=len(ext_ids), extension_rows=ext_rows,
                       extension_nodes=ext_nodes, total_chunks=nch,
                       completed_chunks=len(comb_ids), completed_rows=comb_rows,
                       nodes=comb_nodes, leaves=0, valid=0, found=0,
                       residual_chunks=len(comb_resid), residual_rows=comb_resid_rows,
                       canonical_partial_sha256=comb_sha,
                       total_width_feasible_rows=39212,
                       extension_chunk_ids_sha256=sha256_text(''.join(f'{i}\n' for i in ext_ids)))
            assert saved == exp, ('extension_wall.json mismatch', saved, exp)
            print('VERIFY extension_wall.json matches recomputation')
        else:
            print('NOTE no search_extension/extension_wall.json present; extension recomputed only')
    else:
        print('NOTE no extension outputs in search_extension/; baseline wall only')

    for c in checks:
        print('CHECK', c)
    print('D3_Q5_L39_VERIFY_PASSED')
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    finally:
        shutil.rmtree(SCRATCH, ignore_errors=True)
