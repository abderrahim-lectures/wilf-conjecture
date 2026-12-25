#!/usr/bin/env python3
"""Merge the 16 deterministic key-shard outputs of gen_farkas.py for cell
(q,|L|)=(5,39) into the canonical package files.

Outputs:
  cells/q5_L39/farkas_q5_L39.jsonl.gz   (deterministic gzip, mtime=0)
  cells/q5_L39/survkeys_q5_L39.jsonl
Exact integer/SHA operations only; no floating point.
"""
import gzip, hashlib, json, os, re, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
CELL = os.path.join(ROOT, 'cells', 'q5_L39')
NSH = 16


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def main():
    cert_lines = []
    surv_lines = []
    n_keys = 0
    for s in range(NSH):
        cpath = os.path.join(CELL, f'farkas_q5_L39_s{s}.jsonl.gz')
        spath = os.path.join(CELL, f'survkeys_q5_L39_s{s}.jsonl')
        log = os.path.join(CELL, f'gen_farkas_s{s}.log')
        st = os.path.join(CELL, f'gen_farkas_s{s}.status')
        assert open(st).read().strip() == '0', (s, 'status')
        logtxt = open(log).read()
        assert 'fails=0' in logtxt and 'DONE keys=' in logtxt, (s, logtxt[-300:])
        with gzip.open(cpath, 'rt') as f:
            lines = [l for l in f if l.strip()]
        cert_lines.extend(lines)
        slines = [l for l in open(spath) if l.strip()]
        for l in slines:
            r = json.loads(l)
            assert 'fail' not in r, (s, 'generator failed key', r)
        surv_lines.extend(slines)
        m = re.search(r'DONE keys=(\d+) feasible=(\d+) certified=(\d+) fails=(\d+)', logtxt)
        assert m and int(m.group(2)) == len(slines) and int(m.group(3)) == len(lines), (s, m.group(0), len(slines), len(lines))
        n_keys += int(m.group(1))

    out_cert = os.path.join(CELL, 'farkas_q5_L39.jsonl.gz')
    with open(out_cert, 'wb') as raw:
        with gzip.GzipFile(fileobj=raw, mode='wb', mtime=0) as gz:
            for l in cert_lines:
                gz.write((l if l.endswith('\n') else l + '\n').encode())
    out_surv = os.path.join(CELL, 'survkeys_q5_L39.jsonl')
    with open(out_surv, 'w') as f:
        f.writelines(surv_lines)
    print(f'keys={n_keys} certified={len(cert_lines)} feasible_keys={len(surv_lines)}')
    print(f'farkas_gz_sha256={sha256(out_cert)}')
    print(f'survkeys_sha256={sha256(out_surv)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
