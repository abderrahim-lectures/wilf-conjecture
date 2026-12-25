#!/usr/bin/env python3
"""Negative controls: confirm the independent verifiers reject tampered rows
and tampered Farkas certificates, while accepting the untampered samples.
Exact integers/Fractions only."""
import gzip, json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(MY, '..', '..', '..'))
M7 = os.path.join(REPO, '.ultramath', 'smy1s4cae', 'm7')
CELL = os.path.join(M7, 'cells', 'q6_L42')
WORK = os.path.join(MY, 'work')
ROWS = os.path.join(CELL, 'sigs_q6_L42.txt')

def run(cmd):
    return subprocess.run(cmd, capture_output=True, text=True)

def allow_line_for_rec(rec, mode):
    a = list(rec['alpha']); p = list(rec['p'])
    t = [42] + a + p[1:] + [0,0,0,0,0,0,0,0,0,0]
    # indices: t[0]=42; t[1..5]=alpha; t[6..9]=p2..p5; t[10..]=...
    # fill aq at idx 13, m at 15, rho at 17
    t[13] = rec['aq']
    if mode != 'coarse':
        t[15] = rec['m']; t[17] = rec['rho']
    assert len(t) == 20
    return ' '.join(map(str, t)) + '\n'

def row_negative():
    with open(ROWS) as f:
        orig = [next(f) for _ in range(3)]
    # original passes
    p = os.path.join(WORK, 'neg_rows_ok.txt')
    open(p, 'w').writelines(orig)
    r = run([sys.executable, os.path.join(HERE, 'verify_rows_indep.py'), p, '6', '42'])
    assert r.returncode == 0 and 'bad=0' in r.stdout, r.stdout + r.stderr
    os.remove(p)
    variants = []
    for name, idx, delta in [('L', 0, 1), ('n', 10, 1), ('aq', 13, -1), ('m', 15, 1)]:
        parts = orig[0].split()
        parts[idx] = str(int(parts[idx]) + delta)
        variants.append((name, ' '.join(parts) + '\n'))
    parts = orig[0].split(); parts[17] = '-1'
    variants.append(('rho_neg', ' '.join(parts) + '\n'))
    for name, line in variants:
        p = os.path.join(WORK, 'neg_rows_bad.txt')
        open(p, 'w').write(line)
        r = run([sys.executable, os.path.join(HERE, 'verify_rows_indep.py'), p, '6', '42'])
        assert r.returncode == 1 and 'bad=1' in r.stdout, (name, r.stdout, r.stderr)
        os.remove(p)
    print(f'ROW_NEGATIVE_CONTROLS_PASSED bad_variants={len(variants)}')

def cert_negative(mode, certfile):
    with gzip.open(certfile, 'rt') as f:
        rec = json.loads(f.readline())
    # valid sample
    valid = rec
    tampered = []
    # B: negative z
    b = json.loads(json.dumps(rec))
    ent = b['zlabel'][0]
    ent[1] = -ent[1] if ent[1] != 0 else -1
    tampered.append(('neg_z', b))
    # C: zero certificate
    c = json.loads(json.dumps(rec))
    c['y'] = [[0, 1] for _ in range(len(rec['y']))]
    c['zlabel'] = []
    tampered.append(('zero', c))
    # D: duplicate label
    d = json.loads(json.dumps(rec))
    if d['zlabel']:
        d['zlabel'].append(json.loads(json.dumps(d['zlabel'][0])))
    else:
        d['y'][0] = [0, 1]
    tampered.append(('dup_label', d))
    # E: wrong key (aq+1)
    e = json.loads(json.dumps(rec))
    e['aq'] = rec['aq'] + 1
    tampered.append(('foreign_aq', e))
    allowp = os.path.join(WORK, f'neg_{mode}_allow.txt')
    open(allowp, 'w').write(allow_line_for_rec(rec, mode))
    ver = os.path.join(HERE, 'verify_certs_indep.py')
    # valid
    vp = os.path.join(WORK, f'neg_{mode}_ok.jsonl')
    open(vp, 'w').write(json.dumps(valid) + '\n')
    r = run([sys.executable, ver, mode, vp, allowp])
    assert r.returncode == 0 and 'bad=0 dup=0 foreign=0' in r.stdout, (mode, r.stdout, r.stderr)
    os.remove(vp)
    for name, trec in tampered:
        tp = os.path.join(WORK, f'neg_{mode}_{name}.jsonl')
        open(tp, 'w').write(json.dumps(trec) + '\n')
        r = run([sys.executable, ver, mode, tp, allowp])
        assert r.returncode != 0, (mode, name, r.stdout, r.stderr)
        assert ('bad=1' in r.stdout or 'dup=1' in r.stdout or 'foreign=1' in r.stdout), (mode, name, r.stdout)
        os.remove(tp)
    # also check m7's own verifier rejects zero certificate (single bad)
    if mode == 'coarse':
        z = tampered[1][1]
        zp = os.path.join(WORK, 'neg_m7_zero.jsonl.gz')
        with gzip.open(zp, 'wt') as f:
            f.write(json.dumps(z) + '\n')
        r = run([sys.executable, os.path.join(M7, 'scripts', 'verify_farkas.py'), zp])
        assert 'bad=1' in r.stdout or 'BAD' in r.stdout, r.stdout
        os.remove(zp)
    else:
        z = tampered[1][1]
        zp = os.path.join(WORK, 'neg_m7_q6_L42.jsonl.gz')  # tokens: neq, m7, q6, L42...
        with gzip.open(zp, 'wt') as f:
            f.write(json.dumps(z) + '\n')
        r = run([sys.executable, os.path.join(M7, 'scripts', 'verify_sharp_ours.py'), zp])
        assert r.returncode != 0 and 'bad=1' in r.stdout, (mode, r.stdout, r.stderr)
        os.remove(zp)
    print(f'CERT_NEGATIVE_CONTROLS_PASSED mode={mode} variants={len(tampered)}')
    os.remove(allowp)

def main():
    os.makedirs(WORK, exist_ok=True)
    row_negative()
    cert_negative('coarse', os.path.join(CELL, 'farkas_q6_L42.jsonl.gz'))
    cert_negative('sharp', os.path.join(CELL, 'sharp_farkas_q6_L42.jsonl.gz'))
    cert_negative('width', os.path.join(CELL, 'width_farkas_q6_L42.jsonl.gz'))
    print('NEGATIVE_CONTROLS_INDEP_PASSED')
    return 0

if __name__ == '__main__':
    sys.exit(main())
