#!/usr/bin/env python3
"""Single exact verifier / audit orchestrator for cell (q,|L|)=(5,38).
All mathematical certificate checks use exact integer/Fraction arithmetic
(delegated to verify_farkas.py, verify_sharp.py, audit_keys and
audit_q5_L38.py); this script orchestrates them, checks exact expected
counts/hashes, runs the positive controls and a live 50-row search_v7 control.

Usage: python3 scripts/verify_all.py [--no-controls] [--no-enum]
  --no-controls  skip the unpruned-vs-pruned positive controls
  --no-enum      skip the full C++/Python enumeration recomputation controls
"""
import hashlib, os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
REPO = os.path.abspath(os.path.join(ROOT, '..', '..', '..'))
SCR = os.path.join(ROOT, 'scripts')
CELL = os.path.join(ROOT, 'cells', 'q5_L38')
SCH = os.path.join(CELL, 'sharp_chunks')
LOGS = os.path.join(ROOT, 'logs')
os.makedirs(LOGS, exist_ok=True)

EXP_L38_SHA = '47fdf4772d3af4123d35e6c2b594cc1743ed12f5046d54b005cc2e6f841053ce'
EXP_L37_SHA = '6137969dc6912c3242bef9f3c6434403714b24ebb8a8e63b2b497885da823a50'
EXP_L36_SHA = 'd7f143e7d51c64a4d3aef89eb220e0c92cce828b1cac4ba95fefdde082859d39'
EXP_L35_SHA = '03fa5912704a248240c5a9aa29c6dcf253414f55affaf31d1e7accfbb3e63400'
EXP_L25_SHA = '0c8644ef81348359e664f95a457877458d6c71713b515c58b5b303fbced79f7e'

def run(cmd, logpath=None, env_extra=None):
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    p = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    if logpath:
        with open(logpath, 'w') as f:
            f.write(p.stdout)
    if p.returncode != 0:
        print(p.stdout[-5000:])
        raise RuntimeError(f'command failed ({p.returncode}): {cmd}')
    return p.stdout

def check_contains(text, needle, what):
    if needle not in text:
        print(text[-5000:])
        raise AssertionError(f'{what}: missing {needle!r}')

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def main():
    nochk = '--no-controls' in sys.argv
    noenum = '--no-enum' in sys.argv
    scratch = os.path.join(ROOT, '.scratch')
    os.makedirs(scratch, exist_ok=True)

    if not noenum:
        # 1. Recompute enumerations from our C++ source and compare SHAs
        out = run(['bash', '-c', f'{SCR}/enum_q5_fast 5 38 | sha256sum'])
        assert out.split()[0] == EXP_L38_SHA, out
        print('VERIFY enum L=38 recomputed sha256=' + EXP_L38_SHA)
        for L, exp in ((37, EXP_L37_SHA), (36, EXP_L36_SHA), (35, EXP_L35_SHA)):
            out = run(['bash', '-c', f'{SCR}/enum_q5_fast 5 {L} | sha256sum'])
            assert out.split()[0] == exp, (L, out)
            print(f'VERIFY enum L={L} reproduces accepted sha256={exp}')
        # C++ vs reference Python enumerator on L=25 (byte identical)
        pyref = os.path.join(REPO, '.ultramath', 'smxxp4gfx', 'm1', 'scripts',
                             'enum_signatures.py')
        if os.path.exists(pyref):
            tmpd = tempfile.mkdtemp(dir=scratch)
            try:
                t1 = os.path.join(tmpd, 'py25.txt'); t2 = os.path.join(tmpd, 'cpp25.txt')
                out = run(['python3', pyref, '5', '25', t1])
                check_contains(out, f'rows=107330 sha256={EXP_L25_SHA}', 'python enum L=25')
                run([f'{SCR}/enum_q5_fast', '5', '25', t2])
                h1 = sha256(t1); h2 = sha256(t2)
                assert h1 == h2 == EXP_L25_SHA, (h1, h2)
                print('VERIFY enum L=25 C++ and Python reference byte-identical sha256=' + EXP_L25_SHA)
            finally:
                shutil.rmtree(tmpd, ignore_errors=True)
        else:
            print('WARN reference enum_signatures.py absent; skipping L=25 cross-check')

    # 2. Independent exact LP Farkas verifier
    out = run(['python3', f'{SCR}/verify_farkas.py',
               f'{CELL}/farkas_q5_L38.jsonl.gz'],
              logpath=os.path.join(LOGS, 'verify_farkas_rerun.out'))
    check_contains(out, 'DONE checked=164475 bad=0', 'verify_farkas')
    print('VERIFY LP Farkas certificates checked=164475 bad=0')

    # 3. Independent exact sharpened-window / width verifier
    tmpd = tempfile.mkdtemp(dir=scratch)
    try:
        files = []
        for c in range(8):
            tag = f'{c:02d}'
            src = os.path.join(SCH, f'q5_L38_c{tag}_sharp_farkas.jsonl.gz')
            dst = os.path.join(tmpd, f'sharp_farkas_q5_L38_c{tag}.jsonl.gz')
            os.symlink(src, dst)
            files.append(dst)
        files.append(os.path.join(CELL, 'width_farkas_q5_L38.jsonl.gz'))
        out = run(['python3', f'{SCR}/verify_sharp.py'] + files,
                  logpath=os.path.join(LOGS, 'verify_sharp_rerun.out'))
        exp = {'sharp_farkas_q5_L38_c00.jsonl.gz': 2955,
               'sharp_farkas_q5_L38_c01.jsonl.gz': 4053,
               'sharp_farkas_q5_L38_c02.jsonl.gz': 1872,
               'sharp_farkas_q5_L38_c03.jsonl.gz': 2306,
               'sharp_farkas_q5_L38_c04.jsonl.gz': 3595,
               'sharp_farkas_q5_L38_c05.jsonl.gz': 1619,
               'sharp_farkas_q5_L38_c06.jsonl.gz': 1552,
               'sharp_farkas_q5_L38_c07.jsonl.gz': 999,
               'width_farkas_q5_L38.jsonl.gz': 9433}
        for name, n in exp.items():
            check_contains(out, f'{name}: certs={n} bad=0', f'verify_sharp {name}')
        check_contains(out, 'ALL SHARP CERTS: total=28384 bad=0', 'verify_sharp total')
        print('VERIFY sharp certificates checked=18951 bad=0')
        print('VERIFY width certificates checked=9433 bad=0')
    finally:
        shutil.rmtree(tmpd, ignore_errors=True)

    # 4. Partition / SHA / search audit
    out = run(['python3', f'{SCR}/audit_q5_L38.py'],
              logpath=os.path.join(LOGS, 'audit_q5_L38_rerun.out'))
    check_contains(out, 'Q5_L38_AUDIT_PASSED', 'audit')
    for line in out.strip().splitlines():
        if line.startswith('AUDIT ') or line.startswith('Q5_L38_AUDIT_PASSED'):
            print(line)
    print('VERIFY audit_q5_L38 PASSED')

    # 5. Positive controls: search_v7 vs unpruned on 1,109 + 2,000 + 2,000 rows
    if not nochk:
        controls = [
            (5, 'positive_rows.txt',
             os.path.abspath(os.path.join(REPO, '.ultramath', 'smxy17cya', 'm1',
                  'cells', 'positive_rows.txt')),
             'pos_orig_verify.out', 'pos_v7_verify.out',
             (44775, 11774, 3771, 0), (47360, 11774, 3771, 0)),
            (5, 'positive_random.txt',
             os.path.abspath(os.path.join(REPO, '.ultramath', 'smxy17cya', 'm1',
                  'cells', 'positive_random.txt')),
             'posrand_orig_verify.out', 'posrand_v7_verify.out',
             (6037327, 69648, 17493, 0), (6323910, 69648, 17493, 0)),
            (6, 'positive_random_q6.txt',
             os.path.abspath(os.path.join(REPO, '.ultramath', 'smxy17cya', 'm1',
                  'cells', 'positive_random_q6.txt')),
             'posrand_q6_orig_verify.out', 'posrand_q6_v7_verify.out',
             (16953367, 104653, 19610, 0), (18039055, 104653, 19610, 0)),
        ]
        done_re = re.compile(r'^DONE q=\d+ rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)', re.M)
        for q, name, path, lo, lv, v7exp, unp_exp in controls:
            if not os.path.exists(path):
                raise RuntimeError('missing control file ' + path)
            out_u = run([f'{SCR}/unpruned_search', str(q), path],
                        logpath=os.path.join(LOGS, lo), env_extra={'OMP_NUM_THREADS': '1'})
            out_v = run([f'{SCR}/search_v7', str(q), path],
                        logpath=os.path.join(LOGS, lv), env_extra={'OMP_NUM_THREADS': '1'})
            mu = done_re.search(out_u); mv = done_re.search(out_v)
            assert mu and mv, (name, out_u[-500:], out_v[-500:])
            tu = tuple(int(mu.group(j)) for j in range(2, 6))
            tv = tuple(int(mv.group(j)) for j in range(2, 6))
            assert tu == unp_exp, (name, 'unpruned', tu, unp_exp)
            assert tv == v7exp, (name, 'v7', tv, v7exp)
            outc = run(['python3', f'{SCR}/check_positive.py',
                        os.path.join(LOGS, lo), os.path.join(LOGS, lv)])
            check_contains(outc, 'CHECK_POSITIVE_PASSED', f'control {name}')
            print(f'VERIFY positive control {name}: PASSED v7={tv} unpruned={tu}')

        # Actual L=38 first-50 width-feasible rows: live v7 rerun matches saved
        samp = os.path.join(CELL, 'sample_q5_L38_50.txt')
        out_v = run([f'{SCR}/search_v7', '5', samp],
                    logpath=os.path.join(LOGS, 'sample_q5_L38_50_v7_verify.out'),
                    env_extra={'OMP_NUM_THREADS': '1'})
        mv = re.search(r'^DONE q=5 rows=50 nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)', out_v, re.M)
        assert mv, out_v[-500:]
        tv = tuple(int(mv.group(j)) for j in range(1, 5))
        assert tv == (58871, 0, 0, 0), tv
        print(f'VERIFY actual L=38 50-row sample v7 rerun={tv}')

    print('D5_Q5_L38_VERIFY_PASSED')
    return 0

if __name__ == '__main__':
    sys.exit(main())
