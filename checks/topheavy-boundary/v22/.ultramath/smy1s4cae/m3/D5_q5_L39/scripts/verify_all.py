#!/usr/bin/env python3
"""Single exact verifier / audit orchestrator for cell (q,|L|)=(5,39).
All mathematical certificate checks use exact integer/Fraction arithmetic
(delegated to verify_farkas.py, verify_sharp.py, audit_keys and
audit_q5_L39.py); this script orchestrates them, checks exact expected
counts/hashes, runs the positive controls and a live 50-row search_v7 control.

Usage: python3 scripts/verify_all.py [--no-controls] [--no-enum]
  --no-controls  skip the unpruned-vs-pruned positive controls
  --no-enum      skip the full C++/Python enumeration recomputation controls
"""
import hashlib, os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
REPO = os.path.abspath(os.path.join(ROOT, '..', '..', '..', '..'))
SCR = os.path.join(ROOT, 'scripts')
CELL = os.path.join(ROOT, 'cells', 'q5_L39')
SCH = os.path.join(CELL, 'sharp_chunks')
LOGS = os.path.join(ROOT, 'logs')
os.makedirs(LOGS, exist_ok=True)

EXP_L39_SHA = '7734698c0db893452f20e4cffe2eb43e98af8c3be47f1fcb8931412c818bee75'
EXP_L38_SHA = '47fdf4772d3af4123d35e6c2b594cc1743ed12f5046d54b005cc2e6f841053ce'
EXP_L37_SHA = '6137969dc6912c3242bef9f3c6434403714b24ebb8a8e63b2b497885da823a50'
EXP_L36_SHA = 'd7f143e7d51c64a4d3aef89eb220e0c92cce828b1cac4ba95fefdde082859d39'
EXP_L35_SHA = '03fa5912704a248240c5a9aa29c6dcf253414f55affaf31d1e7accfbb3e63400'
EXP_L25_SHA = '0c8644ef81348359e664f95a457877458d6c71713b515c58b5b303fbced79f7e'

# Accepted inherited source SHA-256 pins (byte-identical to accepted
# research/topheavy-beyond-9/D5_q5_L38/scripts copies; see PROVENANCE.txt).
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

    # 0. Inherited source pins
    for fn, exp in SRC_PINS.items():
        h = sha256(os.path.join(SCR, fn))
        assert h == exp, (fn, h, exp)
    print('VERIFY inherited source pins: 13 files byte-identical')

    if not noenum:
        # 1. Recompute enumerations from our C++ source and compare SHAs
        out = run(['bash', '-c', f'{SCR}/enum_q5_fast 5 39 | sha256sum'])
        assert out.split()[0] == EXP_L39_SHA, out
        print('VERIFY enum L=39 recomputed sha256=' + EXP_L39_SHA)
        for L, exp in ((38, EXP_L38_SHA), (37, EXP_L37_SHA), (36, EXP_L36_SHA), (35, EXP_L35_SHA)):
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
               f'{CELL}/farkas_q5_L39.jsonl.gz'],
              logpath=os.path.join(LOGS, 'verify_farkas_rerun.out'))
    check_contains(out, 'DONE checked=205271 bad=0', 'verify_farkas')
    print('VERIFY LP Farkas certificates checked=205271 bad=0')

    # 3. Independent exact sharpened-window / width verifier
    tmpd = tempfile.mkdtemp(dir=scratch)
    try:
        files = []
        for c in range(8):
            tag = f'{c:02d}'
            src = os.path.join(SCH, f'q5_L39_c{tag}_sharp_farkas.jsonl.gz')
            dst = os.path.join(tmpd, f'sharp_farkas_q5_L39_c{tag}.jsonl.gz')
            os.symlink(src, dst)
            files.append(dst)
        files.append(os.path.join(CELL, 'width_farkas_q5_L39.jsonl.gz'))
        out = run(['python3', f'{SCR}/verify_sharp.py'] + files,
                  logpath=os.path.join(LOGS, 'verify_sharp_rerun.out'))
        exp = {'sharp_farkas_q5_L39_c00.jsonl.gz': 3725,
               'sharp_farkas_q5_L39_c01.jsonl.gz': 4947,
               'sharp_farkas_q5_L39_c02.jsonl.gz': 2293,
               'sharp_farkas_q5_L39_c03.jsonl.gz': 3521,
               'sharp_farkas_q5_L39_c04.jsonl.gz': 4204,
               'sharp_farkas_q5_L39_c05.jsonl.gz': 1577,
               'sharp_farkas_q5_L39_c06.jsonl.gz': 1948,
               'sharp_farkas_q5_L39_c07.jsonl.gz': 1023,
               'width_farkas_q5_L39.jsonl.gz': 8812}
        for name, n in exp.items():
            check_contains(out, f'{name}: certs={n} bad=0', f'verify_sharp {name}')
        check_contains(out, 'ALL SHARP CERTS: total=32050 bad=0', 'verify_sharp total')
        print('VERIFY sharp certificates checked=23238 bad=0')
        print('VERIFY width certificates checked=8812 bad=0')
    finally:
        shutil.rmtree(tmpd, ignore_errors=True)

    # 4. Partition / SHA / search audit
    out = run(['python3', f'{SCR}/audit_q5_L39.py'],
              logpath=os.path.join(LOGS, 'audit_q5_L39_rerun.out'))
    check_contains(out, 'Q5_L39_AUDIT_PASSED', 'audit')
    for line in out.strip().splitlines():
        if line.startswith('AUDIT ') or line.startswith('Q5_L39_AUDIT_PASSED'):
            print(line)
    print('VERIFY audit_q5_L39 PASSED')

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

        # Actual L=39 first-50 width-feasible rows: live v7 rerun matches saved
        samp = os.path.join(CELL, 'sample_q5_L39_50.txt')
        out_v = run([f'{SCR}/search_v7', '5', samp],
                    logpath=os.path.join(LOGS, 'sample_q5_L39_50_v7_verify.out'),
                    env_extra={'OMP_NUM_THREADS': '1'})
        mv = re.search(r'^DONE q=5 rows=50 nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)', out_v, re.M)
        assert mv, out_v[-500:]
        tv = tuple(int(mv.group(j)) for j in range(1, 5))
        assert tv == (60685, 0, 0, 0), tv
        print(f'VERIFY actual L=39 50-row sample v7 rerun={tv}')

    print('D5_Q5_L39_VERIFY_PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())
