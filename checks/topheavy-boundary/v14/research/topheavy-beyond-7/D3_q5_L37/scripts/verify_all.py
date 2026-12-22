#!/usr/bin/env python3
"""Single exact verifier / audit orchestrator for the exclusion of cell
(q,|L|)=(5,37).  All mathematical certificate checks are integer/Fraction
computations (delegated to verify_farkas.py, verify_sharp.py, audit_q5_L37.py);
this script only orchestrates them, checks exact expected counts/hashes, and
runs the positive controls.

Usage: python3 scripts/verify_all.py [--deep-unpruned] [--no-controls]
  --deep-unpruned  also recompute the 50-row unpruned actual-L=37 control
                   (saved run took ~46 min wall / 5,880,635,314 nodes)
  --no-controls    skip the unpruned-vs-pruned positive controls
"""
import hashlib, os, re, subprocess, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
SCR = os.path.join(ROOT, 'scripts')
CELL = os.path.join(ROOT, 'cells', 'q5_L37')
LOGS = os.path.join(ROOT, 'logs')
os.makedirs(LOGS, exist_ok=True)

EXP_ENUM_SHA = '6137969dc6912c3242bef9f3c6434403714b24ebb8a8e63b2b497885da823a50'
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
        print(p.stdout)
        raise RuntimeError(f'command failed ({p.returncode}): {cmd}')
    return p.stdout


def check_contains(text, needle, what):
    if needle not in text:
        print(text[-3000:])
        raise AssertionError(f'{what}: missing {needle!r}')


def main():
    deep_unpruned = '--deep-unpruned' in sys.argv
    nochk = '--no-controls' in sys.argv

    # 1. Recompute full enumeration from our C++ source (stream to sha256sum)
    out = run(['bash', '-c', f'{SCR}/enum_q5_fast 5 37 | sha256sum'])
    assert out.split()[0] == EXP_ENUM_SHA, out
    print('VERIFY enum L=37 recomputed sha256=' + EXP_ENUM_SHA)
    out = run(['bash', '-c', f'{SCR}/enum_q5_fast 5 36 | sha256sum'])
    assert out.split()[0] == EXP_L36_SHA, out
    print('VERIFY enum L=36 reproduces accepted file sha256=' + EXP_L36_SHA)
    out = run(['bash', '-c', f'{SCR}/enum_q5_fast 5 35 | sha256sum'])
    assert out.split()[0] == EXP_L35_SHA, out
    print('VERIFY enum L=35 reproduces accepted production file sha256=' + EXP_L35_SHA)
    # C++ vs reference Python enumerator on L=25 (byte identical)
    pyref = os.path.abspath(os.path.join(ROOT, '..', '..', '..', '.ultramath',
                                         'smxxp4gfx', 'm1', 'scripts', 'enum_signatures.py'))
    if os.path.exists(pyref):
        tmp1 = os.path.join(LOGS, '_enum_l25_py.tmp')
        tmp2 = os.path.join(LOGS, '_enum_l25_cpp.tmp')
        try:
            out = run(['python3', pyref, '5', '25', tmp1])
            check_contains(out, f'rows=107330 sha256={EXP_L25_SHA}', 'python enum L=25')
            run([f'{SCR}/enum_q5_fast', '5', '25', tmp2])
            h1 = hashlib.sha256(open(tmp1, 'rb').read()).hexdigest()
            h2 = hashlib.sha256(open(tmp2, 'rb').read()).hexdigest()
            assert h1 == h2 == EXP_L25_SHA, (h1, h2)
            print('VERIFY enum L=25 C++ and Python reference byte-identical sha256=' + EXP_L25_SHA)
        finally:
            for p in (tmp1, tmp2):
                if os.path.exists(p):
                    os.remove(p)
    else:
        print('WARN reference enum_signatures.py absent; skipping L=25 cross-check')

    # 2. Independent exact Farkas verifier for all 130,963 LP certificates
    out = run(['python3', f'{SCR}/verify_farkas.py',
               f'{CELL}/farkas_q5_L37.jsonl.gz'],
              logpath=os.path.join(LOGS, 'verify_farkas_rerun.out'))
    check_contains(out, 'DONE checked=130963 bad=0', 'verify_farkas')
    print('VERIFY LP Farkas certificates checked=130963 bad=0')

    # 3. Independent exact sharpened-window/width verifier
    out = run(['python3', f'{SCR}/verify_sharp.py',
               f'{CELL}/sharp_farkas_q5_L37.jsonl.gz'],
              logpath=os.path.join(LOGS, 'verify_sharp_rerun.out'))
    check_contains(out, 'certs=14893 bad=0', 'verify_sharp sharp')
    print('VERIFY sharp certificates checked=14893 bad=0')
    out = run(['python3', f'{SCR}/verify_sharp.py',
               f'{CELL}/width_farkas_q5_L37.jsonl.gz'],
              logpath=os.path.join(LOGS, 'verify_width_rerun.out'))
    check_contains(out, 'certs=5389 bad=0', 'verify_sharp width')
    print('VERIFY width certificates checked=5389 bad=0')

    # 4. Partition / SHA / search-total audit
    out = run(['python3', f'{SCR}/audit_q5_L37.py'],
              logpath=os.path.join(LOGS, 'audit_q5_L37_rerun.out'))
    check_contains(out, 'Q5_L37_AUDIT_PASSED', 'audit')
    for line in out.strip().splitlines():
        if line.startswith('AUDIT '):
            print(line)
    print('VERIFY audit_q5_L37 PASSED')

    # 5. Positive controls: search_v7 vs unpruned on 1,109 + 2,000 + 2,000 rows
    if not nochk:
        controls = [
            (5, 'positive_rows.txt',
             os.path.abspath(os.path.join(ROOT, '..', '..', '..', '.ultramath',
                  'smxy17cya', 'm1', 'cells', 'positive_rows.txt')),
             'pos_orig_verify.out', 'pos_v7_verify.out',
             (44775, 11774, 3771, 0), (47360, 11774, 3771, 0)),
            (5, 'positive_random.txt',
             os.path.abspath(os.path.join(ROOT, '..', '..', '..', '.ultramath',
                  'smxy17cya', 'm1', 'cells', 'positive_random.txt')),
             'posrand_orig_verify.out', 'posrand_v7_verify.out',
             (6037327, 69648, 17493, 0), (6323910, 69648, 17493, 0)),
            (6, 'positive_random_q6.txt',
             os.path.abspath(os.path.join(ROOT, '..', '..', '..', '.ultramath',
                  'smxy17cya', 'm1', 'cells', 'positive_random_q6.txt')),
             'posrand_q6_orig_verify.out', 'posrand_q6_v7_verify.out',
             (16953367, 104653, 19610, 0), (18039055, 104653, 19610, 0)),
        ]
        for q, name, path, lo, lv, v7exp, unp_exp in controls:
            if not os.path.exists(path):
                raise RuntimeError('missing control file ' + path)
            out_u = run([f'{SCR}/unpruned_search', str(q), path],
                        logpath=os.path.join(LOGS, lo), env_extra={'OMP_NUM_THREADS': '1'})
            out_v = run([f'{SCR}/search_v7', str(q), path],
                        logpath=os.path.join(LOGS, lv), env_extra={'OMP_NUM_THREADS': '1'})
            done_re = re.compile(r'^DONE q=\d+ rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)', re.M)
            mu = done_re.search(out_u); mv = done_re.search(out_v)
            assert mu and mv, (name, out_u[-500:], out_v[-500:])
            tu = tuple(int(mu.group(j)) for j in range(2, 6))
            tv = tuple(int(mv.group(j)) for j in range(2, 6))
            assert tu == unp_exp, (name, 'unpruned', tu, unp_exp)
            assert tv == v7exp, (name, 'v7', tv, v7exp)
            outc = run(['python3', f'{SCR}/check_positive.py',
                        os.path.join(LOGS, lo), os.path.join(LOGS, lv)])
            check_contains(outc, 'CHECK_POSITIVE_PASSED', f'control {name}')
            print(f'VERIFY positive control {name}: PASSED v7={tv}')

        # Actual L=37 50-row sample control (saved unpruned run: 5,880,635,314 nodes,
        # leaves=valid=found=0; v7 rerun checked live).
        samp = os.path.join(CELL, 'sample_l37_50.txt')
        out_v = run([f'{SCR}/search_v7', '5', samp],
                    logpath=os.path.join(LOGS, 'sample_l37_50_v7_verify.out'),
                    env_extra={'OMP_NUM_THREADS': '1'})
        mv = re.search(r'^DONE q=5 rows=50 nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)', out_v, re.M)
        assert mv, out_v[-500:]
        tv = tuple(int(mv.group(j)) for j in range(1, 5))
        assert tv == (43944, 0, 0, 0), tv
        saved_u = open(os.path.join(LOGS, 'sample_l37_50_orig.out')).read()
        mu = re.search(r'^DONE q=5 rows=50 nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)', saved_u, re.M)
        assert mu, saved_u[-500:]
        tu = tuple(int(mu.group(j)) for j in range(1, 5))
        assert tu == (5880635314, 0, 0, 0), tu
        print(f'VERIFY actual L=37 50-row sample: v7={tv} saved_unpruned={tu}')
        if deep_unpruned:
            out_u = run([f'{SCR}/unpruned_search', '5', samp],
                        logpath=os.path.join(LOGS, 'sample_l37_50_orig_verify.out'),
                        env_extra={'OMP_NUM_THREADS': '1'})
            mu = re.search(r'^DONE q=5 rows=50 nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)', out_u, re.M)
            assert mu
            tu2 = tuple(int(mu.group(j)) for j in range(1, 5))
            assert tu2 == tu, (tu2, tu)
            print(f'VERIFY actual L=37 50-row unpruned rerun: {tu2}')

    print('D3_Q5_L37_VERIFY_PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())
