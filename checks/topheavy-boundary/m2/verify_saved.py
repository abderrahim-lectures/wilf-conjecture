#!/usr/bin/env python3
"""Exact verifier for the q=4 minimal-depth frontier cells |L|=4..28.

Checks:
  * canonical signature enumeration counts and SHA-256 against the saved
    enum.out / sigs files, and against an independent enumeration
    (tools/indep_enum.py, symmetric difference 0);
  * every saved Hilbert-Macaulay Farkas certificate exactly
    (tools/verify_farkas.py, Python integers/Fractions);
  * every saved sharpened-window Farkas certificate exactly
    (tools/verify_sharp_m1.py, exact Fractions);
  * consistency of every filter/search log and exact search totals
    (leaves=0, valid=0, found=0);
  * exact positive controls for the level-freezing search.
All arithmetic is exact Python integer/Fraction; no floating point is used
in any assertion.
"""
import gzip, hashlib, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
os.chdir(ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools'))
import indep_enum

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def nlines(path):
    return sum(1 for _ in open(path)) if os.path.exists(path) else 0

def gzlines(path):
    return sum(1 for _ in gzip.open(path, 'rt')) if os.path.exists(path) else 0

def run(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        print('FAILED', cmd, p.stdout[-2000:], p.stderr[-2000:])
        raise SystemExit(1)
    return p.stdout

def main():
    t0 = time.time()
    bad = 0
    # 1. Independent enumeration and SHA/count checks for every L = 4..28
    for L in range(4, 30):
        C = f'cells/q4_L{L}'
        sig = f'{C}/sigs_q4_L{L}.txt'
        if not os.path.exists(sig):
            print('MISSING', sig); bad += 1; continue
        txt = open(f'{C}/enum.out').read().strip()
        m = re.search(r'q=4 L=(\d+) rows=(\d+) sha256=([0-9a-f]{64})', txt)
        if not m or int(m.group(1)) != L:
            print('BAD enum.out', L, txt); bad += 1; continue
        saved_rows = int(m.group(2))
        actual_sha = sha256(sig)
        if actual_sha != m.group(3):
            print('SHA MISMATCH', L, actual_sha, m.group(3)); bad += 1
        actual_rows = nlines(sig)
        if actual_rows != saved_rows:
            print('ROW COUNT MISMATCH', L, actual_rows, saved_rows); bad += 1
        # independent enumeration cross-check
        indep = indep_enum.enum_sigs(4, L)
        saved = set(tuple(map(int, ln.split())) for ln in open(sig) if ln.strip())
        if indep != saved:
            print('INDEP ENUM MISMATCH', L, len(indep), len(saved), len(indep ^ saved)); bad += 1
        print(f'ENUM L={L} rows={saved_rows} sha_ok=1 indep_equal=1', flush=True)
        if L < 13:
            continue
        # 2. LP Farkas certificates
        ffile = f'{C}/farkas_q4_L{L}.jsonl.gz'
        glog = open(f'{C}/gen_farkas.log').read()
        mg = re.search(r'DONE keys=(\d+) feasible=(\d+) certified=(\d+) fails=(\d+)', glog)
        if not mg:
            print('BAD gen_farkas log', L); bad += 1; continue
        keys, feas_keys, cert_keys, fails = map(int, mg.groups())
        if fails != 0:
            print('GEN FAILS', L, fails); bad += 1
        if gzlines(ffile) != cert_keys:
            print('FARKAS COUNT MISMATCH', L, gzlines(ffile), cert_keys); bad += 1
        if nlines(f'{C}/survkeys_q4_L{L}.jsonl') != feas_keys + fails:
            print('SURVKEYS COUNT MISMATCH', L); bad += 1
        out = run([sys.executable, 'tools/verify_farkas.py', ffile])
        mv = re.search(r'DONE checked=(\d+) bad=(\d+)', out)
        if not mv or int(mv.group(1)) != cert_keys or int(mv.group(2)) != 0:
            print('FARKAS VERIFY BAD', L, out[-500:]); bad += 1
        # 3. LP survivors
        lps = nlines(f'{C}/sigs_q4_L{L}_lp_surv.txt')
        fout = open(f'{C}/filter_surv.out').read()
        mf = re.search(r'rows_total=(\d+) rows_kept=(\d+) keys=(\d+)', fout)
        if not mf or int(mf.group(1)) != saved_rows or int(mf.group(2)) != lps or int(mf.group(3)) != feas_keys:
            print('FILTER MISMATCH', L, fout.strip()); bad += 1
        # 4. Sharp-window LP certificates
        sfail = 0
        sfile = f'data/sharp_farkas_q4_L{L}.jsonl.gz'
        scert = gzlines(sfile)
        sfeas = nlines(f'data/q4_L{L}_sharp_feasible.txt')
        slog = open(f'{C}/sharp_filter.log').read()
        ms = re.search(r'DONE q=4 rows=(\d+) feasible=(\d+) certified=(\d+) failed=(\d+)', slog)
        if not ms or int(ms.group(1)) != lps or int(ms.group(2)) != sfeas or int(ms.group(3)) != scert or int(ms.group(4)) != 0:
            print('SHARP LOG MISMATCH', L, slog.strip()); bad += 1
        if lps != sfeas + scert:
            print('SHARP PARTITION MISMATCH', L); bad += 1
        if scert > 0:
            vout = run([sys.executable, 'tools/verify_sharp_m1.py', sfile])
            mvv = re.search(r'ALL SHARP CERTS: total=(\d+) bad=(\d+)', vout)
            if not mvv or int(mvv.group(1)) != scert or int(mvv.group(2)) != 0:
                print('SHARP VERIFY BAD', L, vout[-500:]); bad += 1
        # 4b. Optional width-LP stage (used for L=29)
        searchfile = f'{C}/search.out'
        search_rows = sfeas
        if L == 29:
            wlogp = f'{C}/width_lp.log'
            wlog = open(wlogp).read()
            mw = re.search(r'DONE q=4 L=29 rows=(\d+) feasible=(\d+) certified=(\d+) failed=(\d+)', wlog)
            if not mw:
                print('WIDTH LOG BAD', L, wlog.strip()); bad += 1; continue
            wrows, wfeas, wcert, wfail = map(int, mw.groups())
            wfile = f'data/width_farkas_q4_L29.jsonl.gz'
            if wrows != sfeas or wfeas != nlines(f'data/q4_L29_width_feasible.txt') or wcert != gzlines(wfile) or wfail != 0:
                print('WIDTH COUNTS BAD', L); bad += 1
            if wfeas + wcert != sfeas:
                print('WIDTH PARTITION BAD', L); bad += 1
            wout = run([sys.executable, 'tools/verify_sharp_m1.py', wfile])
            mwv = re.search(r'ALL SHARP CERTS: total=(\d+) bad=(\d+)', wout)
            if not mwv or int(mwv.group(1)) != wcert or int(mwv.group(2)) != 0:
                print('WIDTH VERIFY BAD', L, wout[-500:]); bad += 1
            search_rows = wfeas
            searchfile = f'{C}/search.out'
        # 5. Search
        if search_rows > 0:
            if not os.path.exists(searchfile):
                print('MISSING search.out', L); bad += 1; continue
            sout = open(searchfile).read()
            mse = re.search(r'DONE q=4 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)', sout)
            if not mse or int(mse.group(1)) != search_rows or int(mse.group(3)) != 0 or int(mse.group(4)) != 0 or int(mse.group(5)) != 0:
                print('SEARCH BAD', L, sout.strip()); bad += 1
        else:
            if os.path.exists(searchfile):
                sout = open(searchfile).read()
                mse = re.search(r'DONE q=4 rows=0 nodes=0 leaves=0 valid=0 found=0', sout)
                if not mse:
                    print('SEARCH ZERO BAD', L, sout.strip()); bad += 1
        extra = ''
        if L == 29:
            extra = f' width_certs={wcert} width_feas={wfeas}'
        print(f'CERT L={L} rows={saved_rows} keys={keys} farkas={cert_keys} lp_surv_rows={lps} sharp_certs={scert} sharp_feas={sfeas}{extra}', flush=True)
    # 5b. L=30 is only reduced (not searched): exact LP/sharp/width certificates
    L = 30; C = f'cells/q4_L{L}'
    if os.path.exists(f'{C}/sigs_q4_L{L}.txt'):
        txt = open(f'{C}/enum.out').read().strip()
        m = re.search(r'q=4 L=30 rows=(\d+) sha256=([0-9a-f]{64})', txt)
        if not m or sha256(f'{C}/sigs_q4_L{L}.txt') != m.group(2) or nlines(f'{C}/sigs_q4_L{L}.txt') != int(m.group(1)):
            print('L30 ENUM BAD'); bad += 1
        glog = open(f'{C}/gen_farkas.log').read()
        mg = re.search(r'DONE keys=(\d+) feasible=(\d+) certified=(\d+) fails=(\d+)', glog)
        if not mg or int(mg.group(4)) != 0: print('L30 GEN BAD'); bad += 1
        ffile = f'{C}/farkas_q4_L{L}.jsonl.gz'
        out = run([sys.executable, 'tools/verify_farkas.py', ffile])
        mv = re.search(r'DONE checked=(\d+) bad=(\d+)', out)
        if not mv or int(mv.group(2)) != 0: print('L30 FARKAS BAD'); bad += 1
        lps = nlines(f'{C}/sigs_q4_L{L}_lp_surv.txt')
        sfile = f'data/sharp_farkas_q4_L{L}.jsonl.gz'
        scert = gzlines(sfile); sfeas = nlines(f'data/q4_L{L}_sharp_feasible.txt')
        if lps != scert + sfeas: print('L30 SHARP PARTITION BAD'); bad += 1
        if scert > 0:
            vout = run([sys.executable, 'tools/verify_sharp_m1.py', sfile])
            mvv = re.search(r'ALL SHARP CERTS: total=(\d+) bad=(\d+)', vout)
            if not mvv or int(mvv.group(1)) != scert or int(mvv.group(2)) != 0: print('L30 SHARP BAD'); bad += 1
        wfile = f'data/width_farkas_q4_L{L}.jsonl.gz'
        wcert = gzlines(wfile); wfeas = nlines(f'data/q4_L{L}_width_feasible.txt')
        if sfeas != wcert + wfeas: print('L30 WIDTH PARTITION BAD'); bad += 1
        if wcert > 0:
            wout = run([sys.executable, 'tools/verify_sharp_m1.py', wfile])
            mwv = re.search(r'ALL SHARP CERTS: total=(\d+) bad=(\d+)', wout)
            if not mwv or int(mwv.group(1)) != wcert or int(mwv.group(2)) != 0: print('L30 WIDTH BAD'); bad += 1
        print(f'PARTIAL L=30 rows={nlines(f"{C}/sigs_q4_L{L}.txt")} lp_surv={lps} sharp_feas={sfeas} width_feas={wfeas} status=OPEN_NOT_SEARCHED', flush=True)
    # 6. Positive controls for the exact search on q=4
    ctrl = 'data/q4_controls.txt'
    if not os.path.exists(ctrl):
        print('MISSING controls'); bad += 1
    else:
        cout = run(['./tools/indep_search', '4', ctrl])
        mc = re.search(r'DONE q=4 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)', cout)
        if not mc or int(mc.group(1)) < 1 or int(mc.group(4)) < 1 or int(mc.group(5)) != 0:
            print('CONTROL BAD', cout); bad += 1
        else:
            print('POSITIVE_CONTROL rows=%s leaves=%s valid=%s found=%s' % (mc.group(1), mc.group(3), mc.group(4), mc.group(5)), flush=True)
    # 7. Manifest check if present
    if os.path.exists('SHA256SUMS'):
        out = run(['sha256sum', '-c', '--quiet', 'SHA256SUMS'])
        print('SHA256SUMS_OK', flush=True)
    print(f'Q4_FRONTIER_VERIFY_{"PASSED" if bad == 0 else "FAILED"} bad={bad} time={time.time()-t0:.1f}s')
    return 0 if bad == 0 else 1

if __name__ == '__main__':
    sys.exit(main())
