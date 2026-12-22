import sys, os, json, gzip, time
from multiprocessing import Pool
from fractions import Fraction as F
from q10_core import verify_record, Phi, Bfun, Q, all_profiles, cell_list

def work_line(line):
    if not line.strip(): return None
    rec = json.loads(line)
    lbphi, lbB, key = verify_record(rec)
    return (key, lbphi, lbB, sum(key[0]))

def main():
    files = sys.argv[1:]
    ncpu = 4
    t0 = time.time(); seen = {}; nlp = 0
    minphi = None; minB = None; per = {}
    def gen_lines():
        for fn in files:
            op = gzip.open if fn.endswith('.gz') else open
            with op(fn, 'rt') as f:
                for line in f: yield line
    with Pool(ncpu) as pool:
        for res in pool.imap_unordered(work_line, gen_lines(), chunksize=20):
            if res is None: continue
            key, lbphi, lbB, n = res
            if key in seen: raise AssertionError(('duplicate case', key))
            seen[key] = lbB; nlp += 1
            if minphi is None or lbphi < minphi[0]: minphi = (lbphi, key)
            if minB is None or lbB < minB[0]: minB = (lbB, key)
            if n not in per or lbB < per[n][0]: per[n] = (lbB, key)
            if nlp % 5000 == 0:
                print(nlp, 'elapsed', round(time.time()-t0,1), 'minB', minB[0], flush=True)
    print('EXACT VERIFICATION PASSED cases', nlp, 'nset', sorted(per))
    print('min lb_Phi', minphi)
    print('min lb_W0-B10', minB)
    print('min slack above -1:', minB[0]+1, 'time %.2fs' % (time.time()-t0))
    for n in sorted(per): print('per n', n, 'min lb_W0-B10', per[n][0], float(per[n][0]), 'at', per[n][1])

if __name__=='__main__': main()
