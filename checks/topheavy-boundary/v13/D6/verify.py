#!/usr/bin/env python3
"""Exact certificate verifier for D6 (direct Kunz search:
m=34,35 at q=7..10 complete; m=36 at q=7,8,9 partial; m=36,q=10 open).

All assertions use Python integers / exact SHA-256 checks.  No floating point
occurs in any assertion or certificate check.

Default: verify source/binary hashes, row-list SHA-256 sums and line counts,
independent row-verifier logs, every shard search log and its SHA manifest,
aggregate search counts, positive-control differential outputs (mode 0 vs
mode 1 and Blev-disabled), and cross-check logs.
--deep: additionally re-hash every saved shard input file against its
SHA256SUMS manifest (reads ~20 GB).
"""
import hashlib, os, re, sys, glob
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PREV8 = REPO / '.ultramath/smxy17cya/m8'
PREV7 = REPO / '.ultramath/smxy17cya/m7'

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        while True:
            b = f.read(1 << 20)
            if not b: break
            h.update(b)
    return h.hexdigest()

def die(msg):
    raise AssertionError(msg)

# ---- expected hashes of audited inherited sources and our binaries ----
SRC_HASHES = {
    'gen_rows.cpp': '8fda92d61cf9738e4650836f102f69d32a41e051df7760202fa465b33d1d8378',
    'gen_rows_stream.cpp': 'bc9152f1f3e7cecaab810439f519c00ef92d70bcd2ea7cd7f9246bc33185c14a',
    'fast_search.cpp': '3ae1605fecdc36c863966b286081335f56fd64b1303c8fea5eedd165f7aa4f3a',
    'verify_rows.cpp': '28444c869e4faab6dddc575d424e4bbe48da8d138715500944300e18fc96853b',
    'compare_multiset.cpp': '1356e5f8af4904431c1718ef4dfaba151d5bb2c2f7e2abed6c09b57ea38dacb4',
    'gen_positive.py': '7d6865092c7dd407fe5f1a0f1e807f80b40332c0f4c5bb062be6788915ada48c',
    'fast_search_noblev.cpp': '773a0506c02f6633e5a10d29e2faff2aa6ba6b8796d6e0044570f49976129143',
    'gen_positive2.py': '399b5d8873b66adb0f0f4b9932baa55ee50e57ab6c7e6139252cd33da874dbec',
    'gen_positive_highq.py': '601f405f003cefde9adab33d41f5b8c89d0ecc6b2a19419a3865210aee843eaf',
    'compare_pos.py': '14c00f2054909f3eb42a87547210c7916272a8133d879c3366b6929379577f44',
}
BIN_HASHES = {
    'fast_search': '72f4d068f54381e6eeae7d8fb9f928259b66527d0128f2005c751618319d52bb',
    'gen_rows': '64ebeda73e1ec9a0c00b71b406302ffe817017eb6c5858ffaea48d2de307ebba',
    'gen_rows_stream': 'e85f5562d5a4247d0c5fec70f9b893b7068dfb905e4160b6eb336e68bb6af0e8',
    'fast_search_noblev': 'e827a893aeec8e516e9dd26805f46f006d27aa2ab45187139451c625a49ed894',
    'verify_rows': 'ce7c4463a8c6d2311898a01f4b93aafe3f513a9ad187c09e5bdaaf49aa96e7fc',
    'compare_multiset': '97b91647690c029c66e2b2db703c163f0f2d9639b1a2e7b526790f688354b7fc',
}
# Prior accepted binaries from smxy17cya/m8 (audited match)
PRIOR_BIN_MATCH = {
    'fast_search': '72f4d068f54381e6eeae7d8fb9f928259b66527d0128f2005c751618319d52bb',
    'gen_rows': '64ebeda73e1ec9a0c00b71b406302ffe817017eb6c5858ffaea48d2de307ebba',
    'gen_rows_stream': 'e85f5562d5a4247d0c5fec70f9b893b7068dfb905e4160b6eb336e68bb6af0e8',
}

CELLS = [
    # m, q, rows, nodes, rowhash, nshards, logmanifesthash, shardmanifesthash
    (34, 7,  1183624,   344084545, '1a2050db0021e0641a69b73cf2e09298b3e0611891936591b16010c189208c12', 3,   'ed0ab8b4319a13261d420e0f0a1fb3dcf4a84c91122df3410a4ea28d0a17df60', '0d0cbb3d8de7b354f1262e8fb6f3f4380941f357238d7a36fe617c57ecd00cfd'),
    (34, 8,  4315187,   865152142, '5f785044bc927adfaebaeda5abdac32a947519b469f3289b37e064b82863fff8', 9,   '5307826b684bab6a5ea8d7cf0eb40757708f2ee251efa2ef918036373c95f1bb', '66ae72457e16dff53ddd7512aa1ab231c14567f08b8297dc050cd2f3f63388bf'),
    (34, 9,  15715614,  2335145729,'d4f6631cd4e5fda019bf8334c9a5285d357c09950fb41ed0f28c86755f322914', 32,  '7b844cf06f7075d88bde3edc99390097a8664dde1269d45e97ff43e521267348', '6840570f55f901288cd57708862d66e4ec44df7e64025447c78c57255e292140'),
    (34, 10, 47104464,  5390738758,'ac8052dbc116e3537721af1d37a85db0ecd772335545cf1e462605041ab7ea71', 95,  'ecbcc8232f5c2284b816477d212703ee7b0c5d78a29ecc4044852c6cac0ae6b6', '7a11c5339d5a73379bec153754b42cc18f05d9590212edf907cb8318b1b57678'),
    (35, 7,  1564718,   518810901, 'a2b7a42ae73bd142b111fc9dd320f91f326cf4a4bee69a19af541508c7f4c0dd', 4,   'b5e0402fbccb089decf5b35f7dda13c630f350e44b608a48fc19d5156eefae48', 'd62c225deaf315661f13201bb20a0fe8af8316b8c9935b81a6715de6729bef33'),
    (35, 8,  5936687,   1328106207,'2e7fc8080efd33c97eb2a86e7a2d4e5c3dcd9da44fdce1037b3fc1cd07a1f1cd', 12,  'ff521b3aefdeef1bbb3db4402ca39c9cd77d20ca7e43ec35cfab499fe6046662', '8f6997e4ecec080370ffbefb8627614165e567c49def2031ffa7deb167318e1e'),
    (35, 9,  22274116,  3714903497,'17c85f75cb23b3558fe056b30ec18915aab4d227c156013e4d484dd0aa9e62f6', 45,  '5e0019a0b50cb166d52d8de5e6c05481174361093ebb0edf823064e7fa2cdcc3', 'd2f500aca3e68271b8f971cb93c7198b357fe8ea845f0baa27f2c59b23c2397e'),
    (35, 10, 68680221,  8826495100,'9ba3c94b6fa9e7b829025873fad344a5b7d5edfe7319b900b45049cb40ddda4e', 138, '877fe349cc8794b587b02d0f07d178997d38d4a1cc98446a964fe65978f85f5e', '45b55de20872b00ee695c27a3c11384ac5aa66fa63dca45422c3f1283e00721b'),
    (36, 7,  2058131,   713338409, '92a0b70d1ceac26227137a96bf2cb7dc90dab0f33d9bbbce6c258aae9ae53f18', 5,   '8a39161aa00e2324a5467bd81ec92031356037d442eacb48391f409ccbeef389', '81d0bec70fcbf1fab37a1f91d43bfb4e13effb6ebfcd50faf4083606a61e4733'),
    (36, 8,  8059102,   1940297772,'78dfd6f008eb75df63a39d69a5aa2d3764f09a71ea74a95c6f3abf91873864c0', 17,  'cda8b207dc0aeec50c8cbab1ae32efc07b0ffb649ab5c6bcdb6a0fe5bef37c39', '7678d52e763b6c694d3ba3033189275e58bda87f3613f449d899985f2df577d2'),
    (36, 9,  31016209,  5489495338,'45b45b26aa2edd4480daa7991f7eede2cfbe3a209110758de1c5d8a4ed2cf6c4', 63,  '0556f667086e5260973527f4b5adc9a3821bcb6574c1a0f72fedbf74a257ce3a', 'a4e14048c8162e2c803797e6e4d6d0f7c19395a603a13c436bbc47011bf4e02a'),
]

CHUNK = 500000
DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)')
ROW_RE = re.compile(r'^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$')

def parse_done(path, expect_q=None, expect_rows=None):
    lines=[l.rstrip('\n') for l in open(path)]
    d=[l for l in lines if l.startswith('DONE ')]
    if len(d)!=1: die(f'{path}: expected 1 DONE line, got {len(d)}')
    m=DONE_RE.match(d[0])
    if not m: die(f'{path}: malformed DONE {d[0]}')
    q,rows,nodes,leaves,valid,found=map(int,m.groups())
    if expect_q is not None and q!=expect_q: die(f'{path}: q {q}!={expect_q}')
    if expect_rows is not None and rows!=expect_rows: die(f'{path}: rows {rows}!={expect_rows}')
    return dict(q=q,rows=rows,nodes=nodes,leaves=leaves,valid=valid,found=found)

def parse_controls(path):
    rows={}; done=None
    for ln in open(path):
        ln=ln.rstrip('\n')
        if ln.startswith('ROW '):
            m=ROW_RE.match(ln)
            if not m: die(f'bad ROW line in {path}: {ln}')
            idx=int(m.group(1)); rows[idx]=tuple(map(int,m.groups()[1:]))
        elif ln.startswith('DONE '):
            if done is not None: die(f'multiple DONE in {path}')
            mm=DONE_RE.match(ln)
            if not mm: die(f'bad DONE in {path}: {ln}')
            done=tuple(map(int,mm.groups()))
    if done is None: die(f'no DONE in {path}')
    return rows,done

def check_controls(prefix, qs, expected_valid, expect_rows=None):
    for q in qs:
        base=Path(str(prefix).replace('{q}',str(q)))
        modes={}
        for mode in ('mode0','mode1','noblev'):
            p=Path(f'{base}_{mode}.txt')
            if not p.exists(): die(f'missing control output {p}')
            modes[mode]=parse_controls(p)
        rows1,done1=modes['mode1']
        if done1[0]!=q: die(f'control q mismatch {base}')
        if expect_rows and done1[1]!=expect_rows[q]: die(f'control rows {base} {done1[1]}!={expect_rows[q]}')
        if done1[4]!=expected_valid[q]: die(f'control valid {base} {done1[4]}!={expected_valid[q]}')
        if done1[5]!=0: die(f'control found nonzero {base}')
        if len(rows1)!=expect_rows[q]: die(f'not all control rows realized: {base} {len(rows1)}')
        for mode in ('mode0','noblev'):
            rowsx,donex=modes[mode]
            if donex[4]!=done1[4] or donex[5]!=done1[5]:
                die(f'control aggregate mismatch {base} {mode}: {donex} vs {done1}')
            if set(rowsx)!=set(rows1):
                die(f'control row set mismatch {base} {mode}')
            for idx in rows1:
                if rowsx[idx][4:6]!=rows1[idx][4:6]:
                    die(f'control per-row valid/found mismatch {base} {mode} row {idx}')
        # all rows have valid>0
        for idx,v in rows1.items():
            if v[4]<=0: die(f'control row {idx} not realized in {base}')

def main():
    deep = '--deep' in sys.argv[1:]
    # 1. sources and binaries
    for name,h in SRC_HASHES.items():
        p=HERE/'src'/name
        if not p.exists(): die(f'missing source {p}')
        got=sha256(p)
        if got!=h: die(f'source {name} sha {got}!={h}')
    for name,h in BIN_HASHES.items():
        if h is None: continue
        p=HERE/'bin'/name
        if not p.exists(): die(f'missing binary {p}')
        got=sha256(p)
        if got!=h: die(f'binary {name} sha {got}!={h}')
    print('SOURCE/BINARY SHA OK')
    if PREV8.exists():
        for name,h in PRIOR_BIN_MATCH.items():
            p=PREV8/name
            if p.exists():
                got=sha256(p)
                if got!=h: die(f'prior binary {name} sha {got}!={h}')
                if got!=BIN_HASHES[name]: die(f'prior binary {name} differs from recompiled')
        for name,h in SRC_HASHES.items():
            if name in ('fast_search_noblev.cpp','gen_positive2.py','gen_positive_highq.py','compare_pos.py'): continue
            p=PREV8/name
            if p.exists():
                got=sha256(p)
                if got!=h: die(f'prior source {name} sha {got}!={h}')
        print('PRIOR m8 SOURCE/BINARY SHA MATCH OK')

    # 2. cells
    grand_rows=grand_nodes=0
    by_m={34:[0,0],35:[0,0],36:[0,0]}
    for m,q,erows,enodes,rsha,nsh,logmh,shardmh in CELLS:
        mdir=HERE/f'work/m{m}'
        rp=mdir/f'rows_q{q}_m{m}.txt'
        if not rp.exists(): die(f'missing row list {rp}')
        got=sha256(rp)
        if got!=rsha: die(f'row list {rp} sha {got}!={rsha}')
        nl=0
        with open(rp,'rb') as f:
            for chunk in iter(lambda:f.read(1<<20),b''): nl+=chunk.count(b'\n')
        if nl!=erows: die(f'row list {rp} lines {nl}!={erows}')
        vr=mdir/f'verify_rows_q{q}_m{m}.out'
        if not vr.exists(): die(f'missing verify_rows log {vr}')
        vtxt=open(vr).read().strip()
        if vtxt!=f'VERIFY_ROWS PASS q={q} rows={erows}': die(f'verify_rows log content {vr}: {vtxt}')
        # shard/log manifests and summary
        logdir=mdir/f'logs_rows_q{q}_m{m}'
        shdir=mdir/f'shards_rows_q{q}_m{m}'
        lm=logdir/'SHA256SUMS_logs'; sm=shdir/'SHA256SUMS'
        if not lm.exists() or sha256(lm)!=logmh: die(f'log manifest hash mismatch {lm}')
        if not sm.exists() or sha256(sm)!=shardmh: die(f'shard manifest hash mismatch {sm}')
        # verify every log against manifest
        man={}
        for ln in open(lm):
            h,name=ln.split()
            man[name]=h
        if len(man)!=nsh: die(f'{logdir}: manifest entries {len(man)}!={nsh}')
        tot_rows=tot_nodes=tot_leaves=tot_valid=tot_found=0
        for i in range(nsh):
            name=f's_{i:04d}.out'
            lp=logdir/name
            if not lp.exists(): die(f'missing log {lp}')
            if sha256(lp)!=man.get(name): die(f'log sha mismatch {lp}')
            exp_rows=CHUNK if i<nsh-1 else erows-(nsh-1)*CHUNK
            lines=[l.rstrip('\n') for l in open(lp)]
            if len(lines)!=1: die(f'log has extra lines {lp}: {len(lines)}')
            d=parse_done(lp, expect_q=q, expect_rows=exp_rows)
            if d['leaves']!=0 or d['valid']!=0 or d['found']!=0:
                die(f'nonzero leaves/valid/found in {lp}: {d}')
            tot_rows+=d['rows']; tot_nodes+=d['nodes']; tot_leaves+=d['leaves']; tot_valid+=d['valid']; tot_found+=d['found']
        if (tot_rows,tot_nodes,tot_leaves,tot_valid,tot_found)!=(erows,enodes,0,0,0):
            die(f'aggregate mismatch m{m} q{q}: {(tot_rows,tot_nodes,tot_leaves,tot_valid,tot_found)}')
        sp=mdir/f'search_q{q}_m{m}.out'
        d=parse_done(sp, expect_q=q, expect_rows=erows)
        if (d['nodes'],d['leaves'],d['valid'],d['found'])!=(enodes,0,0,0):
            die(f'summary mismatch {sp}: {d}')
        if deep:
            # verify shard manifest hashes by re-hashing every shard file
            tot=0
            for ln in open(sm):
                h,name=ln.split()
                fp=shdir/name
                if not fp.exists(): die(f'missing shard {fp}')
                gh=sha256(fp)
                if gh!=h: die(f'shard sha mismatch {fp}')
                tot+=1
            if tot!=nsh: die(f'{shdir}: manifest entries {tot}!={nsh}')
        grand_rows+=erows; grand_nodes+=enodes
        by_m[m][0]+=erows; by_m[m][1]+=enodes
        print(f'm{m} q{q} OK rows={erows} nodes={enodes} shards={nsh} leaves=valid=found=0')
    if by_m[34]!=[68318889,8935121174]: die(f'm34 total {by_m[34]}')
    if by_m[35]!=[98455742,14388315705]: die(f'm35 total {by_m[35]}')
    if by_m[36]!=[41133442,8143131519]: die(f'm36 partial total {by_m[36]}')
    if grand_rows!=207908073 or grand_nodes!=31466568398: die(f'grand total {grand_rows},{grand_nodes}')
    print(f'm34 FULL rows={by_m[34][0]} nodes={by_m[34][1]}; m35 FULL rows={by_m[35][0]} nodes={by_m[35][1]}')
    print(f'm36 PARTIAL q7..9 rows={by_m[36][0]} nodes={by_m[36][1]} (q=10 not attempted)')
    print(f'GRAND ALL SAVED CELLS rows={grand_rows} nodes={grand_nodes} all leaves=valid=found=0')

    # 3. cross-checks for enumerators
    for fname,expected in [
        ('compare_q7_m34.txt','EQUAL n=1183624 duplicates=no'),
        ('compare_q7_m35.txt','EQUAL n=1564718 duplicates=no'),
        ('compare_q8_m34.txt','EQUAL n=4315187 duplicates=no'),
        ('compare_q8_m35.txt','EQUAL n=5936687 duplicates=no')]:
        p=HERE/'work/crosscheck'/fname
        if not p.exists() or open(p).read().strip()!=expected: die(f'crosscheck {p}')
    p=HERE/'work/crosscheck/reproduce_q7_m33_sha.txt'
    if not p.exists() or open(p).read().split()[0]!='899b56ce877edb985aa2406606c823096fad36349019f2d490a09d309687975f':
        die('prior q7 m33 SHA reproduction mismatch')
    print('ENUMERATOR CROSS-CHECK OK')

    # 4. positive controls
    pv2={2:89,3:410,4:1502,5:3715,6:8534}
    pr2={2:57,3:202,4:488,5:977,6:1766}
    check_controls(HERE/'work/positive2/out_q{q}', range(2,7), pv2, pr2)
    phq={7:58,8:83,9:82,10:61}; prhq={7:25,8:25,9:25,10:25}
    check_controls(HERE/'work/positive_highq/out_q{q}', range(7,11), phq, prhq)
    # inherited m8 positive controls if present
    if (PREV8/'work/positive').exists():
        exp={2:(26,30),3:(64,96),4:(118,228),5:(192,408),6:(295,719)}
        for q in range(2,7):
            a=parse_done(PREV8/f'work/positive/out_q{q}_mode0.txt',expect_q=q)[ 'valid']
            b=parse_done(PREV8/f'work/positive/out_q{q}_mode1.txt',expect_q=q)['valid']
            if a!=b or a!=exp[q][1]: die(f'inherited positive q{q} mismatch')
    print('POSITIVE CONTROLS OK (mode0=mode1=noblev per row; all genuine rows realized)')
    print('VERIFY_D6_ALL_PASSED')


if __name__=='__main__':
    try:
        main()
    except AssertionError as e:
        print('VERIFY_D6_FAILED:', e)
        sys.exit(1)
