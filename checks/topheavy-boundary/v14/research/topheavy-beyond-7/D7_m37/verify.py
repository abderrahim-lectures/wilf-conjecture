#!/usr/bin/env python3
"""Exact certificate verifier for D7: direct Kunz search at m=37, q=7,8,9.

All assertions use Python integers / exact SHA-256 checks.  No floating point
occurs in any assertion or certificate check.

Default: verify source/binary hashes against the accepted D6 package, row-list
SHA-256 sums and line counts, independent row-verifier logs, every shard search
log and its SHA manifest, aggregate search counts, positive-control
differential outputs (mode 0 vs mode 1 and Blev-disabled), and cross-check logs.
--deep: additionally re-hash every saved shard input file against its
SHA256SUMS manifest (reads ~5.2 GB).
"""
import hashlib, os, re, sys, glob
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PREV6 = REPO / 'research/topheavy-beyond-6/D6'
PREV8 = REPO / '.ultramath/smxy17cya/m8'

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
# Every source was copied verbatim from the accepted D6 package; every binary
# below is byte-identical to the accepted D6 binary (recompiled from source
# with the recorded flags).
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

CELLS = [
    # m, q, rows, nodes, rowhash, nshards, logmanifesthash, shardmanifesthash
    (37, 7, 2660524, 1087013860, 'f5a36a9fd067501b96a38c461329664822ed6fb62d145c189106e118eec2558b', 6,
     '3541b3216a212185d949a89e837a2880a11d498dcdf6237b4b0af0d083829160',
     '560f0729585795e1c398aa5fcea3f40a546665588a53e73c8522b81f0509dc04'),
    (37, 8, 10801768, 3015359821, 'b1b6fcfa68a063745441f8381c81d435bbb8d73f36c3d687ef94d4740f3590cb', 22,
     'e50641d7012f1305acbbd36f2c1b9ca96f60c59cee5e2d397c615014f6139712',
     '06dbd67bec042370f60e8b701781997b0dbe9f60fc8f396a8c9d81762a070a10'),
    (37, 9, 42600955, 8894836897, 'f3fa466e2824772fc39c3498f088380ed4dbd26bcc0ff718cc64745b47bbc253', 86,
     'f226937be8fcbce326d500dffd02d6fb1f618cbdc590ab88f1a66042fb1f8001',
     '03555a481e6c0e05ca66d5c63586aeeb7606af53b0a88a9b92ee7afc7352f652'),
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

def check_controls(prefix, qs, expected_valid, expect_rows=None, expect_found=0):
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
        if done1[5]!=expect_found: die(f'control found mismatch {base} {done1[5]}')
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
        p=HERE/'bin'/name
        if not p.exists(): die(f'missing binary {p}')
        got=sha256(p)
        if got!=h: die(f'binary {name} sha {got}!={h}')
    print('SOURCE/BINARY SHA OK (all identical to accepted D6)')
    if PREV6.exists():
        for name,h in SRC_HASHES.items():
            p=PREV6/'src'/name
            if not p.exists(): die(f'missing prior D6 source {p}')
            got=sha256(p)
            if got!=h: die(f'prior D6 source {name} sha {got}!={h}')
        for name,h in BIN_HASHES.items():
            p=PREV6/'bin'/name
            if not p.exists(): die(f'missing prior D6 binary {p}')
            got=sha256(p)
            if got!=h: die(f'prior D6 binary {name} sha {got}!={h}')
        print('PRIOR D6 SOURCE/BINARY SHA MATCH OK')

    # 2. cells
    grand_rows=grand_nodes=0
    by_q={7:[0,0,0],8:[0,0,0],9:[0,0,0]}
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
        logdir=mdir/f'logs_rows_q{q}_m{m}'
        shdir=mdir/f'shards_rows_q{q}_m{m}'
        lm=logdir/'SHA256SUMS_logs'; sm=shdir/'SHA256SUMS'
        if not lm.exists() or sha256(lm)!=logmh: die(f'log manifest hash mismatch {lm}')
        if not sm.exists() or sha256(sm)!=shardmh: die(f'shard manifest hash mismatch {sm}')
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
            tot=0
            shard_man={}
            for ln in open(sm):
                h,name=ln.split()
                shard_man[name]=h
                tot+=1
            if tot!=nsh: die(f'{shdir}: manifest entries {tot}!={nsh}')
            if set(shard_man)!={f's_{i:04d}.txt' for i in range(nsh)}:
                die(f'{shdir}: shard name set mismatch')
            for i in range(nsh):
                name=f's_{i:04d}.txt'
                fp=shdir/name
                if not fp.exists(): die(f'missing shard {fp}')
                h=hashlib.sha256(); nl=0
                with open(fp,'rb') as f:
                    while True:
                        b=f.read(1<<20)
                        if not b: break
                        h.update(b); nl+=b.count(b'\n')
                if h.hexdigest()!=shard_man[name]: die(f'shard sha mismatch {fp}')
                exp_rows=CHUNK if i<nsh-1 else erows-(nsh-1)*CHUNK
                if nl!=exp_rows: die(f'shard line count mismatch {fp}: {nl}!={exp_rows}')
        grand_rows+=erows; grand_nodes+=enodes
        by_q[q][0]+=erows; by_q[q][1]+=enodes; by_q[q][2]+=nsh
        print(f'm{m} q{q} OK rows={erows} nodes={enodes} shards={nsh} leaves=valid=found=0')
    if grand_rows!=56063247 or grand_nodes!=12997210578: die(f'grand total {grand_rows},{grand_nodes}')
    if sum(v[2] for v in by_q.values())!=114: die('shard total')
    print(f'm37 FULL q=7,8,9 rows={grand_rows} nodes={grand_nodes} shards=114 all leaves=valid=found=0')

    # 3. enumerator cross-checks
    for fname,expected in [
        ('compare_q7_m37.txt','EQUAL n=2660524 duplicates=no'),
        ('compare_q8_m37.txt','EQUAL n=10801768 duplicates=no'),
        ('compare_q7_m36_vs_D6.txt','EQUAL n=2058131 duplicates=no')]:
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
    if PREV6.exists():
        for q in range(2,7):
            a=HERE/f'work/positive2/rows_q{q}.txt'; b=PREV6/f'work/positive2/rows_q{q}.txt'
            if a.exists() and b.exists() and sha256(a)!=sha256(b): die(f'positive2 row file differs from D6 q{q}')
        for q in range(7,11):
            a=HERE/f'work/positive_highq/rows_q{q}.txt'; b=PREV6/f'work/positive_highq/rows_q{q}.txt'
            if a.exists() and b.exists() and sha256(a)!=sha256(b): die(f'positive_highq row file differs from D6 q{q}')
    if (PREV8/'work/positive').exists():
        exp={2:(26,30),3:(64,96),4:(118,228),5:(192,408),6:(295,719)}
        for q in range(2,7):
            a=parse_done(PREV8/f'work/positive/out_q{q}_mode0.txt',expect_q=q)['valid']
            b=parse_done(PREV8/f'work/positive/out_q{q}_mode1.txt',expect_q=q)['valid']
            if a!=b or a!=exp[q][1]: die(f'inherited positive q{q} mismatch')
    print('POSITIVE CONTROLS OK (mode0=mode1=noblev per row; all genuine rows realized)')
    print('VERIFY_D7_ALL_PASSED')

if __name__=='__main__':
    try:
        main()
    except AssertionError as e:
        print('VERIFY_D7_FAILED:', e)
        sys.exit(1)
