#!/usr/bin/env python3
"""Exact verifier for the universal genus bound package (research/universal-genus-bound).

Checks:
  * source locators in sources/ae-2g-plus-1-2026.txt (SHA-256 pinned);
  * exhaustive genus<=13 verification (2413 proper semigroups, Kunz enumeration);
  * named families and huge recorded rows (named_families_check.py);
  * analytic consequences (analytic_ug.py);
  * completion frontier + q=26 p_q=1 signature (completion_ug_check.py);
  * K=12 concentrated saved residual cases (k12_ug_check.py);
  * LP/signature row-level integration data (lp_ug_integration.py);
  * saved full-row pruning logs/hashes; with --full also re-runs row_verify/row_prune.
All arithmetic is exact Python integer arithmetic; SHA-256 and gzip are exact.
"""
import os, sys, json, hashlib, subprocess, argparse, gzip
HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.abspath(os.path.join(HERE,'..','..'))
sys.path.insert(0,os.path.join(HERE,'src'))
from kunz_genus_check import positive_vectors,is_kunz,semigroup_from_kunz

SOURCE_SHA='df48b50c4fb9bb0273a1de63e41cf1973f539aa57a39eb2c39d110104f8dc992'
GENUS13_SHA='2e57802b7d3d5e8f05fd87ed82ccef565a3a0f892c6e530ce7fe120eb0f57a9d'
Q4_L39_FULL_SHA='9e0f8be50dd6669c68ea85d5666bc3f71630f0a0e7b3e889bf9637371f0245d8'
Q4_L39_GZ_SHA='4d6e000b269f99959492d749c8fc011af14502e11a7e76cbe1716739a324b952'
Q4_L40_FULL_SHA='af914bddbb51a99c2c60022a96bc0593ad731000d9c3c9d1d9478e913f3785a2'
Q4_L40_GZ_SHA='5d13fa66b1d4e643af8a27341b6d1f2d7208b5f32e7305dac5e20f05cd7bcc57'
Q5_L38_FULL_SHA='47fdf4772d3af4123d35e6c2b594cc1743ed12f5046d54b005cc2e6f841053ce'
Q5_L39_FULL_SHA='7734698c0db893452f20e4cffe2eb43e98af8c3be47f1fcb8931412c818bee75'
Q5_L39_GZ_SHA='f1d56cc4ca870a5273901ba0bb99db029dfcdd504e4544bf43533d0c4f2122d6'
Q6_L42_FULL_SHA='63140b379505f2504c4be3b283984383600d595dbdaafeaa223ad8965159e031'
Q6_L42_GZ_SHA='05a4250a55e91be5cbc095aa9fe261197a3f4382176f286b08d2b38c39117de4'
Q7_L43_FULL_SHA='586f4dd025920c31361aad42a900f79a57ed5d568d68ba8e3dbda8440ef9d634'
Q7_L43_GZ_SHA='08c5d132b7dc9615e203d126d433bf392709c04795e4e11bb80b088d31cea718'

def sha_file(path):
    h=hashlib.sha256()
    with open(path,'rb') as f:
        for c in iter(lambda:f.read(1<<20),b''): h.update(c)
    return h.hexdigest()

def sha_gz_decompressed(path):
    h=hashlib.sha256()
    with gzip.open(path,'rb') as f:
        for c in iter(lambda:f.read(1<<20),b''): h.update(c)
    return h.hexdigest()

def norm(s): return ''.join(s.split())

def check_source():
    path=os.path.join(ROOT,'sources/ae-2g-plus-1-2026.txt')
    assert sha_file(path)==SOURCE_SHA
    lines=open(path,encoding='utf-8').read().split('\n')
    checks=[
      (330,330,'Remark 4.2. In the situation of theorem 4.1, we have by corollary 2.6,'),
      (358,359,'Estimate (7) is actually valid for any numerical semigroup T satisfying the inequality F (T ) > m(T ) ≥ 2 .'),
      (360,361,'In fact for any such T , all integers n with 1 ≤ n ≤ 2 · m(T ) − 1 are either gaps or minimal generators, thus'),
      (362,362,'e(T ) + g(T ) ≥ 2 · m(T ) − 1'),
      (363,366,'We first treat the case m(T ) > e(T ). Then (2 · m(T ) − e(T ) − 2) · (e(T ) − 1) − (m(T ) − 2) · e(T ) = (e(T ) − 2) · (m(T ) − e(T ) − 1) ≥0'),
      (370,372,'e(T ) (8) g(T ) ≥ 2 · m(T ) − e(T ) − 1 ≥ 1 + (m(T ) − 2) · e(T ) − 1'),
      (373,377,'In case m(T ) = e(T ) we have m(T ) · (e(T ) − 1) = m(T ) · (m(T ) − 1) > m(T )2 − m(T ) − 1 = (m(T ) − 1) + (m(T ) − 2) · m(T ) = (e(T ) − 1) + (m(T ) − 2) · e(T )'),
      (378,381,'and thus, as F (T ) > m(T ), e(T ) g(T ) ≥ m(T ) > 1 + (m(T ) − 2) · e(T ) − 1'),
      (382,383,'(even with strict inequality). Note however that in the remaining case F (T ) < m(T ), i.e. T = ⟨m, m + 1, . . . , 2m − 1⟩, inequality (8) does not hold for m ≥ 3.'),
      (384,385,'It is not clear to us whether estimate (8) has any relation to Wilf’s question for nonsymmetric T .'),
    ]
    for a,b,frag in checks:
        got=norm(' '.join(lines[a-1:b]))
        exp=norm(frag)
        assert got==exp, (a,b,got[:120],exp[:120])
    return dict(source_sha=SOURCE_SHA,locators_checked=len(checks),status='verbatim')

def check_genus13():
    recs=[]
    for m in range(2,15):
        for x in positive_vectors(m-1,13):
            g=sum(x)
            if g<1 or g>13 or not is_kunz(m,x): continue
            recs.append(semigroup_from_kunz(m,x))
    assert len(recs)==2413
    from collections import Counter
    by=Counter(r['g'] for r in recs)
    assert [by[k] for k in range(1,14)]==[1,2,4,7,12,23,39,67,118,204,343,592,1001]
    eq=0
    for r in recs:
        m,e,g,c,ell,F=r['m'],r['e'],r['g'],r['c'],r['ell'],r['F']
        q=(c+m-1)//m; rho=q*m-c
        slack=g-(2*m-e-1)
        assert slack>=0 and ell==c-g and ell<=(q-2)*m+e+1-rho
        cond=(F<=2*m-1 and max(r['P'])<=2*m-1)
        assert (slack==0)==cond
        if slack==0: eq+=1
    assert eq==468
    recs.sort(key=lambda r:(r['g'],r['m'],r['x']))
    h=hashlib.sha256()
    for r in recs:
        q=(r['c']+r['m']-1)//r['m']; rho=q*r['m']-r['c']; slack=r['g']-(2*r['m']-r['e']-1)
        h.update(("g=%d m=%d x=%s e=%d c=%d ell=%d q=%d rho=%d slack=%d Pmax=%d F=%d\n" %
                  (r['g'],r['m'],','.join(map(str,r['x'])),r['e'],r['c'],r['ell'],q,rho,slack,max(r['P']),r['F'])).encode())
    assert h.hexdigest()==GENUS13_SHA, h.hexdigest()
    return dict(total=len(recs),counts_by_genus={str(k):by[k] for k in range(1,14)},
                equality=eq,bad=0,record_sha256=GENUS13_SHA)

def run_script(name):
    p=os.path.join(HERE,'src',name)
    res=subprocess.run([sys.executable,p],capture_output=True,text=True)
    if res.returncode!=0:
        print(res.stdout); print(res.stderr); raise SystemExit('%s failed'%name)
    return res.stdout

def parse_prune_log(path):
    txt=open(path).read().strip()
    # exact string pattern parsed as fields, no floats
    d={}
    for tok in txt.split():
        if '=' in tok:
            k,v=tok.split('=',1); d[k]=v
    return d,txt

def check_saved_logs(full=False):
    out={}
    # full files and expected summary strings
    specs=[
      ('q4_L39_full','research/topheavy-beyond-11/D8_q4_L39/data/q4_L39_sigs.txt.gz',True,4,39,Q4_L39_GZ_SHA,Q4_L39_FULL_SHA,
       'q=4 L=39 rows=10209541 bad_rows=0 eq_rows=0 keys=83931 bad_keys=0 min_slack=35 max_slack=347 m=[49,242] e=[5,21] rho=[0,237]',
       'logs/prune_q4_L39_full.log'),
      ('q4_L40_full','research/universal-genus-bound/data/q4_L40_sigs.txt.gz',True,4,40,Q4_L40_GZ_SHA,Q4_L40_FULL_SHA,
       'q=4 L=40 rows=13221060 bad_rows=0 eq_rows=0 keys=99576 bad_keys=0 min_slack=35 max_slack=366 m=[51,254] e=[5,22] rho=[0,251]',
       'logs/prune_q4_L40_full.log'),
      ('q5_L38_full','research/topheavy-beyond-9/D5_q5_L38/cells/q5_L38/sigs_q5_L38.txt',False,5,38,Q5_L38_FULL_SHA,Q5_L38_FULL_SHA,
       'q=5 L=38 rows=13310588 bad_rows=0 eq_rows=0 keys=167939 bad_keys=0 min_slack=65 max_slack=327 m=[39,154] e=[5,17] rho=[0,151]',
       'logs/prune_q5_L38_full.log'),
      ('q5_L39_full','research/universal-genus-bound/data/q5_L39_sigs.txt.gz',True,5,39,Q5_L39_GZ_SHA,Q5_L39_FULL_SHA,
       'q=5 L=39 rows=17931541 bad_rows=0 eq_rows=0 keys=209522 bad_keys=0 min_slack=67 max_slack=342 m=[40,156] e=[5,17] rho=[0,150]',
       'logs/prune_q5_L39_full.log'),
      ('q6_L42_full','research/universal-genus-bound/data/q6_L42_sigs.txt.gz',True,6,42,Q6_L42_GZ_SHA,Q6_L42_FULL_SHA,
       'q=6 L=42 rows=20073441 bad_rows=0 eq_rows=0 keys=339768 bad_keys=0 min_slack=92 max_slack=332 m=[36,108] e=[5,13] rho=[0,93]',
       'logs/prune_q6_L42_full.log'),
      ('q7_L43_full','research/universal-genus-bound/data/q7_L43_sigs.txt.gz',True,7,43,Q7_L43_GZ_SHA,Q7_L43_FULL_SHA,
       'q=7 L=43 rows=14104928 bad_rows=0 eq_rows=0 keys=341239 bad_keys=0 min_slack=109 max_slack=316 m=[31,79] e=[5,11] rho=[0,73]',
       'logs/prune_q7_L43_full.log'),
    ]
    for name,rel,isgz,q,L,filesha,fullsha,expect,logrel in specs:
        path=os.path.join(ROOT,rel)
        assert sha_file(path)==filesha, (name,'file sha')
        logpath=os.path.join(HERE,logrel)
        d,txt=parse_prune_log(logpath)
        assert txt==expect, (name,txt)
        if full:
            if isgz:
                assert sha_gz_decompressed(path)==fullsha,(name,'decompressed sha')
            # rerun row_prune deciding by gzip magic
            binp=os.path.join(HERE,'src','row_prune')
            if not os.path.exists(binp):
                raise SystemExit('row_prune binary missing; run run_all.sh')
            if isgz:
                p1=subprocess.Popen(['gzip','-dc',path],stdout=subprocess.PIPE)
                res=subprocess.run([binp,str(q),str(L),'-','-'],stdin=p1.stdout,capture_output=True,text=True)
                p1.stdout.close(); p1.wait()
                assert p1.returncode==0
            else:
                with open(path,'rb') as f:
                    res=subprocess.run([binp,str(q),str(L),'-','-'],stdin=f,capture_output=True,text=True)
            assert res.returncode==0, res.stderr
            assert res.stdout.strip()==expect, (name,res.stdout.strip())
        out[name]=dict(path=rel,sha256=filesha,full_sha256=fullsha,summary=expect,log=logrel)
    return out


def check_verify_logs(full=False):
    specs=[
      ('q4_L40',4,40,'research/universal-genus-bound/data/q4_L40_sigs.txt.gz',
       'logs/verify_q4_L40_full.log',13221060,35,366,'[51,254]','[5,22]','[0,251]'),
      ('q5_L39',5,39,'research/universal-genus-bound/data/q5_L39_sigs.txt.gz',
       'logs/verify_q5_L39_full.log',17931541,67,342,'[40,156]','[5,17]','[0,150]'),
      ('q6_L42',6,42,'research/universal-genus-bound/data/q6_L42_sigs.txt.gz',
       'logs/verify_q6_L42_full.log',20073441,92,332,'[36,108]','[5,13]','[0,93]'),
      ('q7_L43',7,43,'research/universal-genus-bound/data/q7_L43_sigs.txt.gz',
       'logs/verify_q7_L43_full.log',14104928,109,316,'[31,79]','[5,11]','[0,73]'),
    ]
    import re
    out={}
    for name,q,L,datarel,logrel,rows,min_s,max_s,mr,er,rr in specs:
        txt=open(os.path.join(HERE,logrel)).read()
        lines=[ln.strip() for ln in txt.splitlines() if ln.strip()]
        pat=re.compile(r'rows=(\d+) bad_identity=(\d+) bad_ug=(\d+) negW=(\d+) min_slack=(-?\d+) max_slack=(-?\d+) m=(\[\d+,\d+\]) e=(\[\d+,\d+\]) rho=(\[\d+,\d+\])')
        mm=pat.fullmatch(lines[0])
        assert mm,(name,lines[0])
        got=mm.groups()
        assert int(got[0])==rows and int(got[1])==0 and int(got[2])==0 and int(got[3])==rows
        assert int(got[4])==min_s and int(got[5])==max_s and got[6]==mr and got[7]==er and got[8]==rr
        assert lines[1].startswith('MIN_SLACK_ROW ') and lines[2].startswith('MIN_M_ROW ')
        if full:
            rv=os.path.join(HERE,'src','row_verify')
            res=subprocess.run([rv,str(q),str(L),os.path.join(ROOT,datarel)],capture_output=True,text=True)
            assert res.returncode==0, res.stderr
            gotlines=[ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
            assert gotlines==lines,(name,gotlines[:1],lines[:1])
        out[name]=dict(log=logrel,rows=rows,min_slack=min_s,max_slack=max_s,
                       m_range=mr,e_range=er,rho_range=rr,min_rows=[lines[1],lines[2]])
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--full',action='store_true',help='also re-scan full row files (slow)')
    args=ap.parse_args()
    print('== source locators ==')
    src=check_source(); print(src)
    print('== genus<=13 ==')
    g13=check_genus13(); print(g13)
    print('== named families / analytic / completion / K12 / LP integration ==')
    outputs={}
    for name in ['named_families_check.py','analytic_ug.py','completion_ug_check.py','k12_ug_check.py','lp_ug_integration.py','ilp_ug_integration.py','witness_check.py','controls_ug.py','negative_locus_ug.py']:
        out=run_script(name); outputs[name]=out
        print(name,'OK')
    # verify key certificate claims
    k12=json.load(open(os.path.join(HERE,'certificates/k12_ug.json')))
    assert k12['pruned_rows']==0 and k12['forced']['bad_rows']==0 and k12['nonforced']['bad_rows']==0
    comp=json.load(open(os.path.join(HERE,'certificates/completion_ug.json')))
    assert comp['open_lines']==40930 and comp['min_worst_slack']==356 and comp['frontier_worst_slack']==404
    lp=json.load(open(os.path.join(HERE,'certificates/lp_integration_ug.json')))
    assert lp['summary']['total_pruned_rows']==0 and lp['summary']['total_pruned_keys']==0
    print('== saved/full row logs ==')
    logs=check_saved_logs(full=args.full); print({k:v['summary'] for k,v in logs.items()})
    print('== row_verify logs ==')
    vlogs=check_verify_logs(full=args.full); print({k:v['rows'] for k,v in vlogs.items()})
    # write consolidated certificate
    cert=dict(source=src,genus13=g13,
              certificates={n:json.load(open(os.path.join(HERE,'certificates',m))) for n,m in [
                ('named_families','named_families.json'),('analytic','analytic_ug.json'),
                ('completion','completion_ug.json'),('k12','k12_ug.json'),('lp','lp_integration_ug.json'),('ilp','ilp_integration_ug.json'),('witnesses','witnesses.json'),('controls','controls_ug.json'),('negative_locus','negative_locus_ug.json')]},
              full_row_logs=logs, row_verify_logs=vlogs, full_mode=bool(args.full),
              verifier_sha256=sha_file(os.path.abspath(__file__)))
    cp=os.path.join(HERE,'certificates','universal_genus_certificate.json')
    with open(cp,'w') as f: json.dump(cert,f,indent=1,sort_keys=True); f.write('\n')
    print('UNIVERSAL_GENUS_BOUND_VERIFY_OK')
    return 0

if __name__=='__main__':
    sys.exit(main())
