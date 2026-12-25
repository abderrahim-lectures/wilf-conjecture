#!/usr/bin/env python3
"""Exact provenance + delta verifier for the resumed K=12 nonforced wall.

Checks (all exact integer / SHA-256, no floating point):
  * prior package outputs are an exact byte prefix of every current shard file
    (so every prior completed line is preserved byte-identically and no prior
    result was altered); prior package certificate SHA is pinned;
  * recomputes prior canonical partial SHA (7cee4eea...) from prior outputs;
  * extracts all added lines (current bytes minus prior prefix); validates each
    exact CASE12 grammar, deterministic shard membership, key uniqueness,
    dmax/def consistency, D length 13, D[0]=1, sum(D)==nodes, leaves=found=0,
    no CAPPED; sums added nodes and counts;
  * recomputes current totals from all current lines and matches the pinned
    updated wall state (completed, residual, nodes, canonical case-order SHA);
  * reads canonical cases file, forms exact complement residual key list in
    canonical case order, writes logs/residual_keys.txt, pins its SHA and
    per-shard residual counts;
  * writes logs/resume_provenance.json.
"""
import hashlib, json, os, re, sys
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.abspath(os.path.join(HERE,'..'))
sys.path.insert(0, os.path.join(PKG,'scripts'))
from find_repo import find_repo
REPO=find_repo(PKG)
PRIOR=os.environ.get('PRIOR_DIR', os.path.join(REPO,'research','topheavy-beyond-11','K12_nonforced'))
COPIED=PRIOR
K=12
SHA_CASES='e91c5770ccd2b78acce2ae4486ac9a73c302aa39ca5a68c5eb373e2ca442e516'
SHA_ALLOW='36c5fcb3f42354f76a093b051c85bf808dc28a8a1f4c8726088e41950848bb2c'
PRIOR_CERT_SHA='68d1ff23bea59719f2409d3407ff76ac187682865bd2cb11cc103636ed266231'
PRIOR_REPORT_SHA='edbb33b510b6e09f29a620d2d3dc169071de7b1d86413a1bae7c9f3f753538ec'
PRIOR_COMPLETED=256713; PRIOR_RESIDUAL=91506; PRIOR_NODES=57518547
PRIOR_CANON='7cee4eea0aa28d7d57f32c561439945833e479f478ceedfb5d139767520efabc'
NEW_COMPLETED=267455; NEW_RESIDUAL=80764; NEW_NODES=58924788
NEW_CANON='153a6f19e7e311779cab824387488f1af9d6f743d973e0c8051108ea9ce1a206'
CASE_RE=re.compile(r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")
def sha_bytes(b): return hashlib.sha256(b).hexdigest()
def sha_file(fn):
    h=hashlib.sha256()
    with open(fn,'rb') as f:
        for ch in iter(lambda:f.read(1<<20),b''): h.update(ch)
    return h.hexdigest()
def main():
    assert sha_file(os.path.join(PRIOR,'logs','k12_nonforced_certificate.json'))==PRIOR_CERT_SHA
    assert sha_file(os.path.join(PRIOR,'REPORT.md'))==PRIOR_REPORT_SHA
    assert sha_file(os.path.join(PKG,'data','k12_nonforced_cases.txt'))==SHA_CASES
    assert sha_file(os.path.join(PKG,'data','k12_nonforced_allowed.txt'))==SHA_ALLOW
    rows=[]; keys={}
    for ln in open(os.path.join(PKG,'data','k12_nonforced_cases.txt')):
        p=ln.split()
        if not p: continue
        a2,a3,a4,de,rho,p4,dmax,na=map(int,p[1:])
        key=(a2,a3,a4,de,rho,p4)
        assert key not in keys
        keys[key]=(dmax,na); rows.append((key,dmax,na))
    assert len(rows)==348219
    order=sorted(range(len(rows)), key=lambda i:(13+rows[i][0][0]+rows[i][0][1]+rows[i][0][2]+rows[i][0][5]-rows[i][0][4], rows[i][2], i))
    base,rem=divmod(len(rows),32)
    shard_of={}; pos=0; exp_size=[]
    for s in range(32):
        sz=base+(1 if s<rem else 0); exp_size.append(sz)
        for i in order[pos:pos+sz]: shard_of[rows[i][0]]=s
        pos+=sz
    assert pos==len(rows)
    prior_saved={}; prior_nodes=0
    prior_canon=hashlib.sha256()
    new_saved={}; new_nodes=0
    added_total=0; added_nodes_total=0; added_by_shard=[]; residual_by_shard=[]
    for s in range(32):
        fn='outputs/nonforced_shards/shard_%02d_of_32.txt'%s
        pb=open(os.path.join(PRIOR,fn),'rb').read()
        cb=open(os.path.join(PKG,fn),'rb').read()
        assert cb.startswith(pb), ('prior not byte prefix',s)
        # parse prior lines
        for b in pb.split(b'\n')[:-1]:
            ln=b.decode(); m=CASE_RE.match(ln); assert m, ln
            key=tuple(map(int,m.groups()[:6])); assert key not in prior_saved and shard_of[key]==s
            prior_saved[key]=ln; prior_nodes+=int(m.group(8))
        # added lines
        ab=cb[len(pb):]
        assert ab==b'' or ab.endswith(b'\n')
        add_lines=ab.split(b'\n')[:-1] if ab else []
        added_by_shard.append(len(add_lines))
        for b in add_lines:
            ln=b.decode(); m=CASE_RE.match(ln); assert m, ln
            a2,a3,a4,de,rho,p4,dmax,nd,lv,fd=map(int,m.groups()[:10])
            D=list(map(int,m.group(11).split(','))); rest=m.group(12)
            key=(a2,a3,a4,de,rho,p4)
            assert key in keys and shard_of[key]==s and key not in prior_saved and key not in new_saved
            assert rest=='' and dmax==keys[key][0]
            assert len(D)==13 and D[0]==1 and sum(D)==nd and lv==0 and fd==0
            new_saved[key]=ln; new_nodes+=nd; added_total+=1; added_nodes_total+=nd
        # parse all current lines
        cur_keys=set()
        for b in cb.split(b'\n')[:-1]:
            ln=b.decode(); m=CASE_RE.match(ln); assert m, ln
            key=tuple(map(int,m.groups()[:6])); assert key in keys and shard_of[key]==s and key not in cur_keys
            cur_keys.add(key)
        # rebuild per-shard counts from current lines
        done_cnt=len(cur_keys)
        residual_by_shard.append(exp_size[s]-done_cnt)
    assert len(prior_saved)==PRIOR_COMPLETED and prior_nodes==PRIOR_NODES
    for key,_,_ in rows:
        if key in prior_saved: prior_canon.update((prior_saved[key]+'\n').encode())
    assert prior_canon.hexdigest()==PRIOR_CANON
    # full new current parse (all shards) for canonical SHA
    all_saved={}; all_nodes=0
    for s in range(32):
        fn=os.path.join(PKG,'outputs','nonforced_shards','shard_%02d_of_32.txt'%s)
        for ln in open(fn):
            sline=ln.rstrip('\n'); m=CASE_RE.match(sline); assert m, sline
            key=tuple(map(int,m.groups()[:6])); assert key not in all_saved and shard_of[key]==s
            assert int(m.group(9))==0 and int(m.group(10))==0 and 'CAPPED' not in sline
            all_saved[key]=sline; all_nodes+=int(m.group(8))
    assert len(all_saved)==NEW_COMPLETED and all_nodes==NEW_NODES
    assert set(prior_saved) <= set(all_saved)
    assert all(all_saved[k]==v for k,v in prior_saved.items())
    assert len(all_saved)-len(prior_saved)==added_total and all_nodes-prior_nodes==added_nodes_total
    assert sum(residual_by_shard)==NEW_RESIDUAL
    canon=hashlib.sha256()
    resid_lines=[]
    for key,_,_ in rows:
        if key in all_saved: canon.update((all_saved[key]+'\n').encode())
        else: resid_lines.append('%d %d %d %d %d %d'%key)
    assert canon.hexdigest()==NEW_CANON
    # verify capped-key records: every recorded CAPPED key is a valid residual key
    capped_total=0; capped_by_shard=[]
    capdir=os.path.join(PKG,'work','capped')
    for s in range(32):
        fn=os.path.join(capdir,'shard_%02d_capped.txt'%s)
        seen_cap=set(); cnt=0
        if os.path.exists(fn):
            for ln in open(fn):
                p=ln.split(); assert len(p)==7, ln
                c=int(p[0]); key=tuple(map(int,p[1:]))
                assert c in (150,200,300), (s,c)
                assert key in keys and shard_of[key]==s and key not in all_saved, (s,key)
                assert key not in seen_cap, (s,key)
                seen_cap.add(key); cnt+=1
        capped_by_shard.append(cnt); capped_total+=cnt
    resid_text='\n'.join(resid_lines)+('\n' if resid_lines else '')
    rid_sha=sha_bytes(resid_text.encode())
    with open(os.path.join(PKG,'logs','residual_keys.txt'),'w') as f: f.write(resid_text)
    cert={'prior_completed':PRIOR_COMPLETED,'prior_residual':PRIOR_RESIDUAL,'prior_nodes':PRIOR_NODES,
          'prior_canonical_case_order_sha256':PRIOR_CANON,'prior_certificate_sha256':PRIOR_CERT_SHA,
          'new_completed':NEW_COMPLETED,'new_residual':NEW_RESIDUAL,'new_nodes':NEW_NODES,
          'new_canonical_case_order_sha256':NEW_CANON,
          'added_completed':added_total,'added_nodes':added_nodes_total,
          'added_by_shard':added_by_shard,'residual_by_shard':residual_by_shard,
          'capped_recorded_total':capped_total,'capped_recorded_by_shard':capped_by_shard,
          'residual_keys_sha256':rid_sha,'leaves':0,'found':0,'capped':0,
          'cases_sha256':SHA_CASES,'allowed_sha256':SHA_ALLOW,
          'prior_outputs_byte_prefix_all_32':True}
    with open(os.path.join(PKG,'logs','resume_provenance.json'),'w') as f:
        json.dump(cert,f,indent=1,sort_keys=True); f.write('\n')
    print('prior_completed=%d prior_nodes=%d prior_canon=%s'%(PRIOR_COMPLETED,PRIOR_NODES,PRIOR_CANON))
    print('new_completed=%d new_residual=%d new_nodes=%d new_canon=%s'%(NEW_COMPLETED,NEW_RESIDUAL,NEW_NODES,NEW_CANON))
    print('added_completed=%d added_nodes=%d residual_keys_sha256=%s'%(added_total,added_nodes_total,rid_sha))
    print('added_by_shard='+','.join(map(str,added_by_shard)))
    print('residual_by_shard='+','.join(map(str,residual_by_shard)))
    print('capped_recorded_total=%d'%capped_total)
    print('K12_NONFORCED_RESUME_PROVENANCE_PASSED')
    return 0
if __name__=='__main__': sys.exit(main())
