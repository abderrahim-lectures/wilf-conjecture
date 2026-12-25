#!/usr/bin/env python3
"""Exact current-state summary for K=12 nonforced outputs (no allowed scan)."""
import hashlib, json, os, re, sys
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.abspath(os.path.join(HERE,'..'))
K=12
CASE_RE=re.compile(r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")
cf=os.path.join(PKG,'data','k12_nonforced_cases.txt')
rows=[]; keys={}
for ln in open(cf):
    p=ln.split()
    if not p: continue
    a2,a3,a4,de,rho,p4,dmax,na=map(int,p[1:])
    key=(a2,a3,a4,de,rho,p4)
    keys[key]=(dmax,na); rows.append((key,dmax,na))
order=sorted(range(len(rows)), key=lambda i:(13+rows[i][0][0]+rows[i][0][1]+rows[i][0][2]+rows[i][0][5]-rows[i][0][4], rows[i][2], i))
base,rem=divmod(len(rows),32)
exp_by_shard=[]; pos=0
for s in range(32):
    sz=base+(1 if s<rem else 0); exp_by_shard.append(set(rows[i][0] for i in order[pos:pos+sz])); pos+=sz
seen={}; saved={}; total_nodes=0; tot_lv=tot_fd=tot_cap=0; stats=[]
for si in range(32):
    fn=os.path.join(PKG,'outputs','nonforced_shards','shard_%02d_of_32.txt'%si)
    done={}; nodes=0; cap=0
    if os.path.exists(fn):
        for ln in open(fn):
            m=CASE_RE.match(ln.rstrip('\n'))
            if not m: print('BADLINE',fn,ln[:80]); sys.exit(1)
            a2,a3,a4,de,rho,p4,dmax,nd,lv,fd=map(int,m.groups()[:10])
            rest=m.group(12)
            key=(a2,a3,a4,de,rho,p4)
            assert key in exp_by_shard[si] and key not in done and key not in seen, (key,fn)
            D=list(map(int,m.group(11).split(',')))
            assert len(D)==13 and D[0]==1 and sum(D)==nd and dmax==keys[key][0]
            assert lv==0 and fd==0
            if 'CAPPED' in rest: cap+=1; tot_cap+=1
            done[key]=nd; seen[key]=si; saved[key]=ln.rstrip('\n'); nodes+=nd; total_nodes+=nd; tot_lv+=lv; tot_fd+=fd
    stats.append((si,len(done),len(exp_by_shard[si]),len(exp_by_shard[si])-len(done),nodes,cap))
ch=hashlib.sha256()
for key,_,_ in rows:
    if key in saved: ch.update((saved[key]+'\n').encode())
n=len(seen); resid=len(rows)-n
print('completed=%d residual=%d nodes=%d leaves=%d found=%d capped=%d'%(n,resid,total_nodes,tot_lv,tot_fd,tot_cap))
print('canonical_case_order_sha256=%s'%ch.hexdigest())
for st in stats:
    print('shard %02d: %d/%d residual=%d nodes=%d capped=%d'%st)
if '--json' in sys.argv:
    json.dump({'completed':n,'residual':resid,'nodes':total_nodes,'leaves':tot_lv,'found':tot_fd,'capped':tot_cap,'canonical_sha256':ch.hexdigest(),'shards':[{'shard':s[0],'done':s[1],'expected':s[2],'residual':s[3],'nodes':s[4],'capped':s[5]} for s in stats]}, open(os.path.join(PKG,'logs','status_wall.json'),'w'), indent=1, sort_keys=True)
