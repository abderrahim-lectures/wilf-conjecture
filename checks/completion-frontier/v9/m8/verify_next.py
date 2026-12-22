#!/usr/bin/env python3
"""Independent exact verifier for the m8 next-layer completion certificates.

Checks (all exact Python integers / fractions-free; cadical is an exact
UNSAT oracle for sampled finite Kunz CNFs):
  1. Re-enumerates all deficit partitions of the 9 layers (q,L), recomputes
     partition_stats, negative-m intervals, exact bipartite matching with an
     explicit vertex-cover certificate, and structural kills; compares the
     residual list and all summary counts against next_residuals.jsonl /
     next_scan_summary.json.
  2. Recomputes the KDC (Kneser divisor criterion) alive-rho set and Svoray
     kill for every residual pair; for every killed rho re-checks a KDC
     witness directly (all allowed divisors d have bound > |L_r|).  Compares
     verdicts and alive lists against next_filtered.jsonl.
  3. Re-runs the exact C++ extra_filter (SHA-256 pinned) and checks that its
     survivor set is exactly the CNF-verdict set of next_final.jsonl.
  4. Checks exact task coverage of certs_next/tasks.jsonl (every CNF pair and
     every alive rho exactly once; statuses unsat/empty; no SAT).
  5. For a deterministic sample (or all) of saved tasks rebuilds the exact
     Kunz CNF, checks its SHA-256 / nvars / nclauses, and re-solves with
     cadical; an 'empty' record must have build_kunz_cnf return None.
Exit 0 iff every check passes.
"""
import sys, os, json, hashlib, subprocess, tempfile
from collections import Counter
import lib as LB
import sumset_lib as S

CADICAL='cadical'
LAYERS=[(10,45),(11,48),(12,52),(13,53),(14,56),(15,59),(16,62),(17,65),(18,68)]

def sha256_file(p):
    h=hashlib.sha256()
    with open(p,'rb') as fh:
        for b in iter(lambda: fh.read(1<<20), b''): h.update(b)
    return h.hexdigest()

def cnf_sha(nvars,clauses):
    h=hashlib.sha256(); h.update(("p cnf %d %d\n"%(nvars,len(clauses))).encode())
    for cl in clauses: h.update((" ".join(str(x) for x in cl)+" 0\n").encode())
    return h.hexdigest()

def run_cadical(nvars,clauses,timeout=300):
    with tempfile.NamedTemporaryFile('w',dir='.scratch',suffix='.cnf',delete=False) as fh:
        fn=fh.name
        fh.write("p cnf %d %d\n"%(nvars,len(clauses)))
        for cl in clauses: fh.write(" ".join(str(x) for x in cl)+" 0\n")
    try:
        try:
            p=subprocess.run([CADICAL,'--quiet',fn],capture_output=True,text=True,timeout=timeout)
        except subprocess.TimeoutExpired:
            return 'timeout',None
    finally:
        try: os.unlink(fn)
        except OSError: pass
    out=p.stdout
    if 's UNSATISFIABLE' in out: return 'unsat',None
    if 's SATISFIABLE' in out:
        model=set()
        for line in out.splitlines():
            if line.startswith('v '):
                for tok in line.split()[1:]:
                    x=int(tok)
                    if x>0: model.add(x)
        return 'sat',model
    return 'error',None

def recompute_scan():
    all_res=[]; summaries=[]
    for q,L in LAYERS:
        Delta=L-q; C=L-2*q; n_parts=0; crude=[]
        for lam in LB.partitions_iter(Delta,q-1):
            n_parts+=1
            h,Ppos,Pany=LB.partition_stats(lam,q)
            ms=LB.negative_m_interval(Ppos,Pany,h,q,L)
            for m in ms:
                B3=min(Pany,Ppos+m-1-h)
                assert m*Delta < B3*L
                crude.append((lam,m,h,Ppos,Pany,B3))
        bmatch=0; struct=0; residual=[]
        for lam,m,h,Ppos,Pany,B3 in crude:
            T=(m*Delta)//L+1
            Bm,cp,ct,cv=LB.bmatch_with_cover(lam,q,m)
            assert Bm<=B3 and cv==Bm
            if Bm<T:
                ok,msg=LB.check_vertex_cover(lam,q,m,cp,ct,cv,T); assert ok,msg
                bmatch+=1; continue
            rs=LB.structural_kill(lam,q,m,Delta,L,T)
            if rs: struct+=1; continue
            residual.append({'q':q,'L':L,'C':C,'Delta':Delta,'lam':list(lam),'m':m,'T':T,
                             'h':h,'Ppos':Ppos,'Pany':Pany,'Bmatch':Bm})
        all_res.extend(residual)
        summaries.append({'q':q,'L':L,'C':C,'Delta':Delta,'partitions':n_parts,
            'crude_negative_pairs':len(crude),'bmatch_kills':bmatch,'structural_kills':struct,
            'residual_pairs':len(residual),'rho_tasks':sum(r['m']-1 for r in residual)})
    return all_res,summaries

def check_kdc_witness(Slev,q,m,rho):
    w=S.kdc_violation(Slev,q,m,rho)
    if w is None: return False,'not_killed'
    a,b,r,sr,bounds=w
    assert 1<=a<=b and r==a+b+1 and r<=q-1 and sr==Slev[r]
    ds=S.allowed_divs(m,rho)
    assert [d for d,_ in bounds]==ds
    for d,bd in bounds:
        exp=d*((Slev[a]+d-1)//d+(Slev[b]+d-1)//d-1)
        assert bd==exp and bd>sr, (q,m,rho,a,b,d,bd,sr)
    return True,'ok'

def main():
    args=sys.argv[1:]; sample=25; layers_filter=None; slice_spec=None
    i=0
    while i<len(args):
        if args[i]=='--sample': sample=int(args[i+1]); i+=2
        elif args[i]=='--layers': layers_filter=set(args[i+1].split(',')); i+=2
        elif args[i]=='--slice':
            a,b=args[i+1].split('/'); slice_spec=(int(a),int(b)); i+=2
        else: raise SystemExit('unknown arg '+args[i])
    os.makedirs('.scratch',exist_ok=True)
    print('== stage 1: recompute partition scan from scratch',flush=True)
    res,summaries=recompute_scan()
    saved_res=[json.loads(l) for l in open('next_residuals.jsonl') if l.strip()]
    def rkey(r): return (r['q'],r['L'],tuple(r['lam']),r['m'],r['T'])
    sr=sorted(map(rkey,saved_res)); rr=sorted(map(rkey,res))
    assert sr==rr, 'residual set mismatch'
    assert len(res)==len(saved_res)
    saved_sum={ (s['q'],s['L']):s for s in json.load(open('next_scan_summary.json'))['layers'] }
    for s in summaries:
        t=saved_sum[(s['q'],s['L'])]
        for k in ['C','Delta','partitions','crude_negative_pairs','bmatch_kills','structural_kills','residual_pairs','rho_tasks']:
            assert s[k]==t[k], ('summary mismatch',s['q'],s['L'],k,s[k],t[k])
    # check saved invariant fields
    by_key={rkey(r):r for r in saved_res}
    for r in res:
        t=by_key[rkey(r)]
        for k in ['C','Delta','h','Ppos','Pany','Bmatch']:
            assert r[k]==t[k], ('residual field mismatch',rkey(r),k,r[k],t[k])
    for s in summaries:
        print('  layer q=%d L=%d: parts=%d crude=%d bmatch=%d struct=%d resid=%d rho_tasks=%d'%(
            s['q'],s['L'],s['partitions'],s['crude_negative_pairs'],s['bmatch_kills'],
            s['structural_kills'],s['residual_pairs'],s['rho_tasks']),flush=True)
    print('  stage 1 OK: %d layers, %d residuals'%(len(summaries),len(res)),flush=True)

    print('== stage 2: recompute KDC/Svoray filter',flush=True)
    filt=[json.loads(l) for l in open('next_filtered.jsonl') if l.strip()]
    assert len(filt)==len(saved_res)
    fmap={rkey(r):r for r in filt}
    assert len(fmap)==len(filt)
    stats=Counter(); kdc_rho_kills=0; kdc_witnesses=0
    for r in saved_res:
        k=rkey(r); rec=fmap[k]
        q,L,lam,m,T=r['q'],r['L'],tuple(r['lam']),r['m'],r['T']
        Slev=S.level_sizes(lam,q)
        alive=[]
        for rho in range(m-1):
            if S.kdc_violation(Slev,q,m,rho) is None:
                alive.append(rho)
            else:
                ok,msg=check_kdc_witness(Slev,q,m,rho); assert ok,msg
                kdc_witnesses+=1
        assert alive==rec['alive_rhos_after_kdc'], ('alive mismatch',k)
        if not alive:
            assert rec['verdict']=='KDC'; stats['KDC']+=1
        elif S.svoray_kill(m,T):
            assert rec['verdict']=='SVORAY'; stats['SVORAY']+=1
        else:
            assert rec['verdict']=='CNF'; stats['CNF_pairs']+=1; stats['CNF_tasks']+=len(alive)
        kdc_rho_kills += (m-1-len(alive))
    print('  filter stats:',dict(stats),'KDC rho kills',kdc_rho_kills,'witnesses checked',kdc_witnesses,flush=True)

    print('== stage 3: re-run exact C++ extra_filter and compare survivors',flush=True)
    pinned={}
    for line in open('extra_filter.sha256'):
        h,n=line.split(); pinned[n.strip().lstrip('./')]=h
    for n in ['extra_filter','extra_filter.cpp','completion_pref_src.cpp']:
        assert sha256_file(n)==pinned[n], ('extra_filter sha mismatch',n)
    with tempfile.NamedTemporaryFile('w',dir='.scratch',suffix='.jsonl',delete=False) as fh:
        inp=fh.name
        for r in filt:
            if r['verdict']=='CNF': fh.write(json.dumps(r)+'\n')
    out=inp+'.surv'
    subprocess.check_call(['./extra_filter',inp,out],stdout=subprocess.DEVNULL)
    surv={ (r['q'],r['L'],tuple(r['lam']),r['m'],r['T']) for r in (json.loads(l) for l in open(out) if l.strip())}
    os.unlink(inp); os.unlink(out)
    final=[json.loads(l) for l in open('next_final.jsonl') if l.strip()]
    assert len(final)==len(filt)
    fmap2={rkey(r):r for r in final}
    extra=0; cnf=0
    for r in filt:
        k=rkey(r); t=fmap2[k]
        for fld in ['alive_rhos_after_kdc','q','L','lam','m','T','h','Ppos','Pany','Bmatch','C','Delta']:
            assert r[fld]==t[fld], ('next_final field mismatch',k,fld)
        if r['verdict']=='CNF':
            if k in surv: assert t['verdict']=='CNF'; cnf+=1
            else: assert t['verdict']=='EXTRA'; extra+=1
        else:
            assert t['verdict']==r['verdict']
    assert extra+cnf==stats['CNF_pairs']
    print('  extra_filter survivors=%d extra_kills=%d'%(cnf,extra),flush=True)

    print('== stage 4: task coverage',flush=True)
    tasks=[json.loads(l) for l in open('certs_next/tasks.jsonl') if l.strip()]
    need=Counter(); pair_info={}
    for r in final:
        if r['verdict']!='CNF': continue
        k=(r['q'],r['L'],tuple(r['lam']),r['m'],r['T'])
        pair_info[k]=r
        for rho in r['alive_rhos_after_kdc']:
            need[k+(rho,)]+=1
    got=Counter()
    for t in tasks:
        k=(t['q'],t['L'],tuple(t['lam']),t['m'],t['T'],t['rho'])
        got[k]+=1
        assert t['status'] in ('unsat','empty'), ('bad status',k,t['status'])
    if got!=need:
        miss=list((need-got).items())[:5]; ext=list((got-need).items())[:5]
        raise AssertionError(('coverage mismatch',miss,ext))
    assert all(v==1 for v in got.values())
    tstatus=Counter(t['status'] for t in tasks)
    print('  coverage OK: %d tasks (%d CNF pairs); statuses=%s'%(len(tasks),len(pair_info),dict(tstatus)),flush=True)
    per_layer={}
    for (q,L) in LAYERS:
        ls=[t for t in tasks if t['q']==q and t['L']==L]
        per_layer[(q,L)]={'tasks':len(ls),'unsat':sum(1 for t in ls if t['status']=='unsat'),
                          'empty':sum(1 for t in ls if t['status']=='empty')}
        print('  q=%d L=%d tasks=%d unsat=%d empty=%d'%(q,L,len(ls),per_layer[(q,L)]['unsat'],per_layer[(q,L)]['empty']),flush=True)

    print('== stage 5: sample task rebuild + SHA + cadical UNSAT (%s per layer)'%('all' if sample<0 else sample),flush=True)
    by_layer_tasks={}
    for t in tasks: by_layer_tasks.setdefault((t['q'],t['L']),[]).append(t)
    checked=0; checked_unsat=0; checked_empty=0
    for (q,L) in LAYERS:
        if layers_filter is not None and str(q) not in layers_filter: continue
        ls=sorted(by_layer_tasks.get((q,L),[]),key=lambda t:(t['m'],t['rho'],t['lam']))
        if slice_spec is not None:
            si,sn=slice_spec
            ls=[t for idx,t in enumerate(ls) if idx % sn == si]
        if sample<0 or sample>=len(ls): sel=ls
        elif len(ls)==0: sel=[]
        else:
            empt=[t for t in ls if t['status']=='empty']
            uns=[t for t in ls if t['status']=='unsat']
            if sample>=len(uns): chosen=uns
            else:
                step=max(1,len(uns)//sample)
                chosen=[uns[min(len(uns)-1,i*step)] for i in range(sample)][:len(uns)]
                seen=set(); chosen=[x for x in chosen if not (id(x) in seen or seen.add(id(x)))]
            sel=empt+chosen
        for t in sel:
            k=(t['q'],t['L'],tuple(t['lam']),t['m'],t['T'],t['rho'])
            res=LB.build_kunz_cnf(k[2],k[0],k[3],k[5],k[4])
            if res is None:
                assert t['status']=='empty', ('expected empty mismatch',k)
                checked+=1; checked_empty+=1; continue
            nv,clauses,var,y,dom,b=res
            assert t['status']=='unsat', ('expected unsat',k)
            sha=cnf_sha(nv,clauses)
            assert t.get('cnf_sha256')==sha, ('sha mismatch',k)
            assert t.get('nvars')==nv and t.get('nclauses')==len(clauses), ('size mismatch',k)
            st,model=run_cadical(nv,clauses)
            assert st=='unsat', ('non-unsat',k,st)
            if model is not None:
                ok,D,W,d,dec,err=LB.decode_and_check_kunz(model,var,dom,b,k[0],k[3],k[5],k[2],k[4])
                raise AssertionError(('SAT witness',k,ok,D,W,err))
            checked+=1; checked_unsat+=1
            if checked % 500 == 0:
                print('    ... %d tasks verified so far'%checked,flush=True)
        print('  layer q=%d L=%d: sampled %d tasks verified'%(q,L,len(sel)),flush=True)
    print('  sample OK: %d tasks (%d unsat, %d empty)'%(checked,checked_unsat,checked_empty),flush=True)
    files=['lib.py','sumset_lib.py','extra_filter','extra_filter.cpp','completion_pref_src.cpp',
           'scan_only.py','filter_next.py','run_filtered.py','verify_next.py',
           'next_residuals.jsonl','next_filtered.jsonl','next_final.jsonl','certs_next/tasks.jsonl']
    print('== SHA256 ==')
    for f in files:
        if os.path.exists(f): print(sha256_file(f),f)
    print('ALL NEXT-LAYER CHECKS PASSED')
if __name__=='__main__': main()
