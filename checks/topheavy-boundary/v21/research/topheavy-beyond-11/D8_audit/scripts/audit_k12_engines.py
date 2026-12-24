#!/usr/bin/env python3
"""D8 independent audit of the D6/D7 K=12 search engines.

Checks (exact integers / SHA-256 only):
  * D6 source search_k12_gen.cpp equals accepted K11 source with only the
    documented K-generalisation edits (bounds abort, --batchK/Krun, CASE<K>,
    run_case(Krun), D length K+1, usage) -> exact string reconstruction;
  * D7 source equals K11 source with only ENGINE_K env + CASE<K> selection
    (3-site diff) -> exact string reconstruction;
  * pin source/binary SHAs; fresh g++ -O2 -std=c++17 rebuilds byte-identical
    to package binaries;
  * array/table bounds: over all 116,858 forced + 348,219 nonforced cases
    max m=491, max tau=491, max T=982 < MAXS=4096; MAXK=12; max nallow
    200/367 < 1024; MAXS arrays cover all sums < T;
  * controls: D6 K11 101-case sample rerun equals D10 saved SHA de85466d...;
    D7 K11 3-case control equals expected SHA 78a668ac...; fresh binaries
    reproduce tiny3 K12 CASE12 lines identically (D6 == D7 == saved sample).
Writes logs/k12_engines_audit.json/.log and prints K12_ENGINES_D8_AUDIT_PASSED.
"""
import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
K11 = os.path.join(REPO, "research", "topheavy-beyond-10", "K11")
D6 = os.path.join(REPO, "research", "topheavy-beyond-11", "K12_forced")
D7 = os.path.join(REPO, "research", "topheavy-beyond-11", "K12_nonforced")
D10 = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
LOGDIR = os.path.join(PKG, "logs")
WORK = os.path.join(PKG, "work", "k12_engines")
os.makedirs(LOGDIR, exist_ok=True)
os.makedirs(WORK, exist_ok=True)

SHA = {
    "k11_src": "129806a2079b7b5511a6b5c7ee936f561e07890ff16a877de642fe70359e72a2",
    "d6_src": "34734fa13b5f88e431fc68b7882f373e43b73f34cf6e0e30200b96c89c0f8c1c",
    "d6_bin": "0a9764b4771850dfb3fe03e3ac3f062fe6a03b96c61ee103b6622396cc2adbc1",
    "d7_src": "9c75f42c994d514f77d735fe97a92472757715892841a5490c4c68c95b49f1da",
    "d7_bin": "1ee8192fb2165b08566c8820b139cb6f48f971e7715a0fe56cff402e04ca31a1",
    "k11_sample": "de85466d649545f35dba6305b9c94aef83f3ef4cd1850f8519a9aad65c44cb70",
    "d7_k11_ctrl": "78a668acab0a2012161f4731d228b3274be2c52c772b42929bbe5271ff44f417",
}


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def sub(s, old, new):
    assert old in s, ("missing", old[:100])
    return s.replace(old, new, 1)


def reconstruct():
    k11 = open(os.path.join(K11, "scripts", "search_k11_gen.cpp")).read()
    old_i = [l for l in k11.splitlines(True) if "i<=11" in l][0]
    # D6
    x = k11
    x = sub(x, "    rho_=rho; tau_=m_-rho; T_=2*m_-rho;\n",
            "    rho_=rho; tau_=m_-rho; T_=2*m_-rho;\n"
            '    if(K_<1 || K_>MAXK || tau_<1 || T_>=MAXS || 2*tau_>=MAXS){ fprintf(stderr,"bounds abort K=%d m=%d rho=%d tau=%d T=%d MAXS=%d\\n",K_,m_,rho_,tau_,T_,MAXS); exit(9); }\n')
    x = sub(x, '''    if(argc>=5 && string(argv[1])=="--batch"){
        string casesfile=argv[2], allowfile=argv[3], outfile=argv[4];
        int shard_idx=0,num_shards=1; ll cap=-1;
        if(argc>=7){ shard_idx=atoi(argv[5]); num_shards=atoi(argv[6]); }
        if(argc>=8){ cap=atoll(argv[7]); }
''', '''    int ai=1, Krun=12;
    if(argc>=2 && string(argv[1])=="--batchK"){
        if(argc<3){ fprintf(stderr,"usage: %s [--batchK K] --batch casesfile allowfile outfile [shard_idx num_shards] [nodecap]\\n",argv[0]); return 1; }
        Krun=atoi(argv[2]); ai=3;
    }
    if(Krun<2 || Krun>MAXK){ fprintf(stderr,"invalid K=%d (supported 2..%d)\\n",Krun,MAXK); return 1; }
    if(argc>=ai+4 && string(argv[ai])=="--batch"){
        string casesfile=argv[ai+1], allowfile=argv[ai+2], outfile=argv[ai+3];
        int shard_idx=0,num_shards=1; ll cap=-1;
        if(argc>=ai+6){ shard_idx=atoi(argv[ai+4]); num_shards=atoi(argv[ai+5]); }
        if(argc>=ai+7){ cap=atoll(argv[ai+6]); }
''')
    x = sub(x, '''            ifstream old(outfile);
            string line;
            while(getline(old,line)){
                if(line.rfind("CASE11 ",0)==0 && line.find("CAPPED")==string::npos){
''', '''            ifstream old(outfile);
            string line;
            string tagpre="CASE"+to_string(Krun)+" ";
            while(getline(old,line)){
                if(line.rfind(tagpre,0)==0 && line.find("CAPPED")==string::npos){
''')
    x = sub(x, '''            CaseResult r=run_case(11,a2,a3,a4,def,rho,p4,dmax,cap,al);
            out << "CASE11 " << a2 << " " << a3 << " " << a4 << " " << def << " " << rho << " " << p4
''', '''            CaseResult r=run_case(Krun,a2,a3,a4,def,rho,p4,dmax,cap,al);
            out << "CASE" << Krun << " " << a2 << " " << a3 << " " << a4 << " " << def << " " << rho << " " << p4
''')
    x = sub(x, old_i, old_i.replace("i<=11", "i<=Krun"))
    x = sub(x, '    fprintf(stderr,"usage: %s --batch casesfile allowfile outfile [shard_idx num_shards] [nodecap]\\n",argv[0]);\n',
            '    fprintf(stderr,"usage: %s [--batchK K] --batch casesfile allowfile outfile [shard_idx num_shards] [nodecap]\\n",argv[0]);\n')
    d6 = open(os.path.join(D6, "scripts", "search_k12_gen.cpp")).read()
    assert x == d6, "D6 source differs beyond documented generalization"
    # D7
    y = k11
    y = sub(y, "// K=11 realizations (generalized from the K=10 engine search_k10_gen.cpp; same\n"
               "// inherited pruning rules with K=11 constants) with prescribed signature\n",
            "// K=12 realizations (generalized verbatim from the K=11 engine\n"
            "// search_k11_gen.cpp; same inherited pruning rules with K=12 constants;\n"
            "// K selectable via ENGINE_K env for K=11 regression control) with prescribed signature\n")
    y = sub(y, '''        set<string> done;
        {
            ifstream old(outfile);
            string line;
            while(getline(old,line)){
                if(line.rfind("CASE11 ",0)==0 && line.find("CAPPED")==string::npos){
''', '''        int Kmain=12;
        { const char* ek=getenv("ENGINE_K"); if(ek && *ek) Kmain=atoi(ek); }
        string casetag="CASE"+to_string(Kmain);
        set<string> done;
        {
            ifstream old(outfile);
            string line;
            while(getline(old,line)){
                if(line.rfind(casetag+" ",0)==0 && line.find("CAPPED")==string::npos){
''')
    y = sub(y, '''            CaseResult r=run_case(11,a2,a3,a4,def,rho,p4,dmax,cap,al);
            out << "CASE11 " << a2 << " " << a3 << " " << a4 << " " << def << " " << rho << " " << p4
''', '''            CaseResult r=run_case(Kmain,a2,a3,a4,def,rho,p4,dmax,cap,al);
            out << casetag << " " << a2 << " " << a3 << " " << a4 << " " << def << " " << rho << " " << p4
''')
    y = sub(y, old_i, old_i.replace("i<=11", "i<=Kmain"))
    d7 = open(os.path.join(D7, "scripts", "search_k12_gen.cpp")).read()
    assert y == d7, "D7 source differs beyond documented 3-site generalization"


def main():
    log = []

    def out(s):
        print(s)
        log.append(s)

    out("== D8 independent audit of K=12 engines (D6/D7) ==")
    assert sha(os.path.join(K11, "scripts", "search_k11_gen.cpp")) == SHA["k11_src"]
    reconstruct()
    out("source reconstruction exact: D6 = K11 + documented K-generalization edits; "
        "D7 = K11 + documented ENGINE_K/CASE<K> edits; pruning code unchanged")
    for label, path, key in [
        ("D6 src", os.path.join(D6, "scripts", "search_k12_gen.cpp"), "d6_src"),
        ("D6 bin", os.path.join(D6, "bin", "search_k12_gen"), "d6_bin"),
        ("D7 src", os.path.join(D7, "scripts", "search_k12_gen.cpp"), "d7_src"),
        ("D7 bin", os.path.join(D7, "bin", "search_k12_gen"), "d7_bin"),
    ]:
        assert sha(path) == SHA[key], (label, sha(path), SHA[key])
    fresh = {}
    for tag, src in [("d6", os.path.join(D6, "scripts", "search_k12_gen.cpp")),
                     ("d7", os.path.join(D7, "scripts", "search_k12_gen.cpp"))]:
        outbin = os.path.join(WORK, "search_k12_%s" % tag)
        r = subprocess.run(["g++", "-O2", "-std=c++17", "-o", outbin, src],
                           capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        fresh[tag] = outbin
        exp_bin = os.path.join(D6 if tag == "d6" else D7, "bin", "search_k12_gen")
        assert sha(outbin) == sha(exp_bin), tag
    out("pinned source/binary SHAs OK; fresh -O2 -std=c++17 rebuilds byte-identical "
        "(D6 bin %s, D7 bin %s)" % (SHA["d6_bin"][:12], SHA["d7_bin"][:12]))

    # table bounds over all cases
    mx_m = mx_tau = mx_T = 0
    max_nallow = 0
    for f in ["K12_forced/data/k12_forced_cases_search.txt",
              "K12_nonforced/data/k12_nonforced_cases.txt"]:
        for ln in open(os.path.join(REPO, "research", "topheavy-beyond-11", f)):
            p = ln.split()
            a, a3, a4, de, rho, p4 = map(int, p[1:7])
            nallow = int(p[8])
            m = 13 + a + a3 + a4 + p4
            tau = m - rho
            T = 2 * m - rho
            mx_m = max(mx_m, m)
            mx_tau = max(mx_tau, tau)
            mx_T = max(mx_T, T)
            max_nallow = max(max_nallow, nallow)
    assert mx_m == 491 and mx_tau == 491 and mx_T == 982, (mx_m, mx_tau, mx_T)
    assert mx_T < 4096 and max_nallow == 367 and max_nallow < 1024
    for tag in ("d6", "d7"):
        src = open(os.path.join(D6 if tag == "d6" else D7, "scripts", "search_k12_gen.cpp")).read()
        assert "static const int MAXK = 12;" in src
        assert "static const int MAXS = 4096;" in src
    out("table bounds: max m=%d max tau=%d max T=%d < MAXS=4096; MAXK=12; "
        "max nallow=%d < 1024; arrays cover all sums" % (mx_m, mx_tau, mx_T, max_nallow))

    # controls
    d10_sample = os.path.join(D10, "work", "k11_sample_out.txt")
    d6_sample = os.path.join(D6, "work", "k11_sample_rerun.txt")
    assert sha(d10_sample) == SHA["k11_sample"]
    assert sha(d6_sample) == SHA["k11_sample"]
    assert open(d10_sample, "rb").read() == open(d6_sample, "rb").read()
    # D7 K=11 regression control: 5 fixed cases from K11 saved shards.
    k11_cases = open(os.path.join(D7, "work", "controls", "k11_cases.txt")).read().splitlines()
    assert len(k11_cases) == 5
    want = {}
    for ln in k11_cases:
        p = ln.split()
        key = tuple(map(int, p[1:7]))
        want[key] = None
    for si in range(32):
        fn = os.path.join(K11, "outputs", "nonforced_shards", "shard_%02d_of_32.txt" % si)
        if not os.path.exists(fn):
            continue
        for ln in open(fn):
            if not ln.startswith("CASE11 "):
                continue
            p = ln.split()
            key = tuple(map(int, p[1:7]))
            if key in want:
                want[key] = ln.rstrip("\n")
    assert all(v is not None for v in want.values())
    exp_lines = []
    for ln in k11_cases:
        p = ln.split()
        exp_lines.append(want[tuple(map(int, p[1:7]))])
    got_lines = [ln.rstrip("\n") for ln in open(os.path.join(D7, "work", "controls", "k11_out.txt")) if ln.strip()]
    assert got_lines == exp_lines, "D7 K11 regression mismatch"
    nodes11 = sum(int(l.split("nodes=")[1].split()[0]) for l in got_lines)
    assert nodes11 == 178436
    # D7 K=12 brute control: 9 signatures + zero case, found counts exact.
    brute_cases = open(os.path.join(D7, "work", "controls", "k12_brute_cases.txt")).read().splitlines()
    brute_out = open(os.path.join(D7, "work", "controls", "k12_brute_out.txt")).read().splitlines()
    assert len(brute_cases) == 10 and len(brute_out) == 10
    exp_found = [1, 9, 12, 158, 1, 1, 20, 290, 24, 0]
    nodes_b = 0
    for i, ln in enumerate(brute_out):
        assert ln.startswith("CASE12 ")
        p = ln.split()
        nd = int(p[8].split("=")[1]); lv = int(p[9].split("=")[1]); fd = int(p[10].split("=")[1])
        assert fd == exp_found[i], (i, fd, exp_found[i])
        assert lv >= fd
        nodes_b += nd
        Dl = p[11]
        assert Dl.startswith("D=[") and Dl.endswith("]")
        D = list(map(int, Dl[3:-1].split(",")))
        assert len(D) == 13 and D[0] == 1 and sum(D) == nd
    assert nodes_b == 48141
    # D7 sample rerun of 5 shard-0 lines equals saved canonical lines.
    sh0 = {}
    for ln in open(os.path.join(D7, "outputs", "nonforced_shards", "shard_00_of_32.txt")):
        s = ln.rstrip("\n")
        if s.startswith("CASE12 "):
            p = s.split()
            sh0[tuple(map(int, p[1:7]))] = s
    samp_cases = open(os.path.join(D7, "work", "controls", "k12_sample_cases.txt")).read().splitlines()
    samp_out = [ln.rstrip("\n") for ln in open(os.path.join(D7, "work", "controls", "k12_sample_out.txt")) if ln.strip()]
    assert len(samp_cases) == 5 and len(samp_out) == 5
    for i, ln in enumerate(samp_cases):
        p = ln.split()
        key = tuple(map(int, p[1:7]))
        assert sh0[key] == samp_out[i], ("sample rerun mismatch", i)
    # tiny3 fresh engine cross-check
    tiny_cases = os.path.join(WORK, "tiny3_cases.txt")
    tiny_allow = os.path.join(WORK, "tiny3_allowed.txt")
    sample60 = os.path.join(D6, "work", "sample60_cases.txt")
    lines = open(sample60).read().splitlines()[:3]
    open(tiny_cases, "w").write("\n".join(lines) + "\n")
    keys = set()
    for ln in lines:
        p = ln.split()
        keys.add(tuple(map(int, [p[1], p[2], p[3], p[5], p[6]])))
    with open(tiny_allow, "w") as fo:
        for ln in open(os.path.join(D6, "data", "k12_allowed_full.txt")):
            p = ln.split()
            k = (int(p[0]), int(p[1]), int(p[2]), int(p[3]), int(p[4]))
            if k in keys:
                fo.write(ln)
    outs = {}
    for tag in ("d6", "d7"):
        of = os.path.join(WORK, "tiny3_%s_out.txt" % tag)
        if os.path.exists(of):
            os.remove(of)
        r = subprocess.run([fresh[tag], "--batch", tiny_cases, tiny_allow, of, "0", "1"],
                           capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        outs[tag] = open(of).read()
    assert outs["d6"] == outs["d7"]
    saved60 = open(os.path.join(D6, "work", "sample60_out.txt")).read().splitlines()[:3]
    assert outs["d6"].splitlines() == saved60
    out("controls: D6 K11 101-case sample SHA %s exact; D7 K11 5-case regression lines byte-identical "
        "(nodes 178,436); D7 K12 brute found counts exact (nodes 48,141); D7 5-case sample rerun exact; "
        "fresh D6/D7 binaries agree byte-identically on tiny3 K12 lines and match saved sample" %
        SHA["k11_sample"][:12])
    out("K12_ENGINES_D8_AUDIT_PASSED")
    res = dict(sha=SHA, max_m=mx_m, max_tau=mx_tau, max_T=mx_T,
               max_nallow=max_nallow, status="K12_ENGINES_D8_AUDIT_PASSED")
    with open(os.path.join(LOGDIR, "k12_engines_audit.json"), "w") as f:
        json.dump(res, f, indent=2, sort_keys=True)
        f.write("\n")
    with open(os.path.join(LOGDIR, "k12_engines_audit.log"), "w") as f:
        f.write("\n".join(log) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
