#!/usr/bin/env python3
"""Validate deterministic shard outputs of search_k8_gen and build canonical
merged certificate + summary JSON. Exact Python integers / SHA-256 only."""
import os, sys, re, json, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
DATA = os.path.join(PKG, "data")
OUT = os.path.join(PKG, "outputs")
K = 8
NSH = 32
PAT = re.compile(r"^CASE8 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")
CANON = re.compile(r"^CASE8 a=(\d+) a3=(\d+) a4=(\d+) de=(\d+) rho=(\d+) p4=(\d+) dmax=(\d+) m=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$")

def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()

def main():
    cases = []
    for ln in open(os.path.join(DATA, "k8_189_cases.txt")):
        p = ln.split()
        if not p: continue
        cat = p[0]; assert cat == "nonforced"
        a, a3, a4, de, rho, p4, dmax, nallow = map(int, p[1:9])
        cases.append(dict(a=a, a3=a3, a4=a4, de=de, rho=rho, p4=p4, dmax=dmax,
                          nallow=nallow, m=K+1+a+a3+a4+p4))
    assert len(cases) == 3968
    keyidx = {}
    for i, c in enumerate(cases):
        key = (c["a"], c["a3"], c["a4"], c["rho"], c["p4"])
        assert key not in keyidx
        keyidx[key] = i
    lines = {}
    shard_stats = {}
    for s in range(NSH):
        fn = os.path.join(OUT, "shard_%02d_of_%02d.txt" % (s, NSH))
        got = 0; nodes = 0
        for ln in open(fn):
            ln = ln.strip()
            if not ln: continue
            m = PAT.match(ln)
            assert m, (fn, ln[:120])
            a, a3, a4, de, rho, p4, dmax, n, l, f = map(int, m.groups()[:10])
            D = list(map(int, m.group(11).split(",")))
            rest = m.group(12)
            key = (a, a3, a4, rho, p4)
            assert key in keyidx, (fn, "foreign key", key)
            idx = keyidx[key]
            assert idx % NSH == s, (fn, "wrong shard", key, idx, s)
            assert key not in lines, (fn, "duplicate key", key)
            c = cases[idx]
            assert de == c["de"] and dmax == c["dmax"], (fn, key)
            assert len(D) == K+1 and D[0] == 1 and sum(D) == n and all(x >= 0 for x in D), (fn, key, D, n)
            assert l == 0 and f == 0, (fn, key, l, f)
            assert "CAPPED" not in rest, (fn, key)
            lines[key] = ln
            got += 1; nodes += n
        assert got == len(range(s, len(cases), NSH)), (s, got)
        shard_stats["shard_%02d_of_%02d.txt" % (s, NSH)] = dict(cases=got, nodes=nodes, sha256=sha(fn))
    assert len(lines) == len(cases), (len(lines), len(cases))
    canon_lines = []
    for c in cases:
        key = (c["a"], c["a3"], c["a4"], c["rho"], c["p4"])
        canon_lines.append(lines[key] + "\n")
    canon_text = "".join(canon_lines)
    canon_fn = os.path.join(OUT, "k8_189_canonical.txt")
    with open(canon_fn, "w") as f:
        f.write(canon_text)
    total_nodes = sum(v["nodes"] for v in shard_stats.values())
    summary = dict(
        total_cases=len(cases), unique_keys=len(lines), nshards=NSH,
        total_nodes=total_nodes, leaves_total=0, found_total=0, capped=0,
        p4_cases={"0": sum(1 for c in cases if c["p4"] == 0),
                  "1": sum(1 for c in cases if c["p4"] == 1)},
        max_nodes_case=max(int(PAT.match(v).group(8)) for v in lines.values()),
        canonical_sha256=sha(canon_fn),
        canonical_file="outputs/k8_189_canonical.txt",
        shard_stats=shard_stats)
    with open(os.path.join(OUT, "k8_189_summary.json"), "w") as f:
        json.dump(summary, f, indent=2, sort_keys=True)
    print("merged %d cases from %d shards: total_nodes=%d canonical_sha256=%s"
          % (len(cases), NSH, total_nodes, summary["canonical_sha256"]))
    return 0

if __name__ == "__main__":
    sys.exit(main())
