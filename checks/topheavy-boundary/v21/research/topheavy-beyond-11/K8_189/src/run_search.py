#!/usr/bin/env python3
"""Deterministic resumable exact search driver for the 189 K=8 signatures.

Runs the byte-identical inherited search_k.cpp binary (compiled fresh in
build/search_k) over every reduced case in data/k8_189_cases.txt, one case
per process invocation (single rho, single p4, forced=0, no node cap).
Deterministic sharding: case idx (0-based in sorted order) -> idx % NSHARDS.
Outputs (canonical, one line per completed case, flushed):
  outputs/shard_XX_of_NN.txt
Line format:
  CASE8 a=A a3=B a4=C de=D rho=R p4=P dmax=Q m=M nodes=N leaves=L found=F D=[...]
Any found>0 stops immediately and writes raw stdout to outputs/FOUND_ALERT.txt.
Exact Python integers only; no floating point in any assertion (the search
binary's timing string is ignored in canonical output).
"""
import os, sys, re, subprocess, argparse, time

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
DATA = os.path.join(PKG, "data")
OUT = os.path.join(PKG, "outputs")
WORK = os.path.join(PKG, "work")
BIN = os.path.join(PKG, "build", "search_k")
K = 8

CASE_RE = re.compile(r"^CASE m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+)( CAPPED)? D=\[([0-9,]+)\]$")
TOTAL_RE = re.compile(r"^TOTAL K=(\d+) sig=\((\d+),(\d+),(\d+)\) def=(\d+) p4=(\d+) forced=(\d+) cases=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) time=([0-9.]+)( CAPPED)?$")
CANON_RE = re.compile(r"^CASE8 a=(\d+) a3=(\d+) a4=(\d+) de=(\d+) rho=(\d+) p4=(\d+) dmax=(\d+) m=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$")

def load_cases():
    cases = []
    for ln in open(os.path.join(DATA, "k8_189_cases.txt")):
        p = ln.split()
        if not p: continue
        assert p[0] == "nonforced"
        a, a3, a4, de, rho, p4, dmax, nallow = map(int, p[1:9])
        cases.append(dict(a=a, a3=a3, a4=a4, de=de, rho=rho, p4=p4,
                          dmax=dmax, nallow=nallow, m=K+1+a+a3+a4+p4))
    assert len(cases) == len(set((c["a"], c["a3"], c["a4"], c["rho"], c["p4"]) for c in cases))
    return cases

def load_allowed():
    allow = {}
    for ln in open(os.path.join(DATA, "k8_189_allowed.txt")):
        p = ln.split()
        if not p: continue
        a, a3, a4, rho, p4 = map(int, p[:5])
        assert p[5] == "nonforced"
        U, V, W = map(int, p[6:9])
        allow.setdefault((a, a3, a4, rho, p4), []).append((U, V, W))
    return allow

def canonical_line(c, nodes, leaves, found, D):
    return ("CASE8 a=%d a3=%d a4=%d de=%d rho=%d p4=%d dmax=%d m=%d nodes=%d leaves=%d found=%d D=[%s]"
            % (c["a"], c["a3"], c["a4"], c["de"], c["rho"], c["p4"], c["dmax"],
               c["m"], nodes, leaves, found, ",".join(map(str, D))))

def parse_existing(path):
    keys = {}
    if os.path.exists(path):
        for ln in open(path):
            ln = ln.strip()
            if not ln: continue
            mm = CANON_RE.match(ln)
            assert mm, ("bad saved line", path, ln[:120])
            a, a3, a4, de, rho, p4, dmax, m, nodes, leaves, found = map(int, mm.groups()[:11])
            D = list(map(int, mm.group(12).split(",")))
            assert len(D) == K+1 and D[0] == 1 and sum(D) == nodes
            key = (a, a3, a4, rho, p4)
            assert key not in keys
            keys[key] = (nodes, leaves, found, dmax)
    return keys

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--num-shards", type=int, default=32)
    ap.add_argument("--shard-index", type=int, default=None)
    ap.add_argument("--binary", default=BIN)
    ap.add_argument("--max-cases", type=int, default=None)
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    os.makedirs(WORK, exist_ok=True)
    cases = load_cases()
    allowed = load_allowed()
    for c in cases:
        key = (c["a"], c["a3"], c["a4"], c["rho"], c["p4"])
        assert key in allowed and len(allowed[key]) == c["nallow"]
        assert c["dmax"] == 36 - min(c["a"] + U for (U, V, W) in allowed[key])
    shards = [args.shard_index] if args.shard_index is not None else list(range(args.num_shards))
    total_done = 0
    t_start = time.time()
    for si in shards:
        outp = os.path.join(OUT, "shard_%02d_of_%02d.txt" % (si, args.num_shards))
        done = parse_existing(outp)
        allow_tmp = os.path.join(WORK, "allow_tmp_%02d.txt" % si)
        ndone = 0; nodes_sum = 0
        with open(outp, "a") as fout:
            for idx, c in enumerate(cases):
                if idx % args.num_shards != si:
                    continue
                key = (c["a"], c["a3"], c["a4"], c["rho"], c["p4"])
                if key in done:
                    nodes_sum += done[key][0]
                    continue
                al = allowed[key]
                with open(allow_tmp, "w") as af:
                    for U, V, W in al:
                        af.write("%d %d %d %d %d nonforced %d %d %d\n"
                                 % (c["a"], c["a3"], c["a4"], c["rho"], c["dmax"], U, V, W))
                cmd = [args.binary, str(K), str(c["a"]), str(c["a3"]), str(c["a4"]),
                       str(c["de"]), str(c["rho"]), str(c["rho"]), str(c["p4"]),
                       "0", str(c["dmax"]), "-1", allow_tmp]
                r = subprocess.run(cmd, capture_output=True, text=True)
                if r.returncode != 0:
                    sys.stderr.write("search failed rc=%d cmd=%r\n%s\n%s\n" % (r.returncode, cmd, r.stdout, r.stderr))
                    return 2
                case_lines = [L for L in r.stdout.splitlines() if L.startswith("CASE ")]
                total_lines = [L for L in r.stdout.splitlines() if L.startswith("TOTAL ")]
                assert len(case_lines) == 1 and len(total_lines) == 1, (c, r.stdout[:500])
                mc = CASE_RE.match(case_lines[0]); mt = TOTAL_RE.match(total_lines[0])
                assert mc and mt, (case_lines[0], total_lines[0])
                m, rho, nodes, leaves, found = int(mc.group(1)), int(mc.group(2)), int(mc.group(3)), int(mc.group(4)), int(mc.group(5))
                capped_c = bool(mc.group(6)); D = list(map(int, mc.group(7).split(",")))
                K2, ta, ta3, ta4, de2, p4b, forced, cases_c, nodes_t, leaves_t, found_t = map(int, mt.groups()[:11])
                capped_t = bool(mt.group(13))
                assert not capped_c and not capped_t, ("CAPPED", c)
                assert (K2, ta, ta3, ta4, de2, p4b, forced, cases_c) == (K, c["a"], c["a3"], c["a4"], c["de"], c["p4"], 0, 1)
                assert m == c["m"] and rho == c["rho"]
                assert (nodes, leaves, found) == (nodes_t, leaves_t, found_t)
                assert len(D) == K+1 and D[0] == 1 and sum(D) == nodes and all(x >= 0 for x in D)
                if found > 0:
                    alert = os.path.join(OUT, "FOUND_ALERT.txt")
                    with open(alert, "a") as af:
                        af.write("# case a=%d a3=%d a4=%d de=%d rho=%d p4=%d dmax=%d\n"
                                 % (c["a"], c["a3"], c["a4"], c["de"], c["rho"], c["p4"], c["dmax"]))
                        af.write(r.stdout)
                    print("FOUND>0 in case", c, "->", alert)
                    return 3
                line = canonical_line(c, nodes, leaves, found, D)
                fout.write(line + "\n"); fout.flush()
                done[key] = (nodes, leaves, found, c["dmax"])
                ndone += 1; nodes_sum += nodes; total_done += 1
                if not args.quiet and ndone % 25 == 0:
                    print("shard %02d: %d new done, %d nodes, elapsed %.1fs" % (si, ndone, nodes_sum, time.time()-t_start), flush=True)
                if args.max_cases is not None and ndone >= args.max_cases:
                    break
        if not args.quiet:
            print("SHARD %02d/%02d done_new=%d total_in_shard=%d nodes=%d elapsed=%.1fs"
                  % (si, args.num_shards, ndone, len(done), nodes_sum, time.time()-t_start), flush=True)
    print("RUN_SEARCH_COMPLETE new_cases=%d elapsed=%.1fs" % (total_done, time.time()-t_start))
    return 0

if __name__ == "__main__":
    sys.exit(main())
