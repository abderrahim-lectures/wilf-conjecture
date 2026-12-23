#!/usr/bin/env python3
"""Deterministic resumable shard runner with a wall-time budget.

Runs one shard process at a time (single-threaded: OMP_NUM_THREADS=1),
skips any shard whose saved log has a valid DONE line matching q and the
exact deterministic row count, and stops launching new shards once the
elapsed wall reaches --budget-s.  Logs are written atomically (tmp+rename).
All counts are exact Python integers.
"""
import argparse, os, re, subprocess, sys, time

DONE_RE = re.compile(
    r"^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)(?: time=.*)?$")

def parse_log(path):
    ms = []
    with open(path) as f:
        for line in f:
            m = DONE_RE.match(line.strip())
            if m:
                ms.append(tuple(map(int, m.groups())))
    return ms

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shards", required=True)
    ap.add_argument("--logs", required=True)
    ap.add_argument("--bin", required=True)
    ap.add_argument("--q", type=int, default=7)
    ap.add_argument("--budget-s", type=float, default=600.0)
    a = ap.parse_args()
    t0 = time.time()
    files = sorted(os.listdir(a.shards))
    total = len(files)
    done = 0
    ran = 0
    for name in files:
        if not name.startswith("s"):
            continue
        shard = os.path.join(a.shards, name)
        log = os.path.join(a.logs, f"search_{name}.out")
        exp_rows = sum(1 for _ in open(shard, "rb"))
        if os.path.exists(log):
            ms = parse_log(log)
            if len(ms) == 1 and ms[0][0] == a.q and ms[0][1] == exp_rows and ms[0][3] == 0 and ms[0][4] == 0 and ms[0][5] == 0:
                done += 1
                continue
            raise RuntimeError(f"existing malformed log {log}: {ms}")
        elapsed = time.time() - t0
        if elapsed >= a.budget_s:
            print(f"CHUNK_STOP_BUDGET ran={ran} completed={done}/{total} elapsed={elapsed:.1f}s", flush=True)
            return 0
        env = os.environ.copy()
        env["OMP_NUM_THREADS"] = "1"
        r = subprocess.run([a.bin, str(a.q), shard], capture_output=True, text=True, env=env)
        if r.returncode != 0:
            print(f"SHARD_FAIL {name} rc={r.returncode} stderr={r.stderr[-500:]}", flush=True)
            return 1
        ms = []
        for line in r.stdout.splitlines():
            m = DONE_RE.match(line.strip())
            if m:
                ms.append(tuple(map(int, m.groups())))
        if len(ms) != 1:
            print(f"SHARD_BAD_OUTPUT {name}: {r.stdout[-500:]}", flush=True)
            return 1
        q, rows, nodes, leaves, valid, found = ms[0]
        if q != a.q or rows != exp_rows:
            print(f"SHARD_BAD_QR {name}: {ms[0]} exp_rows={exp_rows}", flush=True)
            return 1
        tmp = log + f".tmp.{os.getpid()}"
        with open(tmp, "w") as f:
            f.write(r.stdout)
        os.replace(tmp, log)
        ran += 1
        done += 1
        print(f"{name} DONE rows={rows} nodes={nodes} leaves={leaves} valid={valid} found={found} elapsed={time.time()-t0:.1f}s", flush=True)
        if leaves != 0 or valid != 0 or found != 0:
            print(f"NONZERO_RESULT {name}", flush=True)
            return 2
    print(f"ALL_SHARDS_DONE ran={ran} total={total} elapsed={time.time()-t0:.1f}s", flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
