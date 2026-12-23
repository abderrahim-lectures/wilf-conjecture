#!/usr/bin/env python3
"""Exact resumable single-worker runner for the K=9 nonforced p4=0 residual.

New beyond-10 runner (prior D1/D2/D3 scripts untouched). Uses the fixed exact
driver search_k9_gen_resume.cpp (source SHA verified), compiled with
g++ -O3 -march=native -funroll-loops -std=c++17.  Deterministic sharding:
nonempty case index % 16; canonical destinations:
  shards 0..5  -> research/topheavy-beyond-9/D1/outputs/shards
  shards 6..10 -> research/topheavy-beyond-9/D2/outputs/shards
  shards 11..15-> research/topheavy-beyond-9/D3/outputs/shards

Crash-safe protocol: each shard is run on a staging copy which is an exact
prefix copy of the canonical shard (existing complete lines preserved
verbatim).  Completed CASE9 lines are flushed by the driver.  On normal stop
or deadline the driver is terminated, a partial trailing fragment (if any) is
truncated, the whole staging file is validated in exact Python integers, and
only then atomically committed to the canonical path (temp file + fsync +
os.replace) with the invariant canonical_old_bytes == exact prefix of new.
No duplicate/conflicting keys are ever produced; existing lines are never
modified.
"""
import os, re, sys, time, json, hashlib, signal, subprocess, argparse

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(PKG, "..", "..", ".."))
DATA = os.path.join(REPO, "research/topheavy-beyond-8/D5_k9_p4zero/data")
CASES = os.path.join(DATA, "cases_p4zero.txt")
ALLOW = os.path.join(DATA, "allowed_genD3R.txt")
SRC = os.path.join(REPO, "research/topheavy-beyond-9/D1/scripts/search_k9_gen_resume.cpp")
BIN = os.path.join(PKG, "bin", "search_k9_gen_resume")
WORK = os.path.join(PKG, "work")
LOGS = os.path.join(PKG, "logs")
CERTS = os.path.join(PKG, "certs")

CASES_SHA = "35e2e9e64b506a6cd36c59d9d8c5888dc20f2db3a7d6648473f1a0aa5986a48f"
ALLOW_SHA = "f959195c8b9f3fa469de58f5395d8e66b30302b1771c771cd641a38849a59b6e"
RESUME_SRC_SHA = "9ad9c5b102d9805e9eb5d44b1a7a94a31ea67a5781a0f49963851e920604b6a7"
PRISTINE_SRC_SHA = "0dc48b901638de3a05dccf0d9bffb3d16aaf0a27ee1407a27ed154581adfa322"

CANON_DIR = {}
for s in range(16):
    d = "D1" if s <= 5 else ("D2" if s <= 10 else "D3")
    CANON_DIR[s] = os.path.join(REPO, "research/topheavy-beyond-9", d, "outputs", "shards")

LINE_RE = re.compile(
    r"^CASE9 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) "
    r"leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$"
)

def defect(a2, a3, a4):
    return 390 + 16 * a2 + 6 * a3 - 4 * a4

def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()

def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for c in iter(lambda: f.read(1 << 20), b""):
            h.update(c)
    return h.hexdigest()

def log(msg):
    line = time.strftime("[%Y-%m-%d %H:%M:%S] ") + msg
    print(line, flush=True)
    with open(os.path.join(LOGS, "runner.log"), "a") as f:
        f.write(line + "\n")

def load_and_validate_data():
    if sha_file(CASES) != CASES_SHA:
        raise SystemExit("cases SHA mismatch")
    if sha_file(ALLOW) != ALLOW_SHA:
        raise SystemExit("allowed SHA mismatch")
    if sha_file(SRC) != RESUME_SRC_SHA:
        raise SystemExit("resume source SHA mismatch")
    cases = []
    seen = set()
    with open(CASES) as f:
        for line in f:
            if not line.strip():
                continue
            p = line.split()
            assert len(p) == 9 and p[0] == "genD3R", line
            a2, a3, a4, de, rho, p4, dmax, na = map(int, p[1:])
            assert p4 == 0
            assert de == defect(a2, a3, a4), line
            key = (a2, a3, a4, rho, p4)
            assert key not in seen, key
            seen.add(key)
            cases.append({"key": key, "def": de, "dmax": dmax, "nallow": na,
                          "idx": len(cases), "shard": len(cases) % 16})
    assert len(cases) == 13434
    from collections import defaultdict
    allow = defaultdict(list)
    with open(ALLOW) as f:
        for line in f:
            if not line.strip():
                continue
            q = line.split()
            assert len(q) == 9 and q[5] == "genD3R", line
            key = tuple(map(int, q[:5]))
            allow[key].append(tuple(map(int, q[6:9])))
    for c in cases:
        ts = allow.get(c["key"], [])
        assert len(ts) == c["nallow"] and c["nallow"] >= 1, c["key"]
        assert len(set(ts)) == c["nallow"], c["key"]
        gs = [c["key"][0] + U for U, V, W in ts]
        assert max(gs) <= 45 and c["dmax"] == 45 - min(gs), c["key"]
    exp = [dict() for _ in range(16)]
    for c in cases:
        exp[c["shard"]][c["key"]] = c
    return cases, exp

def parse_case9(line):
    if "CAPPED" in line:
        raise ValueError("CAPPED line: %r" % line[:120])
    m = LINE_RE.match(line)
    if not m:
        raise ValueError("bad CASE9 line: %r" % line[:160])
    a2, a3, a4, de, rho, p4, dmax, nodes, leaves, found = map(int, m.groups()[:10])
    D = list(map(int, m.group(11).split(",")))
    key = (a2, a3, a4, rho, p4)
    if de != defect(a2, a3, a4):
        raise ValueError("defect mismatch %r" % (key,))
    if len(D) != 10 or any(x < 0 for x in D):
        raise ValueError("bad D %r" % (D,))
    if D[0] != 1 or sum(D) != nodes:
        raise ValueError("D/node mismatch %r" % (key,))
    return {"key": key, "nodes": nodes, "leaves": leaves, "found": found,
            "dmax": dmax, "D": D}

def validate_shard(path, s, exp_s):
    info = {"exists": os.path.exists(path), "raw_lines": 0, "unique_lines": 0,
            "duplicates": 0, "nodes": 0, "leaves": 0, "found": 0,
            "missing": [], "keys": set()}
    if not info["exists"]:
        info["missing"] = sorted(set(exp_s) - info["keys"])
        info["complete"] = (len(info["missing"]) == 0)
        info["sha256"] = None
        return info
    seen = set()
    nodes = leaves = found = raw = 0
    with open(path) as f:
        for rawline in f:
            line = rawline.rstrip("\n")
            if not line:
                continue
            raw += 1
            rec = parse_case9(line)
            key = rec["key"]
            if key not in exp_s:
                raise ValueError("foreign/wrong-shard key %r in %s" % (key, path))
            if rec["dmax"] != exp_s[key]["dmax"]:
                raise ValueError("dmax mismatch %r in %s" % (key, path))
            if key in seen:
                info["duplicates"] += 1
                raise ValueError("duplicate key %r in %s" % (key, path))
            seen.add(key)
            nodes += rec["nodes"]; leaves += rec["leaves"]; found += rec["found"]
    info.update({"raw_lines": raw, "unique_lines": len(seen), "nodes": nodes,
                 "leaves": leaves, "found": found, "keys": seen,
                 "missing": sorted(set(exp_s) - seen),
                 "complete": len(set(exp_s) - seen) == 0,
                 "sha256": sha_file(path)})
    return info

def truncate_partial_tail(path):
    if not os.path.exists(path):
        return 0
    with open(path, "rb") as f:
        data = f.read()
    if not data or data.endswith(b"\n"):
        return 0
    pos = data.rfind(b"\n")
    kept = data[:pos + 1] if pos >= 0 else b""
    dropped = len(data) - len(kept)
    with open(path, "r+b") as f:
        f.truncate(len(kept))
    log("TRUNCATED partial trailing fragment: %d bytes dropped from %s" % (dropped, path))
    return dropped

def atomic_write(dest, data, mode=None):
    d = os.path.dirname(dest)
    os.makedirs(d, exist_ok=True)
    tmp = dest + ".tmp.m1.%d" % os.getpid()
    with open(tmp, "wb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    if mode is None:
        mode = os.stat(dest).st_mode & 0o777 if os.path.exists(dest) else 0o640
    os.chmod(tmp, mode)
    os.replace(tmp, dest)

def global_status(exp):
    per = {}
    tot = {"expected": 0, "unique_lines": 0, "remaining": 0, "nodes": 0,
           "leaves": 0, "found": 0, "complete_shards": 0}
    residual = []
    for s in range(16):
        path = os.path.join(CANON_DIR[s], "shard_%02d_of_16.txt" % s)
        inf = validate_shard(path, s, exp[s])
        residual.extend((s, k) for k in inf["missing"])
        per[str(s)] = {
            "expected": len(exp[s]), "unique_lines": inf["unique_lines"],
            "remaining": len(inf["missing"]), "nodes": inf["nodes"],
            "leaves": inf["leaves"], "found": inf["found"],
            "raw_lines": inf["raw_lines"], "duplicates": inf["duplicates"],
            "complete": len(inf["missing"]) == 0,
            "sha256": inf["sha256"],
            "path": os.path.relpath(path, REPO),
        }
        tot["expected"] += len(exp[s])
        tot["unique_lines"] += inf["unique_lines"]
        tot["remaining"] += len(inf["missing"])
        tot["nodes"] += inf["nodes"]; tot["leaves"] += inf["leaves"]; tot["found"] += inf["found"]
        if len(inf["missing"]) == 0:
            tot["complete_shards"] += 1
    os.makedirs(CERTS, exist_ok=True)
    status = {"package": "research/topheavy-beyond-10/K9",
              "cases_sha256": CASES_SHA, "allowed_sha256": ALLOW_SHA,
              "resume_source_sha256": RESUME_SRC_SHA,
              "total_expected_keys": 13434, "per_shard": per, "totals": tot,
              "complete_shards": [s for s in range(16) if per[str(s)]["complete"]]}
    atomic_write(os.path.join(CERTS, "status.json"),
                 (json.dumps(status, indent=1, sort_keys=True) + "\n").encode())
    with open(os.path.join(CERTS, "residual_keys.txt"), "w") as f:
        for s, k in residual:
            f.write("shard=%02d key=%d %d %d %d %d\n" % (s, *k))
    return status

def run_shard(s, exp, cases, deadline, t0, tag):
    canon = os.path.join(CANON_DIR[s], "shard_%02d_of_16.txt" % s)
    os.makedirs(os.path.dirname(canon), exist_ok=True)
    os.makedirs(WORK, exist_ok=True)
    truncate_partial_tail(canon)
    cbytes = open(canon, "rb").read() if os.path.exists(canon) else b""
    if cbytes and not cbytes.endswith(b"\n"):
        raise AssertionError("canonical not newline-terminated after truncation")
    cinfo = validate_shard(canon, s, exp[s])
    if cinfo["complete"]:
        log("shard %02d already complete (%d/%d), skipping" % (s, cinfo["unique_lines"], len(exp[s])))
        return "already_complete"
    work = os.path.join(WORK, "shard_%02d.staging.txt" % s)
    need_rebuild = True
    if os.path.exists(work):
        truncate_partial_tail(work)
        wbytes = open(work, "rb").read()
        if wbytes.startswith(cbytes):
            try:
                winfo = validate_shard(work, s, exp[s])
            except Exception as e:
                log("staging invalid (%s), rebuilding from canonical" % e)
            else:
                if wbytes[:len(cbytes)] == cbytes:
                    need_rebuild = False
                    log("resuming staging shard %02d: canonical=%d staging=%d nodes=%d" %
                        (s, cinfo["unique_lines"], winfo["unique_lines"], winfo["nodes"]))
        if need_rebuild and os.path.exists(work):
            os.remove(work)
    if need_rebuild:
        atomic_write(work, cbytes)
    winfo = validate_shard(work, s, exp[s])
    if not open(work, "rb").read().startswith(cbytes):
        raise AssertionError("staging prefix invariant broken")
    if time.time() >= deadline:
        log("deadline reached before starting shard %02d" % s)
        return "deadline"
    start_unique = winfo["unique_lines"]
    start_nodes = winfo["nodes"]
    cmd = [BIN, "--batch", CASES, ALLOW, work, str(s), "16"]
    dlog = os.path.join(LOGS, "shard_%02d_driver.log" % s)
    log("start shard %02d at %d/%d nodes=%d cmd=%s" %
        (s, start_unique, len(exp[s]), start_nodes, " ".join(cmd)))
    with open(dlog, "ab") as lf:
        lf.write(("\n=== start %s tag=%s ===\n" % (time.strftime("%Y-%m-%d %H:%M:%S"), tag)).encode())
        lf.flush()
        p = subprocess.Popen(cmd, stdout=lf, stderr=subprocess.STDOUT, start_new_session=True)
        last_prog = time.time()
        terminated = False
        while p.poll() is None:
            now = time.time()
            if now >= deadline:
                terminated = True
                log("deadline hit during shard %02d pid=%d; SIGTERM" % (s, p.pid))
                try:
                    os.killpg(os.getpgid(p.pid), signal.SIGTERM)
                except Exception:
                    pass
                try:
                    p.wait(timeout=15)
                except Exception:
                    try:
                        os.killpg(os.getpgid(p.pid), signal.SIGKILL)
                    except Exception:
                        pass
                    try:
                        p.wait(timeout=5)
                    except Exception:
                        pass
                break
            if now - last_prog >= 60:
                cur = validate_shard(work, s, exp[s])
                log("progress shard %02d done=%d/%d nodes=%d leaves=%d found=%d elapsed=%.1fs" %
                    (s, cur["unique_lines"], len(exp[s]), cur["nodes"], cur["leaves"],
                     cur["found"], now - t0))
                last_prog = now
            time.sleep(0.5)
        rc = p.poll()
    truncate_partial_tail(work)
    winfo = validate_shard(work, s, exp[s])
    if winfo["leaves"] != 0 or winfo["found"] != 0:
        log("ALERT nonzero leaves/found in shard %02d: leaves=%d found=%d" %
            (s, winfo["leaves"], winfo["found"]))
    if not terminated and rc != 0:
        raise AssertionError("driver exited rc=%s for shard %02d" % (rc, s))
    if not terminated and not winfo["missing"] and rc == 0:
        log("shard %02d driven to completion rc=0" % s)
    elif not terminated and winfo["missing"] and rc == 0:
        raise AssertionError("driver rc=0 but shard %02d incomplete (%d missing)" %
                             (s, len(winfo["missing"])))
    wbytes = open(work, "rb").read()
    cnow = open(canon, "rb").read() if os.path.exists(canon) else b""
    if cnow != cbytes:
        raise AssertionError("canonical changed during run unexpectedly")
    if not wbytes.startswith(cbytes):
        raise AssertionError("staging does not preserve canonical prefix in shard %02d" % s)
    if wbytes != cbytes:
        atomic_write(canon, wbytes)
    # re-verify canonical after commit
    cinfo2 = validate_shard(canon, s, exp[s])
    assert cinfo2["sha256"] == sha_bytes(wbytes)
    if not open(canon, "rb").read().startswith(cbytes):
        raise AssertionError("canonical prefix invariant broken after commit")
    log("stop shard %02d rc=%s terminated=%s done=%d/%d remaining=%d nodes=%d leaves=%d found=%d sha=%s elapsed=%.1fs" %
        (s, rc, terminated, cinfo2["unique_lines"], len(exp[s]),
         len(cinfo2["missing"]), cinfo2["nodes"], cinfo2["leaves"], cinfo2["found"],
         cinfo2["sha256"], time.time() - t0))
    if len(cinfo2["missing"]) == 0:
        return "complete"
    return "partial"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit-seconds", type=int, default=300)
    ap.add_argument("--shards", default="0,6,7,10,4,5,13,3,2,12,9,15,14,1,8")
    ap.add_argument("--tag", default="run")
    args = ap.parse_args()
    os.makedirs(LOGS, exist_ok=True)
    os.makedirs(CERTS, exist_ok=True)
    if not os.path.exists(BIN):
        raise SystemExit("missing binary " + BIN)
    cases, exp = load_and_validate_data()
    shards = [int(x) for x in args.shards.split(",") if x.strip()]
    t0 = time.time()
    deadline = t0 + args.limit_seconds
    log("runner start tag=%s limit=%ds shards=%s bin_sha=%s" %
        (args.tag, args.limit_seconds, shards, sha_file(BIN)))
    done_this = []
    for s in shards:
        if time.time() >= deadline:
            log("deadline reached; next shard %02d not started" % s)
            break
        res = run_shard(s, exp, cases, deadline, t0, args.tag)
        done_this.append([s, res])
        if res == "deadline":
            break
        if time.time() >= deadline:
            break
    status = global_status(exp)
    wall = round(time.time() - t0, 2)
    summary = {"tag": args.tag, "wall_seconds": wall, "limit_seconds": args.limit_seconds,
               "shards_order": shards, "shard_results": done_this,
               "totals": status["totals"], "complete_shards": status["complete_shards"]}
    with open(os.path.join(LOGS, "run_history.jsonl"), "a") as f:
        f.write(json.dumps(summary, sort_keys=True) + "\n")
    log("final tag=%s complete=%d/13434 residual=%d nodes=%d leaves=%d found=%d complete_shards=%s wall=%.1fs" %
        (args.tag, status["totals"]["unique_lines"], status["totals"]["remaining"],
         status["totals"]["nodes"], status["totals"]["leaves"], status["totals"]["found"],
         status["complete_shards"], wall))
    print("K9_RUNNER_DONE")

if __name__ == "__main__":
    main()
