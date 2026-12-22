#!/usr/bin/env python3
"""Exact audit of the extended q=7..10 minimal-depth |L|-frontier certificate.

Target cells: (q,L) = (7,37),(8,42),(9,45),(10,49)  [new bounds 38,43,46,50]
              and (7,38),(8,43),(9,46),(10,50)      [next layer].

For every cell:
  1. regenerates the saved row list with enum_m7 and requires byte identity
     (and equal SHA-256);
  2. regenerates with the independent enumerator indep_enum_fast (written
     from the defining invariants W0,W,W(T), no A0/B0 interval formula) and
     requires byte identity with the saved list;
  3. checks every row with verify_rows (third exact implementation of all
     necessary conditions N1-N5 + p_q criterion + depth bounds);
  4. parses the saved level-freezing search log and checks q, rows,
     leaves=0, valid=0, found=0.
Baseline controls:
  - enum_m7 reproduces the accepted previous q=7,L=24 list byte-for-byte;
  - indep_search reproduces the accepted previous q=7,L=24 node count 2156;
  - verify_rows accepts the accepted previous frontier lists q=7..10 L=36,41,44,48.
All arithmetic integer; no floating point.
"""
import filecmp, hashlib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ENUM = os.path.join(HERE, "enum_m7")
INDEP = os.path.join(HERE, "indep_enum_fast")
VERIFY = os.path.join(HERE, "verify_rows")
SEARCH = os.path.join(HERE, "indep_search")
OLD = os.path.normpath(os.path.join(HERE, "..", "..", "smxxp4gfx", "m7"))

CELLS = [(7, 37), (8, 42), (9, 45), (10, 49),   # layer A -> bounds 38,43,46,50
         (7, 38), (8, 43), (9, 46), (10, 50),   # layer B -> bounds 39,44,47,51
         (7, 39), (8, 44), (9, 47), (10, 51),   # layer C -> bounds 40,45,48,52
         (8, 45), (9, 48), (10, 52)]            # layer D (q=7,40 pending)

def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def run(cmd, env=None):
    e = os.environ.copy()
    if env:
        e.update(env)
    r = subprocess.run(cmd, capture_output=True, text=True, env=e)
    if r.returncode != 0:
        raise RuntimeError(f"command failed ({r.returncode}): {' '.join(cmd)}\n{r.stdout}\n{r.stderr}")
    return r.stdout

def main():
    tmp1 = os.path.join(HERE, "_audit_enum.tmp")
    tmp2 = os.path.join(HERE, "_audit_indep.tmp")
    lines_out = []
    total_rows = 0
    total_nodes = 0

    # --- baseline controls against the accepted previous package ---
    old24 = os.path.join(OLD, "sigs_q7_L24.txt")
    if not os.path.exists(old24):
        raise RuntimeError(f"missing baseline file {old24}")
    run([ENUM, "7", "24", tmp1])
    if not filecmp.cmp(tmp1, old24, shallow=False):
        raise RuntimeError("baseline: enum_m7 does not reproduce accepted (7,24) list")
    base_sha = sha256(tmp1)
    if base_sha != "c8b3f9cc73d3883390f4b04f1a730089bd59aef9bdcf9ade3d696f19ef03f1ff":
        raise RuntimeError(f"baseline unexpected (7,24) sha {base_sha}")
    sout = run([SEARCH, "7", old24], env={"OMP_NUM_THREADS": "1"})
    if not re.search(r"DONE q=7 rows=22 nodes=2156 leaves=0 valid=0 found=0", sout):
        raise RuntimeError(f"baseline search mismatch: {sout.strip()}")
    lines_out.append("BASELINE enum(7,24) sha=c8b3f9cc73d3883390f4b04f1a730089bd59aef9bdcf9ade3d696f19ef03f1ff search_nodes=2156 PASS")
    for q, L in [(7, 36), (8, 41), (9, 44), (10, 48)]:
        old = os.path.join(OLD, f"sigs_q{q}_L{L}.txt")
        vout = run([VERIFY, str(q), old]).strip()
        if not vout.startswith(f"VERIFY_ROWS PASS q={q} rows="):
            raise RuntimeError(f"baseline verify_rows failed on accepted ({q},{L}): {vout}")
    lines_out.append("BASELINE verify_rows accepts accepted frontier lists (7,36),(8,41),(9,44),(10,48) PASS")
    print(lines_out[-2], flush=True)
    print(lines_out[-1], flush=True)

    for q, L in CELLS:
        sig = os.path.join(HERE, "lists", f"sigs_q{q}_L{L}.txt")
        if not os.path.exists(sig):
            raise RuntimeError(f"missing {sig}")
        with open(sig, "rb") as f:
            nrows = sum(1 for ln in f if ln.strip())
        exp_sha = sha256(sig)
        # 1. regenerate with enum_m7
        run([ENUM, str(q), str(L), tmp1])
        if not filecmp.cmp(tmp1, sig, shallow=False):
            raise RuntimeError(f"enum_m7 byte mismatch ({q},{L})")
        # 2. independent enumeration
        run([INDEP, str(q), str(L), tmp2])
        if not filecmp.cmp(tmp2, sig, shallow=False):
            raise RuntimeError(f"indep_enum_fast byte mismatch ({q},{L})")
        # 3. third row verifier
        vout = run([VERIFY, str(q), sig]).strip()
        if vout != f"VERIFY_ROWS PASS q={q} rows={nrows}":
            raise RuntimeError(f"verify_rows mismatch ({q},{L}): {vout}")
        # 4. search log
        log = os.path.join(HERE, "search_logs", f"search_q{q}_L{L}.out")
        if not os.path.exists(log):
            raise RuntimeError(f"missing search log {log}")
        txt = open(log).read().strip()
        m = re.search(r"DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)", txt)
        if not m:
            raise RuntimeError(f"bad search log {log}: {txt}")
        dq, drows, nodes, leaves, valid, found = map(int, m.groups())
        if dq != q or drows != nrows or leaves != 0 or valid != 0 or found != 0:
            raise RuntimeError(f"search log check failed ({q},{L}): {txt} nrows={nrows}")
        total_rows += nrows
        total_nodes += nodes
        line = f"q={q} L={L} rows={nrows} nodes={nodes} leaves=0 valid=0 found=0 sha256={exp_sha}"
        lines_out.append(line)
        print(line, flush=True)

    for p in [tmp1, tmp2]:
        if os.path.exists(p):
            os.remove(p)
    summary = (f"AUDIT PASSED cells={len(CELLS)} total_rows={total_rows} "
               f"total_nodes={total_nodes} all_found=0 all_indep_byte_equal=yes")
    print(summary, flush=True)
    lines_out.append(summary)
    with open(os.path.join(HERE, "AUDIT.out"), "w") as fh:
        fh.write("\n".join(lines_out) + "\n")
    return 0

if __name__ == "__main__":
    sys.exit(main())
