#!/usr/bin/env python3
"""Exact saved-artifact verifier and full reproduction driver for the
independent engine-correctness audit (research/topheavy-beyond-10/engine_audit).

Checks, with exact integer arithmetic only (no floating point in assertions):
  D5  search_v7 vs fresh reference on chunk_000 (125 rows) and positive_rows
      (1,109 rows, valid>0), plus unpruned_search cross-check.
  D9  fast_search vs fresh reference on q=4,m=20 (72 rows, modes 0/1),
      q=10,m=37 canonical stream prefix (2,000 rows), and genuine q=10
      positive-control rows (25 rows, valid>0), plus single-row samples.
  K11 search_k11_gen vs fresh independent brute-force enumerator on m=24..25,
      rho<=4 (92 realizations / 6 signature groups), including allowed-map
      controls (exact tuple and shifted W), sharded runs and resume.

Usage:
  python3 verify_engine_audit.py --full        # rerun everything, write logs
  python3 verify_engine_audit.py --saved-only  # verify saved logs only
Prints ENGINE_AUDIT_PASSED on success.
"""
import hashlib, importlib.util, os, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LOGS = HERE / "logs"
CONTROLS = HERE / "controls"
REFDIR = HERE / "ref"
BIN = HERE / "bin"
R9 = REPO / "research/topheavy-beyond-9"

# production source/binary paths and exact SHA-256 locks
PROD = {
    "d5_src": (R9 / "D5_q5_L38/scripts/search_v7.cpp",
               "6face1e528084f1cf3a7689f0187c4bf077db344d4bf138a70cb16831892269c"),
    "d5_bin": (R9 / "D5_q5_L38/scripts/search_v7",
               "43448e5ea26be3eb0c46191fcdc5af39a8439af674fe5fc820dbb38b272eeeed"),
    "d5_unp_src": (R9 / "D5_q5_L38/scripts/unpruned_search.cpp",
                   "fc2ec80b3267a50e2b59cafee96dc2ee77461fbbb15a3e90cf2e141b6cb93cb5"),
    "d5_unp_bin": (R9 / "D5_q5_L38/scripts/unpruned_search",
                   "b8d23c23b34fa2ff4c5e7be00d205335a63df68fae6b68c7ac0db08169a1a09f"),
    "d9_fast_src": (R9 / "D9/src/fast_search.cpp",
                    "3ae1605fecdc36c863966b286081335f56fd64b1303c8fea5eedd165f7aa4f3a"),
    "d9_fast_bin": (R9 / "D9/bin/fast_search",
                    "72f4d068f54381e6eeae7d8fb9f928259b66527d0128f2005c751618319d52bb"),
    "d9_gen_src": (R9 / "D9/src/gen_rows_stream.cpp",
                   "bc9152f1f3e7cecaab810439f519c00ef92d70bcd2ea7cd7f9246bc33185c14a"),
    "d9_gen_bin": (R9 / "D9/bin/gen_rows_stream",
                   "e85f5562d5a4247d0c5fec70f9b893b7068dfb905e4160b6eb336e68bb6af0e8"),
    "d9_vr_src": (R9 / "D9/src/verify_rows.cpp",
                  "28444c869e4faab6dddc575d424e4bbe48da8d138715500944300e18fc96853b"),
    "d9_vr_bin": (R9 / "D9/bin/verify_rows",
                  "ce7c4463a8c6d2311898a01f4b93aafe3f513a9ad187c09e5bdaaf49aa96e7fc"),
    "k11_src": (R9 / "D10/scripts/search_k11_gen.cpp",
                "129806a2079b7b5511a6b5c7ee936f561e07890ff16a877de642fe70359e72a2"),
    "k11_bin": (R9 / "D10/outputs/bin/search_k11_gen",
                "39655c20bae021d7cad59f8bda74a68076cb4d529fecf561e330df0f20cd0707"),
}
CONTROL_SHA = {
    "d5_chunk000.txt": "f431e6bcf8c8f369ae60dbe1a070917ed7fc2c91e884044211f3332bb0f8f9bc",
    "d5_positive_rows.txt": "2068780a6bc2f32a6eac613762026db5f351f94597274bd953bb019208414cad",
    "d9_positive_q10_rows.txt": "099d53dd81e2d895b3fa08843f91e93da8466cf305e8f384e5bd2acd98482c8f",
    "d9_q4_m20_rows.txt": "cb2d3211b31cae6735bfa4be911692246ed6deb8c338ec91a354504ed8806579",
    "d9_q10_m37_prefix2000.txt": "5920de07ff07c2b6a271e26f4d4de571534f87bad94d68d09a0359255f37a9b0",
    "k11_brute_cases.txt": "659a635275b6e37dee019a0088fecc99e6facc99954eab57bdae80ff8138f9ab",
    "k11_ref_brute_expected.txt": "af9f11f449bb74ce8a0d44ccc0a3bb3c35627d5eac4f380b9c422fbc1b709c9a",
    "k11_ref_brute_tuple_expected.txt": "7a7b5b4743fe0e2756aac30e02a8a217f19c30db0d52876e2f32706d3fa157dc",
    "k11_brute_allowed_exact.txt": "35dbb0cb17c4e46ea005ba0182b464240a29337a5ec296f4faa6101b623c9b74",
    "k11_brute_allowed_shiftW.txt": "92bf9f2458f314a34f2565a72b91485dd4d97f8c1696a62319e0b9a4cce9592d",
    "k11_wall_sample5_cases.txt": "394051de53120838738dcb7f853b78e5d8d7e8361339b62f83655c98d0cbc551",
    "k11_wall_sample5_allowed.txt": "9e6c9981e4772c6851be69186b6f1d3360287d51d5412f03eef9084f6dc3b693",
}
REF_LOCK = {
    "ref/ref_levelfreeze_v7.py": "5e9bc3759101d5c330885b67577b58f45a3d61ad221e3f42cc98abf4f8109b17",
    "ref/ref_fast_search.py": "f9c30703e00fc671b260466cc5741f9ba0c5b72d18b5e7ddd4572dd8ea90311f",
    "ref/ref_brute_k11.cpp": "5b76868063fbb843a89e54bfef469055cea6a0971c56b0ab5bc6456ee224bef7",
    "ref/gen_rows_stream_prefix.cpp": "ee7b52057396a6eda2242b382c40422d0a30d3027836c47e185aa9f852903d7b",
    "bin/ref_brute_k11": "ba7d48d2c36092a1a6ee1bea8fe3da90501f7510b70f54f984b53c5f8100e8ca",
    "bin/gen_rows_stream_prefix": "f2f6697f8f4a9f6d6a06806da4f99579cb23e2c734c04b9edd82caba22da721c",
}
FRESH_SHA = {
    "bin/fresh_search_v7": "43448e5ea26be3eb0c46191fcdc5af39a8439af674fe5fc820dbb38b272eeeed",
    "bin/fresh_unpruned_search": "b8d23c23b34fa2ff4c5e7be00d205335a63df68fae6b68c7ac0db08169a1a09f",
    "bin/fresh_fast_search": "430fa0f3b4199654b3315e29ee8e377fbe3ba341ed4ec481b8a95fd9bfb6e45f",
    "bin/fresh_gen_rows_stream": "4edafdff8fe25a25b882c6b434a3bb9aa0526f7c779accff6593f026e21388b2",
    "bin/fresh_verify_rows": "c3e50caf419cee5278bcbe24d42c45d12bb395075acb6435a95d6c65ab879f45",
    "bin/fresh_search_k11_gen": "39655c20bae021d7cad59f8bda74a68076cb4d529fecf561e330df0f20cd0707",
}

def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def run(cmd, outpath=None, env_extra=None, stdout_path=None, stderr_path=None):
    env = dict(os.environ)
    env.setdefault("OMP_NUM_THREADS", "1")
    if env_extra:
        env.update(env_extra)
    cmd = [str(c) for c in cmd]
    p = subprocess.run(cmd, cwd=str(REPO), env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode != 0:
        sys.stderr.write("FAILED command %r rc=%d\n%s\n%s\n" %
                         (cmd, p.returncode, p.stdout.decode()[-2000:], p.stderr.decode()[-2000:]))
        raise SystemExit(1)
    if outpath is not None:
        Path(outpath).write_bytes(p.stdout)
    if stdout_path is not None:
        Path(stdout_path).write_bytes(p.stdout)
    if stderr_path is not None:
        Path(stderr_path).write_bytes(p.stderr)
    return p.stdout.decode(), p.stderr.decode()

# ---------- parsers (exact ints only) ----------
RE_V7_ROW = re.compile(r"^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=(\d+)\.(\d{3})$")
RE_V7_DONE = re.compile(r"^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=(\d+)\.(\d{2})s$")
RE_UNP_ROW = re.compile(r"^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")
RE_UNP_DONE = re.compile(r"^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=(\d+)\.(\d+)s$")
RE_REFROW_V7 = re.compile(r"^REFROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")
RE_REFDONE_V7 = re.compile(r"^REFDONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")
RE_FAST_ROW = re.compile(r"^ROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")
RE_FAST_DONE = re.compile(r"^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=(\d+)\.(\d+)s$")
RE_REFROW_FAST = re.compile(r"^REFROW (\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")
RE_REFDONE_FAST = re.compile(r"^REFDONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")
RE_SINGLE = re.compile(r"^idx=(\d+) m=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)$")
RE_CASE11 = re.compile(r"^CASE11 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9]+(?:,[0-9]+){11})\]$")

def parse_v7_output(path: Path, exp_rows: int):
    rows = {}
    done = None
    lines = path.read_text().splitlines()
    for ln in lines:
        m = RE_V7_ROW.match(ln)
        if m:
            g = m.groups()
            idx = int(g[0])
            if idx in rows:
                raise AssertionError(f"duplicate ROW idx {idx} in {path}")
            rows[idx] = tuple(int(x) for x in g[1:5])
            continue
        m = RE_V7_DONE.match(ln)
        if m:
            g = m.groups()
            done = tuple(int(x) for x in g[:6])
            if len(g) != 8:
                raise AssertionError("bad DONE groups")
            continue
        raise AssertionError(f"bad v7 line in {path}: {ln!r}")
    assert done is not None, f"missing DONE in {path}"
    q, nrows, nodes, leaves, valid, found = done
    assert q == 5 and nrows == exp_rows, (path, done)
    assert len(rows) == exp_rows and set(rows) == set(range(exp_rows)), (path, len(rows))
    for k in range(4):
        assert sum(r[k] for r in rows.values()) == done[2 + k], (path, k)
    return rows, done

def parse_ref_v7(path: Path, exp_rows: int):
    rows = {}
    done = None
    for ln in path.read_text().splitlines():
        m = RE_REFROW_V7.match(ln)
        if m:
            g = m.groups()
            idx = int(g[0])
            assert idx not in rows, (path, idx)
            rows[idx] = (int(g[1]), int(g[2]), int(g[3]), int(g[4]), int(g[5]), int(g[6]))
            continue
        m = RE_REFDONE_V7.match(ln)
        if m:
            done = tuple(int(x) for x in m.groups())
            continue
        raise AssertionError(f"bad ref v7 line {path}: {ln!r}")
    assert done is not None
    q, nrows, nodes, leaves, valid, found = done
    assert q == 5 and nrows == exp_rows and len(rows) == exp_rows and set(rows) == set(range(exp_rows))
    return rows, done

def check_v7_vs_ref(v7_path: Path, ref_path: Path, exp_rows: int, exp_totals=None):
    vr, vd = parse_v7_output(v7_path, exp_rows)
    rr, rd = parse_ref_v7(ref_path, exp_rows)
    for i in range(exp_rows):
        assert vr[i] == rr[i][2:], (i, vr[i], rr[i])
    assert vd[2:] == rd[2:], (vd, rd)
    if exp_totals is not None:
        assert vd[2:] == exp_totals, (vd[2:], exp_totals)
    return vd

def parse_unp(path: Path, exp_rows: int):
    rows = {}
    done = None
    for ln in path.read_text().splitlines():
        m = RE_UNP_ROW.match(ln)
        if m:
            g = m.groups()
            i = int(g[0])
            rows[i] = tuple(int(x) for x in g[1:])
            continue
        m = RE_UNP_DONE.match(ln)
        if m:
            g = m.groups()
            done = (int(g[0]), int(g[1]), int(g[2]), int(g[3]), int(g[4]), int(g[5]))
            continue
        raise AssertionError(f"bad unpruned line {path}: {ln!r}")
    assert done is not None and done[0] == 5 and done[1] == exp_rows
    return rows, done

def parse_fast_full(path: Path, exp_q: int, exp_rows: int):
    rows = {}
    done = None
    for ln in path.read_text().splitlines():
        m = RE_FAST_ROW.match(ln)
        if m:
            g = m.groups()
            i = int(g[0])
            assert i not in rows
            rows[i] = (int(g[1]), int(g[2]), int(g[3]), int(g[4]), int(g[5]), int(g[6]))
            continue
        m = RE_FAST_DONE.match(ln)
        if m:
            g = m.groups()
            done = tuple(int(x) for x in g[:6])
            continue
        raise AssertionError(f"bad fast_search line {path}: {ln!r}")
    assert done is not None
    q, nrows, nodes, leaves, valid, found = done
    assert q == exp_q and nrows == exp_rows, (path, done)
    return rows, done

def parse_ref_fast(path: Path, exp_q: int, exp_rows: int):
    rows = {}
    done = None
    for ln in path.read_text().splitlines():
        m = RE_REFROW_FAST.match(ln)
        if m:
            g = m.groups()
            i = int(g[0])
            assert i not in rows
            rows[i] = (int(g[1]), int(g[2]), int(g[3]), int(g[4]), int(g[5]), int(g[6]))
            continue
        m = RE_REFDONE_FAST.match(ln)
        if m:
            done = tuple(int(x) for x in m.groups())
            continue
        raise AssertionError(f"bad ref fast line {path}: {ln!r}")
    assert done is not None
    q, nrows, nodes, leaves, valid, found = done
    assert q == exp_q and nrows == exp_rows
    return rows, done

def check_fast_vs_ref(fast_path: Path, ref_path: Path, exp_q: int, exp_rows: int, exp_totals=None):
    fr, fd = parse_fast_full(fast_path, exp_q, exp_rows)
    rr, rd = parse_ref_fast(ref_path, exp_q, exp_rows)
    assert set(fr) == set(rr), (sorted(fr)[:5], sorted(rr)[:5])
    for i in fr:
        assert fr[i] == rr[i], (i, fr[i], rr[i])
    assert fd[2:] == rd[2:], (fd, rd)
    if exp_totals is not None:
        assert fd[2:] == exp_totals, (fd[2:], exp_totals)
    return fd

def load_ref_fast_module():
    spec = importlib.util.spec_from_file_location("ref_fast_search", str(REFDIR / "ref_fast_search.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def check_single_rows(q, rows_path: Path, bin_log: Path, mode: int, indices):
    mod = load_ref_fast_module()
    rows = []
    for line in rows_path.read_text().splitlines():
        if line.strip():
            v = [int(x) for x in line.split()]
            if len(v) >= 2 * q + 6:
                rows.append(v)
    got = {}
    for ln in bin_log.read_text().splitlines():
        m = RE_SINGLE.match(ln)
        assert m, f"bad single-row line {ln!r}"
        g = m.groups()
        idx = int(g[0])
        assert idx not in got
        got[idx] = tuple(int(x) for x in g[1:])
    assert set(got) == set(indices), (sorted(got), sorted(indices))
    for idx in indices:
        S = mod.Search(q, rows[idx], mode)
        n, l, vv, ff = S.run()
        exp = (S.m, S.rho, n, l, vv, ff)
        assert got[idx] == exp, (idx, got[idx], exp)

def parse_case11(path: Path):
    lines = path.read_text().splitlines()
    cases = []
    for ln in lines:
        assert "CAPPED" not in ln, ln
        m = RE_CASE11.match(ln)
        assert m, f"bad CASE11 line {ln!r}"
        g = m.groups()
        a2, a3, a4, de, rho, p4, dmax, nodes, leaves, found = map(int, g[:10])
        D = [int(x) for x in g[10].split(",")]
        assert len(D) == 12 and D[0] == 1, (ln, D)
        assert sum(D) == nodes, (ln, sum(D), nodes)
        assert leaves >= found, (ln, leaves, found)
        cases.append(dict(a2=a2, a3=a3, a4=a4, de=de, rho=rho, p4=p4,
                          dmax=dmax, nodes=nodes, leaves=leaves, found=found, D=D))
    return cases

def load_k11_expected():
    exp = {}
    for ln in (CONTROLS / "k11_ref_brute_expected.txt").read_text().splitlines():
        if not ln.strip():
            continue
        a2, a3, a4, rho, p4, m, c = map(int, ln.split())
        assert m == 12 + a2 + a3 + a4 + p4
        exp[(a2, a3, a4, rho, p4)] = c
    return exp

def check_k11_cases(path: Path, exp, exp_nodes=None, exp_found_sum=None):
    cases = parse_case11(path)
    assert len(cases) == len(exp), (len(cases), len(exp))
    seen = {}
    for c in cases:
        key = (c["a2"], c["a3"], c["a4"], c["rho"], c["p4"])
        assert key not in seen and key in exp, key
        seen[key] = c
        assert c["de"] == 616 + 20 * c["a2"] + 8 * c["a3"] - 4 * c["a4"], c
        assert c["dmax"] == 66, c
        assert c["found"] == exp[key], (key, c["found"], exp[key])
    assert set(seen) == set(exp)
    assert sum(c["found"] for c in cases) == sum(exp.values())
    if exp_nodes is not None:
        assert sum(c["nodes"] for c in cases) == exp_nodes, sum(c["nodes"] for c in cases)
    if exp_found_sum is not None:
        assert sum(c["found"] for c in cases) == exp_found_sum
    return cases

# ---------- full reproduction ----------
def full_reproduce():
    LOGS.mkdir(parents=True, exist_ok=True)
    # D5
    run(["python3", REFDIR / "ref_levelfreeze_v7.py", "5", CONTROLS / "d5_chunk000.txt"], outpath=LOGS / "d5_chunk000_ref.out")
    run([PROD["d5_bin"][0], "5", CONTROLS / "d5_chunk000.txt"], outpath=LOGS / "d5_chunk000_v7.out")
    run(["python3", REFDIR / "ref_levelfreeze_v7.py", "5", CONTROLS / "d5_positive_rows.txt"], outpath=LOGS / "d5_positive_rows_ref.out")
    run([PROD["d5_bin"][0], "5", CONTROLS / "d5_positive_rows.txt"], outpath=LOGS / "d5_positive_rows_v7.out")
    run([PROD["d5_unp_bin"][0], "5", CONTROLS / "d5_positive_rows.txt"], outpath=LOGS / "d5_positive_rows_unpruned.out")
    # D9
    run([BIN / "gen_rows_stream_prefix", "10", "37", "30", LOGS / "d9_prefix2000_regen.txt", "2000"],
        stdout_path=LOGS / "d9_gen_prefix.stdout")
    assert (LOGS / "d9_prefix2000_regen.txt").read_bytes() == (CONTROLS / "d9_q10_m37_prefix2000.txt").read_bytes()
    (LOGS / "d9_prefix2000_regen.txt").unlink()
    run([PROD["d9_gen_bin"][0], "4", "20", "6", LOGS / "d9_q4_m20_regen.txt"],
        stdout_path=LOGS / "d9_gen_q4m20.stdout")
    assert (LOGS / "d9_q4_m20_regen.txt").read_bytes() == (CONTROLS / "d9_q4_m20_rows.txt").read_bytes()
    (LOGS / "d9_q4_m20_regen.txt").unlink()
    run([PROD["d9_vr_bin"][0], "4", CONTROLS / "d9_q4_m20_rows.txt"], outpath=LOGS / "d9_q4_m20_verify_rows.out")
    run([PROD["d9_vr_bin"][0], "10", CONTROLS / "d9_q10_m37_prefix2000.txt"], outpath=LOGS / "d9_prefix2000_verify_rows.out")
    run([PROD["d9_fast_bin"][0], "4", CONTROLS / "d9_q4_m20_rows.txt", "1"], outpath=LOGS / "d9_q4_m20_fast_mode1.out")
    run([PROD["d9_fast_bin"][0], "4", CONTROLS / "d9_q4_m20_rows.txt", "0"], outpath=LOGS / "d9_q4_m20_fast_mode0.out")
    run(["python3", REFDIR / "ref_fast_search.py", "4", CONTROLS / "d9_q4_m20_rows.txt", "1"], outpath=LOGS / "d9_q4_m20_ref_mode1.out")
    run(["python3", REFDIR / "ref_fast_search.py", "4", CONTROLS / "d9_q4_m20_rows.txt", "0"], outpath=LOGS / "d9_q4_m20_ref_mode0.out")
    run([PROD["d9_fast_bin"][0], "10", CONTROLS / "d9_q10_m37_prefix2000.txt", "1"], outpath=LOGS / "d9_prefix2000_fast_mode1.out")
    run([PROD["d9_fast_bin"][0], "10", CONTROLS / "d9_q10_m37_prefix2000.txt", "1"], outpath=LOGS / "d9_prefix2000_fast_rerun.out")
    run(["python3", REFDIR / "ref_fast_search.py", "10", CONTROLS / "d9_q10_m37_prefix2000.txt", "1"], outpath=LOGS / "d9_prefix2000_ref_mode1.out")
    run([PROD["d9_fast_bin"][0], "10", CONTROLS / "d9_positive_q10_rows.txt", "1"], outpath=LOGS / "d9_positive_q10_fast.out")
    run(["python3", REFDIR / "ref_fast_search.py", "10", CONTROLS / "d9_positive_q10_rows.txt", "1"], outpath=LOGS / "d9_positive_q10_ref.out")
    # single-row samples
    q4_lines = []
    for i in range(72):
        out, _ = run([PROD["d9_fast_bin"][0], "4", CONTROLS / "d9_q4_m20_rows.txt", "1", str(i)])
        q4_lines.append(out.strip())
    (LOGS / "d9_q4_m20_single_rows_bin.out").write_text("\n".join(q4_lines) + "\n")
    sample_idx = [0, 1, 2, 3, 10, 50, 100, 500, 999, 1000, 1500, 1999]
    pr_lines = []
    for i in sample_idx:
        out, _ = run([PROD["d9_fast_bin"][0], "10", CONTROLS / "d9_q10_m37_prefix2000.txt", "1", str(i)])
        pr_lines.append(out.strip())
    (LOGS / "d9_prefix2000_sample_rows_bin.out").write_text("\n".join(pr_lines) + "\n")
    (LOGS / "d9_prefix2000_sample_rows_indices.txt").write_text(" ".join(map(str, sample_idx)) + "\n")
    # K11
    run([PROD["k11_bin"][0], "--batch", CONTROLS / "k11_wall_sample5_cases.txt",
         CONTROLS / "k11_wall_sample5_allowed.txt", LOGS / "k11_wall_sample5_out.txt", "0", "1"],
        stdout_path=LOGS / "k11_wall_sample5.stdout", stderr_path=LOGS / "k11_wall_sample5.stderr")
    run([BIN / "ref_brute_k11", "24", "25", "4", LOGS / "k11_ref_brute_expected_regen.txt",
         LOGS / "k11_ref_brute_tuple_regen.txt"],
        stdout_path=LOGS / "k11_ref_brute.stdout", stderr_path=LOGS / "k11_ref_brute.stderr")
    assert (LOGS / "k11_ref_brute_expected_regen.txt").read_bytes() == (CONTROLS / "k11_ref_brute_expected.txt").read_bytes()
    assert (LOGS / "k11_ref_brute_tuple_regen.txt").read_bytes() == (CONTROLS / "k11_ref_brute_tuple_expected.txt").read_bytes()
    (LOGS / "k11_ref_brute_expected_regen.txt").unlink()
    (LOGS / "k11_ref_brute_tuple_regen.txt").unlink()
    run([PROD["k11_bin"][0], "--batch", CONTROLS / "k11_brute_cases.txt", "NONE",
         LOGS / "k11_none_out.txt", "0", "1"],
        stdout_path=LOGS / "k11_none.stdout", stderr_path=LOGS / "k11_none.stderr")
    run([PROD["k11_bin"][0], "--batch", CONTROLS / "k11_brute_cases.txt", "NONE",
         LOGS / "k11_none_rerun.txt", "0", "1"],
        stdout_path=LOGS / "k11_none_rerun.stdout", stderr_path=LOGS / "k11_none_rerun.stderr")
    assert (LOGS / "k11_none_out.txt").read_bytes() == (LOGS / "k11_none_rerun.txt").read_bytes()
    run([PROD["k11_bin"][0], "--batch", CONTROLS / "k11_brute_cases.txt", CONTROLS / "k11_brute_allowed_exact.txt",
         LOGS / "k11_allowed_exact_out.txt", "0", "1"],
        stdout_path=LOGS / "k11_allowed_exact.stdout", stderr_path=LOGS / "k11_allowed_exact.stderr")
    run([PROD["k11_bin"][0], "--batch", CONTROLS / "k11_brute_cases.txt", CONTROLS / "k11_brute_allowed_shiftW.txt",
         LOGS / "k11_allowed_shiftW_out.txt", "0", "1"],
        stdout_path=LOGS / "k11_allowed_shiftW.stdout", stderr_path=LOGS / "k11_allowed_shiftW.stderr")
    shard_paths = []
    for i in range(6):
        sp = LOGS / f"k11_shard_{i}.txt"
        run([PROD["k11_bin"][0], "--batch", CONTROLS / "k11_brute_cases.txt", CONTROLS / "k11_brute_allowed_exact.txt",
             sp, str(i), "6"],
            stdout_path=LOGS / f"k11_shard_{i}.stdout", stderr_path=LOGS / f"k11_shard_{i}.stderr")
        shard_paths.append(sp)
    concat = b"".join(p.read_bytes() for p in shard_paths)
    (LOGS / "k11_shards_concat.txt").write_bytes(concat)
    assert concat == (LOGS / "k11_allowed_exact_out.txt").read_bytes()
    # resume: rerun shard 3 on its own completed output
    before = (LOGS / "k11_shard_3.txt").read_bytes()
    _, err = run([PROD["k11_bin"][0], "--batch", CONTROLS / "k11_brute_cases.txt", CONTROLS / "k11_brute_allowed_exact.txt",
                  LOGS / "k11_shard_3.txt", "3", "6"],
                 stdout_path=LOGS / "k11_shard_3_resume.stdout", stderr_path=LOGS / "k11_shard_3_resume.stderr")
    assert (LOGS / "k11_shard_3.txt").read_bytes() == before
    assert "processed=0 skipped=1" in err, err
    # ----- fresh source rebuilds and behaviour cross-check -----
    build_cmds = [
        (["g++", "-O2", "-std=c++17", "-fopenmp", "-o", BIN / "fresh_search_v7", PROD["d5_src"][0]], "fresh_search_v7"),
        (["g++", "-O2", "-std=c++17", "-fopenmp", "-o", BIN / "fresh_unpruned_search", PROD["d5_unp_src"][0]], "fresh_unpruned_search"),
        (["g++", "-O2", "-std=c++17", "-fopenmp", "-o", BIN / "fresh_fast_search", PROD["d9_fast_src"][0]], "fresh_fast_search"),
        (["g++", "-O2", "-std=c++17", "-o", BIN / "fresh_gen_rows_stream", PROD["d9_gen_src"][0]], "fresh_gen_rows_stream"),
        (["g++", "-O2", "-std=c++17", "-o", BIN / "fresh_verify_rows", PROD["d9_vr_src"][0]], "fresh_verify_rows"),
        (["g++", "-O2", "-std=c++17", "-o", BIN / "fresh_search_k11_gen", PROD["k11_src"][0]], "fresh_search_k11_gen"),
    ]
    blines = []
    for cmd, name in build_cmds:
        run(cmd)
        blines.append(f"{name} {sha256(BIN / name)}")
    (LOGS / "fresh_build.log").write_text("\n".join(blines) + "\n")
    run([BIN / "fresh_search_v7", "5", CONTROLS / "d5_chunk000.txt"], outpath=LOGS / "fresh_d5_chunk000_v7.out")
    run([BIN / "fresh_search_v7", "5", CONTROLS / "d5_positive_rows.txt"], outpath=LOGS / "fresh_d5_positive_rows_v7.out")
    run([BIN / "fresh_unpruned_search", "5", CONTROLS / "d5_positive_rows.txt"], outpath=LOGS / "fresh_d5_positive_rows_unpruned.out")
    run([BIN / "fresh_fast_search", "4", CONTROLS / "d9_q4_m20_rows.txt", "1"], outpath=LOGS / "fresh_d9_q4_m20_fast_mode1.out")
    run([BIN / "fresh_fast_search", "10", CONTROLS / "d9_q10_m37_prefix2000.txt", "1"], outpath=LOGS / "fresh_d9_prefix2000_fast_mode1.out")
    run([BIN / "fresh_fast_search", "10", CONTROLS / "d9_positive_q10_rows.txt", "1"], outpath=LOGS / "fresh_d9_positive_q10_fast.out")
    run([BIN / "fresh_gen_rows_stream", "4", "20", "6", LOGS / "fresh_d9_gen_q4m20.txt"], outpath=LOGS / "fresh_d9_gen_q4m20.stdout")
    run([BIN / "fresh_verify_rows", "4", CONTROLS / "d9_q4_m20_rows.txt"], outpath=LOGS / "fresh_d9_verify_rows_q4.out")
    run([BIN / "fresh_verify_rows", "10", CONTROLS / "d9_q10_m37_prefix2000.txt"], outpath=LOGS / "fresh_d9_verify_rows_prefix.out")
    run([BIN / "fresh_search_k11_gen", "--batch", CONTROLS / "k11_brute_cases.txt", "NONE",
         LOGS / "fresh_k11_none_out.txt", "0", "1"],
        stdout_path=LOGS / "fresh_k11_none.stdout", stderr_path=LOGS / "fresh_k11_none.stderr")
    # Canonicalize timing fields in logged engine outputs so saved logs and the
    # SHA256SUMS manifest are byte-reproducible on every --full rerun.
    for p in sorted(LOGS.glob("*.out")):
        txt = p.read_text()
        new = re.sub(r"t=[0-9]+\.[0-9]{3}", "t=0.000", txt)
        new = re.sub(r"time=[0-9]+\.[0-9]+s", "time=0.00s", new)
        if new != txt:
            p.write_text(new)

# ---------- checks (used by both modes) ----------
def do_checks():
    # locks
    for name, (path, h) in PROD.items():
        assert path.exists(), f"missing production file {path}"
        assert sha256(path) == h, f"production SHA mismatch {name}: {path}"
    for name, h in CONTROL_SHA.items():
        assert sha256(CONTROLS / name) == h, f"control SHA mismatch {name}"
    for name, h in REF_LOCK.items():
        assert sha256(HERE / name) == h, f"reference SHA mismatch {name}"
    for name, h in FRESH_SHA.items():
        assert sha256(HERE / name) == h, f"fresh build SHA mismatch {name}"

    # D5 chunk_000
    vd = check_v7_vs_ref(LOGS / "d5_chunk000_v7.out", LOGS / "d5_chunk000_ref.out", 125,
                         exp_totals=(175175, 0, 0, 0))
    # compare against canonical saved chunk_000.out structural fields (if readable)
    canon = R9 / "D5_q5_L38/cells/q5_L38/search_chunks/chunk_000.out"
    if canon.exists():
        cr, cd = parse_v7_output(canon, 125)
        assert cd[2:] == vd[2:] and cr == parse_v7_output(LOGS / "d5_chunk000_v7.out", 125)[0]
    # D5 positive_rows
    vd = check_v7_vs_ref(LOGS / "d5_positive_rows_v7.out", LOGS / "d5_positive_rows_ref.out", 1109,
                         exp_totals=(44775, 11774, 3771, 0))
    rr, _ = parse_ref_v7(LOGS / "d5_positive_rows_ref.out", 1109)
    ur, ud = parse_unp(LOGS / "d5_positive_rows_unpruned.out", 1109)
    assert ud[2:] == (47360, 11774, 3771, 0), ud
    nz = {i for i, r in rr.items() if r[4] > 0 or r[5] > 0}
    assert set(ur) == nz, (len(ur), len(nz))
    for i in ur:
        m, rho, nodes, leaves, valid, found = ur[i]
        exp = rr[i]
        assert (m, rho, leaves, valid, found) == (exp[0], exp[1], exp[3], exp[4], exp[5]), (i, ur[i], exp)

    # D9 q4 m20
    assert (LOGS / "d9_q4_m20_verify_rows.out").read_text().strip() == "VERIFY_ROWS PASS q=4 rows=72"
    fd1 = check_fast_vs_ref(LOGS / "d9_q4_m20_fast_mode1.out", LOGS / "d9_q4_m20_ref_mode1.out", 4, 72,
                            exp_totals=(17647, 0, 0, 0))
    fd0 = check_fast_vs_ref(LOGS / "d9_q4_m20_fast_mode0.out", LOGS / "d9_q4_m20_ref_mode0.out", 4, 72,
                            exp_totals=(17849, 0, 0, 0))
    # D9 prefix2000 (also equals first 2000 lines of the regenerated canonical shard if present)
    canon_s0 = REPO / "research/topheavy-beyond-10/D9/work/m37/shards_rows_q10_m37/s_0000.txt"
    if canon_s0.exists():
        with open(canon_s0, "rb") as f:
            head = b"".join(f.readline() for _ in range(2000))
        assert head == (CONTROLS / "d9_q10_m37_prefix2000.txt").read_bytes(), "prefix control differs from canonical s_0000 head"
    assert (LOGS / "d9_prefix2000_verify_rows.out").read_text().strip() == "VERIFY_ROWS PASS q=10 rows=2000"
    fdp = check_fast_vs_ref(LOGS / "d9_prefix2000_fast_mode1.out", LOGS / "d9_prefix2000_ref_mode1.out", 10, 2000,
                            exp_totals=(53650, 0, 0, 0))
    # determinism of rerun (compare exact lines except time field)
    a = (LOGS / "d9_prefix2000_fast_mode1.out").read_text().splitlines()
    b = (LOGS / "d9_prefix2000_fast_rerun.out").read_text().splitlines()
    assert len(a) == len(b) == 1
    ma = RE_FAST_DONE.match(a[0]); mb = RE_FAST_DONE.match(b[0])
    assert ma and mb and ma.groups()[:6] == mb.groups()[:6]
    # D9 positive q10
    fdp2 = check_fast_vs_ref(LOGS / "d9_positive_q10_fast.out", LOGS / "d9_positive_q10_ref.out", 10, 25,
                             exp_totals=(8236, 140, 61, 0))
    fr, _ = parse_fast_full(LOGS / "d9_positive_q10_fast.out", 10, 25)
    assert len(fr) == 25, len(fr)
    # canonical saved D9 DONE-line format check (s_0089, untouched prior log)
    d9log = R9 / "D9/work/m37/logs_rows_q10_m37/s_0089.out"
    if d9log.exists():
        lines = d9log.read_text().splitlines()
        assert len(lines) == 1, len(lines)
        m = RE_FAST_DONE.match(lines[0])
        assert m, lines[0]
        g = m.groups()
        assert tuple(int(x) for x in g[:6]) == (10, 500000, 132790487, 0, 0, 0), g
    # single-row samples
    check_single_rows(4, CONTROLS / "d9_q4_m20_rows.txt", LOGS / "d9_q4_m20_single_rows_bin.out", 1, list(range(72)))
    sample_idx = [int(x) for x in (LOGS / "d9_prefix2000_sample_rows_indices.txt").read_text().split()]
    check_single_rows(10, CONTROLS / "d9_q10_m37_prefix2000.txt", LOGS / "d9_prefix2000_sample_rows_bin.out", 1, sample_idx)

    # K11
    exp = load_k11_expected()
    assert sum(exp.values()) == 92 and len(exp) == 6
    # brute stdout exact
    br = (LOGS / "k11_ref_brute.stdout").read_text().strip()
    assert br == "REF_BRUTE_K11 m=24..25 rho<=4 realizations=92 groups=6", br
    cases_none = check_k11_cases(LOGS / "k11_none_out.txt", exp, exp_nodes=6299, exp_found_sum=92)
    assert (LOGS / "k11_none_out.txt").read_bytes() == (LOGS / "k11_none_rerun.txt").read_bytes()
    # prior D10 saved control output: byte-identical for the NONE run
    prior_none = R9 / "D10/work/brute_k11/brute_out_none.txt"
    if prior_none.exists():
        assert (LOGS / "k11_none_out.txt").read_bytes() == prior_none.read_bytes(), "differs from prior D10 brute_out_none"
    # allowed exact: same found counts, tighter nodes/leaves
    cases_exact = check_k11_cases(LOGS / "k11_allowed_exact_out.txt", exp, exp_nodes=3793, exp_found_sum=92)
    # allowed shifted W: no realizations survive
    cases_shift = parse_case11(LOGS / "k11_allowed_shiftW_out.txt")
    assert len(cases_shift) == 6
    for c in cases_shift:
        key = (c["a2"], c["a3"], c["a4"], c["rho"], c["p4"])
        assert key in exp and c["found"] == 0 and c["leaves"] == 0, c
    assert sum(c["nodes"] for c in cases_shift) == 3527
    # prior D10 saved tuple-control output agrees in nodes/leaves/found/D (dmax differs)
    prior_tuple = R9 / "D10/work/brute_k11/brute_out_tuple.txt"
    if prior_tuple.exists():
        pc = parse_case11(prior_tuple)
        assert len(pc) == len(cases_exact) == 6
        for x, y in zip(pc, cases_exact):
            assert (x["a2"], x["a3"], x["a4"], x["de"], x["rho"], x["p4"], x["nodes"],
                    x["leaves"], x["found"], x["D"]) == \
                   (y["a2"], y["a3"], y["a4"], y["de"], y["rho"], y["p4"], y["nodes"],
                    y["leaves"], y["found"], y["D"]), (x, y)
    # canonical K=11 nonforced wall-sample head (5 cases, 59,201 nodes)
    ws = parse_case11(LOGS / "k11_wall_sample5_out.txt")
    assert len(ws) == 5
    exp_ws_keys = {(0, 54, 208, 0, 0), (0, 59, 229, 34, 0), (0, 61, 239, 68, 0),
                   (0, 62, 247, 26, 0), (0, 63, 249, 10, 0)}
    assert {(c["a2"], c["a3"], c["a4"], c["rho"], c["p4"]) for c in ws} == exp_ws_keys
    assert sum(c["nodes"] for c in ws) == 59201
    assert all(c["leaves"] == 0 and c["found"] == 0 for c in ws)
    prior_sample = R9 / "D10/work/k11_sample_out.txt"
    if prior_sample.exists():
        head5 = b"".join(prior_sample.read_bytes().splitlines(keepends=True)[:5])
        assert (LOGS / "k11_wall_sample5_out.txt").read_bytes() == head5
    # shards and resume
    assert (LOGS / "k11_shards_concat.txt").read_bytes() == (LOGS / "k11_allowed_exact_out.txt").read_bytes()
    for i in range(6):
        lines = [l for l in (LOGS / f"k11_shard_{i}.txt").read_text().splitlines() if l.strip()]
        assert len(lines) == 1
    assert "processed=0 skipped=1" in (LOGS / "k11_shard_3_resume.stderr").read_text()
    # fresh rebuild behaviour cross-checks (exact fields; timings ignored)
    def compare_v7_logs(p1, p2):
        r1, d1 = parse_v7_output(p1, 125 if "chunk000" in str(p1) else 1109)
        r2, d2 = parse_v7_output(p2, 125 if "chunk000" in str(p2) else 1109)
        assert r1 == r2 and d1 == d2
    compare_v7_logs(LOGS / "fresh_d5_chunk000_v7.out", LOGS / "d5_chunk000_v7.out")
    compare_v7_logs(LOGS / "fresh_d5_positive_rows_v7.out", LOGS / "d5_positive_rows_v7.out")
    ur1, ud1 = parse_unp(LOGS / "fresh_d5_positive_rows_unpruned.out", 1109)
    ur2, ud2 = parse_unp(LOGS / "d5_positive_rows_unpruned.out", 1109)
    assert ur1 == ur2 and ud1 == ud2
    def compare_fast_logs(p1, p2, q, n):
        r1, d1 = parse_fast_full(p1, q, n)
        r2, d2 = parse_fast_full(p2, q, n)
        assert r1 == r2 and d1 == d2
    compare_fast_logs(LOGS / "fresh_d9_q4_m20_fast_mode1.out", LOGS / "d9_q4_m20_fast_mode1.out", 4, 72)
    compare_fast_logs(LOGS / "fresh_d9_prefix2000_fast_mode1.out", LOGS / "d9_prefix2000_fast_mode1.out", 10, 2000)
    compare_fast_logs(LOGS / "fresh_d9_positive_q10_fast.out", LOGS / "d9_positive_q10_fast.out", 10, 25)
    assert (LOGS / "fresh_d9_gen_q4m20.txt").read_bytes() == (CONTROLS / "d9_q4_m20_rows.txt").read_bytes()
    assert (LOGS / "fresh_d9_verify_rows_q4.out").read_text().strip() == "VERIFY_ROWS PASS q=4 rows=72"
    assert (LOGS / "fresh_d9_verify_rows_prefix.out").read_text().strip() == "VERIFY_ROWS PASS q=10 rows=2000"
    assert (LOGS / "fresh_k11_none_out.txt").read_bytes() == (LOGS / "k11_none_out.txt").read_bytes()
    bl = (LOGS / "fresh_build.log").read_text().splitlines()
    assert len(bl) == 6
    for line in bl:
        nm, h = line.split()
        assert FRESH_SHA["bin/" + nm] == h, line
    print("ENGINE_AUDIT_PASSED")

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "--saved-only"
    if mode == "--full":
        full_reproduce()
    elif mode != "--saved-only":
        sys.stderr.write("usage: verify_engine_audit.py [--full|--saved-only]\n")
        return 2
    do_checks()
    return 0

if __name__ == "__main__":
    sys.exit(main())
