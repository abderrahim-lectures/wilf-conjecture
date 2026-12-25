#!/usr/bin/env python3
"""Exact verifier for the extended RIT/RIT_m exhaustive scan through |X| <= 32.

All checks use exact Python integers.  It verifies:
  * stored summary/dump consistency and MacMahon completeness totals;
  * exact cross-check of n1=3 counts for m<=30 against m1_corner/corner_ext.out;
  * exact equality of the m<=26 wild records with published m7_ritm m26 dump;
  * every dumped wild shape (111,314 at m<=32): divset, |X1|=3, D=m-4,
    margin formula, window length t, and t=2 uniqueness (Delta_3);
  * deterministic sample exact-vm cross-checks by subset DP;
  * all 14 m5 minimal wild patterns are wild (exact DP) and every wild shape
    through m=32 contains one of them up to S3 coordinate permutation;
  * external input SHA-256 hashes and canonical certificate equality.
No floating point is used.
"""
import hashlib, json, itertools, re, sys
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
OUT = HERE / "scan32_output.txt"
DUMP = HERE / "scan32_dump.txt"
CERT = HERE / "certificate.json"
MAXM = 32

EXT = {
    "minimal14": REPO / "research/etame-rit-n3b/m5_minimal/minimal14.json",
    "corner_out": REPO / "research/etame-rit-n3b/m1_corner/corner_ext.out",
    "m26_dump": REPO / "research/etame-rit-n3b/m7_ritm/ritm_enum_m26_dump.txt",
}
EXT_SHA = {
    "minimal14": "87a5e57191388d14a6bcab2db009349e5eab1363e1c51ce483dc77c10242d588",
    "corner_out": "f8ae735e9266b55cf1d445c4e0ce1299d706dfc4345954a36c2886555a0ca2c7",
    "m26_dump": "783926c408779c81891ee039eabd854e6db2ac8d0ffa3d6f820e5410602c9026",
}

def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def parse_seq(s):
    return tuple(tuple(int(x) for x in part.split(',')) for part in s.split(';'))

def points_of(seq):
    pts = set()
    for k, part in enumerate(seq):
        assert len(part) >= 1 and all(x >= 1 for x in part)
        assert all(part[i] >= part[i+1] for i in range(len(part)-1)), "slice not a partition"
        pts.update((i, j, k) for i, L in enumerate(part) for j in range(L))
    return frozenset(pts)

def exact_vm_and_invariants(pts):
    """Exact loopy-graph matching number via subset DP (integer arithmetic)."""
    assert (0, 0, 0) in pts
    # downset check
    for (i, j, k) in pts:
        if i: assert (i-1, j, k) in pts
        if j: assert (i, j-1, k) in pts
        if k: assert (i, j, k-1) in pts
    n1 = sum(1 for u in pts if u[0]+u[1]+u[2] == 1)
    D = sum(1 for u in pts if u[0]+u[1]+u[2] >= 2)
    # corners (maximal elements)
    corners = []
    for (i, j, k) in pts:
        if (i+1, j, k) not in pts and (i, j+1, k) not in pts and (i, j, k+1) not in pts:
            corners.append((i, j, k))
    nz = [u for u in pts if u != (0, 0, 0)]
    loops = set()
    edges = set()
    pset = pts
    for idx, u in enumerate(nz):
        if (2*u[0], 2*u[1], 2*u[2]) in pset:
            loops.add(u)
        for v in nz[idx+1:]:
            if (u[0]+v[0], u[1]+v[1], u[2]+v[2]) in pset:
                edges.add((u, v))
    verts = set()
    for u in loops:
        verts.add(u)
    for u, v in edges:
        verts.add(u); verts.add(v)
    Vlist = sorted(verts)
    idx = {u: i for i, u in enumerate(Vlist)}
    U = verts - loops
    adj = defaultdict(list)
    for u, v in edges:
        w = (1 if u in U else 0) + (1 if v in U else 0)
        if w > 0:
            iu, iv = idx[u], idx[v]
            adj[iu].append((iv, w))
            adj[iv].append((iu, w))
    n = len(Vlist)
    memo = {}
    def solve(mask):
        if mask == 0:
            return 0
        if mask in memo:
            return memo[mask]
        lb = mask & -mask
        i = lb.bit_length() - 1
        m1 = mask ^ lb
        best = solve(m1)
        for j, w in adj[i]:
            if (m1 >> j) & 1:
                val = w + solve(m1 & ~(1 << j))
                if val > best:
                    best = val
        memo[mask] = best
        return best
    vm = len(loops) + solve((1 << n) - 1)
    return dict(n1=n1, D=D, V=len(verts), loops=len(loops), edges=len(edges),
                corners=len(corners), vm=vm, margin=(n1+1)*vm - 2*D)

def macmahon(maxm):
    a = [0] * (maxm + 1)
    a[0] = 1
    for k in range(1, maxm + 1):
        for _ in range(k):
            for n in range(k, maxm + 1):
                a[n] += a[n-k]
    return a

def parse_kv_line(text, prefix):
    m = re.search(r'^' + re.escape(prefix) + r'(.*)$', text, re.M)
    assert m, prefix
    out = {}
    for tok in m.group(1).split():
        k, v = tok.split(':')
        out[int(k)] = int(v)
    return out

def main():
    # external hash checks
    for key, path in EXT.items():
        assert sha256(path) == EXT_SHA[key], (key, sha256(path))
    out_text = OUT.read_text()
    dump_text = DUMP.read_text()
    # dump summary equals output file
    assert [l for l in dump_text.splitlines() if not l.startswith('W ')] == out_text.splitlines()
    assert "MacMahon counts match: YES" in out_text
    assert "violations=0" in out_text
    assert f"MAXM={MAXM} shapes=37801061 (MacMahon sum=37801061)" in out_text

    # MacMahon totals
    mac = macmahon(MAXM)
    assert sum(mac[1:]) == 37801061
    totals_line = [l for l in out_text.splitlines() if l.startswith('totals by m:')]
    assert len(totals_line) == 1
    totals = {int(k): int(v) for k, v in (tok.split(':') for tok in totals_line[0].split() if ':' in tok and tok[0].isdigit())}
    assert totals == {m: mac[m] for m in range(1, MAXM + 1)}

    n1_line = [l for l in out_text.splitlines() if l.startswith('n1=3 counts:')]
    assert len(n1_line) == 1
    n1_by_m = {int(k): int(v) for k, v in (tok.split(':') for tok in n1_line[0].split() if ':' in tok and tok[0].isdigit())}
    # cross-check m<=30 against published m1_corner/corner_ext.out
    ext_txt = EXT["corner_out"].read_text()
    ext_n1 = {}
    for mm in re.finditer(r'^m=(\d+)\s+n1_3=(\d+)', ext_txt, re.M):
        ext_n1[int(mm.group(1))] = int(mm.group(2))
    for m in range(4, 31):
        assert n1_by_m[m] == ext_n1[m], (m, n1_by_m[m], ext_n1[m])

    m_wild = re.search(r'wild total=(\d+) by m:(.*)', out_text)
    assert m_wild
    wild_total = int(m_wild.group(1))
    wild_by_m = {}
    for tok in m_wild.group(2).split():
        k, v = tok.split(':'); wild_by_m[int(k)] = int(v)
    marg_txt = re.search(r'wild margin histogram \(absolute negative margin\):(.*)', out_text).group(1)
    margin_hist = {}
    for tok in marg_txt.split():
        k, v = tok.lstrip('-').split(':'); margin_hist[int(k)] = int(v)
    t_txt = re.search(r'wild forbidden-window length t histogram:(.*)', out_text).group(1)
    t_hist = {}
    for tok in t_txt.split():
        k, v = tok.split(':'); t_hist[int(k)] = int(v)
    tail = re.search(r'dpCalls=(\d+) maxVdp=(\d+) windowChecks=(\d+) violations=(\d+)', out_text)
    assert tail
    dpCalls, maxVdp, windowChecks, violations = map(int, tail.groups())
    assert violations == 0 and maxVdp <= 28 and dpCalls > 0

    # parse minimal14 patterns (wild check via exact DP)
    min14 = json.loads(EXT["minimal14"].read_text())
    assert len(min14) == 14
    pat_sets = []
    pat_usage = Counter()
    for r in min14:
        canon = frozenset(tuple(u) for u in r['canon'])
        inv = exact_vm_and_invariants(canon)
        assert inv['margin'] == -2 and inv['vm'] == r['vm'] and inv['D'] == r['D']
        variants = set()
        for perm in itertools.permutations(range(3)):
            variants.add(frozenset(tuple(u[perm[j]] for j in range(3)) for u in canon))
        pat_sets.append(variants)
    # check each pattern minimal via m5 data? Here only verify wildness; containment is key.
    t3_variants = pat_sets[0]

    # parse all W records
    recs = []
    by_m_check = Counter()
    marg_check = Counter()
    t_check = Counter()
    samples = []
    for line in dump_text.splitlines():
        if not line.startswith('W '):
            continue
        toks = line.split()
        m, D, vm, marg, t = map(int, toks[1:6])
        seq = parse_seq(toks[6])
        pts = points_of(seq)
        assert len(pts) == m
        assert (1,0,0) in pts and (0,1,0) in pts and (0,0,1) in pts
        n1 = sum(1 for u in pts if u[0]+u[1]+u[2] == 1)
        assert n1 == 3
        Dcalc = sum(1 for u in pts if u[0]+u[1]+u[2] >= 2)
        assert Dcalc == D == m - 4
        assert marg == 4 * vm - 2 * D < 0
        tt = 0
        while (4 + tt) * vm < 2 * D:
            tt += 1
        assert tt == t
        assert t in (1, 2)
        if t == 2:
            assert (m, D, vm, marg) == (20, 16, 6, -8)
            assert pts == frozenset((i,j,k) for i in range(4) for j in range(4) for k in range(4) if i+j+k <= 3)
        recs.append((m, D, vm, marg, t, seq, pts))
        by_m_check[m] += 1
        marg_check[-marg] += 1
        t_check[t] += 1
        # deterministic sample for full exact-vm DP cross-check
        if len(recs) % 5000 == 0:
            inv = exact_vm_and_invariants(pts)
            assert inv['V'] == m - 1 - inv['corners'], (m, inv)
            assert inv['vm'] == vm and inv['margin'] == marg, (m, vm, inv)
            samples.append(m)

    assert len(recs) == wild_total == 111314
    assert dict(by_m_check) == wild_by_m
    assert dict(marg_check) == margin_hist
    assert dict(t_check) == t_hist
    assert windowChecks == sum(r[4] for r in recs)
    # m<=26 records must equal published m7 m26 dump exactly (order and content)
    pub26 = [l for l in EXT["m26_dump"].read_text().splitlines() if l.startswith('W ')]
    ours26 = [l for l in dump_text.splitlines()
              if l.startswith('W ') and int(l.split()[1]) <= 26]
    assert ours26 == pub26 and len(ours26) == 5595

    # containment of the 14 minimal wild patterns in every wild record
    matched = 0
    t3_contained = 0
    t3_free_by_m = Counter()
    for (m, D, vm, marg, t, seq, pts) in recs:
        hit = False
        for variants in pat_sets:
            if any(q <= pts for q in variants):
                hit = True
                break
        assert hit, ("no minimal pattern contained", m, seq)
        matched += 1
        if any(q <= pts for q in t3_variants):
            t3_contained += 1
        else:
            t3_free_by_m[m] += 1

    # build canonical certificate
    cert = {
        "maxm": MAXM,
        "total_nonempty_3var_downsets": 37801061,
        "macmahon_match": True,
        "n1_eq_3_total": sum(n1_by_m.values()),
        "n1_eq_3_by_m": {str(k): v for k, v in sorted(n1_by_m.items()) if v},
        "wild_total": wild_total,
        "wild_by_m": {str(k): v for k, v in sorted(wild_by_m.items())},
        "wild_margin_abs_hist": {str(k): v for k, v in sorted(margin_hist.items())},
        "wild_t_hist": {str(k): v for k, v in sorted(t_hist.items())},
        "dpCalls": dpCalls,
        "maxVdp": maxVdp,
        "windowChecks": windowChecks,
        "violations": violations,
        "minimal14_containment": {
            "matched": matched,
            "total": len(recs),
            "t3_contained": t3_contained,
            "t3_free": len(recs) - t3_contained,
            "t3_free_by_m": {str(k): v for k, v in sorted(t3_free_by_m.items())},
        },
        "external_hashes": EXT_SHA,
        "file_hashes": {
            "scan32_output.txt": sha256(OUT),
            "scan32_dump.txt": sha256(DUMP),
            "rit_scan.cpp": sha256(HERE / "rit_scan.cpp"),
            "verify_scan.py": sha256(HERE / "verify_scan.py"),
        },
    }
    blob = (json.dumps(cert, sort_keys=True, indent=2) + "\n").encode()
    if CERT.exists():
        assert CERT.read_bytes() == blob, "certificate.json mismatch"
    else:
        CERT.write_bytes(blob)
    print("EXTENDED RIT/RIT_m SCAN VERIFIED (sizes <= 32)")
    print("  nonempty 3-var downsets:", cert["total_nonempty_3var_downsets"])
    print("  |X1|=3 shapes total:", cert["n1_eq_3_total"])
    print("  wild shapes:", cert["wild_total"], "by m:", cert["wild_by_m"])
    print("  margin |M| hist:", cert["wild_margin_abs_hist"])
    print("  t hist:", cert["wild_t_hist"])
    print("  minimal14 containment:", cert["minimal14_containment"]["matched"], "/", cert["minimal14_containment"]["total"],
          "T3-free:", cert["minimal14_containment"]["t3_free"])
    print("  output sha256:", cert["file_hashes"]["scan32_output.txt"])
    print("  dump   sha256:", cert["file_hashes"]["scan32_dump.txt"])
    print("  cert   sha256:", hashlib.sha256(blob).hexdigest())
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
