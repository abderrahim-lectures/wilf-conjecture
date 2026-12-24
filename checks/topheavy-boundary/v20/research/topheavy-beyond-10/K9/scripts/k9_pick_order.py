#!/usr/bin/env python3
"""Pick an exact deterministic shard order for this worker avoiding active K9
helper workers (other research/topheavy-beyond-10/K9_* runners) where possible.
Read-only; exact integer arithmetic only."""
import os, re, glob, sys
from collections import defaultdict, Counter
REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", ".."))
CASES = os.path.join(REPO, "research/topheavy-beyond-8/D5_k9_p4zero/data/cases_p4zero.txt")
pat = re.compile(r"^CASE9 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$")
def canon(s):
    d = "D1" if s <= 5 else ("D2" if s <= 10 else "D3")
    return os.path.join(REPO, "research/topheavy-beyond-9", d, "outputs", "shards", "shard_%02d_of_16.txt" % s)
cases = []
for line in open(CASES):
    if not line.strip(): continue
    p = line.split(); a2,a3,a4,de,rho,p4,dmax,na = map(int,p[1:])
    cases.append((a2,a3,a4,rho,p4,dmax))
done = [set() for _ in range(16)]
stats = defaultdict(list); allnodes = []
for s in range(16):
    path = canon(s)
    if not os.path.exists(path): continue
    for line in open(path):
        line = line.rstrip("\n")
        if not line: continue
        m = pat.match(line); assert m, line[:100]
        a2,a3,a4,de,rho,p4,dmax,nodes,leaves,found = map(int, m.groups()[:10])
        done[s].add((a2,a3,a4,rho,p4)); stats[(a2,a3)].append(nodes); allnodes.append(nodes)
gm = sum(allnodes)//len(allnodes) if allnodes else 700000
med = {k: sum(v)//len(v) for k,v in stats.items()}
num = [c for c in [sum(med[k] for k in med)//max(1,len(med))] if False]
def est(c):
    a2,a3,a4,rho,p4,dmax = c
    return med.get((a2,a3), gm)
rem = {}
for s in range(16):
    rem[s] = [c for idx,c in enumerate(cases) if idx % 16 == s and c[:5] not in done[s]]
# other K9 workers' remaining queues from /proc
other_queues = []
active = set()
for pid in os.listdir("/proc"):
    if not pid.isdigit(): continue
    try:
        args = open("/proc/%s/cmdline" % pid, "rb").read().split(b"\0")
    except Exception:
        continue
    args = [a.decode("utf-8", "ignore") for a in args if a]
    text = " ".join(args)
    if "research/topheavy-beyond-10/K9_coord" in text or re.search(r"research/topheavy-beyond-10/K9_k\d+", text):
        m = re.search(r"staging\.txt\s+(\d+)\s+16", text)
        if m:
            active.add(int(m.group(1)))
        if "k9_runner.py" in text and "--shards" in args:
            try:
                i = args.index("--shards")
                q = [int(x) for x in args[i+1].split(",") if x.strip()]
                # determine current shard if a driver child active under this pid? approximate by active set later
                other_queues.append(q)
            except Exception:
                pass
qcount = Counter()
for q in other_queues:
    for s in set(q):
        qcount[s] += 1
order = sorted(range(16), key=lambda s: (
    1 if s in active else 0,
    qcount.get(s, 0),
    sum(est(c) for c in rem[s]),
    s))
order = [s for s in order if rem[s]]
print(",".join(map(str, order)))
