#!/usr/bin/env python3
"""Append member m7's formal-verification nodes to axiom-path/axiom-path.json.

The shared file is edited concurrently by other members, so the update is
done under an exclusive flock on the JSON file itself, re-reads the file
inside the lock, appends only missing node ids, writes to a temp file in the
same directory and renames atomically, then runs `axiom-path.py check`.

Usage:  python3 update_axiom_path.py [path/to/axiom-path.json]
"""
from __future__ import annotations
import fcntl
import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent

NEW_NODES = [
    {
        "id": "thm_m7_criterion_lean",
        "kind": "theorem",
        "name": "Exact p_q-interval criterion, machine-checked over Z (Lean 4, m7)",
        "statement": (
            "Lean 4 + Mathlib theorem TopHeavyCriterion.criterion_interval (and the division-free form "
            "criterion_iff) over integers q,n,D,a,d with 0<=d, 1<=a, 2<=H=n+D: with H=n+D, m0=H+a, "
            "m=m0+p, e=n+p, |L_T|=q-1+d, |L|=H+|L_T|, A=qm-e|L|=A0-p(H+d-1), B=(q-1)m-(e+a)|L_T|=B0-p d, "
            "A0=(q-n)D+qa-n(n-1+d), B0=(q-1)D-(n+a)d, there exist integers p>=0 and rho in [0,m-1] with "
            "W(S)=rho-A<0<=W(T)=rho-B iff max(0,ceil((B0-m0+1)/(d+1))) <= min(floor((A0-1)/(H+d-1)), "
            "floor((A0-B0-1)/(H-1))); rho=max(0,B) is a witness (TopHeavyCriterion.witness_rho). "
            "Consequences kernel-checked: A0-B0=a(q+d)-(n-1)H, A0>=1, A0>B0, i.e. (q-n)D+qa>=n(n-1+d)+1 and "
            "a(q+d)>(n-1)H (necessary_ineq1/2). Axioms: propext, Classical.choice, Quot.sound only."
        ),
        "status": "proved",
        "lean": ".ultramath/smxwhtr8z/m7/Criterion.lean:TopHeavyCriterion.criterion_interval",
        "depends_on": ["thm_m6_top_heavy_interval_criterion", "def_W0", "def_depth"],
        "refs": ["EliahouFromentin2019"],
    },
    {
        "id": "thm_m7_criterion_consequences_lean",
        "kind": "corollary",
        "name": "Parameter-free top-heavy necessary inequalities, machine-checked (m7)",
        "statement": (
            "If integers p>=0, rho>=0 satisfy rho<A=Af(q,n,D,a,d,p), B=Bf(q,n,D,a,d,p)<=rho with 0<=d, "
            "2<=H=n+D, then (q-n)D+qa >= n(n-1+d)+1 and a(q+d) > (n-1)H; proved in Lean 4 as "
            "TopHeavyCriterion.necessary_ineq1 / necessary_ineq2 (standard axioms only)."
        ),
        "status": "proved",
        "lean": ".ultramath/smxwhtr8z/m7/Criterion.lean:TopHeavyCriterion.necessary_ineq2",
        "depends_on": ["thm_m7_criterion_lean"],
        "refs": ["EliahouFromentin2019"],
    },
    {
        "id": "cor_m7_rigid_signature_no_counterexample",
        "kind": "corollary",
        "name": "Rigid depth-4 concentrated signature (1,2,0,3,4): criterion forces p_4=0, rho=0, m=10, W=-1 (m7)",
        "statement": (
            "In the concentrated q=4, n=3 stratum (alpha_1=2, D=alpha_2+alpha_3, delta=4+alpha_2, "
            "H=3+alpha_2+alpha_3, |L|=10+2alpha_2+alpha_3, W_0=rho+18+2alpha_2-alpha_3-4alpha_4), the rigid "
            "signature (alpha_2,alpha_3,alpha_4)=(0,3,4) has A0=1, B0=-19, H+delta-1=9, so the criterion "
            "inequality p_4(H+delta-1)<=A0-1=0 forces p_4=0; then rho<A=1 gives rho=0 and m=H+alpha_4+p_4=10 "
            "with W(S)=-1<0. Hence no minimal-depth counterexample with this signature and m>=20 exists "
            "(Kliem-Stump m<=19), giving a second, criterion-based route to m1's depth-4 concentrated n=3 "
            "exclusion once alpha=(1,2,0,3,4) is forced. Lean: TopHeavyCriterion.rigid_signature_dichotomy, "
            "q4n3_H/L/LT/W0, rigid_signature_A0/B0/m."
        ),
        "status": "proved",
        "lean": ".ultramath/smxwhtr8z/m7/Criterion.lean:TopHeavyCriterion.rigid_signature_dichotomy",
        "depends_on": ["thm_m7_criterion_lean", "thm_q4_concentrated_n3_all_m"],
        "refs": ["EliahouFromentin2019", "KliemStump2022"],
    },
    {
        "id": "check_m7_foundations_audit",
        "kind": "example",
        "name": "Independent exact audit: identities, truncation, criterion box (m7)",
        "statement": (
            "verify_foundations.py recomputes every invariant from the definitions (membership x in S iff "
            "x>=w[x mod m]) over all valid Kunz boxes (m,K)=(3,8),(4,7),(5,5),(6,4),(7,3) (1,517 semigroups) "
            "and checks: d_q=m-p_q, H=sum_{i<q}alpha_i=d_q-alpha_q, n+D=H with D=sum_{j=2}^{q-1}(alpha_j-p_j), "
            "alpha_1=p_1-1, |L|=sum_{i<q}(q-i)alpha_i, W_0=n|L|-q d_q+rho, W=e|L|-c=W_0+p_q(|L|-q), "
            "m=H+alpha_q+p_q, truncation T: q(T)=q-1, same m,rho, |L(T)|=|L|-H, e(T)=e+alpha_q, "
            "p_{q-1}(T)=p_{q-1}+p_q+alpha_q, alpha_{q-1}(T)=alpha_{q-1}-p_{q-1} (for q>=3), "
            "W(S)-W(T)=eH-m-alpha_q|L(T)|, A=A0-p_q(H+delta-1), B=B0-p_q delta, A0-B0=alpha_q(q+delta)-(n-1)H, "
            "delta>=floor(q/2)-1 when alpha_q>=1; plus an exhaustive criterion box: 97,020 tuples "
            "(q 4..10, n 2..8, D 0..8, delta 0..10, alpha_q 1..20), ceil/floor formula vs brute force over "
            "(p_q,rho) coincide in every case (58,897 feasible). Zero failures."
        ),
        "status": "checked",
        "lean": ".ultramath/smxwhtr8z/m7/verify_foundations.py",
        "depends_on": ["thm_m6_top_heavy_interval_criterion", "thm_truncation_general_identities"],
        "refs": ["EliahouFromentin2019"],
    },
    {
        "id": "check_m7_signature_counts",
        "kind": "example",
        "name": "Independent re-derivation of the q=4,rho=0 signature counts 55,951 and 453,874 (m7)",
        "statement": (
            "audit_signatures_q4.py re-implements the necessary signature constraints for q=4, rho=0 "
            "(profile sum n, level-sumset caps, m>=20, e<m/3, |L|>=18, W<0, W(T)>=0, criterion A>=1,B<=0) "
            "with a different loop nesting over (a1,a2,a3,a4,p2,p3,p4) and reproduces exactly 55,951 "
            "signatures for n=5 (m in [23,220]) and 453,874 for n=6 (m in [28,440]), matching m6."
        ),
        "status": "checked",
        "lean": ".ultramath/smxwhtr8z/m7/audit_signatures_q4.py",
        "depends_on": ["check_m6_top_heavy_q4_rho0_n5_n6"],
        "refs": ["EliahouFromentin2019"],
    },
    {
        "id": "check_m7_batch_q4_crossvalidation",
        "kind": "example",
        "name": "Cross-validation of m6's batch_q4 signature search by independent Kunz brute force (m7)",
        "statement": (
            "indep_kunz_check.cpp enumerates all valid Kunz vectors with k_r in {1,2,3,4} by DFS with "
            "incremental Kunz checks and computes the signature (alpha_1..alpha_4, d_2, d_3, d_4) from the "
            "definition (decomposability w_r=w_x+w_y in the Apery set). For every tuple "
            "(m,a1..a4,d2,d3,d4) with m<=9 (6,399 tuples) the set of realizable tuples equals exactly the "
            "set found by m6's batch_q4 (1,705 signatures, symmetric difference 0). Re-run of m6's "
            "certificate ./batch_q4 --max=100000000 t5_35.txt t6_40.txt reproduces "
            "sigs=1387 found=0 timeout=0 totalLeaves=107691625."
        ),
        "status": "checked",
        "lean": ".ultramath/smxwhtr8z/m7/indep_kunz_check.cpp",
        "depends_on": ["check_m6_top_heavy_q4_rho0_n5_n6"],
        "refs": ["EliahouFromentin2019"],
    },
    {
        "id": "thm_m7_completion_identity_lean",
        "kind": "theorem",
        "name": "Completion identity and equivalence of the completion inequality with Wilf (Lean 4, m7)",
        "statement": (
            "Over integers n,p,L,q,m,rho with c=qm-rho, e=n+p, W=eL-c, W_0=nL-q(m-p)+rho: "
            "W = W_0 + p(L-q), q W = L W_0 - (L-q)(nL-c), and for q>0 the completion inequality "
            "L W_0 >= (L-q)(nL-c) is equivalent to 0 <= W. Lean 4: "
            "TopHeavyCriterion.wilf_decomposition, completion_identity, completion_iff_wilf."
        ),
        "status": "proved",
        "lean": ".ultramath/smxwhtr8z/m7/Criterion.lean:TopHeavyCriterion.completion_iff_wilf",
        "depends_on": ["def_W0", "def_wilf", "def_depth"],
        "refs": ["EliahouFromentin2019"],
    },
]


def main():
    ap = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parents[2] / "axiom-path" / "axiom-path.json"
    ap = ap.resolve()
    tool = HERE.parents[2] / "tools" / "scripts" / "axiom-path.py"
    with open(ap, "r+") as fh:
        fcntl.flock(fh, fcntl.LOCK_EX)
        try:
            data = json.load(fh)
            nodes = data["nodes"]
            have = {n.get("id") for n in nodes}
            added = []
            for n in NEW_NODES:
                if n["id"] not in have:
                    nodes.append(n)
                    added.append(n["id"])
            if added:
                tmp = ap.with_suffix(".json.tmp.%d" % os.getpid())
                tmp.write_text(json.dumps(data, ensure_ascii=False, indent=1))
                os.replace(tmp, ap)
            print("added:", added if added else "(none; already present)")
        finally:
            fcntl.flock(fh, fcntl.LOCK_UN)
    r = subprocess.run([sys.executable, str(tool), "check", str(ap.parent)], capture_output=True, text=True)
    print(r.stdout.strip())
    return r.returncode


if __name__ == "__main__":
    sys.exit(main())
