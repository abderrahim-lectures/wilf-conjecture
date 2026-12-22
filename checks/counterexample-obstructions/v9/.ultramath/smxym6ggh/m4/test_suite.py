#!/usr/bin/env python3
"""Self-tests for the LRAT certificate layer and exact SAT witness decoder.

Checks:
  * a valid small UNSAT proof passes both lrat_check.cpp and the independent
    pure-Python reference checker;
  * six corrupted proof/CNF variants are rejected by lrat_check;
  * an actual q=9, p_q=1 semigroup assignment is encoded, solved by CaDiCaL,
    parsed from the competition witness, and verified back to exact semigroup
    invariants (exercising the SAT branch that had zero instances in sweeps).
"""
from __future__ import annotations

import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import certlib as cl
import sat_exist as se
import sat_realise as sr


def write(path, text):
    Path(path).write_text(text, encoding="ascii")


def expect_fail(cnf, proof, label):
    p = cl.run_checker(cnf, proof)
    if p.returncode == 0:
        raise AssertionError(f"corrupted proof accepted: {label}")
    print(f"PASS negative: {label} rejected ({p.stderr.strip().splitlines()[-1][:100]})")


def main():
    tmp = HERE / ".scratch" / "selftest"
    if tmp.exists():
        shutil.rmtree(tmp)
    tmp.mkdir(parents=True)
    cnf = tmp / "unsat.cnf"
    proof = tmp / "unsat.lrat"
    write(cnf, "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n")
    p = subprocess.run([cl.SOLVER_BIN, "--lrat", "--no-binary", "--quiet", str(cnf), str(proof)],
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    assert p.returncode == 20, (p.returncode, p.stdout, p.stderr)
    chk = cl.verify_proof_only(cnf, proof)
    ref = subprocess.run([sys.executable, str(HERE / "lrat_check_ref.py"), str(cnf), str(proof)],
                         capture_output=True, text=True)
    assert ref.returncode == 0 and ref.stdout.startswith("VERIFIED_UNSAT_REF"), ref.stderr
    print("PASS positive: C++ and Python checkers agree:", chk)

    orig = proof.read_text()
    lines = orig.splitlines(True)
    assert len(lines) >= 2
    # 1. truncated proof
    f = tmp / "trunc.lrat"; write(f, "".join(lines[:-1]))
    expect_fail(cnf, f, "truncated final empty clause")
    # 2. missing final hint
    last = lines[-1].split()
    # format id 0 hints... 0; drop the last nonzero hint
    assert last[-1] == "0" and len(last) >= 4
    bad_last = last[:-2] + ["0"]
    f = tmp / "nohint.lrat"; write(f, "".join(lines[:-1]) + " ".join(bad_last) + "\n")
    expect_fail(cnf, f, "dropped final RUP hint")
    # 3. drop an entire nonfinal addition line (body reference breaks)
    f = tmp / "dropmid.lrat"; write(f, "".join(lines[:1] + lines[2:]))
    expect_fail(cnf, f, "dropped middle addition")
    # 4. duplicate clause id (repeat a valid addition)
    dup = lines[:1] + lines[:1] + lines[1:]
    f = tmp / "dupid.lrat"; write(f, "".join(dup))
    expect_fail(cnf, f, "reused clause id")
    # 5. delete inactive clause
    f = tmp / "bad_del.lrat"; write(f, "99 d 99 0\n" + orig)
    expect_fail(cnf, f, "delete inactive clause")
    # 6. CNF missing one clause
    cnf_bad = tmp / "unsat_bad.cnf"
    write(cnf_bad, "p cnf 2 3\n1 2 0\n-1 2 0\n1 -2 0\n")
    expect_fail(cnf_bad, proof, "modified CNF with missing clause")

    # Synthetic RAT-group step (negative hint), then a RUP empty clause.
    rat_cnf = tmp / "rat.cnf"
    rat_proof = tmp / "rat.lrat"
    write(rat_cnf, "p cnf 2 4\n-1 -2 0\n1 2 0\n2 0\n-2 0\n")
    write(rat_proof, "5 1 2 0 -1 0\n6 0 3 4 0\n")
    chk_rat = cl.verify_proof_only(rat_cnf, rat_proof)
    assert "rat=1" in chk_rat and "rup=1" in chk_rat, chk_rat
    print("PASS RAT path:", chk_rat)

    # SAT branch on an actual q=9, p_q=1 semigroup.
    found = None
    for m in (4, 5, 6):
        for rho in range(0, m - 1):
            rstar, eps = sr.rho_params(m, rho)
            doms = []
            for r in range(1, m):
                vals = list(range(1 + eps[r], 10))
                if r == rstar:
                    vals = [9]
                doms.append(vals)
            for vals in itertools.product(*doms):
                lev = [0] + list(vals)
                ok = True
                for i in range(1, m):
                    for j in range(i, m):
                        t = (i + j) % m
                        if t == 0:
                            continue
                        if lev[t] > lev[i] + lev[j] + sr.kappa(i, j, eps):
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    continue
                chk_s = sr.check_semigroup(m, 9, rho, lev)
                if chk_s["prim_by_level"].get(9, 0) != 1:
                    continue
                found = (m, rho, lev, chk_s)
                break
            if found:
                break
        if found:
            break
    assert found is not None
    m, rho, lev_true, chk_s = found
    lm = Counter(lev_true[1:])
    prim = chk_s["prim_by_level"]
    n = 1 + sum(v for j, v in prim.items() if j < 9)
    built = se.build_cnf_exist(m, 9, rho, lm, n, pq=1)
    assert built is not None
    cnf2 = tmp / "sat_semigroup.cnf"
    proof2 = tmp / "sat_semigroup.lrat"
    wit_path = tmp / "sat_semigroup.witness"
    cl.write_dimacs(built[0], cnf2)
    p2 = subprocess.run([cl.SOLVER_BIN, "--lrat", "--no-binary", "--quiet", "-w", str(wit_path),
                         str(cnf2), str(proof2)],
                        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    assert p2.returncode == 10, (p2.returncode, p2.stdout, p2.stderr)
    model = cl.parse_witness_solution(wit_path)
    assert model
    fake_rec = dict(m=m, n=n, alpha_q=lm[9] - 1)
    wit = cl.check_semigroup_from_model(built, model, fake_rec, rho)
    assert wit["W"] == (sum(prim.values()) + 1) * (9 + sum(9 - lev_true[r] for r in range(1, m))) - (9 * m - rho)
    print(f"PASS SAT branch: actual q=9 p_q=1 semigroup m={m} rho={rho} "
          f"decoded e={wit['e']} ell={wit['ell']} W={wit['W']}, CNF model verified")
    print("ALL SELFTESTS PASSED")


if __name__ == "__main__":
    main()
