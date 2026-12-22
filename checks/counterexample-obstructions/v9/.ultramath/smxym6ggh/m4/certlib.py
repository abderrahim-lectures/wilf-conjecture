#!/usr/bin/env python3
"""Shared exact-CNF and LRAT certificate utilities for q=9 carry-form calls.

All arithmetic is exact Python integers.  No floating point is used in any
certificate assertion.  A call is identified by (Delta, idx, rho) from a sweep
JSONL record; its CNF is rebuilt deterministically with the same baseline
encodings as .ultramath/smxy17dm3/m2 (sat_slackk for slack<=4, else sat_exist).
"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sat_exist as se
import sat_slackk as sk
import sat_realise as sr

Q = 9
SOLVER_BIN = "/opt/lean/bin/cadical"
SOLVER_VERSION = "cadical 2.1.2"
CHECKER_BIN = str(HERE / "lrat_check")


def lam_from_record(rec):
    return {int(k): int(v) for k, v in rec["lam"].items()}


def lm_from_record(rec):
    q = Q
    lam = lam_from_record(rec)
    h = sum(lam.values())
    lm = Counter({q - d: mult for d, mult in lam.items()})
    lm[q] += rec["m"] - 1 - h
    return lm


def slack_for(rec, rho):
    return int(rec["bound"][rho]) - int(rec["alpha_q"])


def build_call_cnf(rec, rho, force_mode=None):
    """Rebuild exact carry-form CNF for (rec, rho).

    Returns dict with: built (None for pre-SAT empty), encoding, slack,
    nv, nclauses, clauses; or built=None.
    """
    q = Q
    m = int(rec["m"])
    n = int(rec["n"])
    aq = int(rec["alpha_q"])
    slack = slack_for(rec, rho)
    if slack < 0:
        raise ValueError(f"rho={rho} is bound-killed (slack={slack}); no CNF exists")
    lm = lm_from_record(rec)
    mode = force_mode
    if mode is None:
        mode = "slackk" if slack <= 4 else "exist"
    if mode == "slackk":
        built = sk.build_cnf_slackk(m, q, rho, lm, n, pq=1, slack=slack)
    elif mode == "exist":
        built = se.build_cnf_exist(m, q, rho, lm, n, pq=1)
    else:
        raise ValueError(f"unknown encoding mode {mode}")
    if built is None:
        return dict(built=None, encoding=mode, slack=slack, m=m, n=n, alpha_q=aq)
    cnf = built[0]
    if sum(1 for _ in cnf.clauses) == 0:
        # Empty clause list is unsatisfiable only if explicitly empty clause.
        pass
    return dict(built=built, cnfspec=cnf, encoding=mode, slack=slack,
                m=m, n=n, alpha_q=aq, nv=int(cnf.nv),
                nclauses=len(cnf.clauses))


def canonical_clauses(cnf):
    """Clause order and intra-clause literal order are canonicalized.

    Sorting literals and clauses preserves the CNF exactly.  Duplicate
    literals are kept as emitted by the encoder (the encoders already dedup
    or use cardinality CNFs); tautologies, if any, remain syntactically valid.
    """
    out = []
    for cl in cnf.clauses:
        lits = sorted((int(x) for x in cl), key=lambda z: (abs(z), z))
        out.append(tuple(lits))
    out.sort()
    return out


def write_dimacs(cnf, path: str | os.PathLike, canonical=True):
    if canonical:
        cls = canonical_clauses(cnf)
    else:
        cls = [tuple(int(x) for x in cl) for cl in cnf.clauses]
    with open(path, "w", encoding="ascii", newline="\n") as f:
        f.write(f"p cnf {int(cnf.nv)} {len(cls)}\n")
        for cl in cls:
            if cl:
                f.write(" ".join(map(str, cl)) + " 0\n")
            else:
                f.write("0\n")
    return len(cls)


def sha256_file(path: str | os.PathLike, bufsize: int = 1 << 20):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(bufsize)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def parse_witness_solution(path: str | os.PathLike):
    """Parse competition-format witness file written by cadical -w."""
    lits = []
    try:
        with open(path, "r", encoding="ascii", errors="replace") as f:
            for line in f:
                s = line.strip()
                if not s:
                    continue
                if s.startswith("v"):
                    toks = s.split()[1:]
                    for tok in toks:
                        if tok == "0":
                            continue
                        lits.append(int(tok))
                elif s == "s SATISFIABLE":
                    continue
    except FileNotFoundError:
        return None
    return lits


def check_semigroup_from_model(built, model, rec, rho):
    """Decode a full SAT model and verify the numerical-semigroup Kunz data.

    Returns witness dict with exact integer fields.  Raises on any failure.
    """
    cnf, X, dom, rstar, eps = built[0], built[1], built[2], built[3], built[4]
    model_set = set(int(x) for x in model if int(x) > 0)
    # A model need not list a variable if it is free/false; sr.decode treats
    # positive literals only, so this matches existing sweep behavior.
    pos = set(x for x in model_set if x > 0)
    # sr.decode expects all positive model literals; pass sorted model.
    lev = sr.decode(sorted(pos), X, dom, int(rec["m"]))
    chk = sr.check_semigroup(int(rec["m"]), Q, int(rho), lev)
    p = chk["prim_by_level"]
    e = sum(p.values()) + 1
    ell = Q + sum(Q - lev[r] for r in range(1, int(rec["m"])))
    c = Q * int(rec["m"]) - int(rho)
    W = e * ell - c
    # Verify all asserted CNF clauses are satisfied by the model.
    litset = set(int(x) for x in model)
    for cl in cnf.clauses:
        if not any(int(lit) in litset for lit in cl):
            raise AssertionError("model does not satisfy CNF clause")
    return dict(
        rho=int(rho),
        lev=[int(lev[r]) for r in range(int(rec["m"]))],
        p={str(k): int(v) for k, v in sorted(p.items())},
        e=int(e),
        ell=int(ell),
        W=int(W),
    )


def run_solver_lrat(cnf_path, proof_path, witness_path=None, timeout=None, extra_args=None):
    cmd = [SOLVER_BIN, "--lrat", "--no-binary", "--quiet"]
    if witness_path:
        cmd += ["-w", str(witness_path)]
    if extra_args:
        cmd += list(extra_args)
    cmd += [str(cnf_path), str(proof_path)]
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       timeout=timeout, text=True)
    return p


def run_checker(cnf_path, proof_path, timeout=None):
    cmd = [CHECKER_BIN, str(cnf_path), str(proof_path)]
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       timeout=timeout, text=True)
    return p


def verify_proof_only(cnf_path, proof_path):
    p = run_checker(cnf_path, proof_path)
    if p.returncode != 0 or not p.stdout.startswith("VERIFIED_UNSAT"):
        raise AssertionError(
            f"LRAT checker rejected proof rc={p.returncode} "
            f"stdout={p.stdout!r} stderr={p.stderr!r}"
        )
    return p.stdout.strip()


def load_records_from_glob(pattern):
    import glob
    recs = []
    for fn in sorted(glob.glob(pattern)):
        with open(fn, "r", encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    recs.append((fn, json.loads(line)))
    return recs


def record_key(rec, rho):
    return f"D{int(rec['Delta'])}_idx{int(rec['idx'])}_rho{int(rho)}"
