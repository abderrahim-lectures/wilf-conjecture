#!/usr/bin/env python3
"""Exact verifier for the formal K=9 nonforced p4=0 reduction package.

Checks, using exact Python integers only:
  1. the D6 reduced-data constants/hashes this formalisation refers to
     (read-only prior package);
  2. exact combinatorial instances of D6 Lemmas 1-3 on an exhaustive small
     range and on deterministic random larger instances (an independent
     oracle complementing the Lean proof);
  3. absence of `sorry`/`admit`/`axiom`/`native_decide` in the Lean source;
  4. a fresh `lean` compilation of src/K9Reduction.lean, its axiom printout
     (only propext, Classical.choice, Quot.sound), and the saved build log.

Prints FORMAL_K9_VERIFY_PASSED on success.
"""
import hashlib
import itertools
import random
import re
import subprocess
import sys
from pathlib import Path

PKG = Path(__file__).resolve().parent
REPO = PKG.parents[2]
LEAN_BIN = "lean"


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def counts(delta, tau, rho):
    vals = sorted(delta)
    assert len(vals) == 9
    assert all(1 <= x < tau for x in vals)
    m = tau + rho
    T = 2 * tau + rho
    pair_ms = [vals[i] + vals[j] for i in range(9) for j in range(i, 9)]
    assert len(pair_ms) == 45
    D2 = set(pair_ms)
    mult = {s: pair_ms.count(s) for s in D2}
    D2low = {s for s in D2 if s < tau}
    alpha2 = len(D2low - set(vals))
    inDlow = len(D2low & set(vals))
    coll = 45 - len(D2)
    D2high = {s for s in D2 if tau <= s < T}
    A0 = set(vals) | D2low
    badHigh = {s for s in D2high if s == m or (s - m in A0)}
    U = {s for s in D2high if s != m and (s < m or (s - m not in A0))}
    assert badHigh.isdisjoint(U) and badHigh | U == D2high
    g = alpha2 + len(U)
    loss = 45 - g
    assert loss == coll + inDlow + len(badHigh)
    LP = sum(1 for s in pair_ms if s < tau)
    assert LP == sum(mult[s] for s in D2low)

    # triple multisets i <= j <= k
    tri_ms = [vals[i] + vals[j] + vals[k]
              for i in range(9) for j in range(i, 9) for k in range(j, 9)]
    assert len(tri_ms) == 165
    D3 = set(tri_ms)
    D3low = {s for s in D3 if 0 < s < tau}
    V = len(D3low - (set(vals) | D2low))
    Waux = len({s for s in D3
                if tau <= s < T and s not in D2 and s != m and
                (s <= m or (s - m not in set(vals) | D2 | D3low))})
    return dict(m=m, T=T, D2=D2, D2low=D2low, D2high=D2high, alpha2=alpha2,
                inDlow=inDlow, coll=coll, badHigh=len(badHigh), U=len(U),
                g=g, loss=loss, LP=LP, D3=D3, D3low=D3low, V=V, Waux=Waux)


def comb3(n: int) -> int:
    return n * (n - 1) * (n - 2) // 6 if n >= 3 else 0


def check_instance(delta, tau, rho):
    c = counts(delta, tau, rho)
    alpha2, loss, LP, V, Waux = c["alpha2"], c["loss"], c["LP"], c["V"], c["Waux"]
    # Lemma 1
    assert alpha2 <= LP <= alpha2 + loss
    # Lemma 2 (only when V >= 1)
    if V >= 1:
        mup = max(0, 9 - (alpha2 + loss))
        C = comb3(mup + 2)
        b0 = (2 * tau) // 3 + 1
        D = max(0, (2 * tau + rho) - 3 * b0)
        assert Waux + C + V <= 165 + min(C, D), (delta, tau, rho, c, C, D)
    # Lemma 3: range bound and e1 lower bounds under conductor condition
    a = min(delta)
    A = alpha2 + loss
    e1min = (tau + 1) // 2 if A == 0 else max(1, 10 - A)
    assert a >= e1min, (delta, tau, rho, A, a, e1min)
    if A == 0:
        assert a >= (tau + 1) // 2
    if (tau - 1) not in set(delta):
        R = max(0, min(c["T"] - 1, 3 * tau - 6) - max(tau, 3 * a) + 1)
        R2 = max(0, min(c["T"] - 1, 3 * tau - 6) - max(tau, 3 * e1min) + 1)
        assert Waux <= R <= R2, (delta, tau, rho, c, R, R2)
    return c


def main() -> int:
    print("verify: prior D6 reduced-data anchors")
    d6 = REPO / "research" / "topheavy-beyond-7" / "D6"
    cases = d6 / "data" / "cases_genD3R.txt"
    allowed = d6 / "data" / "allowed_genD3R.txt"
    assert sha256(cases) == "54833c4c46eb2d3f65ab2976ef1cf85dac975cbd1b790e2693c8d15ea8662c4b"
    assert sha256(allowed) == "f959195c8b9f3fa469de58f5395d8e66b30302b1771c771cd641a38849a59b6e"
    lines = cases.read_text().splitlines()
    p4zero = [ln for ln in lines if ln.split()[6] == "0"]
    assert len(lines) == 13829 and len(p4zero) == 13434
    assert len(allowed.read_text().splitlines()) == 32701
    print("  D6 cases_genD3R.txt: 13829 lines, p4=0: 13434; allowed: 32701 lines")

    print("verify: exhaustive small exact instances (tau=10..14, rho=0..5)")
    n_ex = 0
    n_vpos = 0
    for tau in range(10, 15):
        for delta in itertools.combinations(range(1, tau), 9):
            for rho in range(0, 6):
                c = check_instance(delta, tau, rho)
                n_ex += 1
                if c["V"] >= 1:
                    n_vpos += 1
    print(f"  checked {n_ex} instances ({n_vpos} with V>=1)")

    print("verify: deterministic random larger instances")
    rng = random.Random(20261223)
    n_rnd = 0
    n_rnd_vpos = 0
    for _ in range(800):
        tau = rng.randint(15, 120)
        delta = tuple(sorted(rng.sample(range(1, tau), 9)))
        rho = rng.randint(0, 250)
        c = check_instance(delta, tau, rho)
        n_rnd += 1
        if c["V"] >= 1:
            n_rnd_vpos += 1
    # targeted larger tables where V>=1 is common
    for tau in (20, 30, 45, 60, 90):
        for _ in range(100):
            delta = tuple(sorted(rng.sample(range(1, tau), 9)))
            for rho in (0, tau // 2, tau):
                c = check_instance(delta, tau, rho)
                n_rnd += 1
                if c["V"] >= 1:
                    n_rnd_vpos += 1
    print(f"  checked {n_rnd} random instances ({n_rnd_vpos} with V>=1)")

    print("verify: Lean source hygiene")
    src = PKG / "src" / "K9Reduction.lean"
    text = src.read_text()
    bad = re.findall(r"\b(sorry|admit|native_decide|axiom|constant)\b", text)
    assert not bad, f"forbidden tokens: {bad}"
    for name in ("lemma1", "lemma2", "lemma3_e1_bounds", "lemma3_range",
                 "lemma3", "lemma3_full"):
        assert f"lemma {name} " in text
    print(f"  {src.relative_to(PKG)}: {len(text.splitlines())} lines, no sorry/admit/native_decide/axiom")

    print("verify: fresh Lean compilation")
    log_path = PKG / "logs" / "lean_build.log"
    log_path.parent.mkdir(exist_ok=True)
    proc = subprocess.run([LEAN_BIN, str(src.relative_to(PKG))], cwd=PKG,
                          capture_output=True, text=True)
    out = proc.stdout + proc.stderr
    log_path.write_text(out)
    if proc.returncode != 0:
        print(out)
        return 1
    expected_axioms = "[propext, Classical.choice, Quot.sound]"
    ax_lines = [ln for ln in out.splitlines() if ln.startswith("'TopHeavy.K9.")]
    assert len(ax_lines) == 6, ax_lines
    for ln in ax_lines:
        assert expected_axioms in ln, ln
        assert "sorryAx" not in ln
    print(f"  lean exit 0; axiom printout ({len(ax_lines)} theorems) uses only standard axioms")
    print("FORMAL_K9_VERIFY_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
