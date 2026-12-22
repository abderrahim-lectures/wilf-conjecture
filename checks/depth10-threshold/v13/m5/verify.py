#!/usr/bin/env python3
"""Exact integer verifier for the analytic Boolean truncation-defect
theorems (proof.md) and the finite extension q=17..200.

Usage:
  python3 verify.py --generate   # (re)write certificate.json
  python3 verify.py              # verify certificate.json exactly
"""
import json
import hashlib
import sys
from math import comb

QMIN, QMAX = 17, 200
EXTRA_LARGE = 5   # test n = q+1 .. q+EXTRA_LARGE
BIG_Q_MIN = 61    # record small-n hold sets for these q


def Bmin(q, n, T):
    """B_q(n) = min_{1<=k<=q} (q-k)(n^2 - T[k]), T[k]=C(n+k-1,k)."""
    return min((q - k) * (n * n - T[k]) for k in range(1, q + 1))


def cond(q, n):
    """Exact evaluation of (BT): returns (holds, maxF, noB, Slack)."""
    # T[k] = C(n+k-1,k), k=0..q;  U[k] = C(n+k-2,k), k=1..q
    T = [1] * (q + 1)
    for k in range(1, q + 1):
        T[k] = T[k - 1] * (n + k - 1) // k
    U = [0] * (q + 1)
    U[1] = n - 1
    for k in range(2, q + 1):
        U[k] = U[k - 1] * (n + k - 2) // k
    phi_q = n * n - T[q - 1]              # T[q-1] = C(n+q-2,q-1)
    Bq = Bmin(q, n, T)
    delta_q = phi_q - Bq
    if q - 1 >= 1:
        phi_qm1 = n * n - T[q - 2]        # T[q-2] = C(n+q-3,q-2)
        Bqm1 = Bmin(q - 1, n, T)
        delta_qm1 = phi_qm1 - Bqm1
    else:
        delta_qm1 = 0
    slack = delta_q - delta_qm1
    V = T[q - 1] * (q - 1) // (n + q - 2) if q >= 2 else 1
    # V = C(n+q-3,q-1); use direct comb to avoid division assumptions
    V = comb(n + q - 3, q - 1)
    maxF = None
    for k in range(2, q + 1):
        # simplified identity (q-k)*U[k] - V; check equal to original formula
        f_simpl = (q - k) * U[k] - V
        f_orig = q * U[k] - (n - 1) * T[k - 1] - V
        assert f_simpl == f_orig, ("F identity failed", q, n, k)
        if maxF is None or f_simpl > maxF:
            maxF = f_simpl
    noB = -(n - 1) * n - V
    holds = max(maxF, noB) <= slack
    return holds, maxF, noB, slack


def scan():
    small = {}
    total_cells = 0
    interval_ok = True
    large_ok = True
    boundary_fail = True
    for q in range(QMIN, QMAX + 1):
        lo = (q + 3) // 2
        # interval ceil((q+2)/2) .. q-2
        for n in range(lo, q - 1):
            total_cells += 1
            if not cond(q, n)[0]:
                interval_ok = False
                raise AssertionError(("interval failure", q, n))
        # large n q+1 .. q+EXTRA_LARGE
        for n in range(q + 1, q + EXTRA_LARGE + 1):
            total_cells += 1
            if not cond(q, n)[0]:
                large_ok = False
                raise AssertionError(("large failure", q, n))
        # boundary n=q-1,q must fail
        for n in (q - 1, q):
            total_cells += 1
            if cond(q, n)[0]:
                boundary_fail = False
                raise AssertionError(("boundary unexpectedly holds", q, n))
        if q >= BIG_Q_MIN:
            holds = []
            for n in range(2, lo):
                total_cells += 1
                if cond(q, n)[0]:
                    holds.append(n)
            small[str(q)] = holds
    return {
        "description": "Exact integer certificate for Boolean truncation-defect (BT), q=17..200",
        "q_min": QMIN, "q_max": QMAX,
        "extra_large": EXTRA_LARGE,
        "big_q_min": BIG_Q_MIN,
        "total_cells": total_cells,
        "interval_all_hold": interval_ok,
        "large_all_hold": large_ok,
        "boundary_all_fail": boundary_fail,
        "small_holds": small,
    }


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    # Exact correction of corrected-q1112-3 Sec.8 wording at q=4:
    # (BT) fails for every n>=5 at q=4 (Slack_4(n) = -n(n-1)/2 < 0,
    # maxF=0, M_noB<0).  Check the first witness n=5 explicitly.
    h4, mx4, nb4, sl4 = cond(4, 5)
    assert h4 is False and (mx4, nb4, sl4) == (0, -40, -10), \
        "q=4 correction witness failed"
    if "--generate" in sys.argv:
        cert = scan()
        with open("certificate.json", "w") as f:
            json.dump(cert, f, sort_keys=True, indent=1)
            f.write("\n")
        print("GENERATED certificate.json cells=%d sha256=%s" %
              (cert["total_cells"], sha256("certificate.json")))
        return
    with open("certificate.json") as f:
        saved = json.load(f)
    cert = scan()
    assert saved == cert, "certificate mismatch"
    with open("SHA256SUMS.txt") as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    hashes = {}
    for ln in lines:
        h, name = ln.split(None, 1)
        hashes[name.strip()] = h
    assert hashes.get("certificate.json") == sha256("certificate.json"), \
        "certificate SHA-256 mismatch"
    assert hashes.get("proof.md") == sha256("proof.md"), "proof.md SHA-256 mismatch"
    assert hashes.get("verify.py") == sha256("verify.py"), "verify.py SHA-256 mismatch"
    print("CERTIFICATE EXACTLY RE-VERIFIED")
    print("q range %d..%d, exact cells=%d" % (QMIN, QMAX, cert["total_cells"]))
    print("interval ceil((q+2)/2)<=n<=q-2 holds for all q: %s" % cert["interval_all_hold"])
    print("large n in q+1..q+%d holds for all q: %s" % (EXTRA_LARGE, cert["large_all_hold"]))
    print("n=q-1 and n=q fail for all q: %s" % cert["boundary_all_fail"])
    print("small-n sporadic hold sets recorded for q=%d..%d" % (BIG_Q_MIN, QMAX))
    print("ALL BOOLEAN TRUNCATION-DEFECT CHECKS PASSED")


if __name__ == "__main__":
    main()
