#!/usr/bin/env python3
"""Certify a given C: enumerate bad shapes, then kill each at all negative
multiplicities via closure (topk=2) or exact SAT D-bound."""
import sys, time, json, os
from verify_boundary import certify_C, stats_fast, negative_m_list
from closure_check import killed_by_closure
from sat_exact_D import max_D_any_rho, check_D

def run(C, sat_timeout=600, verbose=True):
    t0 = time.time()
    nA, nB, bad = certify_C(C, verbose=False)
    if verbose:
        print("C=%d enumeration: nA=%d nB=%d bad=%d (%.1fs)" % (C, nA, nB, len(bad), time.time() - t0), flush=True)
    results = []
    unresolved = []
    for (Cc, q, lam, h, Ppos, Pany) in bad:
        assert Cc == C
        negm = negative_m_list(C, q, h, Ppos, Pany)
        closure_ok = []
        sat_ok = []
        rem = []
        for m in negm:
            k, ns = killed_by_closure(lam, q, m, topk=2)
            if k:
                closure_ok.append(m)
                continue
            # exact D threshold: W<0 requires D >= floor(m*Delta/|L|)+1
            # Delta = q+C, |L| = 2q+C
            T = (m * (q + C)) // (2 * q + C) + 1
            t1 = time.time()
            wits, stats = max_D_any_rho(lam, q, m, T, timeout=sat_timeout)
            if not wits and set(stats) <= {"unsat", "empty"}:
                sat_ok.append((m, T, dict(stats), round(time.time() - t1, 1)))
            else:
                # either a genuine witness or a timeout/error: leave open
                rem.append((m, T, len(wits), dict(stats)))
                unresolved.append((C, q, lam, h, Ppos, Pany, m, T,
                                   wits[0][0] if wits else None,
                                   wits[0][2] if wits else None,
                                   dict(stats)))
        results.append({"q": q, "lam": list(lam), "h": h, "Ppos": Ppos, "Pany": Pany,
                        "negm": negm, "closure_killed": closure_ok,
                        "sat_killed": sat_ok, "open": rem})
        if verbose:
            print("  shape q=%d lam=%s negm=%s closure=%s sat=%s open=%s" % (
                q, lam, negm, closure_ok, [x[0] for x in sat_ok], rem), flush=True)
    out = {"C": C, "nA": nA, "nB": nB, "nbad": len(bad), "results": results,
           "unresolved": unresolved}
    fn = "pipeline_C%d.json" % C
    with open(fn, 'w') as fh:
        json.dump(out, fh, indent=1)
    if verbose:
        print("C=%d DONE unresolved=%d total %.1fs -> %s" % (C, len(unresolved), time.time() - t0, fn), flush=True)
    return out

if __name__ == '__main__':
    C = int(sys.argv[1])
    run(C)
