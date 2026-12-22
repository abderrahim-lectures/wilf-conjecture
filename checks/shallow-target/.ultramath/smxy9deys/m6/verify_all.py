#!/usr/bin/env python3
"""Single reproduction command for research/easy-axiom-2/m6 (criterion (C) at depth q=4).

   python3 verify_all.py            # fast (~2 min): exhaustive q=4 for m<=15, boxes, tight {2,4} cases
   python3 verify_all.py --full     # adds the exhaustive m=16,17 runs (~2 more min)

Checks: completion profile identity W=(e-q)Sigma+slack, (C), (C'), hierarchy identity
s_deficit - s_C = (e-q)Sigma+(e-1)rho, W>=0, n<=2 => alpha_q<=1, exact {2,4}-family maxima,
random vectors, and the refutation of D_alt = m-e by S_t=<9,9t+1,9t+3,9t+4> (t>=6).

Everything is exact integer arithmetic in C++ (g++ -O2); no floating point is used
in any certificate assertion.
"""
import subprocess, sys, os, time

HERE = os.path.dirname(os.path.abspath(__file__))
FULL = "--full" in sys.argv
SRC = ["opt_q4.cpp", "check_box.cpp", "maxsum.cpp", "rand_test2.cpp", "test_Dalt.cpp", "st_family.cpp"]

def build():
    for f in SRC:
        exe = os.path.join(HERE, f[:-4])
        subprocess.run(["g++", "-O2", "-std=c++17", "-o", exe, os.path.join(HERE, f)], check=True)

def run(args, timeout=1800):
    t0 = time.time()
    r = subprocess.run(args, capture_output=True, text=True, cwd=HERE, timeout=timeout)
    dt = time.time() - t0
    out = r.stdout.strip()
    print(out)
    if r.returncode != 0 or "FAILURE" in out:
        print("FAILED:", args)
        sys.exit(1)
    return out, dt

def main():
    build()
    print("=" * 100)
    print("1) EXHAUSTIVE q=4 CHECK  (all numerical semigroups with depth q=4 and multiplicity m)")
    print("   checks: completion identity W=(e-4)Sigma+eD+4(n-1-alpha_4)+rho = (e-4)Sigma+slack,")
    print("           (C) 4*alpha_4 <= eD+4(n-1)+rho,  (C') alpha_4 <= D+n-1+floor(rho/4),  W>=0,  n<=2 => alpha_4<=1")
    total = 0
    mlist = list(range(2, 16)) + ([16, 17] if FULL else [])
    for m in mlist:
        out, _ = run([os.path.join(HERE, "opt_q4"), str(m)])
        total += int(out.split("semigroups(q=4)=")[1].split()[0])
    print("   TOTAL q=4 semigroups checked:", total)
    print("=" * 100)
    print("2) KUNZ BOXES  (all valid Kunz vectors with 1<=k_r<=Q, depth q>=4, general q)")
    for (m, Q) in [(6, 5), (7, 5), (8, 6), (9, 6), (8, 8), (9, 8)]:
        run([os.path.join(HERE, "check_box"), str(m), str(Q)])
    print("=" * 100)
    print("3) EXACT EXTREMAL VALUES OF alpha_4 IN THE TIGHT {alpha_1=alpha_3=0, p_2=a, rho=0} FAMILY")
    print("   k_r in {2,4}, A={r:k_r=2}, alpha_4 = max |(A+A)_{<m} \\ A|;  slack = a*m+4a-alpha_4*(a+4)")
    for (a, m) in [(4, 15), (5, 19), (5, 21), (9, 40), (9, 41), (9, 42), (10, 49)]:
        out, _ = run([os.path.join(HERE, "maxsum"), str(a), str(m)])
        sl = int(out.split("slack=")[1].split()[0])
        assert sl >= -0, out
    print("=" * 100)
    print("4) RANDOM EXACT TESTS  (Kunz vectors in {2,3,4}^{m-1}, always valid; and {1..4} rejection)")
    run([os.path.join(HERE, "rand_test2"), "4000", "11", "40", "0"])
    run([os.path.join(HERE, "rand_test2"), "4000", "12", "25", "1"])
    print("=" * 100)
    print("5) D-NOTATION CHECK: alternative reading D_alt = m - e (brief) on Kunz boxes")
    run([os.path.join(HERE, "test_Dalt"), "8", "5"])
    run([os.path.join(HERE, "test_Dalt"), "9", "6"])
    print("=" * 100)
    print("6) EXACT REFUTATION OF THE ALTERNATIVE READING D_alt = m - e BY S_t = <9,9t+1,9t+3,9t+4>")
    run([os.path.join(HERE, "st_family"), "6", "60"])
    print("=" * 100)
    print("ALL CHECKS PASSED.  No violation of (C) or (C') found; identities hold on every enumerated semigroup.")
    return 0

if __name__ == "__main__":
    sys.exit(main())
