#!/usr/bin/env python3
"""Single exact verifier for the package.
Usage:
  python3 verify_all.py           # book r<=20, nonrealizable certs, full-model boxes, realization scan <=14 (~85 s)
  python3 verify_all.py --full    # also realization scan sizes 15,16 (~2.5 min total)
All assertions use exact integers/Fractions; scipy is used only to propose candidate
lift vectors (milp) or candidate rational combinations (linprog), each of which is
subsequently checked with exact integer/Fraction arithmetic before any assertion.
"""
import sys, json, time, hashlib, os

def main(full=False):
    t0=time.time()
    print('=== 1. Book family B_r and e=4 semigroup S_r, exact verification r=2..20 ===')
    import book_family
    rows=[]
    for r in range(2,21):
        row=book_family.verify_r(r)
        rows.append(row)
        if r in (2,3,4,5,6,8,10,12,16,20): print(' ',row)
    with open('book_family_results.json','w') as f:
        json.dump(dict(r_min=2,r_max=20,rows=rows),f,indent=1)
    print('  book family PASSED for r=2..20')

    print('=== 2. Non-realizable size-14 residue-injective shapes: all injections certified ===')
    import nonrealizable
    out=[]
    for name,X in nonrealizable.SHAPES:
        res=nonrealizable.analyze_shape(name,X)
        out.append(res)
        print(f"  {name}: m={res['m']} margin={res['margin']} vm={res['vm']} D={res['D']} "
              f"corners={res['corners']} injections={res['n_injections']} all certified")
    with open('nonrealizable_certificates.json','w') as f:
        json.dump(out,f,indent=1)
    # controls
    from book_family import book
    from realize import constraints_for_lift, lift_feasible
    from certs import find_integrality_certificate
    X4=book(4); A4,b4,_=constraints_for_lift(X4,(1,4,5),16)
    assert find_integrality_certificate(A4,b4) is None and lift_feasible(X4,(1,4,5),16)
    assert lift_feasible(book(2),(1,2,3),4)
    print('  controls: realizable B_4 and m=4 accepted, no false certificate; PASSED')

    print('=== 3. All full divset models of e=4 semigroups in small Kunz boxes ===')
    import full_model_scan
    full_model_scan.run()

    print('=== 4. Exhaustive realization scan over all 3-var downsets ===')
    import verify_realization_scan
    Nmax=16 if full else 14
    verify_realization_scan.run(Nmax=Nmax, save=True)
    print(f'=== ALL VERIFICATION PASSED in {time.time()-t0:.1f}s ===')

if __name__=='__main__':
    main('--full' in sys.argv)
