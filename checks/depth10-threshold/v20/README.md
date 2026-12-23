# Depth-ten threshold v20 checkers

Exact checkers for the new results of Paper 12 v20: the 12 further Farey
exception profiles (`thm:fareyprogress`), the six exact support-$\{1,2\}$
minima at $q=8$ and $q=10$ (`thm:supportmin810`) and the two independent
depth-28 certificate packages (m3 and m4). Every assertion uses exact Python
`int` / `fractions.Fraction` or exact integer C++.

Commands run from this directory (`checks/depth10-threshold/v20/`). First
decompress the inherited v2 depth-28 certificate:

```sh
bash materialize.sh
```

## Farey exception profiles: 12 further profiles closed (Theorem `thm:fareyprogress`)

```sh
cd research/corrected-depth-7/farey_m2
python3 verify_m2.py
```

It checks exact orbit-averaged active-multiset dual certificates for the 12
profiles, with 632 cell records over 36, 44, 64 and 84 Farey cells. The
minimum exact lower bound is $-3996079743/623623$ at $q=9$, $n=8$, profile
$(4,4,0^6)$. It writes `remaining_after_m2coord.json` with 54 profiles
(SHA-256 `9259bf05...99d95bc4`) and prints `PASSED`.

## Support-$\{1,2\}$ $n=3$ minima at $q=8$ and $q=10$ (Theorem `thm:supportmin810`)

```sh
cd research/corrected-depth-7/support_m1
bash run_all.sh
```

It checks the exact LP dual records (282 for $q=8,10$ with $n=3$ and 228 for
$q=10$ with $n=4$), the exact CAD bad-strata scans, the finite-box logs and
the six witnesses. It prints `ALL EXACT SUPPORT-MINIMA VERIFICATIONS PASSED`.

## Independent depth-28 packages (m3 and m4)

```sh
cd research/corrected-depth-7/depth28_m3
python3 verify_m3.py --procs 2
cd ../depth28_m4
python3 scripts/verify_package.py --procs 2
```

`verify_m3.py` checks the 1,313 records (393 free and 2 complete 460-cell
bundles) covering the 395 earlier open profiles, exact coverage, margins and
the full 4,984-profile residual universe. It prints `M3 DEPTH 28 VERIFICATION
PASSED`. `verify_package.py` checks the 854 records (394 free and one
complete 460-cell bundle), the 395-profile coverage, disjointness and the
minimum exact lower bound. It prints `M4 DEPTH 28 PACKAGE VERIFIED`.
