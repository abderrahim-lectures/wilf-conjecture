# m5 accepted package: q=4 n=4 profile (3,1,0) open-window theorem (W_0>=rho+4>=4)

Coordinator-copied from `.ultramath/smxzjkzvg/m5/` (accepted submission).
Proof in `REPORT.md`; exact verification in `q4_prof31_window/verify.sh`
(coordinator re-ran exit 0, log `verify_m5.log`). `SHA256SUMS.txt` is the
member's root manifest.

Result: for q=4, n=4, support-{1,2}, profile (3,1,0), every m>=51 and
0<=rho<=7 satisfies W_0>=rho+4>=4; combined with the m<=50 exhaustive
enumeration (6,566,867 semigroups, min 4 at m=19 rho=0) and the accepted
rho>=8 bounds, the global exact minimum is W_0=4, attained by
S=<19,30,31,47> U [76,inf).

Observational note: the root SHA manifest has a stale hash for REPORT.md
(and the nested `q4_prof31_window/SHA256SUMS.txt` is an earlier stale copy);
all code/logs/witnesses/verify.sh hashes match their current files and the
coordinator re-ran verify.sh exit 0.
