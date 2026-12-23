# m8 accepted package: depth-3 support-{1,2} minima for n=4,5,6 and cellwise n=4 duals

Coordinator-copied from `.ultramath/smxzjkzvg/m8/` (accepted submission).
Proof in `REPORT.md`; single reproduction command `bash run_all.sh`
(coordinator re-ran exit 0, log `../verify_m8.log`; manifest `SHA256SUMS.txt`
verified).

Results: exact global minima of W_0 for all depth q=3 profiles with n=4,5,6
(15 profiles, table in REPORT.md §1), exact witnesses re-evaluated by
independent Dijkstra/Apery code, and exact cellwise type-window LP dual
certificates (460 records: q=3..8 n=4 416 records, q=3 n=5 20, q=3 n=6 24).
Also refutes finite-box global-minimum use at q=3 n=4 and q=5 n=4
(concentrated witness W_0=0 at m=139 rho=0 u=(6,27,26) vs box min 11).
Open: global exact minima for support-{1,2} n=4 at q=5,6,7 (cellwise bounds
saved) and n>=7 at q=3.
