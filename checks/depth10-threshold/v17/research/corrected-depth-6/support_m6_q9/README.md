# m6 accepted package: q=9 profile (1,2,0^6) all-m minimum W_0 = -1

Coordinator-copied from `.ultramath/smxzjkzvg/m6/q9p2/` (accepted submission).
Proof in `REPORT.md`; single reproduction command:

```sh
bash run_all.sh            # fast exact verification of saved certificates
bash run_all.sh --recollect --c0   # also re-run collector and c0 scan
```

Coordinator reran both (logs `../verify_m6.log` and `../verify_m6_heavy.log`):
fast exact verifier passed (10/10 SHA, 276 records, 1752 dual entries,
no integer lattice point survives); heavy `--recollect --c0` reproduced
the 276 bad strata byte-identically and passed the fresh c(0)=3 scan.
Min exact lb and all certificate SHAs are in REPORT.md §2.
