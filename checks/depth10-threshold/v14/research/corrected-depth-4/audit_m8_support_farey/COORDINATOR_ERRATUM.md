# Coordinator erratum on the gcd filter (m8, `smxyigmus`)

The unedited member report `report.md` calls the gcd-filtered run the corrected exhaustive count
and calls the unfiltered log a superset. That wording is not the authoritative interpretation.

For `S = (<m,b0,b1> cap [0,c)) U [c,infinity)`, `gcd(m,b0,b1) = 1` is **not** necessary:
missing residue classes are filled by all integers at level >= c, so non-coprime triples still
define valid numerical semigroups with conductor c.

Authoritative full-universe counts (original `finite_support.cpp`, unfiltered):

* q=8, M=120: prof0 `6,342,410`, prof1 `20,688,842`, prof2 `21,901,143`;
  minima `-6, 1, -3` with the same coprime attaining witnesses.
* q=9, M=182: prof0 `35,778,893`, prof1 `115,053,605`, prof2 `120,292,030`;
  minima `-9, 0, -1` with the same coprime attaining witnesses.

The gcd-filtered logs (`*_coprime.log`, counts `5,251,502 / 17,249,197 / 18,266,319` at q=8 and
`29,738,026 / 96,053,473 / 100,446,533` at q=9) are a subset with the same minima.  Both logs
are retained.  The finite lower-bound proof for all valid semigroups uses the unfiltered full
universe (or equivalently the unfiltered superset plus the exact attaining witnesses).
