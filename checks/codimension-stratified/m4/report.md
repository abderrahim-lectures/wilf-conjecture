# Independent audit of `results/structured-d.md` and Lean 4 certification of the all-$q$ $n=2$ near-attainment theorem

**Member.** m4 (swarm `smxy1odnb`, direction d5, support/audit and Lean).
**Date.** 2026-12-22.
**Arithmetic.** Every assertion in the saved verifier is Python `int` / `fractions.Fraction` only (no floating point). The Lean 4 development is checked by the kernel; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`; there is no `sorry`, `admit` or `native_decide`.
**Single reproduction command** from the repository root:

```bash
bash .ultramath/smxy1odnb/m4/run.sh
```

It runs the clean-room audit (writes `audit_certificate.json`) and compiles `StructuredDArithmetic.lean` (writes `lean_check.log`), then prints
`M4 STRUCTURED-D AUDIT + LEAN PACKAGE: ALL CHECKS PASSED` (about 65 s on the shared VM).

---

## 1. New proved theorem (Lean 4, standard axioms)

Let
$$B_q(2):=\min_{1\le k\le q}(q-k)(3-k),\qquad
L_q(2):=\min_{1\le k\le q}F_k(q,2),$$
where $F_k(q,2)$ is the piecewise band-polytope value of
`results/homology-resolutions-3.md` Theorem 4.1:
$$F_k(q,2)=\begin{cases}(k+1)(q+2-2k)-2,&k\le\lfloor(q+1)/2\rfloor,\\
a(a+1)+(k-q)(k+1)-2,&a=q+1-k,\ \ k>\lfloor(q+1)/2\rfloor.\end{cases}$$
Let further $f(q,D):=2\lceil q/(D+1)\rceil-D-3+\gcd(q,D+1)$ be the exact $n=2$
codimension formula of `results/structured-d.md` Theorem 3.4. Then:

**Theorem A (closed forms; all $q\ge4$).**
$$B_q(2)=-\Big\lfloor\frac{(q-3)^2}{4}\Big\rfloor,\qquad
L_q(2)=-\Big\lfloor\frac{(q-2)^2}{8}\Big\rfloor .$$
(Lean: `StructuredDAudit.Bq2_closed`, `StructuredDAudit.Lq2_closed`.)

**Theorem B (near-attainment made global; Lean formalization).** For every $q\ge4$ and every
integer $D$ with $1\le D\le q-1$:
$$f(q,D)=B_q(2)\iff(q,D)\in\{(4,2),(4,3),(5,3),(6,4)\},$$
$$f(q,D)=B_q(2)+1\iff(q,D)\in\{(5,2),(5,4),(7,5)\},$$
$$f(q,D)=L_q(2)\iff(q,D)\in\{(4,2),(4,3),(5,3),(6,4),(7,5),(8,6)\},$$
$$f(q,D)=L_q(2)+1\iff(q,D)\in\{(5,2),(5,4),(7,4),(9,7)\}.$$
(Lean: `StructuredDAudit.near_attainment_all_q` and
`StructuredDAudit.near_attainment_min_form`.) This extends the finite check
$4\le q\le120$ of `results/structured-d.md` Theorem 3.5 to **all** $q\ge4$.
The same all-$q$ extension was proved independently in this swarm by member
m8 (direction d2, accepted); the contribution here is a complete,
kernel-checked Lean 4 proof (together with Theorem A) and an independent
arithmetic audit. The proof below uses a shorter inequality than m8's
sharper $f(q,D)\ge4-q$.

### Proof of Theorem A

*$B_q(2)$.* For $1\le k\le q$ put $v_k=(q-k)(3-k)$. If $k\le3$, then
$q-k\ge0$ and $3-k\ge0$, so $v_k\ge0\ge-\lfloor(q-3)^2/4\rfloor$. If $k\ge3$,
put $a=q-k\ge0$, $b=k-3\ge0$; then $a+b=q-3$ and $v_k=-ab$. Since
$4ab=(a+b)^2-(a-b)^2\le(q-3)^2$, we get
$ab\le\lfloor(q-3)^2/4\rfloor$, so $v_k\ge-\lfloor(q-3)^2/4\rfloor$.
Equality is attained at $k=3+\lfloor(q-3)/2\rfloor$: with $m=q-3$,
$a=\lfloor m/2\rfloor$, $b=m-a$ and $ab=\lfloor m^2/4\rfloor$ (check the two
parities of $m$).

*$L_q(2)$.* First, if $k\le\lfloor(q+1)/2\rfloor$, then
$F_k=(k+1)(q+2-2k)-2=k(q-2k)+q$. If $2k\le q$ this is $\ge q>0$; if $q$ is
odd and $k=(q+1)/2$, it equals $q-k=(q-1)/2>0$. So the small branch is
strictly positive, hence at least the negative number
$-\lfloor(q-2)^2/8\rfloor$ (non-positive for $q\ge4$).

Now let $k>\lfloor(q+1)/2\rfloor$ and $t=q+1-k$. Using $a=t$, a direct expansion gives
$$8F_k(q,2)=8\bigl(2t^2-(q+2)t+q\bigr)=(4t-(q+2))^2-(q-2)^2\ge-(q-2)^2.$$
Thus $F_k\in\mathbb Z$ satisfies $8F_k\ge-(q-2)^2$, so
$F_k\ge\lceil-(q-2)^2/8\rceil=-\lfloor(q-2)^2/8\rfloor$.

For attainment write $q=4u+r$ with $0\le r<4$ and put $k_0=3u+r$
(note $u\ge1$ since $q\ge4$). Then $2k_0=6u+2r>4u+r+1=q+1$, so $k_0$ is in
the large branch, and $t=q+1-k_0=u+1$. Substitution gives
$F_{k_0}=2(u+1)^2-(4u+r+2)(u+1)+(4u+r)=-u(2u+r-2)$.
On the other hand
$$(q-2)^2=(4u+r-2)^2=8u(2u+r-2)+(r-2)^2,\qquad (r-2)^2<8,$$
so $\lfloor(q-2)^2/8\rfloor=u(2u+r-2)$ and hence
$F_{k_0}=-\lfloor(q-2)^2/8\rfloor$. This proves the closed form. $\square$

### Proof of Theorem B

Let $q\ge4$ and $1\le D\le q-1$. Since $\lceil q/(D+1)\rceil\ge1$ and
$\gcd(q,D+1)\ge1$,
$$f(q,D)=2\lceil q/(D+1)\rceil-D-3+\gcd(q,D+1)\ge -D. \tag{1}$$

For $q\ge13$ we have $D\le q-1$, so (1) gives $f(q,D)\ge-(q-1)$. Also
$$(q-2)^2-8(q+1)=q^2-12q-4=(q-13)(q+1)+9>0,$$
hence $8(q+1)\le(q-2)^2$ and therefore
$\lfloor(q-2)^2/8\rfloor\ge q+1$. By Theorem A,
$$L_q(2)=-\lfloor(q-2)^2/8\rfloor\le -(q+1).$$
Thus $f(q,D)\ge-(q-1)\ge L_q(2)+2$. Moreover $B_q(2)\le L_q(2)$ (for $4\le q\le5$
this is checked directly, and for $q\ge6$ it follows from
$(q-2)^2\le2(q-3)^2$, i.e. $q^2-8q+14\ge0$, which is
monotone for $q\ge4$ and nonnegative at $q=6$). Hence
$f(q,D)\ge L_q(2)+2>B_q(2)+1$ and $f(q,D)>L_q(2)+1$: **none** of the four
equalities of Theorem B can hold for $q\ge13$.

It remains to check the finite range $4\le q\le12$, $1\le D\le q-1$. In Lean
this is `near_attainment_finite`, proved by `interval_cases q`, `interval_cases D`
and kernel `decide`; it gives exactly the four sets displayed in Theorem B.
At the same time Theorem A identifies $B_q(2)$ and $L_q(2)$ with the two
displayed closed forms, yielding `near_attainment_min_form`. An independent
Python scan of the same formula for $4\le q\le1500$ agrees (not used as proof).
$\square$

---

## 2. Clean-room audit of `results/structured-d.md`

`audit_clean.py` was written from the definitions in
`results/proof-patterns.md` §2.1, `results/bacher-farey-2.md` §2.1,
`results/homology-resolutions-3.md` Theorem 4.1 and `results/structured-d.md`;
it imports **none** of `research/structured-d/`. It re-derives every invariant
from a Kunz vector (or an explicit Apéry set) and checks the package's exact
claims.

### 2.1 Exhaustive boxes and core identities

| box | semigroups ($q\ge2$) |
|---|---:|
| $m=4,\ q\le8$ | 288 |
| $m=5,\ q\le8$ | 1,379 |
| $m=6,\ q\le8$ | 9,349 |
| $m=7,\ q\le8$ | 43,437 |
| $m=8,\ q\le7$ | 126,532 |
| **total** | **180,985** (179,086 with $q\ge4$; 1,899 with $q=2,3$) |

For every one of these semigroups the verifier checks from scratch:
* all identities (I1)–(I12) recast in codimension form:
  $F=W_0-\rho+nL_p=n(n-1)(q-1)+q(n-1)D-nJ=n(n-1)(q-1)-qD+nE$,
  $|L|=1+(q-1)n-L_p+E$, $\tau=(q-1)(n-1)-L_p+E$,
  $W_0=n\tau-qD+\rho$, $W=e\tau-qD+\rho=W_0+p_q\tau=e|L|-c$;
* $D\le D_k(n,q)$, $L_p\le(q-2)(n-1)$, $E\ge0$;
* the band-polytope bound $F\ge F_{\rm band}(q,n,D)\ge B_q(n)$ in exact
  `Fraction` arithmetic (Theorem 3.2);
* the exclusion $W\ge W_0\ge n(n-1)-qD$ (Corollary 3.14);
* the $n=2$ exact formula $D\le q-1$, $F\ge f(q,D)$ (Theorem 3.4);
* the level-gap bounds (3.3)–(3.5) of m8 (Lemma A, Theorems D/G);
* the level-shadow, chain, multiset and type bounds of m4
  (Theorems 3.16–3.18), including $E\ge y_*(n,D)$,
  $E\ge\binom{R_*(n,D)}2$, $E\ge D+p_q-t$;
* the boundary identities at $q=2$ and $q=3$ (m1 Theorems 3.9–3.10,
  including $F=2n(n-1)-3D+n\beta_{2,2}$ at $q=3$);
* structured-class identities (m2 Theorems 3.6–3.8) for every symmetric,
  pseudo-symmetric or MED semigroup in the boxes: 999 symmetric
  (13 with $n=2$), 348 pseudo-symmetric (0 with $n=2$ and $m\ge4$),
  82,646 MED.

### 2.2 Exact certificates and explicit witnesses

* **Dual certificates.** The report's dual multipliers are re-checked
  independently in exact `Fraction` arithmetic for the full stated grid
  $4\le q\le12$, $2\le n\le6$, $D\le200$ plus $D=D_q$: **5,081 distinct
  triples** $(q,n,D)$ pass primal feasibility, dual feasibility
  (nonnegative reduced coefficients), primal = dual objective, and agreement
  with $F_{\rm band}$. See the erratum E2 below for the reported count 5,107.
* **$n=2$ sharp family.** 63 full Apéry constructions ($q\le12$, all
  $2\le R\le q$) pass the direct Apéry-closure test, reconstruct the Kunz
  vector and satisfy $q,n=2,D=R-1,J=\sum_{r=2}^R\lceil rq/R\rceil$,
  $F=f(q,D)$; 1,767 further parameter cases ($q\le60$) pass the level and
  residue conditions.
* **Small-$D$ sharp families.** 814 family instances ($4\le q\le40$,
  $2\le n\le9$, $D=1,2,3$) satisfy Kunz validity, $J=qD$ and
  $F=n(n-1)(q-1)-qD$.
* **Closed forms near-attainment.** $B_q(2)$ and $L_q(2)$ agree with the
  closed forms for $4\le q\le300$; the exact hit sets for $4\le q\le120$
  are the four sets of Theorem B (also confirmed for $q\le1500$ by a direct
  scan of $f$).
* **m4 witnesses.** The $q=4,m=60,\rho=51$, $B=\{95,97,101,103,106,116,119\}$
  semigroup is reconstructed from its $(q,m,\rho,B)$ data; it has
  $n=8,\ D=25,\ b_q=25,\ J=100,\ E=0,\ p_q=27,\ t=52,\ F=68$, with the exact
  primitive list printed in `research/structured-d/m4/report.md` §6.1. The
  five $E=0$, $D=\binom n2$ sharpness witnesses ($n=3,\dots,7$, $q=4$) and
  the 12 $n=2$ chain-equality Kunz vectors of §6.3 are all verified; the
  $y_*,R_*$ table entries of §6.4 are reproduced.
* **$S_k$ and band-relaxation witnesses.** For $3\le k\le30$ the semigroup
  $S_k=\langle5k,\dots,5k+4\rangle$ has exactly the invariants of
  Proposition 3.12 (in particular $F=W=5q(2q-1-k)>0$); the exact `Fraction`
  convex combination of the Boolean arrays $E_{j-1},E_j$ is a feasible
  monotone band array with the correct $D$ and $F<0$ for every $6\le k\le30$.
  The two two-generated equality witnesses $\langle5,6\rangle$ and
  $\langle5,7\rangle$ are reconstructed and verified.
* **Independent rerun of m4's own verifier** (not part of `run.sh`, takes
  $\sim100$ s): `python3 research/structured-d/m4/verify.py` prints
  `866768` semigroups, `118 of 134` cells matched, and exits 0, confirming
  the headline counts of that report.

### 2.3 Exact errata found (documentation/count only; no mathematical theorem refuted)

**E1 ($a_s/B_s$ at $n=2$).** `results/structured-d.md` §3.2 and
`research/structured-d/coordinator/coordinator_theorems.md` Theorem C2 state
"for $n=2$, $B_s=1$ and $a_s/B_s=2s-2-q$". With
$a_s=n(H_{s-1}-n)-qB_s$ and $H_{s-1}=s$, $B_s=1$ at $n=2$, the correct value is
$$a_s/B_s=2s-4-q.$$
Witness $s=2$: $a_2/B_2=-q$, whereas $2s-2-q=2-q$. The proof only uses that
$a_s/B_s$ is strictly increasing in $s$, which remains true; no inequality
or conclusion changes. (Verified in `audit_clean.check_errata`.)

**E2 (dual-certificate count).** The printed count "5,107 exact rational dual
certificates" in `results/structured-d.md` (Headline 2 and §4) counts repeated
boundary triples: `verify_dual_certificates.py` checks $D_{\max}$ inside the
loop when $D_{\max}\le200$ and then again after the loop. There are
**5,081 distinct triples** $(q,n,D)$; the 26 pairs $(q,n)$ with $D_{\max}\le200$
are checked twice, giving 5,107 check calls. Correct wording: 5,081 distinct
certificates (5,107 verification calls). The arithmetic itself is unaffected.

No other discrepancy was found in the audited claims.

---

## 3. What is proved, checked, refuted, open

* **Proved in Lean 4 (new formalization, standard axioms).** Theorem A (closed forms
  $B_q(2)=-\lfloor(q-3)^2/4\rfloor$ and $L_q(2)=-\lfloor(q-2)^2/8\rfloor$ for
  all $q\ge4$) and Theorem B (the full all-$q$ near-attainment list for
  $f(q,D)$), with complete human proofs in §1 and the kernel-checked Lean file
  `StructuredDArithmetic.lean`.
* **Checked exactly (new clean-room audit).** 180,985 semigroups in the
  boxes above; 5,081 dual LP certificates; the $n=2$ family (63 full +
  1,767 condition-level); 814 small-$D$ family instances; the near-attainment
  tables for $q\le120$ (and scan to $q=1500$); all explicit witnesses of
  m4/m8 quoted above; 999 symmetric, 348 pseudo-symmetric and 82,646 MED
  structured-class instances; the reported m4 866,768-semigroup rerun and
  118/134 cell count.
* **Refuted (exact witnesses).** Only the two documentation/count errata E1
  and E2. No mathematical assertion of `results/structured-d.md` was refuted
  by the audit.
* **Still open / not done.** Full Wilf's conjecture and the general
  completion inequality; Conjecture L and the realizability gap outside the
  proved strata; the analytic semigroup-level theorem $F\ge f(q,D)$
  (Theorem 3.4) is **not** formalized in Lean here—we formalized its exact
  arithmetic consequence and the closed forms/near-attainment layer only.
  We did not rerun every large member box (e.g. m3/m5/m8 boxes); the
  independent audit covers the boxes and witnesses listed above, while the
  m4 verifier was additionally rerun in full.

---

## 4. Files

* `report.md` — this report.
* `audit_clean.py` — clean-room exact verifier (Python `int`/`Fraction` only).
* `audit_certificate.json` — its certificate.
* `StructuredDArithmetic.lean` — Lean 4 file with Theorem A, Theorem B and
  their `#print axioms` checks.
* `lean_check.log` — compilation log (axioms checks).
* `run.sh` — single reproduction command.
