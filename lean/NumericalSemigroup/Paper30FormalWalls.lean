import Mathlib

set_option maxRecDepth 4096

/-!
# Paper 30, `prop:formal-walls`

This module formalizes the two exact finite claims in `prop:formal-walls`:

* On the width-feasible formal rows of the residual cell
  `(q, |L|) = (5, 38)` (30,425 rows; source file
  `research/topheavy-beyond-9/D5_q5_L38/cells/q5_L38/width_feasible_q5_L38.txt`,
  SHA-256 `a72ee2b5e316a59b6cf7658f06430523c7ad4e8ce911d863b019ec54840668e6`),
  the bound `2 e ell ≥ n d_q` fails on 8,535 rows.
* On the formal frontier rows with `q = 26` and `p_q = 1`
  (`rho = 0, ..., 17`), the bound `W_0 ≥ -p_q` fails on all 18 rows.

The `q = 5` count is certified by the compact multiplicity list
`q5MultiplicityCertificate`, which records the 197 distinct groups
`(n, e, m, p_q)` occurring in the cell together with their multiplicities.
All arithmetic on the certificate is checked by kernel reduction
(`by decide`).  The companion script `verify_certificate.py` (run by
`verify.sh`) checks the source file SHA-256 and that the certificate equals
the exact grouping of the source rows.
-/

namespace Paper30FormalWalls

/-! ## The `(q, |L|) = (5, 38)` cell -/

/-- The `|L| = ell` value of the residual cell. -/
def q5L : Nat := 38

/-- One multiplicity entry of the compact grouping certificate. -/
structure Q5Entry where
  n : Nat
  e : Nat
  m : Nat
  pq : Nat
  mult : Nat
deriving Repr, DecidableEq, Inhabited

/-- The bound asserted in `prop:formal-walls`: `2 e ell ≥ n d_q`, with
`ell = 38` and `d_q = m - p_q`. -/
def Q5BoundHolds (n e m pq : Nat) : Prop :=
  2 * e * q5L ≥ n * (m - pq)

/-- Boolean failure predicate for a group `(n, e, m, p_q)`. -/
def q5GroupFails (n e m pq : Nat) : Bool :=
  decide (2 * e * q5L < n * (m - pq))

theorem q5GroupFails_eq_true_iff (n e m pq : Nat) :
    q5GroupFails n e m pq = true ↔ 2 * e * q5L < n * (m - pq) := by
  simp [q5GroupFails]

/-- Compact multiplicity certificate for the 30,425 rows of the
`(q, |L|) = (5, 38)` width-feasible cell: 197 distinct `(n, e, m, p_q)`
groups with exact multiplicities. -/
def q5MultiplicityCertificate : List Q5Entry := [
  ⟨5, 5, 39, 0, 83⟩,
  ⟨5, 5, 40, 0, 152⟩,
  ⟨5, 5, 41, 0, 161⟩,
  ⟨5, 5, 42, 0, 202⟩,
  ⟨5, 5, 43, 0, 150⟩,
  ⟨5, 5, 44, 0, 74⟩,
  ⟨5, 5, 45, 0, 89⟩,
  ⟨5, 5, 46, 0, 5⟩,
  ⟨5, 5, 47, 0, 9⟩,
  ⟨6, 6, 46, 0, 42⟩,
  ⟨6, 6, 47, 0, 237⟩,
  ⟨6, 6, 48, 0, 399⟩,
  ⟨6, 6, 49, 0, 441⟩,
  ⟨6, 6, 50, 0, 450⟩,
  ⟨6, 6, 51, 0, 470⟩,
  ⟨6, 6, 52, 0, 384⟩,
  ⟨6, 6, 53, 0, 353⟩,
  ⟨6, 6, 54, 0, 227⟩,
  ⟨6, 6, 55, 0, 221⟩,
  ⟨6, 6, 56, 0, 203⟩,
  ⟨6, 6, 57, 0, 92⟩,
  ⟨6, 6, 58, 0, 92⟩,
  ⟨6, 6, 59, 0, 17⟩,
  ⟨6, 6, 60, 0, 17⟩,
  ⟨6, 7, 54, 1, 1⟩,
  ⟨6, 7, 55, 1, 8⟩,
  ⟨6, 7, 56, 1, 19⟩,
  ⟨6, 7, 57, 1, 30⟩,
  ⟨6, 7, 58, 1, 15⟩,
  ⟨6, 7, 59, 1, 19⟩,
  ⟨7, 7, 54, 0, 138⟩,
  ⟨7, 7, 55, 0, 433⟩,
  ⟨7, 7, 56, 0, 645⟩,
  ⟨7, 7, 57, 0, 764⟩,
  ⟨7, 7, 58, 0, 744⟩,
  ⟨7, 7, 59, 0, 797⟩,
  ⟨7, 7, 60, 0, 737⟩,
  ⟨7, 7, 61, 0, 586⟩,
  ⟨7, 7, 62, 0, 641⟩,
  ⟨7, 7, 63, 0, 384⟩,
  ⟨7, 7, 64, 0, 398⟩,
  ⟨7, 7, 65, 0, 403⟩,
  ⟨7, 7, 66, 0, 255⟩,
  ⟨7, 7, 67, 0, 231⟩,
  ⟨7, 7, 68, 0, 164⟩,
  ⟨7, 7, 69, 0, 51⟩,
  ⟨7, 7, 70, 0, 30⟩,
  ⟨7, 8, 62, 1, 4⟩,
  ⟨7, 8, 63, 1, 27⟩,
  ⟨7, 8, 64, 1, 15⟩,
  ⟨7, 8, 65, 1, 30⟩,
  ⟨7, 8, 66, 1, 39⟩,
  ⟨7, 8, 67, 1, 25⟩,
  ⟨7, 8, 68, 1, 30⟩,
  ⟨7, 8, 69, 1, 24⟩,
  ⟨7, 8, 70, 1, 8⟩,
  ⟨7, 8, 71, 1, 12⟩,
  ⟨8, 8, 62, 0, 114⟩,
  ⟨8, 8, 63, 0, 384⟩,
  ⟨8, 8, 64, 0, 552⟩,
  ⟨8, 8, 65, 0, 729⟩,
  ⟨8, 8, 66, 0, 884⟩,
  ⟨8, 8, 67, 0, 704⟩,
  ⟨8, 8, 68, 0, 728⟩,
  ⟨8, 8, 69, 0, 671⟩,
  ⟨8, 8, 70, 0, 556⟩,
  ⟨8, 8, 71, 0, 544⟩,
  ⟨8, 8, 72, 0, 521⟩,
  ⟨8, 8, 73, 0, 277⟩,
  ⟨8, 8, 74, 0, 291⟩,
  ⟨8, 8, 75, 0, 229⟩,
  ⟨8, 8, 76, 0, 117⟩,
  ⟨8, 8, 77, 0, 116⟩,
  ⟨8, 8, 78, 0, 86⟩,
  ⟨8, 8, 79, 0, 27⟩,
  ⟨8, 8, 80, 0, 27⟩,
  ⟨8, 8, 81, 0, 27⟩,
  ⟨8, 9, 71, 1, 8⟩,
  ⟨8, 9, 72, 1, 14⟩,
  ⟨8, 9, 73, 1, 28⟩,
  ⟨8, 9, 74, 1, 12⟩,
  ⟨8, 9, 75, 1, 20⟩,
  ⟨8, 9, 76, 1, 11⟩,
  ⟨8, 9, 77, 1, 2⟩,
  ⟨8, 9, 78, 1, 9⟩,
  ⟨8, 9, 79, 1, 14⟩,
  ⟨8, 9, 80, 1, 6⟩,
  ⟨8, 9, 81, 1, 10⟩,
  ⟨8, 9, 82, 1, 14⟩,
  ⟨9, 9, 71, 0, 58⟩,
  ⟨9, 9, 72, 0, 202⟩,
  ⟨9, 9, 73, 0, 372⟩,
  ⟨9, 9, 74, 0, 489⟩,
  ⟨9, 9, 75, 0, 600⟩,
  ⟨9, 9, 76, 0, 434⟩,
  ⟨9, 9, 77, 0, 468⟩,
  ⟨9, 9, 78, 0, 449⟩,
  ⟨9, 9, 79, 0, 292⟩,
  ⟨9, 9, 80, 0, 325⟩,
  ⟨9, 9, 81, 0, 314⟩,
  ⟨9, 9, 82, 0, 184⟩,
  ⟨9, 9, 83, 0, 223⟩,
  ⟨9, 9, 84, 0, 211⟩,
  ⟨9, 9, 85, 0, 171⟩,
  ⟨9, 9, 86, 0, 58⟩,
  ⟨9, 9, 87, 0, 31⟩,
  ⟨9, 9, 88, 0, 31⟩,
  ⟨9, 10, 81, 1, 2⟩,
  ⟨9, 10, 82, 1, 7⟩,
  ⟨9, 10, 86, 1, 4⟩,
  ⟨9, 10, 87, 1, 1⟩,
  ⟨9, 10, 88, 1, 5⟩,
  ⟨9, 10, 89, 1, 9⟩,
  ⟨10, 10, 79, 0, 8⟩,
  ⟨10, 10, 80, 0, 38⟩,
  ⟨10, 10, 81, 0, 77⟩,
  ⟨10, 10, 82, 0, 174⟩,
  ⟨10, 10, 83, 0, 259⟩,
  ⟨10, 10, 84, 0, 292⟩,
  ⟨10, 10, 85, 0, 238⟩,
  ⟨10, 10, 86, 0, 211⟩,
  ⟨10, 10, 87, 0, 247⟩,
  ⟨10, 10, 88, 0, 280⟩,
  ⟨10, 10, 89, 0, 168⟩,
  ⟨10, 10, 90, 0, 197⟩,
  ⟨10, 10, 91, 0, 168⟩,
  ⟨10, 10, 92, 0, 93⟩,
  ⟨10, 10, 93, 0, 109⟩,
  ⟨10, 10, 94, 0, 122⟩,
  ⟨10, 10, 95, 0, 98⟩,
  ⟨10, 10, 96, 0, 31⟩,
  ⟨10, 10, 97, 0, 31⟩,
  ⟨10, 10, 98, 0, 31⟩,
  ⟨10, 10, 99, 0, 30⟩,
  ⟨10, 11, 91, 1, 5⟩,
  ⟨10, 11, 95, 1, 3⟩,
  ⟨10, 11, 96, 1, 4⟩,
  ⟨10, 11, 97, 1, 3⟩,
  ⟨10, 11, 98, 1, 7⟩,
  ⟨10, 11, 99, 1, 11⟩,
  ⟨10, 11, 100, 1, 15⟩,
  ⟨11, 11, 88, 0, 3⟩,
  ⟨11, 11, 89, 0, 17⟩,
  ⟨11, 11, 90, 0, 52⟩,
  ⟨11, 11, 91, 0, 57⟩,
  ⟨11, 11, 92, 0, 106⟩,
  ⟨11, 11, 93, 0, 138⟩,
  ⟨11, 11, 94, 0, 158⟩,
  ⟨11, 11, 95, 0, 97⟩,
  ⟨11, 11, 96, 0, 119⟩,
  ⟨11, 11, 97, 0, 150⟩,
  ⟨11, 11, 98, 0, 154⟩,
  ⟨11, 11, 99, 0, 90⟩,
  ⟨11, 11, 100, 0, 65⟩,
  ⟨11, 11, 101, 0, 77⟩,
  ⟨11, 11, 102, 0, 89⟩,
  ⟨11, 11, 103, 0, 32⟩,
  ⟨11, 11, 104, 0, 34⟩,
  ⟨11, 11, 105, 0, 33⟩,
  ⟨11, 11, 106, 0, 32⟩,
  ⟨11, 12, 105, 1, 2⟩,
  ⟨11, 12, 106, 1, 6⟩,
  ⟨11, 12, 107, 1, 10⟩,
  ⟨12, 12, 98, 0, 7⟩,
  ⟨12, 12, 99, 0, 18⟩,
  ⟨12, 12, 100, 0, 12⟩,
  ⟨12, 12, 101, 0, 20⟩,
  ⟨12, 12, 102, 0, 39⟩,
  ⟨12, 12, 103, 0, 70⟩,
  ⟨12, 12, 104, 0, 90⟩,
  ⟨12, 12, 105, 0, 58⟩,
  ⟨12, 12, 106, 0, 81⟩,
  ⟨12, 12, 107, 0, 97⟩,
  ⟨12, 12, 108, 0, 99⟩,
  ⟨12, 12, 109, 0, 45⟩,
  ⟨12, 12, 110, 0, 48⟩,
  ⟨13, 13, 107, 0, 1⟩,
  ⟨13, 13, 108, 0, 6⟩,
  ⟨13, 13, 109, 0, 16⟩,
  ⟨13, 13, 110, 0, 6⟩,
  ⟨13, 13, 111, 0, 10⟩,
  ⟨13, 13, 112, 0, 17⟩,
  ⟨13, 13, 113, 0, 37⟩,
  ⟨13, 13, 114, 0, 61⟩,
  ⟨13, 13, 115, 0, 26⟩,
  ⟨13, 13, 116, 0, 14⟩,
  ⟨13, 13, 117, 0, 18⟩,
  ⟨13, 13, 118, 0, 22⟩,
  ⟨13, 13, 119, 0, 26⟩,
  ⟨14, 14, 118, 0, 3⟩,
  ⟨14, 14, 119, 0, 7⟩,
  ⟨14, 14, 120, 0, 17⟩,
  ⟨14, 14, 121, 0, 6⟩,
  ⟨14, 14, 122, 0, 1⟩,
  ⟨14, 14, 123, 0, 5⟩,
  ⟨14, 14, 124, 0, 9⟩,
  ⟨14, 14, 125, 0, 13⟩
]

/-- Total row multiplicity of the certificate. -/
def q5CertificateRows : Nat :=
  (q5MultiplicityCertificate.map Q5Entry.mult).sum

/-- Number of rows in the certificate on which `2 e |L| ≥ n d_q` fails. -/
def q5CertificateFailures : Nat :=
  (q5MultiplicityCertificate.map fun g =>
    if q5GroupFails g.n g.e g.m g.pq then g.mult else 0).sum

theorem q5_certificate_length :
    q5MultiplicityCertificate.length = 197 := by
  decide

theorem q5_certificate_rows :
    q5CertificateRows = 30425 := by
  decide

theorem q5_certificate_failures :
    q5CertificateFailures = 8535 := by
  decide

theorem q5_certificate_all_positive :
    q5MultiplicityCertificate.all (fun g => decide (0 < g.mult)) = true := by
  decide

/-- The group keys in the certificate are pairwise distinct. -/
theorem q5_certificate_keys_nodup :
    (q5MultiplicityCertificate.map fun g => (g.n, g.e, g.m, g.pq)).Nodup := by
  decide

/-! ### Row-level bridge

The 18-column schema of `width_feasible_q5_L38.txt` is

`L, alpha_1..alpha_4, p_2..p_4, n, D, delta, alpha_q, p_q, m, e, rho, 0, 0`.

Only columns `n` (index 8), `p_q` (12), `m` (13), `e` (14), and `L`
(index 0) enter the tested bound. -/

/-- The group `(n, e, m, p_q)` extracted from a parsed row; out-of-range
columns default to `0`, making the map total on arbitrary lists. -/
def q5RowGroup (r : List Nat) : Nat × Nat × Nat × Nat :=
  (r.getD 8 0, r.getD 14 0, r.getD 13 0, r.getD 12 0)

/-- Failure predicate on group keys `(n, e, m, p_q)`. -/
def q5GroupKeyFails (k : Nat × Nat × Nat × Nat) : Bool :=
  q5GroupFails k.1 k.2.1 k.2.2.1 k.2.2.2

/-- Boolean failure predicate on a raw 18-column row. -/
def q5RowFails (r : List Nat) : Bool :=
  q5GroupKeyFails (q5RowGroup r)

/-- Row well-formedness in the 18-column, `L = 38` schema. -/
def q5RowWellFormed (r : List Nat) : Bool :=
  (r.length == 18) && (r.getD 0 0 == q5L)

theorem q5RowWellFormed_spec {r : List Nat} (h : q5RowWellFormed r = true) :
    r.length = 18 ∧ r.getD 0 0 = 38 := by
  unfold q5RowWellFormed q5L at h
  simpa using h

/-- One key `(n, e, m, p_q)` per certificate multiplicity. -/
def q5CertificateExpansion (cert : List Q5Entry) :
    List (Nat × Nat × Nat × Nat) :=
  cert.flatMap fun g => List.replicate g.mult (g.n, g.e, g.m, g.pq)

/-- A list of rows matches a certificate when the row groups are a
permutation of the certificate expansion. -/
def Q5RowsMatch (rows : List (List Nat)) (cert : List Q5Entry) : Prop :=
  (rows.map q5RowGroup).Perm (q5CertificateExpansion cert)

theorem length_flatMap_replicate (cert : List Q5Entry) :
    (cert.flatMap fun g => List.replicate g.mult (g.n, g.e, g.m, g.pq)).length
      = (cert.map Q5Entry.mult).sum := by
  induction cert with
  | nil => simp
  | cons g rest ih =>
      simp [List.flatMap_cons, List.length_append, List.length_replicate, ih]

theorem countP_flatMap_replicate (cert : List Q5Entry)
    (p : Nat × Nat × Nat × Nat → Bool) :
    (cert.flatMap fun g => List.replicate g.mult (g.n, g.e, g.m, g.pq)).countP p
      = (cert.map fun g => if p (g.n, g.e, g.m, g.pq) then g.mult else 0).sum := by
  induction cert with
  | nil => simp
  | cons g rest ih =>
      simp [List.flatMap_cons, List.countP_append, List.countP_replicate, ih]

theorem countP_eq_of_perm {α : Type*} {l₁ l₂ : List α}
    (h : l₁.Perm l₂) (p : α → Bool) :
    l₁.countP p = l₂.countP p := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact (h.filter p).length_eq

theorem q5RowsMatch_length {rows : List (List Nat)} {cert : List Q5Entry}
    (hmatch : Q5RowsMatch rows cert) :
    rows.length = (cert.map Q5Entry.mult).sum := by
  have hlen := hmatch.length_eq
  simp only [List.length_map] at hlen
  unfold q5CertificateExpansion at hlen
  rw [length_flatMap_replicate] at hlen
  exact hlen

theorem q5RowsMatch_failures {rows : List (List Nat)} {cert : List Q5Entry}
    (hmatch : Q5RowsMatch rows cert) :
    rows.countP q5RowFails
      = (cert.map fun g =>
          if q5GroupFails g.n g.e g.m g.pq then g.mult else 0).sum := by
  have h1 : rows.countP q5RowFails
      = (rows.map q5RowGroup).countP q5GroupKeyFails := by
    rw [List.countP_map]
    rfl
  have h2 : (rows.map q5RowGroup).countP q5GroupKeyFails
      = (q5CertificateExpansion cert).countP q5GroupKeyFails :=
    countP_eq_of_perm hmatch q5GroupKeyFails
  have h3 : (q5CertificateExpansion cert).countP q5GroupKeyFails
      = (cert.map fun g =>
          if q5GroupFails g.n g.e g.m g.pq then g.mult else 0).sum := by
    unfold q5CertificateExpansion
    exact countP_flatMap_replicate cert q5GroupKeyFails
  exact h1.trans (h2.trans h3)

/-- Kernel-checked reduction of the `q = 5`, `|L| = 38` part to the compact
certificate.  If `rows` are well-formed 18-column rows with `L = 38` whose
grouped multiplicities equal `q5MultiplicityCertificate`, then there are
30,425 rows and the bound `2 e ell ≥ n d_q` fails on exactly 8,535 of them. -/
theorem prop_formal_walls_q5
    (rows : List (List Nat))
    (hwell : ∀ r ∈ rows, q5RowWellFormed r = true)
    (hmatch : Q5RowsMatch rows q5MultiplicityCertificate) :
    rows.length = 30425 ∧
    rows.countP q5RowFails = 8535 ∧
    (∀ r ∈ rows, r.length = 18 ∧ r.getD 0 0 = 38) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [q5RowsMatch_length hmatch]
    exact q5_certificate_rows
  · rw [q5RowsMatch_failures hmatch]
    exact q5_certificate_failures
  · intro r hr
    exact q5RowWellFormed_spec (hwell r hr)

/-! ## The `q = 26`, `p_q = 1` formal frontier -/

/-- The formal frontier tuple
`(q, n, alpha_q, H, delta, m, e, L, D, A0, B0, p_min, p_max, p_q, A, B)`
from the `ex_m8_pq1_formal_frontier` formal relaxation. -/
structure Q26Params where
  q : Nat
  n : Nat
  alphaq : Nat
  H : Nat
  delta : Nat
  m : Nat
  e : Nat
  L : Nat
  D : Nat
  A0 : Nat
  B0 : Nat
  pmin : Nat
  pmax : Nat
  pq : Nat
  A : Int
  B : Int
deriving Repr, DecidableEq

def q26Params : Q26Params where
  q := 26
  n := 5
  alphaq := 2
  H := 18
  delta := 45
  m := 21
  e := 6
  L := 88
  D := 13
  A0 := 80
  B0 := 10
  pmin := 0
  pmax := 1
  pq := 1
  A := 18
  B := -35

/-- `d_q = m - p_q`. -/
def q26Dq : Int := (q26Params.m : Int) - (q26Params.pq : Int)

/-- `W_0 = n |L| - q d_q + rho`. -/
def q26W0 (rho : Nat) : Int :=
  (q26Params.n : Int) * (q26Params.L : Int)
    - (q26Params.q : Int) * q26Dq + (rho : Int)

/-- `c = q m - rho`. -/
def q26C (rho : Nat) : Int :=
  (q26Params.q : Int) * (q26Params.m : Int) - (rho : Int)

/-- `W = W_0 + p_q (|L| - q) = e |L| - c`. -/
def q26W (rho : Nat) : Int :=
  q26W0 rho
    + (q26Params.pq : Int) * ((q26Params.L : Int) - (q26Params.q : Int))

/-- The bound tested on the frontier: `W_0 ≥ -p_q`. -/
def Q26BoundHolds (rho : Nat) : Prop :=
  q26W0 rho ≥ -(q26Params.pq : Int)

theorem q26_parameters :
    q26Params.q = 26 ∧ q26Params.n = 5 ∧ q26Params.alphaq = 2 ∧
    q26Params.H = 18 ∧ q26Params.delta = 45 ∧ q26Params.m = 21 ∧
    q26Params.e = 6 ∧ q26Params.L = 88 ∧ q26Params.D = 13 ∧
    q26Params.A0 = 80 ∧ q26Params.B0 = 10 ∧ q26Params.pmin = 0 ∧
    q26Params.pmax = 1 ∧ q26Params.pq = 1 ∧ q26Params.A = 18 ∧
    q26Params.B = -35 := by
  decide

theorem q26_A0_identity :
    q26Params.A0
      = (q26Params.q - q26Params.n) * q26Params.D
        + q26Params.q * q26Params.alphaq
        - q26Params.n * (q26Params.n - 1 + q26Params.delta) := by
  decide

theorem q26_B0_identity :
    q26Params.B0
      = (q26Params.q - 1) * q26Params.D
        - (q26Params.n + q26Params.alphaq) * q26Params.delta := by
  decide

theorem q26_dq_eq : q26Dq = 20 := by
  decide

theorem q26_W0_eq (rho : Nat) :
    q26W0 rho = (rho : Int) - 80 := by
  simp [q26W0, q26Dq, q26Params]
  ring

theorem q26_C_eq (rho : Nat) :
    q26C rho = 546 - (rho : Int) := by
  simp [q26C, q26Params]

theorem q26_W_eq (rho : Nat) :
    q26W rho = (rho : Int) - 18 := by
  simp [q26W, q26_W0_eq, q26Params]
  ring

theorem q26_W_eq_eL_sub_c (rho : Nat) :
    q26W rho
      = (q26Params.e : Int) * (q26Params.L : Int) - q26C rho := by
  simp [q26W, q26_W0_eq, q26_C_eq, q26Params]
  ring

theorem q26_W0_upper (rho : Nat) (hrho : rho ≤ 17) :
    q26W0 rho ≤ -63 := by
  rw [q26_W0_eq]
  omega

theorem q26_W0_lt_neg_pq (rho : Nat) (hrho : rho ≤ 17) :
    q26W0 rho < -(q26Params.pq : Int) := by
  rw [q26_W0_eq]
  norm_num [q26Params]
  omega

theorem q26_bound_fails (rho : Nat) (hrho : rho ≤ 17) :
    ¬ Q26BoundHolds rho := by
  unfold Q26BoundHolds
  have h := q26_W0_lt_neg_pq rho hrho
  omega

/-- Boolean failure predicate for frontier rows. -/
def q26BoundFailsBool (rho : Nat) : Bool :=
  decide (q26W0 rho < -(q26Params.pq : Int))

/-- Every row of the `q = 26`, `p_q = 1` frontier, indexed by
`rho : Fin 18`, fails `W_0 ≥ -p_q`. -/
theorem q26_frontier_all_fail :
    ∀ rho : Fin 18, ¬ Q26BoundHolds rho.val := by
  intro rho
  exact q26_bound_fails rho.val (Nat.le_of_lt_succ rho.isLt)

/-- The 18 frontier values `rho = 0, ..., 17`. -/
def q26RhoList : List Nat := List.range 18

theorem q26RhoList_length : q26RhoList.length = 18 := by
  decide

theorem q26RhoList_failed_count :
    q26RhoList.countP q26BoundFailsBool = 18 := by
  decide

theorem q26RhoList_all_fail :
    ∀ rho ∈ q26RhoList, ¬ Q26BoundHolds rho := by
  intro rho hrho
  rw [q26RhoList] at hrho
  exact q26_bound_fails rho (Nat.le_of_lt_succ (List.mem_range.mp hrho))

/-- Combined `prop:formal-walls` theorem: the `q = 5`, `|L| = 38`
certificate count and the `q = 26`, `p_q = 1` frontier failure. -/
theorem prop_formal_walls
    (rows : List (List Nat))
    (hwell : ∀ r ∈ rows, q5RowWellFormed r = true)
    (hmatch : Q5RowsMatch rows q5MultiplicityCertificate) :
    rows.length = 30425 ∧
    rows.countP q5RowFails = 8535 ∧
    (∀ rho : Fin 18, ¬ Q26BoundHolds rho.val) := by
  have h5 := prop_formal_walls_q5 rows hwell hmatch
  exact ⟨h5.1, h5.2.1, q26_frontier_all_fail⟩

end Paper30FormalWalls
