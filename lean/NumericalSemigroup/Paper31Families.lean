import Mathlib
import NumericalSemigroup.Paper31Core

set_option maxRecDepth 4096

/-!
# Paper 31, `prop:named-families` and `prop:parametric-families`

This module formalizes the named-row and parametric-family checks of Section 5
of `papers/wilf-universal-genus.tex` (slug `wilf-universal-genus`, v2).

## What is proved inside Lean

* `RowOK` is the arithmetic certificate predicate for an invariant row
  `(m,c,F,e,g,ell,q,rho,maxP)`: `c = F+1`, `g = c-ell`, `q = ceil(c/m)`,
  `rho < m`, `e ≤ m`, the universal bound `0 ≤ slack = g-(2m-e-1) =
  (q-2)m+e+1-rho-ell`, and the equality criterion
  `slack = 0 ↔ F ≤ 2m-1 ∧ maxP ≤ 2m-1`.
* `prop_named_families`: kernel-checked certificate for the 25 named rows
  (bound, equality criterion, no equality, minimum slack 3 attained) and for
  the two huge rows (all recorded identities, positive slack, and
  `F = c-1 > 2m-1` so the equality criterion is false).  The tables are the
  literal rows of the published source certificate.
* `named_families_transfer`: conditional transport of the named certificate to
  true numerical semigroups realizing the rows.
* `prop_parametric_families`: exact counts `39, 135, 21, 16, 19, 14, 5`
  (total 249) and all arithmetic certificates.
* The ordinary family `{0} ∪ [m,∞)`, the source Remark 2.8 family
  `{0,m} ∪ [m+2,∞)` and the paper equality family `<m> ∪ [4m,∞)` are
  constructed as actual `NS` objects for all `m ≥ 2`; their invariants, bound,
  equality criterion (and the ordinary fractional failure for `m ≥ 3`) are
  proved unconditionally in Lean.
* For the EF family (`10 ≤ m ≤ 30`), depth-five family (odd `19 ≤ m ≤ 49`),
  two-generated family (`135` coprime pairs) and sparse scaling family
  (`k = 1..5`), the formula rows / certificate tables and all arithmetic
  conclusions are proved in Lean (`efRow_ok`, `depth5Row_ok`, `sparseRow_ok`,
  `twoGenRows_all_ok`, and the `*_parametric` theorems).  Conditional transfer
  theorems `ef_instance_transfer` / `depth5_instance_transfer` connect the
  formula rows to any true semigroup realizing them.

## What is checked by the external exact bridge

`research/formalization-paper31/verify_families31.py` recomputes from
definitions (using exact Python integers and `semigroup_tools.invariants`) the
25 named semigroups, the 135 two-generated semigroups, and the EF, depth-five,
paper-equality, ordinary and Remark 2.8 family invariants; it checks that the
Lean tables and formula rows match those values exactly and pins the SHA-256 of
the source certificate/checkers.  The two huge rows and the sparse scaling
family are recorded-invariant rows in the source checker (no semigroup is
constructed there); the bridge checks the same recorded arithmetic.  The
sparse scaling row carries `maxP = 0` only because the source records no
maximum primitive element; its equality criterion RHS is already false from
`F = c-1 > 2m-1`.
-/

namespace NumericalSemigroup.Paper31.Families

open NumericalSemigroup

def rowSlack (m e g : Nat) : Int :=
  (g : Int) - (2 * (m : Int) - (e : Int) - 1)

def rowUnivSlack (m e ell q rho : Nat) : Int :=
  ((q : Int) - 2) * (m : Int) + (e : Int) + 1 - (rho : Int) - (ell : Int)

def RowOK (m c F e g ell q rho maxP : Nat) : Prop :=
  2 ≤ m ∧ e ≤ m ∧ ell ≤ c ∧ c = F + 1 ∧ g = c - ell ∧ 1 ≤ q ∧
  (q : Int) * (m : Int) = (c : Int) + (rho : Int) ∧
  ((q : Int) - 1) * (m : Int) < (c : Int) ∧
  rho < m ∧
  0 ≤ rowSlack m e g ∧
  rowSlack m e g = rowUnivSlack m e ell q rho ∧
  (rowSlack m e g = 0 ↔
    (F : Int) ≤ 2 * (m : Int) - 1 ∧ (maxP : Int) ≤ 2 * (m : Int) - 1)

instance (m c F e g ell q rho maxP : Nat) : Decidable (RowOK m c F e g ell q rho maxP) := by
  unfold RowOK
  infer_instance

structure NamedRow where
  name : String
  m : Nat
  c : Nat
  F : Nat
  e : Nat
  g : Nat
  ell : Nat
  q : Nat
  rho : Nat
  maxP : Nat
deriving DecidableEq, Repr, Inhabited

def NamedRow.ok (r : NamedRow) : Prop :=
  RowOK r.m r.c r.F r.e r.g r.ell r.q r.rho r.maxP

def NamedRow.okB (r : NamedRow) : Bool :=
  decide (RowOK r.m r.c r.F r.e r.g r.ell r.q r.rho r.maxP)

lemma NamedRow.okB_eq (r : NamedRow) : r.okB = true ↔ r.ok := by
  unfold NamedRow.okB NamedRow.ok
  exact decide_eq_true_iff

def NamedRow.slack (r : NamedRow) : Int := rowSlack r.m r.e r.g

def namedRows : List NamedRow := [
  ⟨"EF_concentrated_14_22_23_56", 14, 56, 55, 7, 43, 13, 4, 0, 63⟩,
  ⟨"EF_near_16_25_26_64", 16, 64, 63, 9, 51, 13, 4, 0, 79⟩,
  ⟨"EF_near_17_26_28_68", 17, 68, 67, 10, 55, 13, 4, 0, 83⟩,
  ⟨"EF_near_17_27_28_68", 17, 68, 67, 10, 55, 13, 4, 0, 80⟩,
  ⟨"EF_near_18_28_29_72", 18, 72, 71, 11, 59, 13, 4, 0, 89⟩,
  ⟨"genus221_nearness_60_91_94_98_240", 60, 240, 239, 44, 221, 19, 4, 0, 299⟩,
  ⟨"depth5_concentrated_m19", 19, 90, 89, 7, 67, 23, 5, 5, 101⟩,
  ⟨"depth5_concentrated_m21", 21, 100, 99, 9, 77, 23, 5, 5, 115⟩,
  ⟨"sparse_n5_147_253_255_262_265_648", 147, 648, 647, 118, 621, 27, 5, 87, 794⟩,
  ⟨"bacher_14_17_19_50", 14, 50, 49, 7, 36, 14, 4, 6, 63⟩,
  ⟨"bacher_14_36_37_98", 14, 98, 97, 7, 75, 23, 7, 0, 105⟩,
  ⟨"bacher_50_68_69_300", 50, 300, 299, 32, 259, 41, 6, 0, 349⟩,
  ⟨"bacher_62_82_90_91_304", 62, 304, 303, 31, 262, 42, 5, 6, 365⟩,
  ⟨"bacher_55_82_85_90_91_219", 55, 219, 218, 27, 193, 26, 4, 1, 269⟩,
  ⟨"bacher_19_30_31_106", 19, 106, 105, 7, 79, 27, 6, 8, 116⟩,
  ⟨"bacher_30_51_52_231", 30, 231, 230, 12, 179, 52, 8, 9, 251⟩,
  ⟨"bacher_71_122_123_923", 71, 923, 922, 29, 730, 193, 13, 0, 993⟩,
  ⟨"mixed_B3_480_witness_1920", 480, 1920, 1919, 396, 1875, 45, 4, 0, 2399⟩,
  ⟨"delgado_p6_23_39_40_138", 23, 138, 137, 11, 109, 29, 6, 0, 153⟩,
  ⟨"delgado_p8_34_60_61_272", 34, 272, 271, 16, 218, 54, 8, 0, 297⟩,
  ⟨"EF43_family_m10", 10, 32, 31, 4, 21, 11, 4, 8, 41⟩,
  ⟨"EF43_boundary_m9_class", 9, 29, 28, 4, 18, 11, 4, 7, 37⟩,
  ⟨"paper_equality_family_m6_z0", 6, 24, 23, 6, 20, 4, 4, 0, 29⟩,
  ⟨"paper_equality_family_m2_z0_class", 2, 8, 7, 2, 4, 4, 4, 0, 9⟩,
  ⟨"delgado_near_m3_39_40", 3, 78, 77, 2, 39, 39, 26, 0, 40⟩
]

theorem namedRows_length : namedRows.length = 25 := by decide
theorem namedRows_all_ok : namedRows.all NamedRow.okB = true := by decide
theorem namedRows_slack_ge_three :
    namedRows.all (fun r => decide (3 ≤ NamedRow.slack r)) = true := by decide
theorem namedRows_slack_three_attained :
    namedRows.any (fun r => decide (NamedRow.slack r = 3)) = true := by decide
theorem namedRows_slack_ne_zero :
    namedRows.all (fun r => decide (NamedRow.slack r ≠ 0)) = true := by decide

structure HugeRow where
  name : String
  m : Nat
  c : Nat
  e : Nat
  ell : Nat
  g : Nat
  q : Nat
  rho : Nat
deriving DecidableEq, Repr, Inhabited

def HugeRow.slack (r : HugeRow) : Int := rowSlack r.m r.e r.g

def HugeRowOK (r : HugeRow) : Prop :=
  2 ≤ r.m ∧ r.e ≤ r.m ∧ r.ell ≤ r.c ∧ r.g = r.c - r.ell ∧ 1 ≤ r.q ∧
  (r.q : Int) * (r.m : Int) = (r.c : Int) + (r.rho : Int) ∧
  ((r.q : Int) - 1) * (r.m : Int) < (r.c : Int) ∧
  r.rho < r.m ∧
  0 < rowSlack r.m r.e r.g ∧
  rowSlack r.m r.e r.g = rowUnivSlack r.m r.e r.ell r.q r.rho ∧
  2 * (r.m : Int) - 1 < (r.c : Int) - 1

instance (r : HugeRow) : Decidable (HugeRowOK r) := by
  unfold HugeRowOK
  infer_instance

def HugeRow.ok (r : HugeRow) : Prop := HugeRowOK r
def HugeRow.okB (r : HugeRow) : Bool := decide (HugeRowOK r)

lemma HugeRow.okB_eq (r : HugeRow) : r.okB = true ↔ r.ok := by
  unfold HugeRow.okB HugeRow.ok
  exact decide_eq_true_iff

def hugeRows : List HugeRow := [
  ⟨"bacher_huge_h16_l10", 105046700315, 1890840605670, 105044657350, 3363140, 1890837242530, 18, 0⟩,
  ⟨"bacher_huge_h73_l5", 29181738, 2276175564, 27828468, 20777601, 2255397963, 78, 0⟩
]

theorem hugeRows_length : hugeRows.length = 2 := by decide
theorem hugeRows_all_ok : hugeRows.all HugeRow.okB = true := by decide
theorem hugeRows_slack_pos :
    hugeRows.all (fun r => decide (0 < HugeRow.slack r)) = true := by decide

structure TwoGenRow where
  m : Nat
  b : Nat
  c : Nat
  F : Nat
  e : Nat
  g : Nat
  ell : Nat
  q : Nat
  rho : Nat
  maxP : Nat
deriving DecidableEq, Repr, Inhabited

def TwoGenRow.ok (r : TwoGenRow) : Prop :=
  RowOK r.m r.c r.F r.e r.g r.ell r.q r.rho r.maxP

def TwoGenRow.okB (r : TwoGenRow) : Bool :=
  decide (RowOK r.m r.c r.F r.e r.g r.ell r.q r.rho r.maxP)

lemma TwoGenRow.okB_eq (r : TwoGenRow) : r.okB = true ↔ r.ok := by
  unfold TwoGenRow.okB TwoGenRow.ok
  exact decide_eq_true_iff

def TwoGenRow.slack (r : TwoGenRow) : Int := rowSlack r.m r.e r.g

def twoGenPairs : List (Nat × Nat) :=
  (List.range 11).flatMap fun m0 =>
    let m := m0 + 2
    (List.range (3 * m)).map fun b0 => (m, m + 1 + b0)

def twoGenPairsCoprime : List (Nat × Nat) :=
  twoGenPairs.filter fun p => decide (Nat.gcd p.1 p.2 = 1)

def twoGenRows : List TwoGenRow := [
  ⟨2, 3, 2, 1, 2, 1, 1, 1, 0, 3⟩,
  ⟨2, 5, 4, 3, 2, 2, 2, 2, 0, 5⟩,
  ⟨2, 7, 6, 5, 2, 3, 3, 3, 0, 7⟩,
  ⟨3, 4, 6, 5, 2, 3, 3, 2, 0, 4⟩,
  ⟨3, 5, 8, 7, 2, 4, 4, 3, 1, 5⟩,
  ⟨3, 7, 12, 11, 2, 6, 6, 4, 0, 7⟩,
  ⟨3, 8, 14, 13, 2, 7, 7, 5, 1, 8⟩,
  ⟨3, 10, 18, 17, 2, 9, 9, 6, 0, 10⟩,
  ⟨3, 11, 20, 19, 2, 10, 10, 7, 1, 11⟩,
  ⟨4, 5, 12, 11, 2, 6, 6, 3, 0, 5⟩,
  ⟨4, 7, 18, 17, 2, 9, 9, 5, 2, 7⟩,
  ⟨4, 9, 24, 23, 2, 12, 12, 6, 0, 9⟩,
  ⟨4, 11, 30, 29, 2, 15, 15, 8, 2, 11⟩,
  ⟨4, 13, 36, 35, 2, 18, 18, 9, 0, 13⟩,
  ⟨4, 15, 42, 41, 2, 21, 21, 11, 2, 15⟩,
  ⟨5, 6, 20, 19, 2, 10, 10, 4, 0, 6⟩,
  ⟨5, 7, 24, 23, 2, 12, 12, 5, 1, 7⟩,
  ⟨5, 8, 28, 27, 2, 14, 14, 6, 2, 8⟩,
  ⟨5, 9, 32, 31, 2, 16, 16, 7, 3, 9⟩,
  ⟨5, 11, 40, 39, 2, 20, 20, 8, 0, 11⟩,
  ⟨5, 12, 44, 43, 2, 22, 22, 9, 1, 12⟩,
  ⟨5, 13, 48, 47, 2, 24, 24, 10, 2, 13⟩,
  ⟨5, 14, 52, 51, 2, 26, 26, 11, 3, 14⟩,
  ⟨5, 16, 60, 59, 2, 30, 30, 12, 0, 16⟩,
  ⟨5, 17, 64, 63, 2, 32, 32, 13, 1, 17⟩,
  ⟨5, 18, 68, 67, 2, 34, 34, 14, 2, 18⟩,
  ⟨5, 19, 72, 71, 2, 36, 36, 15, 3, 19⟩,
  ⟨6, 7, 30, 29, 2, 15, 15, 5, 0, 7⟩,
  ⟨6, 11, 50, 49, 2, 25, 25, 9, 4, 11⟩,
  ⟨6, 13, 60, 59, 2, 30, 30, 10, 0, 13⟩,
  ⟨6, 17, 80, 79, 2, 40, 40, 14, 4, 17⟩,
  ⟨6, 19, 90, 89, 2, 45, 45, 15, 0, 19⟩,
  ⟨6, 23, 110, 109, 2, 55, 55, 19, 4, 23⟩,
  ⟨7, 8, 42, 41, 2, 21, 21, 6, 0, 8⟩,
  ⟨7, 9, 48, 47, 2, 24, 24, 7, 1, 9⟩,
  ⟨7, 10, 54, 53, 2, 27, 27, 8, 2, 10⟩,
  ⟨7, 11, 60, 59, 2, 30, 30, 9, 3, 11⟩,
  ⟨7, 12, 66, 65, 2, 33, 33, 10, 4, 12⟩,
  ⟨7, 13, 72, 71, 2, 36, 36, 11, 5, 13⟩,
  ⟨7, 15, 84, 83, 2, 42, 42, 12, 0, 15⟩,
  ⟨7, 16, 90, 89, 2, 45, 45, 13, 1, 16⟩,
  ⟨7, 17, 96, 95, 2, 48, 48, 14, 2, 17⟩,
  ⟨7, 18, 102, 101, 2, 51, 51, 15, 3, 18⟩,
  ⟨7, 19, 108, 107, 2, 54, 54, 16, 4, 19⟩,
  ⟨7, 20, 114, 113, 2, 57, 57, 17, 5, 20⟩,
  ⟨7, 22, 126, 125, 2, 63, 63, 18, 0, 22⟩,
  ⟨7, 23, 132, 131, 2, 66, 66, 19, 1, 23⟩,
  ⟨7, 24, 138, 137, 2, 69, 69, 20, 2, 24⟩,
  ⟨7, 25, 144, 143, 2, 72, 72, 21, 3, 25⟩,
  ⟨7, 26, 150, 149, 2, 75, 75, 22, 4, 26⟩,
  ⟨7, 27, 156, 155, 2, 78, 78, 23, 5, 27⟩,
  ⟨8, 9, 56, 55, 2, 28, 28, 7, 0, 9⟩,
  ⟨8, 11, 70, 69, 2, 35, 35, 9, 2, 11⟩,
  ⟨8, 13, 84, 83, 2, 42, 42, 11, 4, 13⟩,
  ⟨8, 15, 98, 97, 2, 49, 49, 13, 6, 15⟩,
  ⟨8, 17, 112, 111, 2, 56, 56, 14, 0, 17⟩,
  ⟨8, 19, 126, 125, 2, 63, 63, 16, 2, 19⟩,
  ⟨8, 21, 140, 139, 2, 70, 70, 18, 4, 21⟩,
  ⟨8, 23, 154, 153, 2, 77, 77, 20, 6, 23⟩,
  ⟨8, 25, 168, 167, 2, 84, 84, 21, 0, 25⟩,
  ⟨8, 27, 182, 181, 2, 91, 91, 23, 2, 27⟩,
  ⟨8, 29, 196, 195, 2, 98, 98, 25, 4, 29⟩,
  ⟨8, 31, 210, 209, 2, 105, 105, 27, 6, 31⟩,
  ⟨9, 10, 72, 71, 2, 36, 36, 8, 0, 10⟩,
  ⟨9, 11, 80, 79, 2, 40, 40, 9, 1, 11⟩,
  ⟨9, 13, 96, 95, 2, 48, 48, 11, 3, 13⟩,
  ⟨9, 14, 104, 103, 2, 52, 52, 12, 4, 14⟩,
  ⟨9, 16, 120, 119, 2, 60, 60, 14, 6, 16⟩,
  ⟨9, 17, 128, 127, 2, 64, 64, 15, 7, 17⟩,
  ⟨9, 19, 144, 143, 2, 72, 72, 16, 0, 19⟩,
  ⟨9, 20, 152, 151, 2, 76, 76, 17, 1, 20⟩,
  ⟨9, 22, 168, 167, 2, 84, 84, 19, 3, 22⟩,
  ⟨9, 23, 176, 175, 2, 88, 88, 20, 4, 23⟩,
  ⟨9, 25, 192, 191, 2, 96, 96, 22, 6, 25⟩,
  ⟨9, 26, 200, 199, 2, 100, 100, 23, 7, 26⟩,
  ⟨9, 28, 216, 215, 2, 108, 108, 24, 0, 28⟩,
  ⟨9, 29, 224, 223, 2, 112, 112, 25, 1, 29⟩,
  ⟨9, 31, 240, 239, 2, 120, 120, 27, 3, 31⟩,
  ⟨9, 32, 248, 247, 2, 124, 124, 28, 4, 32⟩,
  ⟨9, 34, 264, 263, 2, 132, 132, 30, 6, 34⟩,
  ⟨9, 35, 272, 271, 2, 136, 136, 31, 7, 35⟩,
  ⟨10, 11, 90, 89, 2, 45, 45, 9, 0, 11⟩,
  ⟨10, 13, 108, 107, 2, 54, 54, 11, 2, 13⟩,
  ⟨10, 17, 144, 143, 2, 72, 72, 15, 6, 17⟩,
  ⟨10, 19, 162, 161, 2, 81, 81, 17, 8, 19⟩,
  ⟨10, 21, 180, 179, 2, 90, 90, 18, 0, 21⟩,
  ⟨10, 23, 198, 197, 2, 99, 99, 20, 2, 23⟩,
  ⟨10, 27, 234, 233, 2, 117, 117, 24, 6, 27⟩,
  ⟨10, 29, 252, 251, 2, 126, 126, 26, 8, 29⟩,
  ⟨10, 31, 270, 269, 2, 135, 135, 27, 0, 31⟩,
  ⟨10, 33, 288, 287, 2, 144, 144, 29, 2, 33⟩,
  ⟨10, 37, 324, 323, 2, 162, 162, 33, 6, 37⟩,
  ⟨10, 39, 342, 341, 2, 171, 171, 35, 8, 39⟩,
  ⟨11, 12, 110, 109, 2, 55, 55, 10, 0, 12⟩,
  ⟨11, 13, 120, 119, 2, 60, 60, 11, 1, 13⟩,
  ⟨11, 14, 130, 129, 2, 65, 65, 12, 2, 14⟩,
  ⟨11, 15, 140, 139, 2, 70, 70, 13, 3, 15⟩,
  ⟨11, 16, 150, 149, 2, 75, 75, 14, 4, 16⟩,
  ⟨11, 17, 160, 159, 2, 80, 80, 15, 5, 17⟩,
  ⟨11, 18, 170, 169, 2, 85, 85, 16, 6, 18⟩,
  ⟨11, 19, 180, 179, 2, 90, 90, 17, 7, 19⟩,
  ⟨11, 20, 190, 189, 2, 95, 95, 18, 8, 20⟩,
  ⟨11, 21, 200, 199, 2, 100, 100, 19, 9, 21⟩,
  ⟨11, 23, 220, 219, 2, 110, 110, 20, 0, 23⟩,
  ⟨11, 24, 230, 229, 2, 115, 115, 21, 1, 24⟩,
  ⟨11, 25, 240, 239, 2, 120, 120, 22, 2, 25⟩,
  ⟨11, 26, 250, 249, 2, 125, 125, 23, 3, 26⟩,
  ⟨11, 27, 260, 259, 2, 130, 130, 24, 4, 27⟩,
  ⟨11, 28, 270, 269, 2, 135, 135, 25, 5, 28⟩,
  ⟨11, 29, 280, 279, 2, 140, 140, 26, 6, 29⟩,
  ⟨11, 30, 290, 289, 2, 145, 145, 27, 7, 30⟩,
  ⟨11, 31, 300, 299, 2, 150, 150, 28, 8, 31⟩,
  ⟨11, 32, 310, 309, 2, 155, 155, 29, 9, 32⟩,
  ⟨11, 34, 330, 329, 2, 165, 165, 30, 0, 34⟩,
  ⟨11, 35, 340, 339, 2, 170, 170, 31, 1, 35⟩,
  ⟨11, 36, 350, 349, 2, 175, 175, 32, 2, 36⟩,
  ⟨11, 37, 360, 359, 2, 180, 180, 33, 3, 37⟩,
  ⟨11, 38, 370, 369, 2, 185, 185, 34, 4, 38⟩,
  ⟨11, 39, 380, 379, 2, 190, 190, 35, 5, 39⟩,
  ⟨11, 40, 390, 389, 2, 195, 195, 36, 6, 40⟩,
  ⟨11, 41, 400, 399, 2, 200, 200, 37, 7, 41⟩,
  ⟨11, 42, 410, 409, 2, 205, 205, 38, 8, 42⟩,
  ⟨11, 43, 420, 419, 2, 210, 210, 39, 9, 43⟩,
  ⟨12, 13, 132, 131, 2, 66, 66, 11, 0, 13⟩,
  ⟨12, 17, 176, 175, 2, 88, 88, 15, 4, 17⟩,
  ⟨12, 19, 198, 197, 2, 99, 99, 17, 6, 19⟩,
  ⟨12, 23, 242, 241, 2, 121, 121, 21, 10, 23⟩,
  ⟨12, 25, 264, 263, 2, 132, 132, 22, 0, 25⟩,
  ⟨12, 29, 308, 307, 2, 154, 154, 26, 4, 29⟩,
  ⟨12, 31, 330, 329, 2, 165, 165, 28, 6, 31⟩,
  ⟨12, 35, 374, 373, 2, 187, 187, 32, 10, 35⟩,
  ⟨12, 37, 396, 395, 2, 198, 198, 33, 0, 37⟩,
  ⟨12, 41, 440, 439, 2, 220, 220, 37, 4, 41⟩,
  ⟨12, 43, 462, 461, 2, 231, 231, 39, 6, 43⟩,
  ⟨12, 47, 506, 505, 2, 253, 253, 43, 10, 47⟩
]

theorem twoGenRows_pairs :
    (twoGenRows.map fun r => (r.m, r.b)) = twoGenPairsCoprime := by decide
theorem twoGenPairsCoprime_length : twoGenPairsCoprime.length = 135 := by decide
theorem twoGenRows_length : twoGenRows.length = 135 := by decide
theorem twoGenRows_all_ok : twoGenRows.all TwoGenRow.okB = true := by decide
theorem twoGenRows_equality_count :
    (twoGenRows.filter fun r => decide (TwoGenRow.slack r = 0)).length = 2 := by decide


/-! ## Invariant rows of true numerical semigroups -/

/-- Largest primitive element (minimal generator) of `S`. -/
noncomputable def maxPrim (S : NS) : Nat :=
  S.primitives.max' ⟨S.mult, mult_mem_primitives S⟩

lemma maxPrim_mem (S : NS) : maxPrim S ∈ S.primitives :=
  Finset.max'_mem S.primitives _

lemma le_maxPrim (S : NS) {x : Nat} (hx : x ∈ S.primitives) : x ≤ maxPrim S :=
  Finset.le_max' S.primitives x hx

lemma maxPrim_le (S : NS) {B : Nat} (h : ∀ x ∈ S.primitives, x ≤ B) : maxPrim S ≤ B :=
  Finset.max'_le S.primitives ⟨S.mult, mult_mem_primitives S⟩ B h

/-- The invariant row of a true numerical semigroup. -/
structure InvRow where
  m : Nat
  c : Nat
  F : Nat
  e : Nat
  g : Nat
  ell : Nat
  q : Nat
  rho : Nat
  maxP : Nat
deriving DecidableEq, Repr, Inhabited

noncomputable def InvRow.ofNS (S : NS) : InvRow :=
  { m := S.mult, c := S.conductor, F := S.frob, e := S.embeddingDim,
    g := S.genus, ell := S.L.card, q := S.q, rho := S.rho,
    maxP := maxPrim S }

def InvRow.ok (r : InvRow) : Prop :=
  RowOK r.m r.c r.F r.e r.g r.ell r.q r.rho r.maxP

def InvRow.slack (r : InvRow) : Int := rowSlack r.m r.e r.g

/-! ## Ordinary family `O_m = {0} ∪ [m,∞)` -/

def ordinaryCarrier (m : Nat) : Set Nat := {n | n = 0 ∨ m ≤ n}

lemma ordinary_add (m : Nat) (_hm : 2 ≤ m) {a b : Nat}
    (ha : a ∈ ordinaryCarrier m) (hb : b ∈ ordinaryCarrier m) :
    a + b ∈ ordinaryCarrier m := by
  rcases ha with rfl | ha
  · simpa using hb
  · rcases hb with rfl | hb
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)

def ordinaryNS (m : Nat) (hm : 2 ≤ m) : NS where
  carrier := ordinaryCarrier m
  zero_mem := Or.inl rfl
  add_mem := fun {a b} ha hb => ordinary_add m hm ha hb
  finite_compl := (Set.finite_lt_nat m).subset (by
    intro n hn
    simp [ordinaryCarrier] at hn ⊢
    omega)
  exists_gap := ⟨1, by simp [ordinaryCarrier]; omega⟩

lemma ordinaryNS_mult (m : Nat) (hm : 2 ≤ m) : (ordinaryNS m hm).mult = m := by
  apply le_antisymm
  · exact (ordinaryNS m hm).mult_le (x := m) (Or.inr (le_refl m)) (by omega)
  · have h : (ordinaryNS m hm).mult ∈ (ordinaryNS m hm) := (ordinaryNS m hm).mult_mem
    have hpos : 0 < (ordinaryNS m hm).mult := (ordinaryNS m hm).mult_pos
    change (ordinaryNS m hm).mult = 0 ∨ m ≤ (ordinaryNS m hm).mult at h
    omega

lemma ordinaryNS_frob (m : Nat) (hm : 2 ≤ m) : (ordinaryNS m hm).frob = m - 1 := by
  apply le_antisymm
  · by_contra h
    have hge : m ≤ (ordinaryNS m hm).frob := by omega
    have hmem : (ordinaryNS m hm).frob ∈ (ordinaryNS m hm) := Or.inr hge
    exact (ordinaryNS m hm).frob_not_mem hmem
  · apply (ordinaryNS m hm).le_frob
    intro hmem
    have hpos : 0 < m - 1 := by omega
    change m - 1 = 0 ∨ m ≤ m - 1 at hmem
    omega

lemma ordinaryNS_frob_lt_mult (m : Nat) (hm : 2 ≤ m) :
    (ordinaryNS m hm).frob < (ordinaryNS m hm).mult := by
  rw [ordinaryNS_frob, ordinaryNS_mult]; omega

lemma ordinaryNS_maxPrim (m : Nat) (hm : 2 ≤ m) :
    maxPrim (ordinaryNS m hm) = 2 * m - 1 := by
  have hF := ordinaryNS_frob_lt_mult m hm
  have hpr := primitives_eq_Icc_of_frob_lt_mult (ordinaryNS m hm) hF
  rw [ordinaryNS_mult] at hpr
  apply le_antisymm
  · apply maxPrim_le
    intro x hx
    rw [hpr, Finset.mem_Icc] at hx
    omega
  · apply le_maxPrim
    rw [hpr, Finset.mem_Icc]
    omega

/-- The invariant row formula of the ordinary family. -/
def ordinaryRow (m : Nat) : InvRow :=
  { m := m, c := m, F := m - 1, e := m, g := m - 1, ell := 1,
    q := 1, rho := 0, maxP := 2 * m - 1 }

lemma ordinaryNS_row (m : Nat) (hm : 2 ≤ m) :
    InvRow.ofNS (ordinaryNS m hm) = ordinaryRow m := by
  have hF := ordinaryNS_frob_lt_mult m hm
  have hmul := ordinaryNS_mult m hm
  have hfrob := ordinaryNS_frob m hm
  have hc : (ordinaryNS m hm).conductor = m := by
    rw [show (ordinaryNS m hm).conductor = (ordinaryNS m hm).frob + 1 from rfl, hfrob]
    omega
  have hell : (ordinaryNS m hm).L.card = 1 :=
    ell_eq_one_of_frob_lt_mult _ hF
  have hg : (ordinaryNS m hm).genus = m - 1 := by
    rw [genus_eq_conductor_sub_ell, hc, hell]
  have he : (ordinaryNS m hm).embeddingDim = m := by
    rw [embeddingDim_eq_mult_of_frob_lt_mult _ hF, hmul]
  have hq : (ordinaryNS m hm).q = 1 := q_eq_one_of_frob_lt_mult _ hF
  have hrho : (ordinaryNS m hm).rho = 0 := rho_eq_zero_of_frob_lt_mult _ hF
  have hmp : maxPrim (ordinaryNS m hm) = 2 * m - 1 := ordinaryNS_maxPrim m hm
  simp only [InvRow.ofNS, ordinaryRow, hmul, hc, hfrob, he, hg, hell, hq, hrho, hmp]

lemma ordinaryRow_ok (m : Nat) (hm : 2 ≤ m) : (ordinaryRow m).ok := by
  show RowOK m m (m - 1) m (m - 1) 1 1 0 (2 * m - 1)
  unfold RowOK
  refine ⟨hm, le_refl m, by omega, by omega, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
    omega
  · omega
  · simp [rowSlack]
    omega
  · simp [rowSlack, rowUnivSlack]
    omega
  · simp [rowSlack]
    constructor <;> intro <;> omega


/-! ## Source Remark 2.8 family `<m, m+2, ..., 2m+1> = {0, m} ∪ [m+2,∞)` -/

def sourceCarrier (m : Nat) : Set Nat := {n | n = 0 ∨ n = m ∨ m + 2 ≤ n}

lemma source_add (m : Nat) (hm : 2 ≤ m) {a b : Nat}
    (ha : a ∈ sourceCarrier m) (hb : b ∈ sourceCarrier m) :
    a + b ∈ sourceCarrier m := by
  rcases ha with rfl | rfl | ha
  · simpa using hb
  · rcases hb with rfl | rfl | hb
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inr (by omega))
  · rcases hb with rfl | rfl | hb
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inr (by omega))

def sourceNS (m : Nat) (hm : 2 ≤ m) : NS where
  carrier := sourceCarrier m
  zero_mem := Or.inl rfl
  add_mem := fun {a b} ha hb => source_add m hm ha hb
  finite_compl := (Set.finite_lt_nat (m + 2)).subset (by
    intro n hn
    simp [sourceCarrier] at hn ⊢
    omega)
  exists_gap := ⟨1, by simp [sourceCarrier]; omega⟩

lemma sourceNS_mult (m : Nat) (hm : 2 ≤ m) : (sourceNS m hm).mult = m := by
  apply le_antisymm
  · exact (sourceNS m hm).mult_le (x := m) (Or.inr (Or.inl rfl)) (by omega)
  · have h : (sourceNS m hm).mult ∈ (sourceNS m hm) := (sourceNS m hm).mult_mem
    have hpos : 0 < (sourceNS m hm).mult := (sourceNS m hm).mult_pos
    change (sourceNS m hm).mult = 0 ∨ (sourceNS m hm).mult = m ∨ m + 2 ≤ (sourceNS m hm).mult at h
    omega

lemma sourceNS_frob (m : Nat) (hm : 2 ≤ m) : (sourceNS m hm).frob = m + 1 := by
  apply le_antisymm
  · by_contra h
    have hge : m + 2 ≤ (sourceNS m hm).frob := by omega
    have hmem : (sourceNS m hm).frob ∈ (sourceNS m hm) := Or.inr (Or.inr hge)
    exact (sourceNS m hm).frob_not_mem hmem
  · apply (sourceNS m hm).le_frob
    intro hmem
    change m + 1 = 0 ∨ m + 1 = m ∨ m + 2 ≤ m + 1 at hmem
    omega

lemma sourceNS_conductor (m : Nat) (hm : 2 ≤ m) :
    (sourceNS m hm).conductor = m + 2 := by
  rw [show (sourceNS m hm).conductor = (sourceNS m hm).frob + 1 from rfl,
    sourceNS_frob m hm]

lemma sourceNS_L (m : Nat) (hm : 2 ≤ m) :
    (sourceNS m hm).L = ({0, m} : Finset Nat) := by
  ext x
  rw [NS.mem_L, sourceNS_conductor]
  constructor
  · rintro ⟨hx, hlt⟩
    change x = 0 ∨ x = m ∨ m + 2 ≤ x at hx
    rcases hx with rfl | rfl | hge
    · simp
    · simp
    · omega
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨Or.inl rfl, by omega⟩
    · exact ⟨Or.inr (Or.inl rfl), by omega⟩

lemma sourceNS_ell (m : Nat) (hm : 2 ≤ m) : (sourceNS m hm).L.card = 2 := by
  rw [sourceNS_L]
  exact Finset.card_pair (by omega)

lemma sourceNS_primitives (m : Nat) (hm : 2 ≤ m) :
    (sourceNS m hm).primitives =
      insert m (Finset.Icc (m + 2) (2 * m + 1) \ {2 * m}) := by
  ext x
  rw [NS.mem_primitives]
  constructor
  · intro hx
    rcases hx with ⟨hmem, hpos, hindec⟩
    change x = 0 ∨ x = m ∨ m + 2 ≤ x at hmem
    rcases hmem with rfl | rfl | hge
    · omega
    · exact Finset.mem_insert.mpr (Or.inl rfl)
    · apply Finset.mem_insert.mpr
      right
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
      refine ⟨⟨hge, ?_⟩, ?_⟩
      · by_contra hgt
        have hsub : x - m ∈ (sourceNS m hm) := Or.inr (Or.inr (by omega))
        have hsubpos : 0 < x - m := by omega
        exact hindec m (x - m) (Or.inr (Or.inl rfl)) hsub (by omega) hsubpos (by omega)
      · intro heq
        subst heq
        exact hindec m m (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
          (by omega) (by omega) (by omega)
  · intro hx
    rw [Finset.mem_insert] at hx
    rcases hx with hxm | hxrest
    · have hxm' : m = x := hxm.symm
      subst x
      have hmul : (sourceNS m hm).mult = m := sourceNS_mult m hm
      simpa [hmul] using mult_isPrimitive (sourceNS m hm)
    · rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hxrest
      rcases hxrest with ⟨⟨hge, hle⟩, hne⟩
      refine ⟨Or.inr (Or.inr hge), by omega, ?_⟩
      intro y z hy hz hypos hzpos hxy
      change y = 0 ∨ y = m ∨ m + 2 ≤ y at hy
      change z = 0 ∨ z = m ∨ m + 2 ≤ z at hz
      rcases hy with rfl | rfl | hyge
      · omega
      · rcases hz with rfl | rfl | hzge
        · omega
        · omega
        · omega
      · rcases hz with rfl | rfl | hzge
        · omega
        · omega
        · omega

lemma sourceNS_maxPrim (m : Nat) (hm : 2 ≤ m) :
    maxPrim (sourceNS m hm) = 2 * m + 1 := by
  have hpr := sourceNS_primitives m hm
  apply le_antisymm
  · apply maxPrim_le
    intro x hx
    rw [hpr, Finset.mem_insert] at hx
    rcases hx with rfl | hxrest
    · omega
    · rw [Finset.mem_sdiff, Finset.mem_Icc] at hxrest
      omega
  · apply le_maxPrim
    rw [hpr, Finset.mem_insert]
    right
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    omega

lemma sourceNS_embeddingDim (m : Nat) (hm : 2 ≤ m) :
    (sourceNS m hm).embeddingDim = m := by
  unfold NS.embeddingDim
  rw [sourceNS_primitives]
  have hnot : m ∉ Finset.Icc (m + 2) (2 * m + 1) \ {2 * m} := by
    rw [Finset.mem_sdiff, Finset.mem_Icc]
    omega
  rw [Finset.card_insert_of_notMem hnot]
  have hmem2m : (2 * m) ∈ Finset.Icc (m + 2) (2 * m + 1) := by
    rw [Finset.mem_Icc]; omega
  have hsdiff : Finset.Icc (m + 2) (2 * m + 1) \ {2 * m} =
      (Finset.Icc (m + 2) (2 * m + 1)).erase (2 * m) :=
    Finset.sdiff_singleton_eq_erase (2 * m) _
  rw [hsdiff, Finset.card_erase_of_mem hmem2m, Nat.card_Icc]
  omega

lemma sourceNS_q (m : Nat) (hm : 2 ≤ m) : (sourceNS m hm).q = 2 := by
  unfold NS.q
  rw [sourceNS_conductor, sourceNS_mult]
  have hlo : 2 * m ≤ m + 2 + m - 1 := by omega
  have hhi : m + 2 + m - 1 < (2 + 1) * m := by omega
  exact Nat.div_eq_of_lt_le hlo hhi

lemma sourceNS_rho (m : Nat) (hm : 2 ≤ m) : (sourceNS m hm).rho = m - 2 := by
  unfold NS.rho
  rw [sourceNS_q, sourceNS_mult, sourceNS_conductor]
  omega

def sourceRow (m : Nat) : InvRow :=
  { m := m, c := m + 2, F := m + 1, e := m, g := m, ell := 2,
    q := 2, rho := m - 2, maxP := 2 * m + 1 }

lemma sourceNS_row (m : Nat) (hm : 2 ≤ m) :
    InvRow.ofNS (sourceNS m hm) = sourceRow m := by
  have hmul := sourceNS_mult m hm
  have hfrob := sourceNS_frob m hm
  have hc := sourceNS_conductor m hm
  have hell := sourceNS_ell m hm
  have hg : (sourceNS m hm).genus = m := by
    rw [genus_eq_conductor_sub_ell, hc, hell]
    omega
  have he := sourceNS_embeddingDim m hm
  have hq := sourceNS_q m hm
  have hrho := sourceNS_rho m hm
  have hmp := sourceNS_maxPrim m hm
  simp only [InvRow.ofNS, sourceRow, hmul, hc, hfrob, he, hg, hell, hq, hrho, hmp]

lemma sourceRow_ok (m : Nat) (hm : 2 ≤ m) : (sourceRow m).ok := by
  show RowOK m (m + 2) (m + 1) m m 2 2 (m - 2) (2 * m + 1)
  unfold RowOK
  refine ⟨hm, le_refl m, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_add, Nat.cast_ofNat]
    omega
  · simp only [Nat.cast_add, Nat.cast_ofNat]
    omega
  · omega
  · simp [rowSlack]; omega
  · simp [rowSlack, rowUnivSlack]; omega
  · unfold rowSlack
    constructor <;> intro h <;> omega


/-! ## Paper equality family `<m> ∪ [4m,∞)` -/

def peqCarrier (m : Nat) : Set Nat := {n | m ∣ n ∨ 4 * m ≤ n}

lemma peq_add (m : Nat) (_hm : 2 ≤ m) {a b : Nat}
    (ha : a ∈ peqCarrier m) (hb : b ∈ peqCarrier m) :
    a + b ∈ peqCarrier m := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl (Nat.dvd_add ha hb)
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

def peqNS (m : Nat) (hm : 2 ≤ m) : NS where
  carrier := peqCarrier m
  zero_mem := Or.inl (dvd_zero m)
  add_mem := fun {a b} ha hb => peq_add m hm ha hb
  finite_compl := (Set.finite_lt_nat (4 * m)).subset (by
    intro n hn
    simp [peqCarrier] at hn ⊢
    omega)
  exists_gap := ⟨1, by
    rintro (hdiv | hge)
    · have hle := Nat.le_of_dvd (by omega : 0 < (1 : Nat)) hdiv
      omega
    · omega⟩

lemma peqNS_mem_ge_mult (m : Nat) (hm : 2 ≤ m) {n : Nat}
    (hn : n ∈ peqNS m hm) (hpos : 0 < n) : m ≤ n := by
  change m ∣ n ∨ 4 * m ≤ n at hn
  rcases hn with hdiv | hge
  · exact Nat.le_of_dvd hpos hdiv
  · omega

lemma peqNS_mult (m : Nat) (hm : 2 ≤ m) : (peqNS m hm).mult = m := by
  apply le_antisymm
  · exact (peqNS m hm).mult_le (x := m) (Or.inl (dvd_refl m)) (by omega)
  · have hmem := (peqNS m hm).mult_mem
    have hpos := (peqNS m hm).mult_pos
    exact peqNS_mem_ge_mult m hm hmem hpos

lemma peqNS_frob (m : Nat) (hm : 2 ≤ m) : (peqNS m hm).frob = 4 * m - 1 := by
  apply le_antisymm
  · by_contra h
    have hge : 4 * m ≤ (peqNS m hm).frob := by omega
    have hmem : (peqNS m hm).frob ∈ (peqNS m hm) := Or.inr hge
    exact (peqNS m hm).frob_not_mem hmem
  · apply (peqNS m hm).le_frob
    rintro (hdiv | hge)
    · have h4 : m ∣ 4 * m := ⟨4, by ring⟩
      have h1 : m ∣ 1 := by
        have hsub := Nat.dvd_sub h4 hdiv
        have : 4 * m - (4 * m - 1) = 1 := by omega
        simpa [this] using hsub
      have hle := Nat.le_of_dvd (by omega : 0 < (1 : Nat)) h1
      omega
    · omega

lemma peqNS_conductor (m : Nat) (hm : 2 ≤ m) :
    (peqNS m hm).conductor = 4 * m := by
  rw [show (peqNS m hm).conductor = (peqNS m hm).frob + 1 from rfl,
    peqNS_frob m hm]
  omega

lemma peqNS_L (m : Nat) (hm : 2 ≤ m) :
    (peqNS m hm).L = (Finset.range 4).image (fun k => k * m) := by
  ext x
  rw [NS.mem_L, peqNS_conductor]
  constructor
  · rintro ⟨hx, hlt⟩
    change m ∣ x ∨ 4 * m ≤ x at hx
    rcases hx with hdiv | hge
    · obtain ⟨k, rfl⟩ := hdiv
      have hk : k < 4 := by
        by_contra hk4
        have hge4 : 4 ≤ k := by omega
        have hmpos : 0 < m := by omega
        have : 4 * m ≤ m * k := by
          calc 4 * m = m * 4 := by ring
            _ ≤ m * k := Nat.mul_le_mul_left m hge4
        omega
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by ring⟩
    · omega
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨k, hk, rfl⟩
    have hk4 : k < 4 := Finset.mem_range.mp hk
    refine ⟨Or.inl ?_, ?_⟩
    · exact ⟨k, by ring⟩
    · have hmpos : 0 < m := by omega
      exact Nat.mul_lt_mul_of_pos_right hk4 hmpos

lemma peqNS_ell (m : Nat) (hm : 2 ≤ m) : (peqNS m hm).L.card = 4 := by
  rw [peqNS_L]
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Nat.mul_right_cancel (by omega : 0 < m) hab

lemma peqNS_primitives (m : Nat) (hm : 2 ≤ m) :
    (peqNS m hm).primitives =
      insert m (Finset.Icc (4 * m + 1) (5 * m - 1)) := by
  ext x
  rw [NS.mem_primitives]
  constructor
  · intro hx
    rcases hx with ⟨hmem, hpos, hindec⟩
    change m ∣ x ∨ 4 * m ≤ x at hmem
    rcases hmem with hdiv | hge
    · obtain ⟨k, rfl⟩ := hdiv
      by_cases hk1 : k = 1
      · rw [Finset.mem_insert]
        left
        rw [hk1]
        ring
      · exfalso
        have hkpos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this] at hpos
          simp at hpos
        have hk2 : 2 ≤ k := by omega
        have hsubmem : m * k - m ∈ (peqNS m hm) := by
          apply Or.inl
          use k - 1
          have : m * k - m = m * (k - 1) := by
            rw [Nat.mul_sub_one]
          rw [this]
        have hsubpos : 0 < m * k - m := by
          have : m * k = m * 2 + m * (k - 2) := by
            rw [← Nat.mul_add]
            congr 1
            omega
          omega
        exact hindec m (m * k - m) (Or.inl (dvd_refl m)) hsubmem (by omega)
          hsubpos (by omega)
    · rw [Finset.mem_insert]
      right
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have : x = 4 * m := by omega
        have h3m : 3 * m ∈ (peqNS m hm) := by
          apply Or.inl
          exact ⟨3, by ring⟩
        exact hindec m (3 * m) (Or.inl (dvd_refl m)) h3m (by omega) (by omega) (by omega)
      · by_contra hgt
        have hsubmem : x - m ∈ (peqNS m hm) := by
          apply Or.inr
          omega
        have hsubpos : 0 < x - m := by omega
        exact hindec m (x - m) (Or.inl (dvd_refl m)) hsubmem (by omega) hsubpos (by omega)
  · intro hx
    rw [Finset.mem_insert] at hx
    rcases hx with hxm | hxrest
    · have hxm' : m = x := hxm.symm
      subst x
      have hmul : (peqNS m hm).mult = m := peqNS_mult m hm
      simpa [hmul] using mult_isPrimitive (peqNS m hm)
    · rw [Finset.mem_Icc] at hxrest
      rcases hxrest with ⟨hge, hle⟩
      have hmem : x ∈ (peqNS m hm) := Or.inr (by omega)
      have hge_m : m ≤ x := peqNS_mem_ge_mult m hm hmem (by omega)
      refine ⟨hmem, by omega, ?_⟩
      intro y z hy hz hypos hzpos hxy
      by_cases hy4 : 4 * m ≤ y
      · have hz_m : m ≤ z := peqNS_mem_ge_mult m hm hz hzpos
        omega
      · by_cases hz4 : 4 * m ≤ z
        · have hy_m : m ≤ y := peqNS_mem_ge_mult m hm hy hypos
          omega
        · have hydiv : m ∣ y := by
            change m ∣ y ∨ 4 * m ≤ y at hy
            omega
          have hzdiv : m ∣ z := by
            change m ∣ z ∨ 4 * m ≤ z at hz
            omega
          have hxdiv : m ∣ x := by
            rw [hxy]
            exact Nat.dvd_add hydiv hzdiv
          have h4 : m ∣ 4 * m := ⟨4, by ring⟩
          have hsub : m ∣ x - 4 * m := Nat.dvd_sub hxdiv h4
          have hsubpos : 0 < x - 4 * m := by omega
          have hle_m : m ≤ x - 4 * m := Nat.le_of_dvd hsubpos hsub
          omega

lemma peqNS_maxPrim (m : Nat) (hm : 2 ≤ m) :
    maxPrim (peqNS m hm) = 5 * m - 1 := by
  have hpr := peqNS_primitives m hm
  apply le_antisymm
  · apply maxPrim_le
    intro x hx
    rw [hpr, Finset.mem_insert] at hx
    rcases hx with hxm | hxrest
    · omega
    · rw [Finset.mem_Icc] at hxrest
      omega
  · apply le_maxPrim
    rw [hpr, Finset.mem_insert]
    right
    rw [Finset.mem_Icc]
    omega

lemma peqNS_embeddingDim (m : Nat) (hm : 2 ≤ m) :
    (peqNS m hm).embeddingDim = m := by
  unfold NS.embeddingDim
  rw [peqNS_primitives]
  have hnot : m ∉ Finset.Icc (4 * m + 1) (5 * m - 1) := by
    rw [Finset.mem_Icc]
    omega
  rw [Finset.card_insert_of_notMem hnot, Nat.card_Icc]
  omega

lemma peqNS_genus (m : Nat) (hm : 2 ≤ m) : (peqNS m hm).genus = 4 * m - 4 := by
  rw [genus_eq_conductor_sub_ell, peqNS_conductor, peqNS_ell]

lemma peqNS_q (m : Nat) (hm : 2 ≤ m) : (peqNS m hm).q = 4 := by
  unfold NS.q
  rw [peqNS_conductor, peqNS_mult]
  have hlo : 4 * m ≤ 4 * m + m - 1 := by omega
  have hhi : 4 * m + m - 1 < (4 + 1) * m := by omega
  exact Nat.div_eq_of_lt_le hlo hhi

lemma peqNS_rho (m : Nat) (hm : 2 ≤ m) : (peqNS m hm).rho = 0 := by
  unfold NS.rho
  rw [peqNS_q, peqNS_mult, peqNS_conductor]
  omega

def peqRow (m : Nat) : InvRow :=
  { m := m, c := 4 * m, F := 4 * m - 1, e := m, g := 4 * m - 4,
    ell := 4, q := 4, rho := 0, maxP := 5 * m - 1 }

lemma peqNS_row (m : Nat) (hm : 2 ≤ m) :
    InvRow.ofNS (peqNS m hm) = peqRow m := by
  have hmul := peqNS_mult m hm
  have hfrob := peqNS_frob m hm
  have hc := peqNS_conductor m hm
  have hell := peqNS_ell m hm
  have hg := peqNS_genus m hm
  have he := peqNS_embeddingDim m hm
  have hq := peqNS_q m hm
  have hrho := peqNS_rho m hm
  have hmp := peqNS_maxPrim m hm
  simp only [InvRow.ofNS, peqRow, hmul, hc, hfrob, he, hg, hell, hq, hrho, hmp]

lemma peqRow_ok (m : Nat) (hm : 2 ≤ m) : (peqRow m).ok := by
  show RowOK m (4 * m) (4 * m - 1) m (4 * m - 4) 4 4 0 (5 * m - 1)
  unfold RowOK
  refine ⟨hm, le_refl m, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_mul, Nat.cast_ofNat]
    omega
  · simp only [Nat.cast_mul, Nat.cast_ofNat]
    omega
  · omega
  · simp [rowSlack]; omega
  · simp [rowSlack, rowUnivSlack]; omega
  · unfold rowSlack
    constructor <;> intro h <;> omega


/-! ## Eliahou--Fromentin family and depth-five family formula rows -/

/-- Row with the displayed invariant formulas of the EF family
`<m,m+2,m+3> ∪ [3m+2,∞)` for `10 ≤ m ≤ 30`. -/
def efRow (m : Nat) : InvRow :=
  { m := m, c := 3 * m + 2, F := 3 * m + 1, e := m - 6, g := 3 * m - 9,
    ell := 11, q := 4, rho := m - 2, maxP := 4 * m + 1 }

lemma efRow_ok (m : Nat) (hm : 10 ≤ m) : (efRow m).ok := by
  show RowOK m (3 * m + 2) (3 * m + 1) (m - 6) (3 * m - 9) 11 4 (m - 2) (4 * m + 1)
  unfold RowOK
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · omega
  · simp [rowSlack]; omega
  · simp [rowSlack, rowUnivSlack]; omega
  · unfold rowSlack
    constructor <;> intro h <;> omega

/-- Largest primitive element for the depth-five family (piecewise at `m = 19`). -/
def depth5MaxP (m : Nat) : Nat :=
  if m = 19 then 101 else 6 * m - 11

/-- Row with the displayed invariant formulas of the depth-five family
`<m,(3m-5)/2,(3m-3)/2> ∪ [5m-5,∞)` for odd `19 ≤ m ≤ 49`. -/
def depth5Row (m : Nat) : InvRow :=
  { m := m, c := 5 * m - 5, F := 5 * m - 6, e := m - 12, g := 5 * m - 28,
    ell := 23, q := 5, rho := 5, maxP := depth5MaxP m }

lemma depth5Row_ok (m : Nat) (hm : 19 ≤ m) : (depth5Row m).ok := by
  show RowOK m (5 * m - 5) (5 * m - 6) (m - 12) (5 * m - 28) 23 5 5 (depth5MaxP m)
  unfold RowOK
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_ofNat]
    omega
  · simp only [Nat.cast_ofNat]
    omega
  · omega
  · simp [rowSlack]; omega
  · simp [rowSlack, rowUnivSlack]; omega
  · unfold rowSlack
    constructor <;> intro h <;> omega

/-- Recorded-invariant row of the sparse scaling family for `k = 1,...,5`. -/
def sparseRow (k : Nat) : InvRow :=
  { m := 147 * k, c := 648 * k, F := 648 * k - 1, e := 147 * k - 29,
    g := 648 * k - 27, ell := 27, q := 5, rho := 87 * k, maxP := 0 }

lemma sparseRow_ok (k : Nat) (hk : 1 ≤ k) : (sparseRow k).ok := by
  show RowOK (147 * k) (648 * k) (648 * k - 1) (147 * k - 29) (648 * k - 27)
    27 5 (87 * k) 0
  unfold RowOK
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_ofNat]
    omega
  · simp only [Nat.cast_ofNat]
    omega
  · omega
  · simp [rowSlack]; omega
  · simp [rowSlack, rowUnivSlack]; omega
  · unfold rowSlack
    constructor <;> intro h <;> omega


/-! ## Conclusions extracted from an arithmetic row certificate -/

lemma RowOK_conclusions {m c F e g ell q rho maxP : Nat}
    (h : RowOK m c F e g ell q rho maxP) :
    e + g ≥ 2 * m - 1 ∧
    g ≥ 2 * m - e - 1 ∧
    (ell : Int) ≤ ((q : Int) - 2) * (m : Int) + (e : Int) + 1 - (rho : Int) ∧
    ((e + g = 2 * m - 1) ↔ (F ≤ 2 * m - 1 ∧ maxP ≤ 2 * m - 1)) := by
  unfold RowOK at h
  rcases h with ⟨hm2, hem, hellc, hc, hg, hq1, hqm, hqlt, hrho, hsl, hun, heq⟩
  unfold rowSlack at hsl
  have h1 : 2 * m - e - 1 ≤ g := by omega
  have h2 : e + g ≥ 2 * m - 1 := by omega
  have h3 : (ell : Int) ≤ ((q : Int) - 2) * (m : Int) + (e : Int) + 1 - (rho : Int) := by
    unfold rowSlack at hun
    rw [hun] at hsl
    unfold rowUnivSlack at hsl
    omega
  have h4 : (e + g = 2 * m - 1) ↔ (rowSlack m e g = 0) := by
    unfold rowSlack
    constructor <;> intro hh <;> omega
  have h5 : (((F : Int) ≤ 2 * (m : Int) - 1 ∧ (maxP : Int) ≤ 2 * (m : Int) - 1)) ↔
      (F ≤ 2 * m - 1 ∧ maxP ≤ 2 * m - 1) := by
    constructor
    · rintro ⟨hF, hM⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨hF, hM⟩
      exact ⟨by omega, by omega⟩
  exact ⟨h2, h1, h3, h4.trans (heq.trans h5)⟩

lemma InvRow.ok_conclusions {r : InvRow} (h : r.ok) :
    r.e + r.g ≥ 2 * r.m - 1 ∧
    r.g ≥ 2 * r.m - r.e - 1 ∧
    (r.ell : Int) ≤ ((r.q : Int) - 2) * (r.m : Int) + (r.e : Int) + 1 - (r.rho : Int) ∧
    ((r.e + r.g = 2 * r.m - 1) ↔ (r.F ≤ 2 * r.m - 1 ∧ r.maxP ≤ 2 * r.m - 1)) :=
  RowOK_conclusions h

lemma NamedRow.ok_conclusions {r : NamedRow} (h : r.ok) :
    r.e + r.g ≥ 2 * r.m - 1 ∧
    ((r.e + r.g = 2 * r.m - 1) ↔ (r.F ≤ 2 * r.m - 1 ∧ r.maxP ≤ 2 * r.m - 1)) :=
  ⟨(RowOK_conclusions h).1, (RowOK_conclusions h).2.2.2⟩

lemma InvRow.ofNS_ok_conclusions (S : NS) (h : (InvRow.ofNS S).ok) :
    S.embeddingDim + S.genus ≥ 2 * S.mult - 1 ∧
    S.genus ≥ 2 * S.mult - S.embeddingDim - 1 ∧
    (S.L.card : Int) ≤ ((S.q : Int) - 2) * (S.mult : Int) +
      (S.embeddingDim : Int) + 1 - (S.rho : Int) ∧
    ((S.embeddingDim + S.genus = 2 * S.mult - 1) ↔
      (S.frob ≤ 2 * S.mult - 1 ∧ maxPrim S ≤ 2 * S.mult - 1)) := by
  unfold InvRow.ok at h
  exact RowOK_conclusions h

lemma InvRow.ofNS_eq_fields {S : NS} {r : InvRow} (h : InvRow.ofNS S = r) :
    S.mult = r.m ∧ S.conductor = r.c ∧ S.frob = r.F ∧
    S.embeddingDim = r.e ∧ S.genus = r.g ∧ S.L.card = r.ell ∧
    S.q = r.q ∧ S.rho = r.rho ∧ maxPrim S = r.maxP := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Named-row extraction and transfer -/

def NamedRow.toInvRow (r : NamedRow) : InvRow :=
  { m := r.m, c := r.c, F := r.F, e := r.e, g := r.g, ell := r.ell,
    q := r.q, rho := r.rho, maxP := r.maxP }

def namedInvRows : List InvRow := namedRows.map NamedRow.toInvRow

lemma NamedRow.toInvRow_ok {r : NamedRow} (h : r.ok) : r.toInvRow.ok := h

lemma namedRows_extract_ok :
    ∀ r ∈ namedRows, r.ok := by
  intro r hr
  have h := (List.all_eq_true.mp namedRows_all_ok) r hr
  exact (NamedRow.okB_eq r).mp h

lemma namedRows_extract_slack_ge_three :
    ∀ r ∈ namedRows, 3 ≤ NamedRow.slack r := by
  intro r hr
  have h := (List.all_eq_true.mp namedRows_slack_ge_three) r hr
  simpa using h

lemma namedRows_extract_slack_ne_zero :
    ∀ r ∈ namedRows, NamedRow.slack r ≠ 0 := by
  intro r hr
  have h := (List.all_eq_true.mp namedRows_slack_ne_zero) r hr
  simpa using h

lemma namedRows_extract_min_attained :
    ∃ r ∈ namedRows, NamedRow.slack r = 3 := by
  have h := (List.any_eq_true.mp namedRows_slack_three_attained)
  rcases h with ⟨r, hr, h3⟩
  exact ⟨r, hr, by simpa using h3⟩

lemma hugeRows_extract_ok :
    ∀ r ∈ hugeRows, r.ok := by
  intro r hr
  have h := (List.all_eq_true.mp hugeRows_all_ok) r hr
  exact (HugeRow.okB_eq r).mp h

lemma hugeRows_extract_slack_pos :
    ∀ r ∈ hugeRows, 0 < HugeRow.slack r := by
  intro r hr
  have h := (List.all_eq_true.mp hugeRows_slack_pos) r hr
  simpa using h

lemma HugeRow.ok_eqCriterion (r : HugeRow) (h : r.ok) (maxP : Nat) :
    (HugeRow.slack r = 0 ↔
      (r.c - 1 : Int) ≤ 2 * (r.m : Int) - 1 ∧ (maxP : Int) ≤ 2 * (r.m : Int) - 1) := by
  unfold HugeRow.ok HugeRowOK at h
  rcases h with ⟨hm2, hem, hellc, hg, hq1, hqm, hqlt, hrho, hsl, hun, hF⟩
  change rowSlack r.m r.e r.g = 0 ↔
    (r.c - 1 : Int) ≤ 2 * (r.m : Int) - 1 ∧ (maxP : Int) ≤ 2 * (r.m : Int) - 1
  constructor
  · intro hs0
    omega
  · rintro ⟨h1, _⟩
    omega

/-! ## `prop:named-families` -/

theorem prop_named_families :
    namedRows.length = 25 ∧
    (∀ r ∈ namedRows, r.ok ∧ 3 ≤ NamedRow.slack r ∧ NamedRow.slack r ≠ 0) ∧
    (∀ r ∈ namedRows, r.e + r.g ≥ 2 * r.m - 1 ∧
      ((r.e + r.g = 2 * r.m - 1) ↔
        (r.F ≤ 2 * r.m - 1 ∧ r.maxP ≤ 2 * r.m - 1))) ∧
    (∃ r ∈ namedRows, NamedRow.slack r = 3) ∧
    hugeRows.length = 2 ∧
    (∀ r ∈ hugeRows, r.ok) ∧
    (∀ r ∈ hugeRows, 0 < HugeRow.slack r) ∧
    (∀ r ∈ hugeRows, ∀ maxP : Nat,
      (HugeRow.slack r = 0 ↔
        (r.c - 1 : Int) ≤ 2 * (r.m : Int) - 1 ∧ (maxP : Int) ≤ 2 * (r.m : Int) - 1)) := by
  refine ⟨namedRows_length, ?_, ?_, namedRows_extract_min_attained, hugeRows_length,
    hugeRows_extract_ok, hugeRows_extract_slack_pos, ?_⟩
  · intro r hr
    exact ⟨namedRows_extract_ok r hr, namedRows_extract_slack_ge_three r hr,
      namedRows_extract_slack_ne_zero r hr⟩
  · intro r hr
    exact NamedRow.ok_conclusions (namedRows_extract_ok r hr)
  · intro r hr maxP
    exact HugeRow.ok_eqCriterion r (hugeRows_extract_ok r hr) maxP

/-- Transport of the named-row certificate to true numerical semigroups realizing
the rows.  The companion Python bridge verifies the hypothesis for the 25 named
semigroups of the source certificate. -/
theorem named_families_transfer (Ss : List NS)
    (h : Ss.map InvRow.ofNS = namedInvRows) :
    Ss.length = 25 ∧
    (∀ S ∈ Ss,
      (InvRow.ofNS S).ok ∧
      3 ≤ InvRow.slack (InvRow.ofNS S) ∧
      InvRow.slack (InvRow.ofNS S) ≠ 0 ∧
      S.embeddingDim + S.genus ≥ 2 * S.mult - 1 ∧
      (S.embeddingDim + S.genus = 2 * S.mult - 1 ↔
        S.frob ≤ 2 * S.mult - 1 ∧ maxPrim S ≤ 2 * S.mult - 1)) ∧
    (∃ S ∈ Ss, InvRow.slack (InvRow.ofNS S) = 3) := by
  have hlen : Ss.length = 25 := by
    have := congrArg List.length h
    simp only [List.length_map, namedInvRows, namedRows_length] at this
    exact this
  refine ⟨hlen, ?_, ?_⟩
  · intro S hS
    have hmem : InvRow.ofNS S ∈ namedInvRows := by
      rw [← h]
      exact List.mem_map.mpr ⟨S, hS, rfl⟩
    rw [namedInvRows, List.mem_map] at hmem
    rcases hmem with ⟨r, hr, hrow⟩
    have hokr := NamedRow.toInvRow_ok (namedRows_extract_ok r hr)
    have hok : (InvRow.ofNS S).ok := by
      rw [← hrow]; exact hokr
    have hsl : 3 ≤ InvRow.slack (InvRow.ofNS S) := by
      rw [← hrow]
      exact namedRows_extract_slack_ge_three r hr
    have hsne : InvRow.slack (InvRow.ofNS S) ≠ 0 := by
      rw [← hrow]
      exact namedRows_extract_slack_ne_zero r hr
    have hconcl := InvRow.ofNS_ok_conclusions S hok
    exact ⟨hok, hsl, hsne, hconcl.1, hconcl.2.2.2⟩
  · rcases namedRows_extract_min_attained with ⟨r, hr, h3⟩
    have hmem : r.toInvRow ∈ namedInvRows := by
      rw [namedInvRows]
      exact List.mem_map.mpr ⟨r, hr, rfl⟩
    rw [← h] at hmem
    rcases List.mem_map.mp hmem with ⟨S, hS, hrow⟩
    refine ⟨S, hS, ?_⟩
    rw [hrow]
    change NamedRow.slack r = 3
    exact h3


/-! ## `prop:parametric-families` -/

/-- The 16 odd parameters `19 ≤ m ≤ 49` of the depth-five family. -/
def depth5Params : List Nat :=
  [19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49]

theorem depth5Params_length : depth5Params.length = 16 := by decide
theorem depth5Params_ge : ∀ m ∈ depth5Params, 19 ≤ m := by
  intro m hm; simp [depth5Params] at hm; omega
theorem depth5Params_le : ∀ m ∈ depth5Params, m ≤ 49 := by
  intro m hm; simp [depth5Params] at hm; omega

theorem ordinary_family_count : (Finset.Icc 2 40).card = 39 := by decide
theorem peq_family_count : (Finset.Icc 2 20).card = 19 := by decide
theorem source_family_count : (Finset.Icc 2 15).card = 14 := by decide
theorem ef_family_count : (Finset.Icc 10 30).card = 21 := by decide
theorem sparse_family_count : (Finset.Icc 1 5).card = 5 := by decide
theorem total_family_count : 39 + 135 + 21 + 16 + 19 + 14 + 5 = 249 := by decide

/-- Ordinary family: all `39` rows `O_m = {0} ∪ [m,∞)`, `2 ≤ m ≤ 40`, satisfy
the bound with equality and the exact invariants; the fractional bound fails
for `m ≥ 3`. -/
theorem ordinary_family_parametric :
    ∀ (m : Nat) (hm : 2 ≤ m),
      InvRow.ofNS (ordinaryNS m hm) = ordinaryRow m ∧
      (ordinaryRow m).ok ∧
      InvRow.slack (ordinaryRow m) = 0 ∧
      (3 ≤ m → ¬ (((ordinaryNS m hm).genus : Int) - 1) *
        (((ordinaryNS m hm).embeddingDim : Int) - 1) ≥
        (((ordinaryNS m hm).mult : Int) - 2) * ((ordinaryNS m hm).embeddingDim : Int)) := by
  intro m hm
  have hrow := ordinaryNS_row m hm
  have hok := ordinaryRow_ok m hm
  have hsl : InvRow.slack (ordinaryRow m) = 0 := by
    change rowSlack m m (m - 1) = 0
    unfold rowSlack
    omega
  have hfrac : 3 ≤ m → ¬ (((ordinaryNS m hm).genus : Int) - 1) *
        (((ordinaryNS m hm).embeddingDim : Int) - 1) ≥
        (((ordinaryNS m hm).mult : Int) - 2) * ((ordinaryNS m hm).embeddingDim : Int) := by
    intro hm3
    have hbc := fractional_bound_boundary_case (ordinaryNS m hm) (ordinaryNS_frob_lt_mult m hm)
    rcases hbc with ⟨h2, _⟩ | ⟨h3, hfail⟩
    · rw [ordinaryNS_mult] at h2; omega
    · exact hfail
  exact ⟨hrow, hok, hsl, hfrac⟩

/-- Source Remark 2.8 family: all `14` rows `{0,m} ∪ [m+2,∞)`, `2 ≤ m ≤ 15`,
satisfy the bound with exact invariants. -/
theorem source_family_parametric :
    ∀ (m : Nat) (hm : 2 ≤ m),
      InvRow.ofNS (sourceNS m hm) = sourceRow m ∧ (sourceRow m).ok := by
  intro m hm
  exact ⟨sourceNS_row m hm, sourceRow_ok m hm⟩

/-- Paper equality family: all `19` rows `<m> ∪ [4m,∞)`, `2 ≤ m ≤ 20`,
satisfy the bound with exact invariants. -/
theorem peq_family_parametric :
    ∀ (m : Nat) (hm : 2 ≤ m),
      InvRow.ofNS (peqNS m hm) = peqRow m ∧ (peqRow m).ok := by
  intro m hm
  exact ⟨peqNS_row m hm, peqRow_ok m hm⟩

/-- EF family: all `21` formula rows for `10 ≤ m ≤ 30` satisfy the arithmetic
certificate and the displayed invariant formulas. -/
theorem ef_family_parametric :
    ∀ m : Nat, m ∈ Finset.Icc 10 30 →
      (efRow m).ok ∧
      (efRow m).c = 3 * m + 2 ∧ (efRow m).ell = 11 ∧
      (efRow m).e = m - 6 ∧ (efRow m).g = 3 * m - 9 := by
  intro m hm
  have hm10 : 10 ≤ m := (Finset.mem_Icc.mp hm).1
  exact ⟨efRow_ok m hm10, rfl, rfl, rfl, rfl⟩

/-- Depth-five family: all `16` formula rows for odd `19 ≤ m ≤ 49` satisfy the
arithmetic certificate and the displayed invariant formulas. -/
theorem depth5_family_parametric :
    ∀ m ∈ depth5Params,
      (depth5Row m).ok ∧
      (depth5Row m).c = 5 * m - 5 ∧ (depth5Row m).ell = 23 ∧
      (depth5Row m).e = m - 12 ∧ (depth5Row m).g = 5 * m - 28 := by
  intro m hm
  have hm19 : 19 ≤ m := depth5Params_ge m hm
  exact ⟨depth5Row_ok m hm19, rfl, rfl, rfl, rfl⟩

/-- Sparse scaling family: the `5` recorded-invariant rows `k = 1,...,5`
satisfy the arithmetic certificate and the recorded formulas. -/
theorem sparse_family_parametric :
    ∀ k : Nat, k ∈ Finset.Icc 1 5 →
      (sparseRow k).ok ∧
      (sparseRow k).m = 147 * k ∧ (sparseRow k).c = 648 * k ∧
      (sparseRow k).e = 147 * k - 29 ∧ (sparseRow k).g = 648 * k - 27 ∧
      (sparseRow k).ell = 27 ∧ (sparseRow k).q = 5 ∧ (sparseRow k).rho = 87 * k := by
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  exact ⟨sparseRow_ok k hk1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two-generated family: all `135` coprime-pair rows satisfy the arithmetic
certificate, the pairs enumerate the definition range, and equality occurs in
exactly two instances. -/
theorem two_gen_family_parametric :
    twoGenPairsCoprime.length = 135 ∧
    twoGenRows.length = 135 ∧
    (∀ r ∈ twoGenRows, r.ok) ∧
    (twoGenRows.map fun r => (r.m, r.b)) = twoGenPairsCoprime ∧
    (twoGenRows.filter fun r => decide (TwoGenRow.slack r = 0)).length = 2 := by
  refine ⟨twoGenPairsCoprime_length, twoGenRows_length, ?_,
    twoGenRows_pairs, twoGenRows_equality_count⟩
  intro r hr
  have h := (List.all_eq_true.mp twoGenRows_all_ok) r hr
  exact (TwoGenRow.okB_eq r).mp h

/-- The complete `prop:parametric-families` certificate: the seven family
groups have the stated counts (total 249) and every certified instance
satisfies the bound, the equality criterion and the displayed formulas. -/
theorem prop_parametric_families :
    (Finset.Icc 2 40).card = 39 ∧
    twoGenRows.length = 135 ∧
    (Finset.Icc 10 30).card = 21 ∧
    depth5Params.length = 16 ∧
    (Finset.Icc 2 20).card = 19 ∧
    (Finset.Icc 2 15).card = 14 ∧
    (Finset.Icc 1 5).card = 5 ∧
    39 + 135 + 21 + 16 + 19 + 14 + 5 = 249 ∧
    (∀ (m : Nat) (hm : 2 ≤ m),
      InvRow.ofNS (ordinaryNS m hm) = ordinaryRow m ∧ (ordinaryRow m).ok) ∧
    (∀ (m : Nat) (_hm : 2 ≤ m), InvRow.slack (ordinaryRow m) = 0) ∧
    (∀ (m : Nat) (hm : 2 ≤ m), 3 ≤ m →
      ¬ (((ordinaryNS m hm).genus : Int) - 1) *
          (((ordinaryNS m hm).embeddingDim : Int) - 1) ≥
          (((ordinaryNS m hm).mult : Int) - 2) * ((ordinaryNS m hm).embeddingDim : Int)) ∧
    (∀ (m : Nat) (hm : 2 ≤ m),
      InvRow.ofNS (sourceNS m hm) = sourceRow m ∧ (sourceRow m).ok) ∧
    (∀ (m : Nat) (hm : 2 ≤ m),
      InvRow.ofNS (peqNS m hm) = peqRow m ∧ (peqRow m).ok) ∧
    (∀ m : Nat, m ∈ Finset.Icc 10 30 → (efRow m).ok) ∧
    (∀ m ∈ depth5Params, (depth5Row m).ok) ∧
    (∀ k : Nat, k ∈ Finset.Icc 1 5 → (sparseRow k).ok) ∧
    twoGenRows.length = 135 ∧
    (twoGenRows.map fun r => (r.m, r.b)) = twoGenPairsCoprime ∧
    (∀ r ∈ twoGenRows, r.ok) ∧
    (twoGenRows.filter fun r => decide (TwoGenRow.slack r = 0)).length = 2 := by
  refine ⟨ordinary_family_count, twoGenRows_length, ef_family_count,
    depth5Params_length, peq_family_count, source_family_count,
    sparse_family_count, total_family_count, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    twoGenRows_length, twoGenRows_pairs, ?_, twoGenRows_equality_count⟩
  · intro m hm; exact ⟨(ordinary_family_parametric m hm).1, (ordinary_family_parametric m hm).2.1⟩
  · intro m hm; exact (ordinary_family_parametric m hm).2.2.1
  · intro m hm hm3; exact (ordinary_family_parametric m hm).2.2.2 hm3
  · intro m hm; exact source_family_parametric m hm
  · intro m hm; exact peq_family_parametric m hm
  · intro m hm; exact (ef_family_parametric m hm).1
  · intro m hm; exact (depth5_family_parametric m hm).1
  · intro k hk; exact (sparse_family_parametric k hk).1
  · intro r hr; exact (two_gen_family_parametric).2.2.1 r hr

/-- Conditional transport for the EF family: any true numerical semigroup whose
invariant row is the certified formula row for `m` satisfies the displayed
formulas, the bound and the equality criterion. -/
theorem ef_instance_transfer (m : Nat) (hm : m ∈ Finset.Icc 10 30) (S : NS)
    (hrow : InvRow.ofNS S = efRow m) :
    S.conductor = 3 * m + 2 ∧ S.L.card = 11 ∧ S.embeddingDim = m - 6 ∧
    S.genus = 3 * m - 9 ∧
    S.embeddingDim + S.genus ≥ 2 * S.mult - 1 ∧
    (S.embeddingDim + S.genus = 2 * S.mult - 1 ↔
      S.frob ≤ 2 * S.mult - 1 ∧ maxPrim S ≤ 2 * S.mult - 1) := by
  have hm10 : 10 ≤ m := (Finset.mem_Icc.mp hm).1
  have hok : (InvRow.ofNS S).ok := by
    rw [hrow]; exact efRow_ok m hm10
  have hf := InvRow.ofNS_eq_fields hrow
  have hc := InvRow.ofNS_ok_conclusions S hok
  exact ⟨hf.2.1, hf.2.2.2.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hc.1, hc.2.2.2⟩

/-- Conditional transport for the depth-five family. -/
theorem depth5_instance_transfer (m : Nat) (hm : m ∈ depth5Params) (S : NS)
    (hrow : InvRow.ofNS S = depth5Row m) :
    S.conductor = 5 * m - 5 ∧ S.L.card = 23 ∧ S.embeddingDim = m - 12 ∧
    S.genus = 5 * m - 28 ∧
    S.embeddingDim + S.genus ≥ 2 * S.mult - 1 ∧
    (S.embeddingDim + S.genus = 2 * S.mult - 1 ↔
      S.frob ≤ 2 * S.mult - 1 ∧ maxPrim S ≤ 2 * S.mult - 1) := by
  have hm19 : 19 ≤ m := depth5Params_ge m hm
  have hok : (InvRow.ofNS S).ok := by
    rw [hrow]; exact depth5Row_ok m hm19
  have hf := InvRow.ofNS_eq_fields hrow
  have hc := InvRow.ofNS_ok_conclusions S hok
  exact ⟨hf.2.1, hf.2.2.2.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hc.1, hc.2.2.2⟩

end NumericalSemigroup.Paper31.Families

