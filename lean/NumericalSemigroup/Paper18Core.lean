import Mathlib
import NumericalSemigroup.Basic
import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.Paper28SumsetsDefs
import NumericalSemigroup.Paper28CarryKunz
import NumericalSemigroup.Paper30KunzBase
import NumericalSemigroup.GeneralProfileBands

/-!
# Paper 18 (`wilf-apery-realisability`): carry-form layer

Residue-level vocabulary and the carry-form realisability criterion
(`thm:carrykunz`), its Kunz reformulation (`cor:kunz`) and the carry and
primitive formulas (`thm:carry`).  All finite-index notions reuse Paper 28's
`Sumsets` API and Paper 30's Kunz semigroup constructor.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper18

noncomputable section

attribute [local instance] Classical.propDecidable

open Sumsets Paper30Census

/-! ## Residue vocabulary -/

/-- `ε_i = 1_{i+ρ ≥ m}` for indices reduced modulo `m`. -/
def epsAt (m ρ i : ℕ) : ℕ :=
  if m ≤ i % m + ρ then 1 else 0

/-- The carry correction `κ(i,j) = ε_{c₀} + δ - ε_i - ε_j`, in `ℤ`. -/
def kappaAt (m ρ i j : ℕ) : ℤ :=
  (epsAt m ρ ((i + j) % m) : ℤ) +
    (if m ≤ i + j then (1 : ℤ) else 0) - (epsAt m ρ i : ℤ) - (epsAt m ρ j : ℤ)

/-- The Apéry value produced by a level function: `w_i = i + m(ℓ_i-ε_i)`. -/
def wOf (m : ℕ) (ρ : ℕ) (ell : ℕ → ℕ) (i : ℕ) : ℕ :=
  i + m * (ell i - epsAt m ρ i)

/-- Conditions (i)--(iii) of Theorem `thm:carrykunz`. -/
def CarryKunzConds (m q ρ : ℕ) (ell : ℕ → ℕ) : Prop :=
  ell 0 = 0 ∧
  (∀ i, i < m → ell i ≤ q) ∧
  (∀ i, 1 ≤ i → i < m → 1 + epsAt m ρ i ≤ ell i) ∧
  ell (m - 1 - ρ) = q ∧
  (∀ i j, 1 ≤ i → i < m → 1 ≤ j → j < m →
    (ell ((i + j) % m) : ℤ) ≤
      (ell i : ℤ) + (ell j : ℤ) + kappaAt m ρ i j)

/-- The coordinate `x_i = ℓ_i - ε_i`. -/
def xCoord (m : ℕ) (ρ : ℕ) (ell : ℕ → ℕ) (i : ℕ) : ℕ :=
  ell i - epsAt m ρ i

/-- The Kunz form of (i)--(iii) on the coordinates `x_i = ℓ_i - ε_i`. -/
def KunzConds (m q ρ : ℕ) (x : ℕ → ℕ) : Prop :=
  x 0 = 0 ∧
  (∀ i, 1 ≤ i → i < m → 1 ≤ x i) ∧
  (∀ i, 1 ≤ i → i < m → x i + epsAt m ρ i ≤ q) ∧
  x (m - 1 - ρ) = q ∧
  (∀ i j, 1 ≤ i → 1 ≤ j → i + j < m → j < m →
    x (i + j) ≤ x i + x j) ∧
  (∀ i j, 1 ≤ i → 1 ≤ j → m < i + j → i < m → j < m →
    x (i + j - m) ≤ x i + x j + 1)

lemma epsAt_le_one (m ρ i : ℕ) : epsAt m ρ i ≤ 1 := by
  unfold epsAt
  split_ifs <;> omega

lemma epsAt_zero_of_lt (m ρ i : ℕ) (hrho : ρ < m) (hi : i < m) :
    epsAt m ρ i = 0 ↔ i + ρ < m := by
  unfold epsAt
  rw [Nat.mod_eq_of_lt hi]
  by_cases h : m ≤ i + ρ
  · rw [if_pos h]; constructor <;> intro hh <;> omega
  · rw [if_neg h]; constructor <;> intro _ <;> omega

lemma epsAt_one_of_lt (m ρ i : ℕ) (hi : i < m) :
    epsAt m ρ i = 1 ↔ m ≤ i + ρ := by
  unfold epsAt
  rw [Nat.mod_eq_of_lt hi]
  by_cases h : m ≤ i + ρ
  · rw [if_pos h]; constructor <;> intro _ <;> omega
  · rw [if_neg h]; constructor <;> intro hh <;> omega

lemma epsAt_zero (m ρ : ℕ) (hm : 0 < m) (hrho : ρ < m) : epsAt m ρ 0 = 0 := by
  unfold epsAt
  have h : ¬ m ≤ 0 % m + ρ := by
    rw [Nat.zero_mod]
    omega
  simp only [h, ↓reduceIte]

/-- `epsAt` is definitionally Paper 28's `Sumsets.eps`. -/
lemma epsAt_eq_eps (S : NS) (i : ℕ) :
    epsAt S.mult S.rho i = Sumsets.eps S i := rfl

/-- Natural-number form of `w_i = (i mod m) + m (ℓ_i - ε_i)`. -/
lemma wRes_eq_mod_add (S : NS) (i : ℕ) :
    Sumsets.wRes S i =
      i % S.mult + S.mult * (Sumsets.ell S i - Sumsets.eps S i) := by
  have hle : Sumsets.eps S i ≤ Sumsets.ell S i := by
    by_contra hnot
    have hle' : Sumsets.ell S i < Sumsets.eps S i := Nat.lt_of_not_le hnot
    have heps : Sumsets.eps S i ≤ 1 := Sumsets.eps_le_one S i
    have heps1 : Sumsets.eps S i = 1 := by omega
    have hell0 : Sumsets.ell S i = 0 := by omega
    have hint := Sumsets.wRes_int_eq S i
    rw [heps1, hell0] at hint
    have hmod : ((i % S.mult : ℕ) : ℤ) < (S.mult : ℤ) := by
      exact_mod_cast Nat.mod_lt i S.mult_pos
    have hnonneg : (0 : ℤ) ≤ (Sumsets.wRes S i : ℤ) := by positivity
    omega
  have hint := Sumsets.wRes_int_eq S i
  have hcast : ((Sumsets.wRes S i : ℕ) : ℤ) =
      ((i % S.mult + S.mult * (Sumsets.ell S i - Sumsets.eps S i) : ℕ) : ℤ) := by
    rw [hint, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle]
  exact_mod_cast hcast

/-- Every numerical semigroup satisfies the carry conditions for its level
function. -/
theorem carryKunzConds_of_NS (S : NS) :
    CarryKunzConds S.mult S.q S.rho (Sumsets.ell S) := by
  refine ⟨Sumsets.ell_zero S, ?_, ?_, Sumsets.ell_rstar S, ?_⟩
  · intro i _
    exact Sumsets.ell_le_q S i
  · intro i hi1 him
    have hEq := wRes_eq_mod_add S i
    rw [Nat.mod_eq_of_lt him] at hEq
    have hw_ge : S.mult ≤ Sumsets.wRes S i := by
      have hpos : 0 < Sumsets.wRes S i := by
        by_contra hzero
        have hz : Sumsets.wRes S i = 0 := by omega
        have hmod := Sumsets.wRes_mod S i
        rw [hz, Nat.zero_mod, Nat.mod_eq_of_lt him] at hmod
        omega
      exact S.mult_le (Sumsets.wRes_mem S i) hpos
    have hxpos : 1 ≤ Sumsets.ell S i - Sumsets.eps S i := by
      by_contra hlt
      have hx0 : Sumsets.ell S i - Sumsets.eps S i = 0 := by omega
      rw [hEq, hx0] at hw_ge
      simp at hw_ge
      omega
    have hxle : Sumsets.ell S i - Sumsets.eps S i ≤ Sumsets.ell S i := Nat.sub_le _ _
    have heps : Sumsets.eps S i ≤ Sumsets.ell S i := by omega
    rw [epsAt_eq_eps S i]
    omega
  · intro i j hi1 him hj1 hjm
    have h := Sumsets.carrykunz_res_ineq S him hjm
    simpa [kappaAt, Sumsets.kappaRes, epsAt_eq_eps S] using h


/-! ## Kunz-list bridge and the converse construction -/

/-- The Kunz list `(ℓ_1-ε_1, …, ℓ_{m-1}-ε_{m-1})` attached to a carry
function. -/
def kunzListOf (m : ℕ) (ρ : ℕ) (ell : ℕ → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (m - 1) =>
    ell (i.1 + 1) - epsAt m ρ (i.1 + 1))

lemma nthDef_kunzListOf (m : ℕ) (ρ : ℕ) (ell : ℕ → ℕ) {i : ℕ} (hi : i < m - 1) :
    nthDef (kunzListOf m ρ ell) i =
      ell (i + 1) - epsAt m ρ (i + 1) := by
  simpa [kunzListOf] using
    (Paper30Census.nthDef_ofFn
      (fun i : Fin (m - 1) => ell (i.1 + 1) - epsAt m ρ (i.1 + 1)) hi)

lemma kunzListOf_length (m : ℕ) (ρ : ℕ) (ell : ℕ → ℕ) :
    (kunzListOf m ρ ell).length = m - 1 := by
  simp [kunzListOf]

/-- The carry inequality at `(i,j)` implies the corresponding Kunz inequality
on `x = ℓ - ε` in the nonwrap or wrap case. -/
lemma kunz_ineq_of_carry {m q ρ : ℕ} {ell : ℕ → ℕ}
    (h : CarryKunzConds m q ρ ell) {i j : ℕ}
    (hi1 : 1 ≤ i) (hi : i < m) (hj1 : 1 ≤ j) (hj : j < m) :
    (i + j < m →
      ell (i + j) - epsAt m ρ (i + j) ≤
        (ell i - epsAt m ρ i) + (ell j - epsAt m ρ j)) ∧
    (m < i + j →
      ell (i + j - m) - epsAt m ρ (i + j - m) ≤
        (ell i - epsAt m ρ i) + (ell j - epsAt m ρ j) + 1) := by
  rcases h with ⟨h0, hle, hlow, hstar, hcarry⟩
  have hei : epsAt m ρ i ≤ ell i := by
    have := hlow i hi1 hi
    omega
  have hej : epsAt m ρ j ≤ ell j := by
    have := hlow j hj1 hj
    omega
  have hc := hcarry i j hi1 hi hj1 hj
  constructor
  · intro hlt
    have hεc : epsAt m ρ (i + j) ≤ ell (i + j) := by
      have := hlow (i + j) (by omega) hlt
      omega
    have hc' : (ell ((i + j) % m) : ℤ) ≤
        (ell i : ℤ) + (ell j : ℤ) +
          ((epsAt m ρ ((i + j) % m) : ℤ) +
            (if m ≤ i + j then (1 : ℤ) else 0) -
            (epsAt m ρ i : ℤ) - (epsAt m ρ j : ℤ)) := hc
    have hmod : (i + j) % m = i + j := Nat.mod_eq_of_lt hlt
    have hδ : (if m ≤ i + j then (1 : ℤ) else 0) = 0 := by
      have : ¬ m ≤ i + j := by omega
      simp [this]
    simp only [kappaAt, hmod, hδ, add_zero, sub_zero] at hc'
    have hgoalZ : ((ell (i + j) - epsAt m ρ (i + j) : ℕ) : ℤ) ≤
        (((ell i - epsAt m ρ i) + (ell j - epsAt m ρ j) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hεc, Nat.cast_add, Nat.cast_sub hei, Nat.cast_sub hej]
      linarith
    exact_mod_cast hgoalZ
  · intro hgt
    have hc0 : i + j - m < m := by omega
    have hεc : epsAt m ρ (i + j - m) ≤ ell (i + j - m) := by
      have hpos : 1 ≤ i + j - m := by omega
      have := hlow (i + j - m) hpos hc0
      omega
    have hmod : (i + j) % m = i + j - m := by
      have hlt2 : i + j < 2 * m := by omega
      rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hgt)]
      exact Nat.mod_eq_of_lt hc0
    have hδ : (if m ≤ i + j then (1 : ℤ) else 0) = 1 := by
      simp [Nat.le_of_lt hgt]
    simp only [kappaAt, hmod, hδ] at hc
    have hgoalZ : ((ell (i + j - m) - epsAt m ρ (i + j - m) : ℕ) : ℤ) ≤
        ((((ell i - epsAt m ρ i) + (ell j - epsAt m ρ j) + 1 : ℕ)) : ℤ) := by
      rw [Nat.cast_sub hεc, Nat.cast_add, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub hei, Nat.cast_sub hej]
      linarith
    exact_mod_cast hgoalZ

/-- Conditions (i)--(iii) give an admissible Kunz list. -/
theorem isKunzList_kunzListOf {m q ρ : ℕ} {ell : ℕ → ℕ}
    (hm : 2 ≤ m) (h : CarryKunzConds m q ρ ell) :
    IsKunzList m (kunzListOf m ρ ell) := by
  rcases h with ⟨h0, hle, hlow, hstar, hcarry⟩
  refine ⟨hm, kunzListOf_length m ρ ell, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < m - 1 := by simpa [kunzListOf_length] using hi
    rw [nthDef_kunzListOf m ρ ell hi']
    have hpos := hlow (i + 1) (by omega) (by omega)
    omega
  · intro i j hi hj hij
    have hi' : i < m - 1 := by omega
    have hj' : j < m - 1 := by omega
    rw [nthDef_kunzListOf m ρ ell hi', nthDef_kunzListOf m ρ ell hj',
      nthDef_kunzListOf m ρ ell (by omega : i + j + 1 < m - 1)]
    have hstep := (kunz_ineq_of_carry (h := by exact ⟨h0, hle, hlow, hstar, hcarry⟩)
      (i := i + 1) (j := j + 1) (by omega) (by omega) (by omega) (by omega)).1
      (by omega : i + 1 + (j + 1) < m)
    have hidx : i + 1 + (j + 1) = i + j + 2 := by omega
    rw [hidx] at hstep
    exact hstep
  · intro i j hi hj hij
    have hi' : i < m - 1 := by omega
    have hj' : j < m - 1 := by omega
    rw [nthDef_kunzListOf m ρ ell hi', nthDef_kunzListOf m ρ ell hj',
      nthDef_kunzListOf m ρ ell (by omega : i + j + 1 - m < m - 1)]
    have hstep := (kunz_ineq_of_carry (h := by exact ⟨h0, hle, hlow, hstar, hcarry⟩)
      (i := i + 1) (j := j + 1) (by omega) (by omega) (by omega) (by omega)).2
      (by omega : m < i + 1 + (j + 1))
    have hsum : i + 1 + (j + 1) - m = i + j + 1 - m + 1 := by omega
    rw [hsum] at hstep
    exact hstep

/-- In the constructed semigroup, the Apéry representative of residue `i < m`
is exactly `w_i = i + m(ℓ_i - ε_i)`. -/
lemma nsOfCode_aperyRep_wOf {m q ρ : ℕ} {ell : ℕ → ℕ}
    (hm : 2 ≤ m) (hρ : ρ < m) (h : CarryKunzConds m q ρ ell) {i : ℕ} (hi : i < m) :
    let S := nsOfCode m (kunzListOf m ρ ell)
      (isKunzList_kunzListOf (q := q) hm h)
    S.aperyRep ⟨i, by rw [nsOfCode_mult]; exact hi⟩ = wOf m ρ ell i := by
  intro S
  have hmS : S.mult = m := nsOfCode_mult m (kunzListOf m ρ ell)
    (isKunzList_kunzListOf (q := q) hm h)
  have hr : S.aperyRep ⟨i, by rw [hmS]; exact hi⟩ = Xget m (kunzListOf m ρ ell) i :=
    nsOfCode_aperyRep m (kunzListOf m ρ ell) (isKunzList_kunzListOf (q := q) hm h) ⟨i, by rw [hmS]; exact hi⟩
  rw [hr]
  unfold Xget wOf
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Nat.zero_mod, ite_true]
    simp [wOf, h.1, epsAt_zero m ρ (by omega) hρ]
  · rw [if_neg hi0]
    rw [nthDef_kunzListOf m ρ ell (by omega)]
    have : i - 1 + 1 = i := by omega
    rw [this]
    ring


/-- The candidate maximal Apéry value `w_{r*}` with `r* = m-1-ρ`. -/
def rstarOf (m ρ : ℕ) : ℕ := m - 1 - ρ

lemma rstarOf_lt (m ρ : ℕ) (hm : 0 < m) : rstarOf m ρ < m := by
  unfold rstarOf; omega

lemma rstarOf_add_rho (m ρ : ℕ) (hρ : ρ < m) :
    rstarOf m ρ + ρ = m - 1 := by
  unfold rstarOf; omega

/-- Every `w_i` is at most `w_{r*}` under the carry conditions. -/
lemma wOf_le_rstar {m q ρ : ℕ} {ell : ℕ → ℕ}
    (hm : 2 ≤ m) (h : CarryKunzConds m q ρ ell)
    {i : ℕ} (hi : i < m) :
    wOf m ρ ell i ≤ wOf m ρ ell (rstarOf m ρ) := by
  rcases h with ⟨h0, hle, hlow, hstar, hcarry⟩
  change ell (rstarOf m ρ) = q at hstar
  have hρlt : ρ < m := by
    by_contra hge
    have hrstar0 : rstarOf m ρ = 0 := by unfold rstarOf; omega
    have hq0 : q = 0 := by rw [← hstar, hrstar0, h0]
    have hlow1 := hlow 1 (by omega) (by omega)
    have hle1 := hle 1 (by omega)
    omega
  have hq1 : 1 ≤ q := by
    have hlow1 := hlow 1 (by omega) (by omega)
    have hle1 := hle 1 (by omega)
    omega
  have hrs_lt : rstarOf m ρ < m := rstarOf_lt m ρ (by omega)
  have hεr : epsAt m ρ (rstarOf m ρ) = 0 := by
    rw [epsAt_zero_of_lt m ρ _ hρlt hrs_lt]
    rw [rstarOf_add_rho m ρ hρlt]; omega
  have hwr : wOf m ρ ell (rstarOf m ρ) = m * q + rstarOf m ρ := by
    unfold wOf
    rw [hεr, hstar]
    have hsub : q - 0 = q := by omega
    rw [hsub]
    ring
  rw [hwr]
  unfold wOf
  have hεi := epsAt_le_one m ρ i
  by_cases he : epsAt m ρ i = 0
  · rw [he]
    have hlt : i + ρ < m := (epsAt_zero_of_lt m ρ i hρlt hi).mp he
    have hir : i ≤ rstarOf m ρ := by unfold rstarOf; omega
    have hlei : ell i ≤ q := hle i hi
    -- `i + m * ell i ≤ r* + m q`
    calc i + m * (ell i - 0) = i + m * ell i := by simp
      _ ≤ rstarOf m ρ + m * q := by
        have hmul : m * ell i ≤ m * q := Nat.mul_le_mul_left m hlei
        omega
      _ = m * q + rstarOf m ρ := by ring
  · have he1 : epsAt m ρ i = 1 := by omega
    rw [he1]
    have hlei : ell i ≤ q := hle i hi
    have hxle : ell i - 1 ≤ q - 1 := by omega
    have hmul : m * (ell i - 1) ≤ m * (q - 1) := Nat.mul_le_mul_left m hxle
    have hqpos : 1 ≤ q := hq1
    have hmq : m * (q - 1) + m = m * q := by
      calc m * (q - 1) + m = m * (q - 1) + m * 1 := by rw [Nat.mul_one]
        _ = m * (q - 1 + 1) := by rw [Nat.mul_add]
        _ = m * q := by rw [Nat.sub_add_cancel hq1]
    have hbound : i + m * (ell i - 1) ≤ m * (q - 1) + (m - 1) := by omega
    have htarget : m * (q - 1) + (m - 1) ≤ m * q + rstarOf m ρ := by
      have hle1 : m * (q - 1) + (m - 1) ≤ m * (q - 1) + m := by omega
      rw [hmq] at hle1
      have := Nat.zero_le (rstarOf m ρ)
      omega
    exact le_trans hbound htarget

/-- The Apéry set of the Kunz-constructed semigroup is the image of `wOf`. -/
lemma apery_eq_image_wOf {m q ρ : ℕ} {ell : ℕ → ℕ}
    (hm : 2 ≤ m) (hρ : ρ < m) (h : CarryKunzConds m q ρ ell) :
    let S := nsOfCode m (kunzListOf m ρ ell)
      (isKunzList_kunzListOf (q := q) hm h)
    S.apery = (Finset.range m).image (wOf m ρ ell) := by
  intro S
  have hmS : S.mult = m := nsOfCode_mult m (kunzListOf m ρ ell)
    (isKunzList_kunzListOf (q := q) hm h)
  ext x
  constructor
  · intro hx
    have hxeq := S.eq_aperyRep_of_mem_apery hx
    have hmodEq : x % S.mult = x % m := by rw [hmS]
    have hfin : (⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ : Fin S.mult) =
        ⟨x % m, by rw [hmS]; exact Nat.mod_lt x (by omega)⟩ :=
      Fin.ext hmodEq
    have hmem_range : x % m < m := Nat.mod_lt x (by omega)
    have hrep := nsOfCode_aperyRep_wOf hm hρ h hmem_range
    refine Finset.mem_image.mpr ⟨x % m, Finset.mem_range.mpr hmem_range, ?_⟩
    calc wOf m ρ ell (x % m)
        = S.aperyRep ⟨x % m, by rw [hmS]; exact hmem_range⟩ := hrep.symm
      _ = S.aperyRep ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ :=
          congrArg S.aperyRep hfin.symm
      _ = x := hxeq.symm
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, hwi⟩
    have him : i < m := Finset.mem_range.mp hi
    have hS : wOf m ρ ell i = S.aperyRep ⟨i, by rw [hmS]; exact him⟩ :=
      (nsOfCode_aperyRep_wOf hm hρ h him).symm
    rw [← hwi, hS]
    exact (S.mem_apery).2 (S.aperyRep_apery _)

/-- Converse construction: conditions (i)--(iii) produce a numerical semigroup
whose Apéry representatives are `w_i = i + m(ℓ_i-ε_i)`. -/
theorem exists_NS_of_carryKunzConds {m q ρ : ℕ} {ell : ℕ → ℕ}
    (hm : 2 ≤ m) (hq : 1 ≤ q) (hρ : ρ < m)
    (h : CarryKunzConds m q ρ ell) :
    ∃ S : NS, S.mult = m ∧ S.conductor = q * m - ρ ∧ S.q = q ∧
      S.rho = ρ ∧
      ∀ i, i < m → ∀ hi : i < S.mult,
        S.aperyRep ⟨i, hi⟩ = wOf m ρ ell i := by
  let S := nsOfCode m (kunzListOf m ρ ell)
    (isKunzList_kunzListOf (q := q) hm h)
  have hmS : S.mult = m := nsOfCode_mult m (kunzListOf m ρ ell)
    (isKunzList_kunzListOf (q := q) hm h)
  have hρlt : ρ < m := hρ
  have hrstar_lt : rstarOf m ρ < m := rstarOf_lt m ρ (by omega)
  have hrs_lt : rstarOf m ρ < S.mult := by rw [hmS]; exact hrstar_lt
  have hrep_max : S.aperyRep ⟨rstarOf m ρ, hrs_lt⟩ =
      wOf m ρ ell (rstarOf m ρ) := by
    have := nsOfCode_aperyRep_wOf hm hρ h hrstar_lt
    simpa [hmS] using this
  have hmax_val : wOf m ρ ell (rstarOf m ρ) = m * q + rstarOf m ρ := by
    rcases h with ⟨h0, hle, hlow, hstar, hcarry⟩
    change ell (rstarOf m ρ) = q at hstar
    have hεr : epsAt m ρ (rstarOf m ρ) = 0 := by
      rw [epsAt_zero_of_lt m ρ _ hρlt hrstar_lt]
      rw [rstarOf_add_rho m ρ hρlt]; omega
    unfold wOf
    rw [hεr, hstar]
    have : q - 0 = q := by omega
    rw [this]; ring
  -- max Apéry = w_{r*}
  have hmax : S.apery.max' S.apery_nonempty = m * q + rstarOf m ρ := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      rw [apery_eq_image_wOf (q := q) hm hρ h] at hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have him := Finset.mem_range.mp hi
      rw [← hmax_val]
      exact wOf_le_rstar hm h him
    · have hmem : S.aperyRep ⟨rstarOf m ρ, hrs_lt⟩ ∈ S.apery :=
        (S.mem_apery).2 (S.aperyRep_apery _)
      have heq : S.aperyRep ⟨rstarOf m ρ, hrs_lt⟩ = m * q + rstarOf m ρ := by
        rw [hrep_max, hmax_val]
      have hmem2 : m * q + rstarOf m ρ ∈ S.apery := by
        rw [← heq]; exact hmem
      exact Finset.le_max' S.apery (m * q + rstarOf m ρ) hmem2
  -- conductor
  have hfrob : S.frob + S.mult = m * q + rstarOf m ρ := by
    rw [← S.apery_max]
    exact hmax
  have hcond : S.conductor = q * m - ρ := by
    have hc : S.conductor = S.frob + 1 := rfl
    -- `r* = m - 1 - ρ`, so `frob + m = m q + (m - 1 - ρ)`.
    rw [Nat.mul_comm m q] at hfrob
    unfold rstarOf at hfrob
    have hqm : ρ ≤ q * m := by
      have hle : m ≤ m * q := Nat.le_mul_of_pos_right (m := q) m (by omega)
      have hle' : m ≤ q * m := by simpa [Nat.mul_comm] using hle
      omega
    have hfrob' : S.frob = q * m - 1 - ρ := by omega
    rw [hc, hfrob']
    omega
  have hqS : S.q = q := by
    unfold NS.q
    rw [hcond, hmS]
    have hqm : ρ ≤ q * m := by
      have hle : m ≤ m * q := Nat.le_mul_of_pos_right (m := q) m (by omega)
      have hle' : m ≤ q * m := by simpa [Nat.mul_comm] using hle
      omega
    have hsplit : q * m - ρ + m - 1 = m * q + (m - 1 - ρ) := by
      rw [Nat.mul_comm m q]
      omega
    rw [hsplit]
    rw [Nat.mul_add_div (by omega : 0 < m)]
    have hlt : m - 1 - ρ < m := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hρS : S.rho = ρ := by
    unfold NS.rho
    rw [hcond, hmS, hqS]
    have hqm : ρ ≤ q * m := by
      have hle : m ≤ m * q := Nat.le_mul_of_pos_right (m := q) m (by omega)
      have hle' : m ≤ q * m := by simpa [Nat.mul_comm] using hle
      omega
    omega
  refine ⟨S, hmS, hcond, hqS, hρS, ?_⟩
  intro i hi hiS
  exact nsOfCode_aperyRep_wOf hm hρ h hi

/-- **Theorem `thm:carrykunz`**: carry-form realisability criterion. -/
theorem thm_carrykunz
    (m q ρ : ℕ) (hm : 2 ≤ m) (hq : 1 ≤ q)
    (hρ : ρ < m) (hρ2 : 2 ≤ q → ρ ≤ m - 2)
    (ell : ℕ → ℕ) :
    (∃ S : NS, S.mult = m ∧ S.q = q ∧ S.rho = ρ ∧
      ∀ i, i < m → ∀ hi : i < S.mult,
        S.aperyRep ⟨i, hi⟩ = wOf m ρ ell i) ↔
    CarryKunzConds m q ρ ell := by
  constructor
  · rintro ⟨S, hmS, hqS, hρS, hw⟩
    have hmpos : 0 < m := by omega
    have hC := carryKunzConds_of_NS S
    rw [hmS, hqS, hρS] at hC
    rcases hC with ⟨h0C, hleC, hlowC, hstarC, hcarryC⟩
    have heps : ∀ i, epsAt m ρ i = Sumsets.eps S i := by
      intro i
      unfold epsAt Sumsets.eps
      rw [hmS, hρS]
    -- From the Apéry equality, `ell` agrees with `Sumsets.ell S` below `m`.
    have hEqell : ∀ i, i < m → ell i = Sumsets.ell S i := by
      intro i hi
      have hiS : i < S.mult := by rw [hmS]; exact hi
      have hwS := hw i hi hiS
      by_cases hi0 : i = 0
      · subst hi0
        have hap0 : S.aperyRep ⟨0, hiS⟩ = 0 := by
          have hle := S.aperyRep_le ⟨0, hiS⟩ S.zero_mem (by simp)
          omega
        have hw0 : (0 : ℕ) = wOf m ρ ell 0 := by
          exact hap0.symm.trans hwS
        have he0 : epsAt m ρ 0 = 0 := epsAt_zero m ρ hmpos hρ
        unfold wOf at hw0
        rw [he0, Nat.sub_zero] at hw0
        have hmul0 : m * ell 0 = 0 := by omega
        have hell0 : ell 0 = 0 := by
          rcases Nat.mul_eq_zero.mp hmul0 with hm0 | h0
          · omega
          · exact h0
        rw [hell0, Sumsets.ell_zero S]
      · -- nonzero residue: the Apéry value is at least the multiplicity
        have hmodr : S.aperyRep ⟨i, hiS⟩ % S.mult = i := S.aperyRep_mod _
        have hap_pos : 0 < S.aperyRep ⟨i, hiS⟩ := by
          by_contra hpos
          have hz : S.aperyRep ⟨i, hiS⟩ = 0 := by omega
          rw [hz, Nat.zero_mod] at hmodr
          exact hi0 hmodr.symm
        have hap_ge : m ≤ S.aperyRep ⟨i, hiS⟩ := by
          have hsm : S.mult ≤ S.aperyRep ⟨i, hiS⟩ :=
            S.mult_le (S.aperyRep_spec _).1 hap_pos
          omega
        have hw_ge : m ≤ wOf m ρ ell i := by
          rw [← hwS]; exact hap_ge
        have hεle : epsAt m ρ i ≤ ell i := by
          by_contra hnot
          have he1 : epsAt m ρ i = 1 := by
            have := epsAt_le_one m ρ i; omega
          have hell0 : ell i = 0 := by omega
          unfold wOf at hw_ge
          rw [he1, hell0] at hw_ge
          simp at hw_ge
          omega
        have hwr : Sumsets.wRes S i = wOf m ρ ell i := by
          unfold Sumsets.wRes
          have hfin : (⟨i % S.mult, Nat.mod_lt i S.mult_pos⟩ : Fin S.mult) =
              ⟨i, hiS⟩ := by
            apply Fin.ext
            change i % S.mult = i
            rw [hmS, Nat.mod_eq_of_lt hi]
          rw [hfin, hwS]
        have hEq := wRes_eq_mod_add S i
        rw [hwr] at hEq
        rw [hmS, Nat.mod_eq_of_lt hi] at hEq
        unfold wOf at hEq
        rw [heps i] at hEq
        have hmul_eq : m * (ell i - Sumsets.eps S i) =
            m * (Sumsets.ell S i - Sumsets.eps S i) := by omega
        have hsubeq := Nat.mul_left_cancel hmpos hmul_eq
        have hεleS : Sumsets.eps S i ≤ Sumsets.ell S i := by
          rw [← heps i]
          have := hlowC i (by omega) hi
          omega
        calc ell i = (ell i - Sumsets.eps S i) + Sumsets.eps S i :=
              (Nat.sub_add_cancel (by rwa [← heps])).symm
          _ = (Sumsets.ell S i - Sumsets.eps S i) + Sumsets.eps S i := by rw [hsubeq]
          _ = Sumsets.ell S i := Nat.sub_add_cancel hεleS
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqell 0 hmpos]; exact h0C
    · intro i hi
      rw [hEqell i hi]; exact hleC i hi
    · intro i hi1 hi
      rw [hEqell i hi]; exact hlowC i hi1 hi
    · have hrslt : m - 1 - ρ < m := by omega
      rw [hEqell (m - 1 - ρ) hrslt]; exact hstarC
    · intro i j hi1 him hj1 hjm
      have hc0lt : (i + j) % m < m := Nat.mod_lt _ hmpos
      rw [hEqell ((i + j) % m) hc0lt, hEqell i him, hEqell j hjm]
      exact hcarryC i j hi1 him hj1 hjm
  · intro hC
    rcases exists_NS_of_carryKunzConds hm hq hρ hC with ⟨S, hmS, hc, hqS, hρS, hw⟩
    exact ⟨S, hmS, hqS, hρS, hw⟩


/-- Equivalence of the carry conditions with the corrected Kunz form on
`x_i = ℓ_i - ε_i`.  Besides `x_i ≥ 1` and the Kunz inequalities, the Kunz
form retains the maximum/range requirements (`x_i+ε_i ≤ q` and
`x_{r*} = q`); omitting them is a genuine erratum of the printed
`cor:kunz` (see `cor_kunz_printed_counterexample`). -/
theorem carryKunzConds_iff_kunzConds {m q ρ : ℕ} {ell : ℕ → ℕ}
    (hρ : ρ < m) :
    CarryKunzConds m q ρ ell ↔ KunzConds m q ρ (xCoord m ρ ell) := by
  have hmpos : 0 < m := by omega
  have hrs_lt : m - 1 - ρ < m := by omega
  have hε0 : epsAt m ρ 0 = 0 := epsAt_zero m ρ hmpos hρ
  have hεr : epsAt m ρ (m - 1 - ρ) = 0 := by
    rw [epsAt_zero_of_lt m ρ _ hρ hrs_lt]
    omega
  constructor
  · rintro ⟨h0, hle, hlow, hstar, hcarry⟩
    have hlow' : ∀ i, 1 ≤ i → i < m → epsAt m ρ i ≤ ell i := by
      intro i hi1 hi; have := hlow i hi1 hi; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold xCoord; rw [h0, hε0, Nat.sub_zero]
    · intro i hi1 hi
      unfold xCoord
      have := hlow i hi1 hi; omega
    · intro i hi1 hi
      unfold xCoord
      have := hlow' i hi1 hi
      have := hle i hi
      omega
    · unfold xCoord; rw [hεr, hstar]; simp
    · intro i j hi1 hj1 hij hj
      have him : i < m := by omega
      have hstep := (kunz_ineq_of_carry (q := q)
        (h := ⟨h0, hle, hlow, hstar, hcarry⟩)
        (i := i) (j := j) hi1 him hj1 hj).1 (by omega : i + j < m)
      simpa [xCoord] using hstep
    · intro i j hi1 hj1 hgt him hj
      have hstep := (kunz_ineq_of_carry (q := q)
        (h := ⟨h0, hle, hlow, hstar, hcarry⟩)
        (i := i) (j := j) hi1 him hj1 hj).2 (by omega : m < i + j)
      simpa [xCoord] using hstep
  · rintro ⟨hx0, hxpos, hxrange, hxstar, hkunz1, hkunz2⟩
    have hxdef : ∀ i, xCoord m ρ ell i = ell i - epsAt m ρ i := fun i => rfl
    have hle : ∀ i, i < m → ell i ≤ q := by
      intro i hi
      have hxadd : xCoord m ρ ell i + epsAt m ρ i ≤ q := by
        by_cases hi1 : 1 ≤ i
        · exact hxrange i hi1 hi
        · have hi0 : i = 0 := by omega
          subst hi0
          rw [hx0, hε0]
          omega
      have hxle : epsAt m ρ i ≤ ell i := by
        by_cases hi1 : 1 ≤ i
        · have hp := hxpos i hi1 hi
          unfold xCoord at hp; omega
        · have hi0 : i = 0 := by omega
          subst hi0
          rw [hε0]
          omega
      have hxval : xCoord m ρ ell i = ell i - epsAt m ρ i := rfl
      rw [hxval, Nat.sub_add_cancel hxle] at hxadd
      exact hxadd
    have h0 : ell 0 = 0 := by
      have := hx0
      unfold xCoord at this
      rw [hε0, Nat.sub_zero] at this
      exact this
    have hlow : ∀ i, 1 ≤ i → i < m → 1 + epsAt m ρ i ≤ ell i := by
      intro i hi1 hi
      have hp := hxpos i hi1 hi
      unfold xCoord at hp
      omega
    have hstar : ell (m - 1 - ρ) = q := by
      have := hxstar
      unfold xCoord at this
      rw [hεr, Nat.sub_zero] at this
      exact this
    refine ⟨h0, hle, hlow, hstar, ?_⟩
    intro i j hi1 him hj1 hjm
    have hle_i : epsAt m ρ i ≤ ell i := by have := hlow i hi1 him; omega
    have hle_j : epsAt m ρ j ≤ ell j := by have := hlow j hj1 hjm; omega
    have hxi : (xCoord m ρ ell i : ℤ) = (ell i : ℤ) - (epsAt m ρ i : ℤ) := by
      unfold xCoord; rw [Nat.cast_sub hle_i]
    have hxj : (xCoord m ρ ell j : ℤ) = (ell j : ℤ) - (epsAt m ρ j : ℤ) := by
      unfold xCoord; rw [Nat.cast_sub hle_j]
    by_cases hlt : i + j < m
    · have hmod : (i + j) % m = i + j := Nat.mod_eq_of_lt hlt
      have hδ : (if m ≤ i + j then (1 : ℤ) else 0) = 0 := by
        have : ¬ m ≤ i + j := by omega
        simp [this]
      have hle_c : epsAt m ρ (i + j) ≤ ell (i + j) := by
        have := hlow (i + j) (by omega) hlt; omega
      have hxc : (xCoord m ρ ell (i + j) : ℤ) =
          (ell (i + j) : ℤ) - (epsAt m ρ (i + j) : ℤ) := by
        unfold xCoord; rw [Nat.cast_sub hle_c]
      have hk := hkunz1 i j hi1 hj1 hlt hjm
      have hkZ : (xCoord m ρ ell (i + j) : ℤ) ≤
          (xCoord m ρ ell i : ℤ) + (xCoord m ρ ell j : ℤ) := by
        exact_mod_cast hk
      rw [hxc, hxi, hxj] at hkZ
      simp only [kappaAt, hmod, hδ, add_zero, sub_zero]
      linarith
    · by_cases heq : i + j = m
      · have hmod : (i + j) % m = 0 := by rw [heq, Nat.mod_self]
        have hδ : (if m ≤ i + j then (1 : ℤ) else 0) = 1 := by
          rw [heq]; simp
        have hx0' : (xCoord m ρ ell 0 : ℤ) = 0 := by
          have : xCoord m ρ ell 0 = 0 := hx0
          omega
        have hk := hxpos i hi1 him
        have hk2 := hxpos j hj1 hjm
        simp only [kappaAt, hmod, hδ, hε0, h0]
        have hiZ : (1 : ℤ) ≤ (xCoord m ρ ell i : ℤ) := by exact_mod_cast hk
        have hjZ : (1 : ℤ) ≤ (xCoord m ρ ell j : ℤ) := by exact_mod_cast hk2
        linarith
      · have hgt : m < i + j := by omega
        have hc0lt : i + j - m < m := by omega
        have hmod : (i + j) % m = i + j - m := by
          rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hgt)]
          exact Nat.mod_eq_of_lt hc0lt
        have hδ : (if m ≤ i + j then (1 : ℤ) else 0) = 1 := by
          simp [Nat.le_of_lt hgt]
        have hposc : 1 ≤ i + j - m := by omega
        have hle_c : epsAt m ρ (i + j - m) ≤ ell (i + j - m) := by
          have := hlow (i + j - m) hposc hc0lt; omega
        have hxc : (xCoord m ρ ell (i + j - m) : ℤ) =
            (ell (i + j - m) : ℤ) - (epsAt m ρ (i + j - m) : ℤ) := by
          unfold xCoord; rw [Nat.cast_sub hle_c]
        have hk := hkunz2 i j hi1 hj1 hgt him hjm
        have hkZ : (xCoord m ρ ell (i + j - m) : ℤ) ≤
            (xCoord m ρ ell i : ℤ) + (xCoord m ρ ell j : ℤ) + 1 := by
          exact_mod_cast hk
        rw [hxc, hxi, hxj] at hkZ
        simp only [kappaAt, hmod, hδ]
        linarith

/-- **Corollary `cor:kunz` (corrected form)**: the carry conditions are
equivalent to the Kunz conditions on `x_i = ℓ_i - ε_i`. -/
theorem cor_kunz {m q ρ : ℕ} {ell : ℕ → ℕ} (hρ : ρ < m) :
    CarryKunzConds m q ρ ell ↔
      xCoord m ρ ell 0 = 0 ∧
        (∀ i, 1 ≤ i → i < m → 1 ≤ xCoord m ρ ell i) ∧
        (∀ i, 1 ≤ i → i < m →
          xCoord m ρ ell i + epsAt m ρ i ≤ q) ∧
        xCoord m ρ ell (m - 1 - ρ) = q ∧
        (∀ i j, 1 ≤ i → 1 ≤ j → i + j < m → j < m →
          xCoord m ρ ell (i + j) ≤
            xCoord m ρ ell i + xCoord m ρ ell j) ∧
        (∀ i j, 1 ≤ i → 1 ≤ j → m < i + j → i < m → j < m →
          xCoord m ρ ell (i + j - m) ≤
            xCoord m ρ ell i + xCoord m ρ ell j + 1) :=
  carryKunzConds_iff_kunzConds hρ

/-- **Erratum witness for printed `cor:kunz`**: `m=3,q=2,ρ=0`,
`ℓ=(0,1,1)` has `x=(1,1)`, so `x_i ≥ 1` and every Kunz inequality hold,
but `ℓ_{r*}=ℓ_2=1≠2=q`, so the printed equivalence omitting the
maximum/range clause is false. -/
theorem cor_kunz_printed_counterexample :
    let m := 3
    let q := 2
    let ρ := 0
    let ell : ℕ → ℕ := fun i => if i = 0 then 0 else 1
    (∀ i, 1 ≤ i → i < m → 1 ≤ xCoord m ρ ell i) ∧
    (∀ i j, 1 ≤ i → 1 ≤ j → i + j < m → j < m →
      xCoord m ρ ell (i + j) ≤ xCoord m ρ ell i + xCoord m ρ ell j) ∧
    (∀ i j, 1 ≤ i → 1 ≤ j → m < i + j → i < m → j < m →
      xCoord m ρ ell (i + j - m) ≤
        xCoord m ρ ell i + xCoord m ρ ell j + 1) ∧
    ¬ CarryKunzConds m q ρ ell := by
  dsimp only
  constructor
  · intro i hi1 hi
    have hi12 : i = 1 ∨ i = 2 := by omega
    rcases hi12 with rfl | rfl <;> norm_num [xCoord, epsAt]
  constructor
  · intro i j hi1 hj1 hij hj
    have hi12 : i = 1 ∨ i = 2 := by omega
    have hj12 : j = 1 ∨ j = 2 := by omega
    rcases hi12 with rfl | rfl <;> rcases hj12 with rfl | rfl
    all_goals simp [xCoord, epsAt] at hij ⊢
    all_goals omega
  constructor
  · intro i j hi1 hj1 hij him hj
    have hi12 : i = 1 ∨ i = 2 := by omega
    have hj12 : j = 1 ∨ j = 2 := by omega
    rcases hi12 with rfl | rfl <;> rcases hj12 with rfl | rfl
    all_goals simp [xCoord, epsAt] at hij ⊢
    all_goals omega
  · intro hC
    have hstar := hC.2.2.2.1
    norm_num at hstar


/-! ## The carry formula and the primitive test (`thm:carry`) -/

/-- The level of `w_i + w_j` is `ℓ_i + ℓ_j + κ(i,j)` in `ℤ`. -/
lemma wRes_sum_level (S : NS) {i j : ℕ} (hi : i < S.mult) (hj : j < S.mult) :
    ((Sumsets.wRes S i + Sumsets.wRes S j + S.rho) / S.mult : ℤ) =
      (Sumsets.ell S i : ℤ) + (Sumsets.ell S j : ℤ) +
        Sumsets.kappaRes S i j := by
  set c := (i + j) % S.mult with hcdef
  have hc : c < S.mult := Nat.mod_lt _ S.mult_pos
  set rem := (c + S.rho) % S.mult with hremdef
  have hrem : rem < S.mult := Nat.mod_lt _ S.mult_pos
  have h1Z : (i : ℤ) + (j : ℤ) =
      (c : ℤ) + (S.mult : ℤ) * (if S.mult ≤ i + j then (1 : ℤ) else 0) := by
    simpa [c] using Sumsets.add_cast_eq_mod_add_delta S hi hj
  have h2Z : (c : ℤ) + (S.rho : ℤ) =
      (rem : ℤ) + (S.mult : ℤ) * (Sumsets.eps S c : ℤ) := by
    have h := Sumsets.add_rho_cast_eq_mod_add_eps S hc
    simpa [rem] using h
  have hwi : (Sumsets.wRes S i : ℤ) =
      (i : ℤ) + (S.mult : ℤ) * ((Sumsets.ell S i : ℤ) - (Sumsets.eps S i : ℤ)) := by
    simpa [Nat.mod_eq_of_lt hi] using Sumsets.wRes_int_eq_of_lt S hi
  have hwj : (Sumsets.wRes S j : ℤ) =
      (j : ℤ) + (S.mult : ℤ) * ((Sumsets.ell S j : ℤ) - (Sumsets.eps S j : ℤ)) := by
    simpa [Nat.mod_eq_of_lt hj] using Sumsets.wRes_int_eq_of_lt S hj
  have hz : ((Sumsets.wRes S i + Sumsets.wRes S j + S.rho : ℕ) : ℤ) =
      (rem : ℤ) +
        ((Sumsets.ell S i : ℤ) + (Sumsets.ell S j : ℤ) + Sumsets.kappaRes S i j) *
          (S.mult : ℤ) := by
    push_cast
    unfold Sumsets.kappaRes
    rw [← hcdef]
    linear_combination hwi + hwj + h1Z + h2Z
  have hquot := Sumsets.int_div_eq_of_eq_mod_add_mul S
    (by positivity) (by exact_mod_cast hrem) hz
  simpa [Int.natCast_ediv, Nat.cast_add] using hquot

lemma wRes_le_sum (S : NS) {i j : ℕ} (hi : i < S.mult) (hj : j < S.mult) :
    Sumsets.wRes S ((i + j) % S.mult) ≤ Sumsets.wRes S i + Sumsets.wRes S j := by
  have hc : (i + j) % S.mult < S.mult := Nat.mod_lt _ S.mult_pos
  have hmem : Sumsets.wRes S i + Sumsets.wRes S j ∈ S :=
    S.add_mem (Sumsets.wRes_mem S i) (Sumsets.wRes_mem S j)
  have hmod : (Sumsets.wRes S i + Sumsets.wRes S j) % S.mult = (i + j) % S.mult := by
    rw [Nat.add_mod, Sumsets.wRes_mod S i, Sumsets.wRes_mod S j, ← Nat.add_mod]
  rw [Sumsets.wRes_eq_aperyRep S hc]
  exact S.aperyRep_le ⟨(i + j) % S.mult, hc⟩ hmem hmod

/-- Equality `w_{i+j} = w_i + w_j` is equivalent to level equality. -/
lemma wRes_sum_eq_iff_level (S : NS) {i j : ℕ} (hi : i < S.mult) (hj : j < S.mult) :
    Sumsets.wRes S ((i + j) % S.mult) = Sumsets.wRes S i + Sumsets.wRes S j ↔
      (Sumsets.ell S ((i + j) % S.mult) : ℤ) =
        (Sumsets.ell S i : ℤ) + (Sumsets.ell S j : ℤ) + Sumsets.kappaRes S i j := by
  set c := (i + j) % S.mult with hcdef
  have hc : c < S.mult := Nat.mod_lt _ S.mult_pos
  constructor
  · intro hEq
    have hdiv := congrArg (fun n : ℕ => (n + S.rho) / S.mult) hEq
    -- `hdiv : (w_c + ρ)/m = (w_i + w_j + ρ)/m`
    calc (Sumsets.ell S c : ℤ) = ((Sumsets.wRes S c + S.rho) / S.mult : ℤ) := rfl
      _ = ((Sumsets.wRes S i + Sumsets.wRes S j + S.rho) / S.mult : ℤ) := by
          exact_mod_cast hdiv
      _ = _ := wRes_sum_level S hi hj
  · intro hℓ
    -- Difference identity `w_i+w_j - w_c = m(ℓ_i+ℓ_j+κ-ℓ_c)`.
    have hcdef' : c = (i + j) % S.mult := rfl
    have h1Z : (i : ℤ) + (j : ℤ) =
        (c : ℤ) + (S.mult : ℤ) * (if S.mult ≤ i + j then (1 : ℤ) else 0) := by
      simpa [c] using Sumsets.add_cast_eq_mod_add_delta S hi hj
    have hwi : (Sumsets.wRes S i : ℤ) =
        (i : ℤ) + (S.mult : ℤ) * ((Sumsets.ell S i : ℤ) - (Sumsets.eps S i : ℤ)) := by
      simpa [Nat.mod_eq_of_lt hi] using Sumsets.wRes_int_eq_of_lt S hi
    have hwj : (Sumsets.wRes S j : ℤ) =
        (j : ℤ) + (S.mult : ℤ) * ((Sumsets.ell S j : ℤ) - (Sumsets.eps S j : ℤ)) := by
      simpa [Nat.mod_eq_of_lt hj] using Sumsets.wRes_int_eq_of_lt S hj
    have hwc : (Sumsets.wRes S c : ℤ) =
        (c : ℤ) + (S.mult : ℤ) * ((Sumsets.ell S c : ℤ) - (Sumsets.eps S c : ℤ)) := by
      simpa [Nat.mod_eq_of_lt hc] using Sumsets.wRes_int_eq_of_lt S hc
    have hrel : (Sumsets.wRes S i : ℤ) + (Sumsets.wRes S j : ℤ) -
        (Sumsets.wRes S c : ℤ) =
        (S.mult : ℤ) * ((Sumsets.ell S i : ℤ) + (Sumsets.ell S j : ℤ) +
          Sumsets.kappaRes S i j - (Sumsets.ell S c : ℤ)) := by
      unfold Sumsets.kappaRes
      rw [← hcdef]
      linear_combination hwi + hwj - hwc + h1Z
    rw [hℓ] at hrel
    have hrel0 : (Sumsets.wRes S i : ℤ) + (Sumsets.wRes S j : ℤ) -
        (Sumsets.wRes S c : ℤ) = 0 := by simpa using hrel
    have hcast : ((Sumsets.wRes S i + Sumsets.wRes S j : ℕ) : ℤ) =
        (Sumsets.wRes S c : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hcast.symm

/-- Primitive-decomposition criterion for `w_i`, `i ≠ 0`. -/
lemma wRes_primitive_iff_no_carry_decomp (S : NS) {i : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult) :
    S.IsPrimitive (Sumsets.wRes S i) ↔
      ¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a < S.mult ∧ b < S.mult ∧
        (a + b) % S.mult = i ∧
        (Sumsets.ell S i : ℤ) =
          (Sumsets.ell S a : ℤ) + (Sumsets.ell S b : ℤ) + Sumsets.kappaRes S a b := by
  constructor
  · intro hprim hdec
    rcases hdec with ⟨a, b, ha1, hb1, ham, hbm, hmod, hℓ⟩
    have hwab : Sumsets.wRes S ((a + b) % S.mult) =
        Sumsets.wRes S a + Sumsets.wRes S b :=
      (wRes_sum_eq_iff_level S ham hbm).2 (by rwa [hmod])
    rw [hmod] at hwab
    have hap : 0 < Sumsets.wRes S a := by
      have hpos : Sumsets.wRes S a ≠ 0 := by
        intro hz
        have hmoda := Sumsets.wRes_mod S a
        rw [hz, Nat.zero_mod, Nat.mod_eq_of_lt ham] at hmoda
        omega
      omega
    have hbp : 0 < Sumsets.wRes S b := by
      have hpos : Sumsets.wRes S b ≠ 0 := by
        intro hz
        have hmodb := Sumsets.wRes_mod S b
        rw [hz, Nat.zero_mod, Nat.mod_eq_of_lt hbm] at hmodb
        omega
      omega
    exact hprim.2.2 (Sumsets.wRes S a) (Sumsets.wRes S b)
      (Sumsets.wRes_mem S a) (Sumsets.wRes_mem S b) hap hbp hwab
  · intro hno
    by_contra hprim
    -- `w_i` is not primitive, hence decomposes into two positive semigroup elements.
    have hwi_mem : Sumsets.wRes S i ∈ S := Sumsets.wRes_mem S i
    have hwi_pos : 0 < Sumsets.wRes S i := by
      have hne : Sumsets.wRes S i ≠ 0 := by
        intro hz
        have hmodi := Sumsets.wRes_mod S i
        rw [hz, Nat.zero_mod, Nat.mod_eq_of_lt him] at hmodi
        omega
      omega
    have hnotall : ¬ ∀ y z : ℕ, y ∈ S → z ∈ S → 0 < y → 0 < z →
        Sumsets.wRes S i ≠ y + z := by
      intro hall
      exact hprim ⟨hwi_mem, hwi_pos, hall⟩
    push_neg at hnotall
    rcases hnotall with ⟨y, z, hyS, hzS, hy0, hz0, heq⟩
    have hdecAp : Sumsets.IsDecompAp S i := ⟨y, z, hyS, hzS, hy0, hz0, heq⟩
    have hi0 : i ≠ 0 := by omega
    rcases (Sumsets.decomp_iff_sum_apery S hi0 him).1 hdecAp with
      ⟨a, b, ham, hbm, ha0, hb0, hwab⟩
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hmod : (a + b) % S.mult = i := by
      have hmodsum := Sumsets.mod_residue_of_wRes_eq S hwab
      simpa [Nat.mod_eq_of_lt him] using hmodsum
    have hEqsum : Sumsets.wRes S ((a + b) % S.mult) =
        Sumsets.wRes S a + Sumsets.wRes S b := by
      rw [hmod]; exact hwab
    have hℓ := (wRes_sum_eq_iff_level S ham hbm).1 hEqsum
    rw [hmod] at hℓ
    exact hno ⟨a, b, ha1, hb1, ham, hbm, hmod, hℓ⟩

/-- `ℓ_i` is the level index of `w_i`. -/
lemma wRes_inLevel_ell (S : NS) (i : ℕ) :
    S.inLevel (Sumsets.ell S i) (Sumsets.wRes S i) := by
  have hdiv := Nat.div_add_mod (Sumsets.wRes S i + S.rho) S.mult
  have hdiv' : (Sumsets.wRes S i + S.rho) / S.mult * S.mult +
      (Sumsets.wRes S i + S.rho) % S.mult = Sumsets.wRes S i + S.rho := by
    rw [Nat.mul_comm]; exact hdiv
  have hmodlt := Nat.mod_lt (Sumsets.wRes S i + S.rho) S.mult_pos
  have hm := S.mult_pos
  have hρ := S.rho_lt_mult
  unfold NS.inLevel Sumsets.ell
  constructor
  · have hle : (Sumsets.wRes S i + S.rho) / S.mult * S.mult ≤
        Sumsets.wRes S i + S.rho := by
      calc (Sumsets.wRes S i + S.rho) / S.mult * S.mult
          ≤ (Sumsets.wRes S i + S.rho) / S.mult * S.mult +
              (Sumsets.wRes S i + S.rho) % S.mult := Nat.le_add_right _ _
        _ = Sumsets.wRes S i + S.rho := hdiv'
    omega
  · have h1 : ((Sumsets.wRes S i + S.rho) / S.mult + 1) * S.mult =
        (Sumsets.wRes S i + S.rho) / S.mult * S.mult + S.mult := by ring
    omega


/-- A primitive element strictly larger than `m` is an Apéry element: if
`x-m ∈ S` and `x>m`, then `x = m + (x-m)` is a nontrivial decomposition. -/
lemma primitive_apery_of_gt_mult (S : NS) {x : ℕ} (hx : S.IsPrimitive x)
    (hgt : S.mult < x) : x ∈ S.apery := by
  rw [S.mem_apery]
  refine ⟨hx.1, Or.inr ?_⟩
  intro hsub
  have hpos : 0 < x - S.mult := by omega
  have hdecomp : x = S.mult + (x - S.mult) := (Nat.add_sub_cancel' (by omega)).symm
  exact hx.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos hdecomp

/-- A primitive element in a level `j ≥ 2` is an Apéry element. -/
lemma primitive_apery_of_level_ge_two (S : NS) {x j : ℕ} (hx : S.IsPrimitive x)
    (hlev : S.inLevel j x) (hj : 2 ≤ j) : x ∈ S.apery := by
  apply primitive_apery_of_gt_mult S hx
  have hlow := hlev.1
  have hρ := S.rho_lt_mult
  have hm := S.mult_pos
  have hj2m : 2 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj
  omega

/-- The exact level of an Apéry element determines its `Sumsets.ell` index. -/
lemma ell_eq_of_inLevel_wRes {S : NS} {i j : ℕ} (hj1 : 1 ≤ j)
    (hlev : S.inLevel j (Sumsets.wRes S i)) : Sumsets.ell S i = j := by
  have hρ := S.rho_lt_mult
  have hm := S.mult_pos
  unfold NS.inLevel at hlev
  have hlow : j * S.mult ≤ Sumsets.wRes S i + S.rho := by omega
  have hup : Sumsets.wRes S i + S.rho < (j + 1) * S.mult := by omega
  have hdiv : Sumsets.ell S i = (Sumsets.wRes S i + S.rho) / S.mult := rfl
  rw [hdiv]
  exact Nat.div_eq_of_lt_le hlow hup

/-- The level-`j` primitive count as a filter of residue indices, for
`j ≥ 2`. -/
theorem Plevel_eq_image_wRes_filter (S : NS) {j : ℕ} (hj : 2 ≤ j)
    (hjq : j ≤ S.q) :
    S.Plevel j =
      ((Finset.range S.mult).filter
        (fun i => Sumsets.ell S i = j ∧ S.IsPrimitive (Sumsets.wRes S i))).image
        (fun i => Sumsets.wRes S i) := by
  classical
  ext x
  constructor
  · intro hx
    have hxd := (S.mem_Plevel).1 hx
    have hxp : x ∈ S.primitives := hxd.2.2
    have hlev := hxd.2.1
    have hap : x ∈ S.apery := primitive_apery_of_level_ge_two S
      ((S.mem_primitives).1 hxp) hlev hj
    let i := x % S.mult
    have hi : i < S.mult := Nat.mod_lt x S.mult_pos
    have hxrep := S.eq_aperyRep_of_mem_apery hap
    have hw_eq : Sumsets.wRes S i = x := by
      unfold Sumsets.wRes
      have hfin : (⟨i % S.mult, Nat.mod_lt i S.mult_pos⟩ : Fin S.mult) =
          ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ := by
        apply Fin.ext
        change (x % S.mult) % S.mult = x % S.mult
        exact Nat.mod_mod _ _
      rw [hfin]
      exact hxrep.symm
    have hell_eq : Sumsets.ell S i = j := by
      apply ell_eq_of_inLevel_wRes (S := S) (j := j) (by omega)
      rwa [hw_eq]
    refine Finset.mem_image.mpr ⟨i, ?_, hw_eq⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hi, hell_eq, ?_⟩
    rw [hw_eq]
    exact (S.mem_primitives).1 hxp
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hℓ : Sumsets.ell S i = j := hi.2.1
    have hprim : S.IsPrimitive (Sumsets.wRes S i) := hi.2.2
    rw [S.mem_Plevel]
    refine ⟨Sumsets.wRes_mem S i, ?_, (S.mem_primitives).2 hprim⟩
    have hlev := wRes_inLevel_ell S i
    rwa [hℓ] at hlev

/-- `wRes` is injective on `[0,m)`. -/
lemma wRes_injOn (S : NS) : Set.InjOn (Sumsets.wRes S) (Set.Iio S.mult) := by
  intro a ha b hb hab
  have hmod := congrArg (fun n => n % S.mult) hab
  rw [Sumsets.wRes_mod S a, Sumsets.wRes_mod S b,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

/-- For `2 ≤ j ≤ q`, the profile entry `p_j` is the number of residue
indices `i` of level `j` for which `w_i` is primitive. -/
theorem p_eq_primitive_index_count (S : NS) {j : ℕ} (hj : 2 ≤ j)
    (hjq : j ≤ S.q) :
    S.p j =
      ((Finset.range S.mult).filter
        (fun i => Sumsets.ell S i = j ∧ S.IsPrimitive (Sumsets.wRes S i))).card := by
  classical
  unfold NS.p
  rw [Plevel_eq_image_wRes_filter S hj hjq]
  rw [Finset.card_image_of_injOn]
  intro a ha b hb hab
  have haF := Finset.mem_coe.mp ha
  have hbF := Finset.mem_coe.mp hb
  have ham : a < S.mult := Finset.mem_range.mp (Finset.mem_filter.mp haF).1
  have hbm : b < S.mult := Finset.mem_range.mp (Finset.mem_filter.mp hbF).1
  exact wRes_injOn S ham hbm hab

/-- The `Xlevel q` Apéry set is the image of the level-`q` residue indices. -/
lemma Xlevel_q_eq_image_filter (S : NS) :
    S.Xlevel S.q =
      ((Finset.range S.mult).filter (fun i => Sumsets.ell S i = S.q)).image
        (fun i => Sumsets.wRes S i) := by
  classical
  ext x
  constructor
  · intro hx
    have hxd := (S.mem_Xlevel).1 hx
    have hap : x ∈ S.apery := hxd.1
    have hlev : S.inLevel S.q x := hxd.2
    let i := x % S.mult
    have hi : i < S.mult := Nat.mod_lt x S.mult_pos
    have hxrep := S.eq_aperyRep_of_mem_apery hap
    have hw_eq : Sumsets.wRes S i = x := by
      unfold Sumsets.wRes
      have hfin : (⟨i % S.mult, Nat.mod_lt i S.mult_pos⟩ : Fin S.mult) =
          ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ := by
        apply Fin.ext
        change (x % S.mult) % S.mult = x % S.mult
        exact Nat.mod_mod _ _
      rw [hfin]
      exact hxrep.symm
    have hell : Sumsets.ell S i = S.q := by
      apply ell_eq_of_inLevel_wRes (S := S) (j := S.q)
        (by have := S.q_pos; omega)
      rwa [hw_eq]
    refine Finset.mem_image.mpr ⟨i, ?_, hw_eq⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hi, hell⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [S.mem_Xlevel]
    refine ⟨Sumsets.wRes_apery S i, ?_⟩
    have hlev := wRes_inLevel_ell S i
    rwa [hi.2] at hlev

/-- For `q ≥ 2`, `alpha_q` is the number of all level-`q` residue indices
minus `p_q`. -/
theorem alpha_q_eq_level_count_sub_pq (S : NS) (hq : 2 ≤ S.q) :
    S.alpha S.q =
      ((Finset.range S.mult).filter (fun i => Sumsets.ell S i = S.q)).card - S.p S.q := by
  classical
  -- `Plevel q` is the primitive part of `Xlevel q`
  have hP_eq : (S.Xlevel S.q).filter (fun x => x ∈ S.primitives) = S.Plevel S.q := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, hxp⟩
      have hxd := (S.mem_Xlevel).1 hxX
      rw [S.mem_Plevel]
      exact ⟨(S.mem_apery).1 hxd.1 |>.1, hxd.2, hxp⟩
    · intro hx
      have hxd := (S.mem_Plevel).1 hx
      have hxp : x ∈ S.primitives := hxd.2.2
      have hap : x ∈ S.apery := primitive_apery_of_level_ge_two S
        ((S.mem_primitives).1 hxp) hxd.2.1 (by omega)
      exact Finset.mem_filter.mpr ⟨(S.mem_Xlevel).2 ⟨hap, hxd.2.1⟩, hxp⟩
  have hXcard : (S.Xlevel S.q).card =
      ((Finset.range S.mult).filter (fun i => Sumsets.ell S i = S.q)).card := by
    rw [Xlevel_q_eq_image_filter S, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have haF := Finset.mem_coe.mp ha
    have hbF := Finset.mem_coe.mp hb
    have ham : a < S.mult := Finset.mem_range.mp (Finset.mem_filter.mp haF).1
    have hbm : b < S.mult := Finset.mem_range.mp (Finset.mem_filter.mp hbF).1
    exact wRes_injOn S ham hbm hab
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S.Xlevel S.q) (p := fun x => x ∈ S.primitives)
  rw [hP_eq] at hsplit
  have hpq : (S.Plevel S.q).card = S.p S.q := rfl
  rw [hpq, hXcard] at hsplit
  have hα : S.alpha S.q = ((S.Xlevel S.q).filter (fun x => x ∉ S.primitives)).card := by
    unfold NS.alpha NS.XqMinusP
    have hnot : ¬ S.q < S.q := lt_irrefl _
    simp [hnot]
  rw [hα]
  omega

/-- **Theorem `thm:carry`**: the exact level of a sum, the equivalence
`w_{i+j}=w_i+w_j` with equality in the carry inequality, the
primitive-decomposition criterion, and the profile identities.  The paper's
part (iii) needs `q ≥ 2`; for `q = 1` the assertion `p_1 = 1 + α_1` fails
(see `thm_carry_q1_counterexample`). -/
theorem thm_carry (S : NS) (hq : 2 ≤ S.q) :
    (∀ i j : ℕ, i < S.mult → j < S.mult →
      ((Sumsets.wRes S i + Sumsets.wRes S j + S.rho) / S.mult : ℤ) =
        (Sumsets.ell S i : ℤ) + (Sumsets.ell S j : ℤ) + Sumsets.kappaRes S i j ∧
      (Sumsets.ell S ((i + j) % S.mult) : ℤ) ≤
        (Sumsets.ell S i : ℤ) + (Sumsets.ell S j : ℤ) + Sumsets.kappaRes S i j ∧
      (Sumsets.wRes S ((i + j) % S.mult) = Sumsets.wRes S i + Sumsets.wRes S j ↔
        (Sumsets.ell S ((i + j) % S.mult) : ℤ) =
          (Sumsets.ell S i : ℤ) + (Sumsets.ell S j : ℤ) + Sumsets.kappaRes S i j)) ∧
    (∀ i : ℕ, 1 ≤ i → i < S.mult →
      (S.IsPrimitive (Sumsets.wRes S i) ↔
        ¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a < S.mult ∧ b < S.mult ∧
          (a + b) % S.mult = i ∧
          (Sumsets.ell S i : ℤ) =
            (Sumsets.ell S a : ℤ) + (Sumsets.ell S b : ℤ) + Sumsets.kappaRes S a b)) ∧
    S.p 1 = 1 + S.alpha 1 ∧
    (∀ j : ℕ, 2 ≤ j → j < S.q →
      S.p j = ((Finset.range S.mult).filter
        (fun i => Sumsets.ell S i = j ∧ S.IsPrimitive (Sumsets.wRes S i))).card) ∧
    S.p S.q = ((Finset.range S.mult).filter
        (fun i => Sumsets.ell S i = S.q ∧ S.IsPrimitive (Sumsets.wRes S i))).card ∧
    S.alpha S.q = ((Finset.range S.mult).filter
        (fun i => Sumsets.ell S i = S.q)).card - S.p S.q := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    have hlev := wRes_sum_level S hi hj
    have hineq := Sumsets.carrykunz_res_ineq S hi hj
    have hiff := wRes_sum_eq_iff_level S hi hj
    exact ⟨hlev, hineq, hiff⟩
  · intro i hi1 him
    exact wRes_primitive_iff_no_carry_decomp S hi1 him
  · simpa [Nat.add_comm] using GeneralProfileBands.p_one_eq_alpha_one_add_one S hq
  · intro j hj hjq
    exact p_eq_primitive_index_count S hj (by omega)
  · exact p_eq_primitive_index_count S hq (le_refl _)
  · exact alpha_q_eq_level_count_sub_pq S hq

/-- **Erratum witness for printed `thm:carry` (iii) at `q=1`**:
`S = ⟨2,3⟩` has `q=1`, `p_1=2`, `alpha_1=0`, so `p_1 ≠ 1+alpha_1`.
(The hypothesis `2 ≤ q` is missing from the printed statement of part (iii).) -/
theorem thm_carry_q1_counterexample :
    ∃ S : NS, S.q = 1 ∧ S.p 1 = 2 ∧ S.alpha 1 = 0 := by
  let gs : List ℕ := [2, 3]
  have hgs : ∀ g ∈ gs, 2 ≤ g := by
    intro g hg
    simp [gs] at hg
    omega
  have hmem : 2 ∈ gs := by simp [gs]
  let S := AperyCertificate.ofGenerators 2 (by norm_num) (by norm_num) gs hgs hmem
    2 (by norm_num) (by norm_num)
  have hcheck : AperyCertificate.checkApery 2 gs 2 [0, 3] [[], [3]] = true := by decide
  have htab : AperyCertificate.IsAperyTable S (fun r => [0, 3].getD r 0) :=
    AperyCertificate.checkApery_sound 2 (by norm_num) (by norm_num) gs hgs hmem 2
      (by norm_num) (by norm_num) [0, 3] [[], [3]] hcheck
  have hmS : S.mult = 2 :=
    AperyCertificate.mult_ofGenerators 2 (by norm_num) (by norm_num) gs hgs hmem 2
      (by norm_num) (by norm_num)
  have hcS : S.conductor = 2 := by
    rw [AperyCertificate.conductor_eq_table_sup htab, hmS]
    have hsup : (Finset.range 2).sup (fun r => [0, 3].getD r 0) = 3 := by decide
    rw [hsup]
  have hqS : S.q = 1 := by
    unfold NS.q
    rw [hcS, hmS]
  have hρS : S.rho = 0 := by
    unfold NS.rho
    rw [hqS, hmS, hcS]
  let w : ℕ → ℕ := fun r => [0, 3].getD r 0
  have hp1 : S.p 1 = 2 := by
    unfold NS.p
    rw [AperyCertificate.Plevel_card_eq_table htab 1]
    have hfilter : (Finset.Ico (1 * S.mult - S.rho) ((1 + 1) * S.mult - S.rho)).filter
        (fun x => 0 < x ∧ w (x % S.mult) ≤ x ∧
          ∀ y, 0 < y → y < x →
            ¬ (w (y % S.mult) ≤ y ∧ w ((x - y) % S.mult) ≤ x - y)) = {2, 3} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_Ico, hmS, hρS]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hx⟩
        have hx23 : x = 2 ∨ x = 3 := by omega
        simpa using hx23
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
          refine ⟨by norm_num, ?_, ?_⟩
          · simp [w, hmS]
          · intro y hy0 hy2
            have hy1 : y = 1 := by omega
            subst hy1
            simp [w, hmS]
        · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
          refine ⟨by norm_num, ?_, ?_⟩
          · simp [w, hmS]
          · intro y hy0 hy3 hcontr
            have hy : y = 1 ∨ y = 2 := by omega
            rcases hy with rfl | rfl <;> simp [w, hmS] at hcontr
    rw [hfilter]
    norm_num
  have hprim3 : w 1 ∈ S.primitives := by
    rw [S.mem_primitives]
    have hw1 : w 1 = 3 := by simp [w]
    have hm3 : (3 : ℕ) ∈ S := by
      rw [← hw1]
      exact (AperyCertificate.IsAperyTable.mem htab (r := 1) (by rw [hmS]; norm_num))
    refine ⟨hm3, ?_, ?_⟩
    · rw [hw1]; norm_num
    · intro y z hy hz hypos hzpos heq
      have hy2 : 2 ≤ y := by simpa [hmS] using S.mult_le hy hypos
      have hz2 : 2 ≤ z := by simpa [hmS] using S.mult_le hz hzpos
      omega
  have hα : S.alpha 1 = 0 := by
    have hfilter_empty : (Finset.range S.mult).filter
        (fun r => S.inLevel 1 (w r) ∧ w r ∉ S.primitives) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      rw [Finset.mem_filter, Finset.mem_range, hmS] at hr
      rcases hr with ⟨hr2, hin, hnot⟩
      have hr01 : r = 0 ∨ r = 1 := by omega
      rcases hr01 with rfl | rfl
      · simp [w, hmS, hρS, NS.inLevel] at hin
      · exact hnot hprim3
    rw [AperyCertificate.alpha_eq_table htab 1]
    have hlt : ¬ (1 < S.q) := by rw [hqS]; omega
    have heq : 1 = S.q := hqS.symm
    rw [if_neg hlt, if_pos heq, hfilter_empty, Finset.card_empty]
  exact ⟨S, hqS, hp1, hα⟩

end

end Paper18
end NumericalSemigroup

