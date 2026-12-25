import NumericalSemigroup.Basic
import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.Paper28SumsetsDefs
import NumericalSemigroup.Paper28CarryKunz

/-!
# Kneser's theorem and the level cut (`cor:kneserlevel`)

This file formalises the statement and the semigroup consequence of
`cor:kneserlevel` of Paper 28:

* `mu m a b` is the arithmetic-combinatorial extremal function
  `min_{h ∣ m} h (⌈a/h⌉ + ⌈b/h⌉ - 1)` capped at `m`;
* `KneserLowerZMod m` is the lower-bound half of Kneser's theorem in `ZMod m`
  (the half used in the paper);
* `KneserMinFormula m` is the full paper statement "the minimum of `|X+Y|`
  over nonempty `X,Y ⊆ G` of sizes `a,b` equals `μ(m,a,b)`";
* `cor_kneserlevel` derives `|L_{a+b+1}| ≥ μ(m, |L_a|, |L_b|)` from the
  carry-Kunz inclusion `L_a + L_b ⊆ L_{a+b+1}` (`carrykunz_Lcum_subset`) and
  the Kneser lower bound.

Kneser's theorem is a classical result not present in Mathlib (Mathlib has
only DeVos's Cauchy–Davenport-type bound `cauchy_davenport_minOrder_add`,
which is weaker for composite `m`).  Accordingly the Kneser step is isolated
as an explicit hypothesis `KneserLowerZMod` / `KneserBoundNat`; everything
else is proved here.  See `REPORT.md` for the audit and the exact gap.
-/

namespace NumericalSemigroup
namespace Sumsets

open scoped Pointwise

/-! ## The extremal function `μ(m,a,b)` -/

/-- The set of positive divisors of `m` (including `m` for `m > 0`). -/
def divFinset (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter (fun d => d ∣ m)

lemma mem_divFinset {m d : ℕ} :
    d ∈ divFinset m ↔ d < m + 1 ∧ d ∣ m := by
  unfold divFinset
  rw [Finset.mem_filter, Finset.mem_range]

lemma one_mem_divFinset {m : ℕ} (hm : 0 < m) : 1 ∈ divFinset m := by
  rw [mem_divFinset]
  exact ⟨Nat.succ_lt_succ hm, one_dvd m⟩

/-- The `h`-term in the Kneser formula. -/
def muTerm (m a b h : ℕ) : ℕ :=
  h * ((a + h - 1) / h + (b + h - 1) / h - 1)

/-- `μ(m,a,b) = min_{h ∣ m} h(⌈a/h⌉+⌈b/h⌉-1)`, capped at `m`. -/
noncomputable def mu (m a b : ℕ) : ℕ :=
  if hm : m = 0 then 0 else
    min m (((divFinset m).image (muTerm m a b)).min'
      ⟨muTerm m a b 1,
        Finset.mem_image.mpr ⟨1, one_mem_divFinset (Nat.pos_of_ne_zero hm), rfl⟩⟩)

lemma mu_le_m (m a b : ℕ) : mu m a b ≤ m := by
  unfold mu
  split_ifs with hm
  · subst hm; exact le_rfl
  · exact min_le_left _ _

lemma mu_le_muTerm {m a b h : ℕ} (hh : 0 < h) (hdvd : h ∣ m) :
    mu m a b ≤ muTerm m a b h := by
  unfold mu
  by_cases hm : m = 0
  · subst hm
    exact Nat.zero_le _
  · rw [dif_neg hm]
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hle : h ≤ m := Nat.le_of_dvd hmpos hdvd
    have hmem : muTerm m a b h ∈ (divFinset m).image (muTerm m a b) := by
      apply Finset.mem_image.mpr
      refine ⟨h, ?_, rfl⟩
      rw [mem_divFinset]
      exact ⟨by omega, hdvd⟩
    have hmin := Finset.min'_le _ _ hmem
    exact le_trans (min_le_right _ _) hmin

/-! ## Kneser hypotheses and the level cut -/

/-- The lower-bound half of Kneser's theorem in `Z/mZ`. -/
def KneserLowerZMod (m : ℕ) : Prop :=
  ∀ X Y : Finset (ZMod m), X.Nonempty → Y.Nonempty →
    mu m X.card Y.card ≤ (X + Y).card

/-- The full paper statement "the minimum of `|X+Y|` equals `μ(m,a,b)`". -/
def KneserMinFormula (m : ℕ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a ≤ m → 1 ≤ b → b ≤ m →
    (∀ X Y : Finset (ZMod m), X.Nonempty → Y.Nonempty →
      X.card = a → Y.card = b → mu m a b ≤ (X + Y).card) ∧
    (∃ X Y : Finset (ZMod m), X.Nonempty ∧ Y.Nonempty ∧
      X.card = a ∧ Y.card = b ∧ (X + Y).card = mu m a b)

/-- Kneser lower bound in the residue representation `{0,…,m-1}`. -/
def KneserBoundNat (m : ℕ) : Prop :=
  ∀ X Y : Finset ℕ, (∀ x ∈ X, x < m) → (∀ y ∈ Y, y < m) →
    X.Nonempty → Y.Nonempty →
    mu m X.card Y.card ≤ (sumsetMod m X Y).card

/-- **Corollary `cor:kneserlevel` (lower bound, `ZMod` form)**. -/
theorem cor_kneserlevel_lower (m : ℕ) (hK : KneserLowerZMod m)
    {a b : ℕ} {X Y : Finset (ZMod m)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (ha : X.card = a) (hb : Y.card = b) :
    mu m a b ≤ (X + Y).card := by
  rw [← ha, ← hb]
  exact hK X Y hX hY

/-- **Corollary `cor_kneserlevel` (minimum formula)**: the paper's statement
"the minimum of `|X+Y|` over nonempty `X,Y ⊆ G` with sizes `a,b` equals
`μ(m,a,b)`", with the classical Kneser input isolated as `KneserMinFormula`. -/
theorem cor_kneserlevel_min (m : ℕ) (hK : KneserMinFormula m)
    {a b : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    (∀ X Y : Finset (ZMod m), X.Nonempty → Y.Nonempty →
      X.card = a → Y.card = b → mu m a b ≤ (X + Y).card) ∧
    (∃ X Y : Finset (ZMod m), X.Nonempty ∧ Y.Nonempty ∧
      X.card = a ∧ Y.card = b ∧ (X + Y).card = mu m a b) :=
  hK a b ha1 ham hb1 hbm

/-- **Corollary `cor:kneserlevel` (semigroup form)**:
for every numerical semigroup `S` with `a + b + 1 ≤ q - 1`,
`|L_{a+b+1}| ≥ μ(m, |L_a|, |L_b|)`, assuming the Kneser lower bound
`KneserBoundNat S.mult`. -/
theorem cor_kneserlevel (S : NS) (hK : KneserBoundNat S.mult) (a b : ℕ)
    (hab : a + b + 1 ≤ S.q - 1) :
    mu S.mult (Lcum S a).card (Lcum S b).card ≤ (Lcum S (a + b + 1)).card := by
  have hXsub : ∀ x ∈ Lcum S a, x < S.mult := fun x hx => ((mem_Lcum S a x).mp hx).1
  have hYsub : ∀ y ∈ Lcum S b, y < S.mult := fun y hy => ((mem_Lcum S b y).mp hy).1
  have hXne : (Lcum S a).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_Lcum]
    exact ⟨S.mult_pos, by rw [ell_zero]; omega⟩
  have hYne : (Lcum S b).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_Lcum]
    exact ⟨S.mult_pos, by rw [ell_zero]; omega⟩
  have h1 := hK (Lcum S a) (Lcum S b) hXsub hYsub hXne hYne
  have h2 : (sumsetMod S.mult (Lcum S a) (Lcum S b)).card ≤
      (Lcum S (a + b + 1)).card :=
    Finset.card_le_card (carrykunz_Lcum_subset S a b hab)
  exact le_trans h1 h2

end Sumsets
end NumericalSemigroup
