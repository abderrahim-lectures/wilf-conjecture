import NumericalSemigroup.Q7SmallLists
import NumericalSemigroup.Q7SmallCore

/-!
# Alignment between the q=7 small-n semantic model and the finite checker

We relate the semantic `Q7Small` model (cells, type lists, pairs, strata)
to the raw computable definitions in `NumericalSemigroup.Q7SmallCore`.
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

/-- Map a checker cell to the semantic model cell. -/
def toModelCell (c : GeneralProfilesQ7Small.Cell) : GeneralProfilesD7.Q7Small.Cell :=
  { isOpen := c.isOpen, ln := c.ln, ld := c.ld, rn := c.mn, rd := c.md,
    en := c.en, ed := c.ed }

/-- The checker-cell index of the `j`-th semantic cell. -/
def coreIdxOfModel (j : Nat) : Nat :=
  if j % 2 = 0 then 12 + j / 2 else j / 2

/-- The semantic cell corresponding to checker-cell index `i`. -/
def coreToModelCell (i : Nat) : GeneralProfilesD7.Q7Small.Cell := toModelCell (GeneralProfilesQ7Small.cellAt i)

lemma model_cells_eq :
    GeneralProfilesD7.Q7Small.cells =
      (List.range 24).map (fun j => coreToModelCell (coreIdxOfModel j)) := by
  decide

lemma core_idx_lt (j : Nat) (hj : j < 24) : coreIdxOfModel j < 24 := by
  unfold coreIdxOfModel
  split_ifs <;> omega

lemma mem_cells_iff_exists_core (c : Cell) :
    c ∈ GeneralProfilesD7.Q7Small.cells ↔ ∃ i < 24, coreToModelCell i = c := by
  rw [model_cells_eq, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact ⟨coreIdxOfModel j, core_idx_lt j hj, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    -- find j with coreIdxOfModel j = i among range 24
    have : ∃ j ∈ List.range 24, coreIdxOfModel j = i := by
      interval_cases i <;> decide
    rcases this with ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

lemma coreToModelCell_injective {i j : Nat} (hi : i < 24) (hj : j < 24)
    (h : coreToModelCell i = coreToModelCell j) : i = j := by
  -- 24 cells have distinct mapped values
  have hcheck : (List.range 24).all (fun a =>
      (List.range 24).all (fun b =>
        if a == b then true else !(decide (coreToModelCell a = coreToModelCell b)))) = true := by
    decide
  simp only [List.all_eq_true, List.mem_range] at hcheck
  by_contra hne
  have hb := hcheck i hi j hj
  simp [hne, h] at hb

/-! ## Small binomial computations -/

lemma binom_eq_choose (n k : Nat) (hn : n ≤ 21) (hk : k ≤ n) :
    GeneralProfilesQ7Small.binom n k = Nat.choose n k := by
  interval_cases n <;> interval_cases k <;> rfl

lemma capFactor_eq_choose (b c : Nat) (hb : b ≤ 5) (hc : c ≤ 7) :
    GeneralProfilesQ7Small.capFactor b c = Nat.choose (b + c - 1) c := by
  unfold GeneralProfilesQ7Small.capFactor
  match c with
  | 0 => simp
  | c'+1 =>
      match b with
      | 0 => simp
      | b'+1 =>
          simp only
          have h := binom_eq_choose (b' + c' + 1) (c' + 1) (by omega) (by omega)
          rw [h]
          congr 1
          omega

/-! ## Checker cell precomputations agree with the semantic formulas -/

lemma core_ceilMult_spec :
    ∀ i < 24, ∀ k, 1 ≤ k → k ≤ 6 →
      GeneralProfilesQ7Small.ceilMult (GeneralProfilesQ7Small.cellAt i) k =
        ceilPos
          (k * (GeneralProfilesQ7Small.cellAt i).mn)
          (GeneralProfilesQ7Small.cellAt i).md := by
  intro i hi k hk1 hk6
  interval_cases i <;> interval_cases k <;> rfl

lemma core_tmaxOff_spec :
    ∀ i < 24, ∀ r, 2 ≤ r → r ≤ 7 →
      GeneralProfilesQ7Small.tmaxOff (GeneralProfilesQ7Small.cellAt i) r + 1 =
        ceilPos
          (r * (GeneralProfilesQ7Small.cellAt i).ld -
            (r - 1) * (GeneralProfilesQ7Small.cellAt i).ln)
          (GeneralProfilesQ7Small.cellAt i).ld := by
  intro i hi r hr2 hr7
  interval_cases i <;> interval_cases r <;> rfl

lemma floorMul_neg_eq (num den k : Nat) (hk : 0 < k) :
    floorMul num den (-(k : Int)) = - (Int.ofNat (ceilPos (k * num) den)) := by
  unfold floorMul ceilPos
  have hkpos : (0 : Int) < (k : Int) := by exact_mod_cast hk
  have hneg : ¬ (-(k : Int) ≥ 0) := by omega
  rw [if_neg hneg]
  congr 1
  simp only [Int.neg_neg]
  congr 1

lemma floorMul_lam_zero (c : Cell) (hln : c.ln < c.ld) :
    floorMul c.ln c.ld 1 = 0 := by
  unfold floorMul
  simp only [ge_iff_le, Int.reduceLE, if_true]
  norm_num [Nat.div_eq_of_lt hln]

lemma cell_ld_pos_model (i : Nat) (hi : i < 24) :
    0 < (GeneralProfilesQ7Small.cellAt i).ld := by
  interval_cases i <;> decide

lemma cell_md_pos_model (i : Nat) (hi : i < 24) :
    0 < (GeneralProfilesQ7Small.cellAt i).md := by
  interval_cases i <;> decide

lemma cell_ln_lt_ld_model (i : Nat) (hi : i < 24) :
    (GeneralProfilesQ7Small.cellAt i).ln < (GeneralProfilesQ7Small.cellAt i).ld := by
  interval_cases i <;> decide

end

end Q7Small
end GeneralProfilesD7
