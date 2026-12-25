import NumericalSemigroup.Basic
import NumericalSemigroup.Paper28Foundation
import NumericalSemigroup.Paper28Section2
import NumericalSemigroup.Paper28MatchingBound

/-!
# Paper 32, Section 7 (residue / Kunz part)

Deficits `d_i = b_i - k_i`, the residue doubling lemma (`lem:residue-doubling`),
the half-position involution lemma (`lem:half-position`) and the `q >= 26`
value-wall kill (`thm:q25-kill`).
-/

namespace NumericalSemigroup
namespace Paper32

open Paper28Section2 Paper28MatchingBound

noncomputable section

variable (S : NS)

/-- Upper bound `b_i = q` when `i ≤ m-1-ρ` and `q-1` otherwise. -/
def bCoord (r : Fin S.mult) : ℕ :=
  if r.1 ≤ S.mult - 1 - S.rho then S.q else S.q - 1

/-- The deficit `d_i = b_i - k_i`. -/
def deficit (r : Fin S.mult) : ℕ := bCoord S r - S.kunzCoord r

lemma levelOf_aperyRep (r : Fin S.mult) :
    levelOf S (S.aperyRep r) =
      S.kunzCoord r + (if r.1 ≤ S.mult - 1 - S.rho then 0 else 1) := by
  unfold levelOf
  have hm := S.mult_pos
  have hr : r.1 < S.mult := r.2
  have hquot : (r.1 + S.rho) / S.mult =
      (if r.1 ≤ S.mult - 1 - S.rho then (0 : ℕ) else 1) := by
    by_cases h : r.1 ≤ S.mult - 1 - S.rho
    · rw [if_pos h]
      exact Nat.div_eq_of_lt (by have := S.rho_lt_mult; omega)
    · rw [if_neg h]
      have hge : S.mult ≤ r.1 + S.rho := by
        have := S.rho_lt_mult; omega
      have hlt2 : r.1 + S.rho - S.mult < S.mult := by
        have := S.rho_lt_mult; omega
      have hsplit : r.1 + S.rho = (r.1 + S.rho - S.mult) + S.mult * 1 := by omega
      rw [hsplit, Nat.add_mul_div_left _ _ hm]
      have hzero : (r.1 + S.rho - S.mult) / S.mult = 0 :=
        Nat.div_eq_of_lt hlt2
      rw [hzero, zero_add]
  have hrep := S.aperyRep_eq_residue_add_mul_kunz r
  have h1 : S.aperyRep r + S.rho =
      (r.1 + S.rho) + S.mult * S.kunzCoord r := by
    rw [hrep]; ring
  rw [h1, Nat.add_mul_div_left _ _ hm, Nat.add_comm, hquot]

lemma levelOf_aperyRep_le_q (r : Fin S.mult) :
    levelOf S (S.aperyRep r) ≤ S.q := by
  have hap : S.aperyRep r ∈ S.apery := (S.mem_apery).mpr (S.aperyRep_apery r)
  obtain ⟨j, hj, hlev⟩ := Paper28Section2.exists_level_of_apery (S := S) hap
  have hjeq : levelOf S (S.aperyRep r) = j :=
    Paper28Section2.levelOf_eq_of_inLevel S hlev
  omega

lemma kunzCoord_le_q (r : Fin S.mult) : S.kunzCoord r ≤ S.q := by
  have h := levelOf_aperyRep_le_q S r
  rw [levelOf_aperyRep] at h
  split_ifs at h <;> omega

lemma kunzCoord_le_bCoord (r : Fin S.mult) : S.kunzCoord r ≤ bCoord S r := by
  have h := levelOf_aperyRep_le_q S r
  rw [levelOf_aperyRep] at h
  unfold bCoord
  split_ifs at h ⊢ <;> omega

lemma deficit_eq_depth (r : Fin S.mult) :
    deficit S r = S.q - levelOf S (S.aperyRep r) := by
  have hle := kunzCoord_le_bCoord S r
  unfold deficit
  rw [levelOf_aperyRep]
  unfold bCoord at hle ⊢
  by_cases h : r.1 ≤ S.mult - 1 - S.rho
  · simp [h]
  · simp [h] at hle ⊢
    omega

/-- Kunz inequality for the doubled residue `2i`. -/
lemma kunzCoord_double_le (i : Fin S.mult) (hne : (2 * i.1) % S.mult ≠ 0) :
    S.kunzCoord ⟨(2 * i.1) % S.mult, Nat.mod_lt _ S.mult_pos⟩ ≤
      2 * S.kunzCoord i + 1 := by
  have hm := S.mult_pos
  have hi := i.2
  have h2i : 2 * i.1 = i.1 + i.1 := by omega
  by_cases hlt : 2 * i.1 < S.mult
  · have hlt' : i.1 + i.1 < S.mult := by omega
    have hmod : (2 * i.1) % S.mult = i.1 + i.1 := by
      rw [h2i]; exact Nat.mod_eq_of_lt hlt'
    have hineq := S.kunz_ineq_add_lt (a := i.1) (b := i.1) hi hi hlt'
    have hfin : (⟨(2 * i.1) % S.mult, Nat.mod_lt _ hm⟩ : Fin S.mult) =
        ⟨i.1 + i.1, hlt'⟩ := Fin.ext hmod
    rw [hfin]
    have hineq' : S.kunzCoord (⟨i.1 + i.1, hlt'⟩ : Fin S.mult) ≤
        S.kunzCoord i + S.kunzCoord i := by simpa using hineq
    have hle : S.kunzCoord i + S.kunzCoord i ≤ 2 * S.kunzCoord i + 1 := by omega
    exact le_trans hineq' hle
  · have hgt : S.mult < i.1 + i.1 := by
      have hge : S.mult ≤ i.1 + i.1 := by omega
      have hne' : S.mult ≠ i.1 + i.1 := by
        intro heq
        have h2eq : 2 * i.1 = S.mult := by omega
        exact hne (Nat.mod_eq_zero_of_dvd ⟨1, by rw [Nat.mul_one, h2eq]⟩)
      omega
    have hineq := S.kunz_ineq_add_gt (a := i.1) (b := i.1) hi hi hgt
    dsimp only at hineq
    have hmod : (2 * i.1) % S.mult = i.1 + i.1 - S.mult := by
      rw [h2i, Nat.mod_eq_sub_mod (Nat.le_of_lt hgt), Nat.mod_eq_of_lt (by omega)]
    have hfin : (⟨(2 * i.1) % S.mult, Nat.mod_lt _ hm⟩ : Fin S.mult) =
        ⟨i.1 + i.1 - S.mult, by omega⟩ := Fin.ext hmod
    rw [hfin]
    have hineq' : S.kunzCoord (⟨i.1 + i.1 - S.mult, by omega⟩ : Fin S.mult) ≤
        S.kunzCoord i + S.kunzCoord i + 1 := by simpa using hineq
    have hle : S.kunzCoord i + S.kunzCoord i + 1 ≤ 2 * S.kunzCoord i + 1 := by omega
    exact le_trans hineq' hle

/-- Paper 32, Lemma `lem:residue-doubling`. -/
theorem lem_residue_doubling (hq : 26 ≤ S.q) (i : Fin S.mult)
    (hi0 : i.1 ≠ 0)
    (hdi : deficit S i = S.q - 2)
    (hother : ∀ j : Fin S.mult, j.1 ≠ 0 → j ≠ i → 0 < deficit S j →
      deficit S j ≤ 3) :
    (2 * i.1) % S.mult = 0 := by
  by_contra hne
  let r : Fin S.mult := ⟨(2 * i.1) % S.mult, Nat.mod_lt _ S.mult_pos⟩
  have hr0 : r.1 ≠ 0 := hne
  have hr_ne_i : r ≠ i := by
    intro h
    have hrval : r.1 = i.1 := congrArg Fin.val h
    have hdec := Nat.div_add_mod (2 * i.1) S.mult
    have hmod : (2 * i.1) % S.mult = i.1 := hrval
    rw [hmod] at hdec
    have h2i : 2 * i.1 = i.1 + i.1 := by omega
    rw [h2i] at hdec
    have hprod : S.mult * ((i.1 + i.1) / S.mult) = i.1 := Nat.add_right_cancel hdec
    rcases Nat.eq_zero_or_pos ((i.1 + i.1) / S.mult) with hq0 | hqpos
    · rw [hq0, Nat.mul_zero] at hprod
      exact hi0 hprod.symm
    · have hmle : S.mult ≤ S.mult * ((i.1 + i.1) / S.mult) := by
        calc S.mult = S.mult * 1 := by rw [Nat.mul_one]
          _ ≤ S.mult * ((i.1 + i.1) / S.mult) := Nat.mul_le_mul_left S.mult hqpos
      rw [hprod] at hmle
      exact (Nat.not_le.mpr i.2) hmle
  have hkr : S.kunzCoord r ≤ 5 := by
    have h1 := kunzCoord_double_le S i hne
    have hle := kunzCoord_le_bCoord S i
    unfold deficit at hdi
    have hb : bCoord S i = S.q ∨ bCoord S i = S.q - 1 := by
      unfold bCoord; split_ifs <;> omega
    have hk12 : S.kunzCoord i = 1 ∨ S.kunzCoord i = 2 := by
      rcases hb with hb | hb
      · right; omega
      · left; omega
    have hfin : (⟨(2 * i.1) % S.mult, Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) = r := rfl
    rw [hfin] at h1
    rcases hk12 with hk | hk <;> rw [hk] at h1 <;> omega
  have hdr : S.q - 6 ≤ deficit S r := by
    have hle := kunzCoord_le_bCoord S r
    have hb : bCoord S r = S.q ∨ bCoord S r = S.q - 1 := by
      unfold bCoord; split_ifs <;> omega
    unfold deficit
    rcases hb with hb | hb <;> omega
  have hdpos : 0 < deficit S r := by omega
  have hsmall := hother r hr0 hr_ne_i hdpos
  omega

end

end Paper32
end NumericalSemigroup
