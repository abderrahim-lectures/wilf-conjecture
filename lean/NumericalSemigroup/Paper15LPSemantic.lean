import NumericalSemigroup.Paper15LP
import NumericalSemigroup.Paper11LPCore

/-! # Realized multiset bridge for the Paper 15 LP windows -/

open scoped BigOperators
open Finset

namespace NumericalSemigroup.Paper15.LP

open NumericalSemigroup
open NumericalSemigroup.Paper12.TypeWindow
open NumericalSemigroup.Paper11.LP.Core

noncomputable section

/-- Left primitives other than the multiplicity. -/
abbrev Bset (S : NS) := Paper11.LP.Core.Bset S

/-- Sum of the offsets `a-levelOf(a)m` over a primitive multiset. -/
def shiftedOffsets (S : NS) (m : Multiset ℕ) : ℤ :=
  (m.map (fun a : ℕ => (a : ℤ) -
    (Paper28Section2.levelOf S a : ℤ) * (S.mult : ℤ))).sum

/-- A left primitive other than `m` is Apéry in its own positive level `<q`. -/
theorem mem_Xlevel_levelOf_of_mem_Bset {S : NS} {a : ℕ} (ha : a ∈ Bset S) :
    a ∈ S.Xlevel (Paper28Section2.levelOf S a) ∧
    1 ≤ Paper28Section2.levelOf S a ∧
    Paper28Section2.levelOf S a ≤ S.q - 1 := by
  have ha' := Paper11.LP.Core.mem_Bset.mp ha
  have haP := (S.mem_Pleft).mp ha'.1
  have hprim := (S.mem_primitives).mp haP.1
  have hap := Paper9.primitive_mem_apery_of_ne_mult haP.1 ha'.2
  have hpos := Paper9.levelOf_pos_of_pos hap hprim.2.1
  have hlt := Paper9.levelOf_lt_q_of_apery_lt_conductor hap haP.2
  refine ⟨(S.mem_Xlevel).mpr ⟨hap,
    (Paper28Section2.inLevel_iff_levelOf S _ a).mpr rfl⟩, hpos, by omega⟩

/-- Sharp offset bounds for one summand. -/
theorem single_offset_bounds {S : NS} {a : ℕ} (ha : a ∈ Bset S) :
    (if Paper28Section2.levelOf S a = 1 then
      1 ≤ (a : ℤ) - (Paper28Section2.levelOf S a : ℤ) * (S.mult : ℤ)
    else
      -(S.rho : ℤ) ≤ (a : ℤ) - (Paper28Section2.levelOf S a : ℤ) * (S.mult : ℤ)) ∧
    (a : ℤ) - (Paper28Section2.levelOf S a : ℤ) * (S.mult : ℤ) ≤ rStar S - 1 := by
  obtain ⟨hx, hj1, hjq⟩ := mem_Xlevel_levelOf_of_mem_Bset ha
  have h := lem_sharpwindow S hj1 hjq hx
  have hup := h.2.2.2
  have hoff : levelOffset S (Paper28Section2.levelOf S a) a =
      (a : ℤ) - (Paper28Section2.levelOf S a : ℤ) * (S.mult : ℤ) := rfl
  rw [hoff] at h hup
  refine ⟨?_, hup.2⟩
  split_ifs with ha1
  · exact h.2.1 ha1
  · exact hup.1

/-- Sum of the sharp lower bounds over a multiset. -/
theorem shiftedOffsets_lower (S : NS) (m : Multiset ℕ)
    (hm : ∀ a ∈ m, a ∈ Bset S) :
    (Paper11.levelOneCount S m : ℤ) -
        (S.rho : ℤ) * ((m.card : ℤ) - (Paper11.levelOneCount S m : ℤ)) ≤
      shiftedOffsets S m := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp [shiftedOffsets, Paper11.levelOneCount]
  | cons a s ih =>
      have ha := single_offset_bounds (hm a (by simp))
      have hs : ∀ b ∈ s, b ∈ Bset S := fun b hb => hm b (by simp [hb])
      have hi := ih hs
      by_cases ha1 : Paper28Section2.levelOf S a = 1
      · have haoff : (1 : ℤ) ≤ (a : ℤ) -
            (Paper28Section2.levelOf S a : ℤ) * (S.mult : ℤ) := by
          simpa [ha1] using ha.1
        simp only [shiftedOffsets, Multiset.map_cons, Multiset.sum_cons,
          Multiset.card_cons, Paper11.levelOneCount, Multiset.countP_cons,
          ha1, if_true, Nat.cast_add, Nat.cast_one] at hi ⊢
        nlinarith
      · have haoff : -(S.rho : ℤ) ≤ (a : ℤ) -
            (Paper28Section2.levelOf S a : ℤ) * (S.mult : ℤ) := by
          simpa [ha1] using ha.1
        simp only [shiftedOffsets, Multiset.map_cons, Multiset.sum_cons,
          Multiset.card_cons, Paper11.levelOneCount, Multiset.countP_cons,
          ha1, if_false, Nat.cast_add, Nat.cast_one, add_zero] at hi ⊢
        nlinarith

/-- Sum of the sharp upper bounds over a multiset. -/
theorem shiftedOffsets_upper (S : NS) (m : Multiset ℕ)
    (hm : ∀ a ∈ m, a ∈ Bset S) :
    shiftedOffsets S m ≤ (m.card : ℤ) * (rStar S - 1) := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp [shiftedOffsets]
  | cons a s ih =>
      have ha := (single_offset_bounds (hm a (by simp))).2
      have hs : ∀ b ∈ s, b ∈ Bset S := fun b hb => hm b (by simp [hb])
      have hi := ih hs
      simp only [shiftedOffsets, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.cast_add, Nat.cast_one] at hi ⊢
      nlinarith

/-- Identify the level from the exact offset sum. -/
theorem level_eq_add_ediv (S : NS) (x j : ℕ) (I T : ℤ)
    (hj : Paper28Section2.levelOf S x = j)
    (hx : (x : ℤ) = I * (S.mult : ℤ) + T) :
    (j : ℤ) = I + (T + (S.rho : ℤ)) / (S.mult : ℤ) := by
  have hm : (S.mult : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.mult_pos)
  have hjnat : j = (x + S.rho) / S.mult := hj.symm
  have hjZ : (j : ℤ) = ((x + S.rho : ℕ) : ℤ) / (S.mult : ℤ) := by
    rw [hjnat, Int.natCast_ediv]
  have hxnum : ((x + S.rho : ℕ) : ℤ) = (T + (S.rho : ℤ)) + (S.mult : ℤ) * I := by
    calc
      ((x + S.rho : ℕ) : ℤ) = (x : ℤ) + (S.rho : ℤ) := by push_cast; rfl
      _ = I * (S.mult : ℤ) + T + (S.rho : ℤ) := by rw [hx]
      _ = (T + (S.rho : ℤ)) + (S.mult : ℤ) * I := by ring
  rw [hjZ, hxnum, Int.add_mul_ediv_left (T + (S.rho : ℤ)) I hm]
  ring

/-- The exact offset sum of a realized representation. -/
theorem shiftedOffsets_eq (S : NS) (m : Multiset ℕ) (x : ℕ) (I : ℤ)
    (hmsum : m.sum = x) (hI : I = Paper11.levelSum S m) :
    (x : ℤ) = I * (S.mult : ℤ) + shiftedOffsets S m := by
  have hAshift := Paper9.sum_shift_decomp m
    (fun p => (Paper28Section2.levelOf S p : ℤ)) (S.mult : ℤ)
  have hpCast := Paper9.sum_map_natCast m
  have hmsumZ : (m.sum : ℤ) = (x : ℤ) := by exact_mod_cast hmsum
  have hzero : shiftedOffsets S m =
      (m.map (fun p : ℕ => (p : ℤ))).sum - I * (S.mult : ℤ) := by
    simpa [shiftedOffsets, hI, Paper11.levelSum] using hAshift
  rw [hpCast, hmsumZ] at hzero
  linarith

/-- The coarse window of an actual representation, in the exact type-vector
coordinates of Paper 15. -/
theorem realized_coarseWindow (S : NS) (τ : TypeVec S.q) {j x : ℕ}
    (m : Multiset ℕ) (hx : x ∈ S.Xlevel j) (hjq : j ≤ S.q)
    (hm : ∀ a ∈ m, a ∈ Bset S) (hmcard : 2 ≤ m.card) (hmsum : m.sum = x)
    (hR : tauR τ = m.card)
    (hS : (tauS τ : ℤ) = Paper11.levelSum S m)
    (hN : tauN1 τ = Paper11.levelOneCount S m) :
    levelOK S.q τ j := by
  have hw := Paper11.window_multiset_refined hjq hx
    (fun a ha => (Paper11.LP.Core.mem_Bset.mp (hm a ha))) hmcard hmsum
  simpa only [Paper12.TypeWindow.levelOK, Paper12.TypeWindow.lo,
    Paper12.TypeWindow.hi, Paper12.TypeWindow.tauC1, hR, hS, hN] using hw

/-- The sharp offset bounds of an actual type realization. -/
theorem realized_offset_bounds (S : NS) (τ : TypeVec S.q) (m : Multiset ℕ)
    (hm : ∀ a ∈ m, a ∈ Bset S)
    (hR : tauR τ = m.card)
    (hN : tauN1 τ = Paper11.levelOneCount S m) :
    offsetMin S τ ≤ shiftedOffsets S m ∧ shiftedOffsets S m ≤ offsetMax S τ := by
  constructor
  · simpa only [offsetMin, hR, hN] using shiftedOffsets_lower S m hm
  · simpa only [offsetMax, hR] using shiftedOffsets_upper S m hm

/-- `lem:sharpwindowtype` for an actual representation of an Apéry element. -/
theorem lem_sharpwindowtype (S : NS) (τ : TypeVec S.q) {j x : ℕ}
    (m : Multiset ℕ) (hx : x ∈ S.Xlevel j) (hjq : j ≤ S.q)
    (hm : ∀ a ∈ m, a ∈ Bset S) (hmcard : 2 ≤ m.card) (hmsum : m.sum = x)
    (hR : tauR τ = m.card)
    (hS : (tauS τ : ℤ) = Paper11.levelSum S m)
    (hN : tauN1 τ = Paper11.levelOneCount S m) :
    sharpLevelOK S τ j := by
  have hc := realized_coarseWindow S τ m hx hjq hm hmcard hmsum hR hS hN
  obtain ⟨hTlo, hThi⟩ := realized_offset_bounds S τ m hm hR hN
  have hj : Paper28Section2.levelOf S x = j :=
    Paper28Section2.levelOf_eq_of_inLevel S ((S.mem_Xlevel).mp hx).2
  have hxoff := shiftedOffsets_eq S m x (tauS τ : ℤ) hmsum hS
  have hlevel := level_eq_add_ediv S x j (tauS τ : ℤ) (shiftedOffsets S m) hj hxoff
  exact lem_sharpwindowtype_of_offsets S τ (shiftedOffsets S m) j hTlo hThi hlevel
    hc.1 (le_trans hc.2 (min_le_left _ _))

/-- The realized fibre of a type at level `j`.  We use the full semantic
representation conditions, so both window theorems apply to every member. -/
def RealizedFibre (S : NS) (τ : TypeVec S.q) (j : ℕ) : Finset ℕ := by
  classical
  exact (S.Xlevel j).filter (fun x => ∃ m : Multiset ℕ,
    2 ≤ m.card ∧ m.sum = x ∧ (∀ a ∈ m, a ∈ Bset S) ∧
    tauR τ = m.card ∧ (tauS τ : ℤ) = Paper11.levelSum S m ∧
    tauN1 τ = Paper11.levelOneCount S m)

/-- Membership in a realized fibre, in expanded form. -/
theorem mem_RealizedFibre {S : NS} {τ : TypeVec S.q} {j x : ℕ} :
    x ∈ RealizedFibre S τ j ↔ x ∈ S.Xlevel j ∧ ∃ m : Multiset ℕ,
      2 ≤ m.card ∧ m.sum = x ∧ (∀ a ∈ m, a ∈ Bset S) ∧
      tauR τ = m.card ∧ (tauS τ : ℤ) = Paper11.levelSum S m ∧
      tauN1 τ = Paper11.levelOneCount S m := by
  classical
  simp [RealizedFibre]

/-- Canonical choice of a representation of a realized-fibre element. -/
def fibreRep (S : NS) (τ : TypeVec S.q) (j x : ℕ) : Multiset ℕ :=
  if hx : x ∈ RealizedFibre S τ j then
    Classical.choose ((mem_RealizedFibre.mp hx).2)
  else 0

/-- Specification of `fibreRep`. -/
theorem fibreRep_spec {S : NS} {τ : TypeVec S.q} {j x : ℕ}
    (hx : x ∈ RealizedFibre S τ j) :
    2 ≤ (fibreRep S τ j x).card ∧ (fibreRep S τ j x).sum = x ∧
    (∀ a ∈ fibreRep S τ j x, a ∈ Bset S) ∧
    tauR τ = (fibreRep S τ j x).card ∧
    (tauS τ : ℤ) = Paper11.levelSum S (fibreRep S τ j x) ∧
    tauN1 τ = Paper11.levelOneCount S (fibreRep S τ j x) := by
  unfold fibreRep
  rw [dif_pos hx]
  exact Classical.choose_spec ((mem_RealizedFibre.mp hx).2)

/-- Offset sum of a fibre element, independent of the chosen representation. -/
def fibreOffset (S : NS) (τ : TypeVec S.q) (x : ℕ) : ℤ :=
  (x : ℤ) - (tauS τ : ℤ) * (S.mult : ℤ)

/-- The canonical representation computes `fibreOffset`. -/
theorem shiftedOffsets_fibreRep {S : NS} {τ : TypeVec S.q} {j x : ℕ}
    (hx : x ∈ RealizedFibre S τ j) :
    shiftedOffsets S (fibreRep S τ j x) = fibreOffset S τ x := by
  obtain ⟨-, hsum, -, -, hS, -⟩ := fibreRep_spec hx
  have h := shiftedOffsets_eq S (fibreRep S τ j x) x (tauS τ : ℤ) hsum hS
  unfold fibreOffset
  linarith

/-- Every fibre offset lies in the finite offset set of `lem:offsetwidth`. -/
theorem fibreOffset_mem_offsetSet {S : NS} {τ : TypeVec S.q} {j x : ℕ}
    (hx : x ∈ RealizedFibre S τ j) : fibreOffset S τ x ∈ offsetSet S τ j := by
  obtain ⟨hcard, hsum, hm, hR, hS, hN⟩ := fibreRep_spec hx
  have hrep := shiftedOffsets_fibreRep hx
  obtain ⟨hlo, hhi⟩ := realized_offset_bounds S τ (fibreRep S τ j x) hm hR hN
  rw [hrep] at hlo hhi
  have hxX := (mem_RealizedFibre.mp hx).1
  have hlev := ((S.mem_Xlevel).mp hxX).2
  have hnatlo : j * S.mult ≤ x + S.rho := Nat.sub_le_iff_le_add.mp hlev.1
  have hnathi : x + S.rho < (j + 1) * S.mult := (Nat.lt_sub_iff_add_lt).mp hlev.2
  have hloZ : (j : ℤ) * (S.mult : ℤ) ≤ (x : ℤ) + (S.rho : ℤ) := by
    exact_mod_cast hnatlo
  have hhiZ : (x : ℤ) + (S.rho : ℤ) < ((j : ℤ) + 1) * (S.mult : ℤ) := by
    exact_mod_cast hnathi
  rw [mem_offsetSet]
  refine ⟨hlo, hhi, ?_, ?_⟩ <;> unfold fibreOffset <;> push_cast at hloZ hhiZ ⊢ <;> linarith

/-- `lem:offsetwidth` for the realized fibre, with its independent type
capacity estimate as an explicit combinatorial input. -/
theorem lem_offsetwidth (S : NS) (p : Profile S.q) (τ : TypeVec S.q) (j : ℕ)
    (hcap : (RealizedFibre S τ j).card ≤ cap p τ) :
    (RealizedFibre S τ j).card ≤ min (cap p τ) (offsetWidth S τ j) := by
  apply lem_offsetwidth_of_injective S p τ j (RealizedFibre S τ j) (fibreOffset S τ)
    (fun _ hx => fibreOffset_mem_offsetSet hx) ?_ hcap
  intro x hx y hy hxy
  apply Nat.cast_injective (R := ℤ)
  unfold fibreOffset at hxy
  linarith

end

end NumericalSemigroup.Paper15.LP
