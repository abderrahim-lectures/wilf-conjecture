import NumericalSemigroup.Paper15Frontier
import NumericalSemigroup.Paper15FrontierCapacity
import NumericalSemigroup.N2General

/-!
# Paper 15: admissibility of local minimal-depth counterexamples

The paper calls `S` minimal-depth when `W(S) < 0 ≤ W(T)`.  This module
proves the arithmetic search conditions at depths four through seven without
strengthening that hypothesis to global minimality among all counterexamples.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15
namespace Frontier

noncomputable section

/-- The local hypothesis directly gives a nonnegative conductor truncation. -/
lemma trunc_W_nonneg (S : NS) (hq : 4 ≤ S.q)
    (hmin : IsMinimalCounterexample S) :
    0 ≤ (GeneralTruncation.truncNS S hq).W := by
  have h := hmin.2.choose_spec
  exact h

/-- Top-heaviness follows from the local truncation hypothesis alone. -/
lemma alpha_top_pos (S : NS) (hq : 4 ≤ S.q)
    (hmin : IsMinimalCounterexample S) : 1 ≤ S.alpha S.q := by
  by_contra hnot
  have ha : S.alpha S.q = 0 := by omega
  have hnonneg := Paper7.W_nonneg_of_trunc_of_alpha_top_zero S hq ha
    (trunc_W_nonneg S hq hmin) (Paper7.truncNS_W_sub S hq)
  exact (not_le_of_gt hmin.1) hnonneg

lemma nTrunc_eq_trunc_card (S : NS) (hq : 4 ≤ S.q) :
    nTrunc S = (GeneralTruncation.truncNS S hq).Pleft.card := by
  unfold nTrunc nLeft
  rw [Paper7.truncNS_Pleft_card S hq]

lemma nTrunc_pos (S : NS) (hq : 4 ≤ S.q) : 0 < nTrunc S := by
  rw [nTrunc_eq_trunc_card S hq]
  let T := GeneralTruncation.truncNS S hq
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  exact Paper7.one_le_Pleft_card T (by omega)

lemma delta_eq_zero_of_nTrunc_eq_one (S : NS) (hq : 4 ≤ S.q)
    (hn : nTrunc S = 1) : delta S hq = 0 := by
  let T := GeneralTruncation.truncNS S hq
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  have hnT : T.Pleft.card = 1 := by
    rw [← nTrunc_eq_trunc_card S hq]
    exact hn
  have hm : T.mult ∈ T.Pleft := N2General.mult_mem_Pleft_of_pos_card (by omega)
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hnT
  have hma : T.mult = a := by
    rw [ha] at hm
    exact Finset.mem_singleton.mp hm
  have hP : T.Pleft = {T.mult} := by simp [ha, hma]
  have hmc : T.mult < T.conductor := by
    have hm' := (T.mem_Pleft).1 (hP ▸ Finset.mem_singleton_self T.mult)
    exact hm'.2
  have hL : T.L.card = T.q := N2General.L_card_eq_q_single hP hmc
  unfold delta Paper9.delta Paper9.Ltrunc
  change T.L.card - (S.q - 1) = 0
  omega

/-- Conditions (N1)--(N3), with the correct depth-three truncation bound at
`q = 4` and the unconditional depth-seven bound at `q = 7`. -/
theorem necessary_N1N3 (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (S : NS) (hmin : IsMinimalCounterexample S)
    (hq47 : S.q = 4 ∨ S.q = 5 ∨ S.q = 6 ∨ S.q = 7) :
    (5 ≤ nLeft S ∧ 20 ≤ S.mult ∧ 3 * emb S < S.mult ∧ S.rho ≤ S.mult - 2) ∧
    (1 ≤ S.alpha S.q ∧ 2 ≤ nTrunc S) ∧
    ∀ hq : 4 ≤ S.q, Phi S.q (nLeft S) ≤ S.W0 ∧
      truncationLowerBound S ≤ (GeneralTruncation.truncNS S hq).W0 := by
  have hW : S.W < 0 := hmin.1
  have hi := Paper31.counterexample_invariants hK hE hSvoray hW
  have hq : 4 ≤ S.q := hmin.2.choose
  have hα : 1 ≤ S.alpha S.q := alpha_top_pos S hq hmin
  have hnT2 : 2 ≤ nTrunc S := by
    by_contra hnot
    have hn1 : nTrunc S = 1 := by
      have hp := nTrunc_pos S hq
      omega
    have hd0 := delta_eq_zero_of_nTrunc_eq_one S hq hn1
    have hd := (prop_delta S hq hα).2.2
    rcases hq47 with hq4 | hq5 | hq6 | hq7 <;> omega
  have hn3 : ∀ hq' : 4 ≤ S.q, Phi S.q (nLeft S) ≤ S.W0 ∧
      truncationLowerBound S ≤ (GeneralTruncation.truncNS S hq').W0 := by
    intro hq'
    have hTq : (GeneralTruncation.truncNS S hq').q = S.q - 1 :=
      GeneralTruncation.truncNS_q S hq'
    have hnT : nTrunc S = (GeneralTruncation.truncNS S hq').Pleft.card :=
      nTrunc_eq_trunc_card S hq'
    constructor
    · rcases hq47 with hq4 | hq5 | hq6 | hq7
      · rw [hq4]
        exact thm_depth4_Phi S hq4
      · rw [hq5]
        exact thm_depth5 S hq5
      · rw [hq6]
        exact thm_depth6 S hq6
      · rw [hq7, Phi_eq_final 7 (nLeft S) (by omega)]
        exact Paper5Done.thm_depth7 S hq7
    · unfold truncationLowerBound
      rw [hnT]
      rcases hq47 with hq4 | hq5 | hq6 | hq7
      · have hT3 : (GeneralTruncation.truncNS S hq').q = 3 := by omega
        have h := h3 (GeneralTruncation.truncNS S hq') hT3
        simpa [truncationLowerBound, hq4] using h
      · have hT4 : (GeneralTruncation.truncNS S hq').q = 4 := by omega
        have h := thm_depth4_Phi (GeneralTruncation.truncNS S hq') hT4
        simpa [truncationLowerBound, hq5] using h
      · have hT5 : (GeneralTruncation.truncNS S hq').q = 5 := by omega
        have h := thm_depth5 (GeneralTruncation.truncNS S hq') hT5
        simpa [truncationLowerBound, hq6] using h
      · have hT6 : (GeneralTruncation.truncNS S hq').q = 6 := by omega
        have h := thm_depth6 (GeneralTruncation.truncNS S hq') hT6
        simpa [truncationLowerBound, hq7] using h
  exact ⟨⟨hi.2.2.1, hi.1, hi.2.1, hi.2.2.2.2⟩, ⟨hα, hnT2⟩, hn3⟩

/-- The exact criterion inequalities used in the search admissibility
predicate.  Only the local truncation sign is needed. -/
lemma criterion_inequalities (S : NS) (hq : 4 ≤ S.q)
    (hmin : IsMinimalCounterexample S) (hn : 2 ≤ S.Pleft.card) :
    Paper9.pMin S hq ≤ (S.p S.q : ℤ) ∧
    (S.p S.q : ℤ) ≤ Paper9.pMax S hq ∧
    Paper9.Bparam S hq (S.p S.q : ℤ) ≤ (S.rho : ℤ) ∧
    (S.rho : ℤ) ≤ Paper9.Aparam S hq (S.p S.q : ℤ) - 1 := by
  have hWT := trunc_W_nonneg S hq hmin
  have hp := Paper9.criterion_interval_of_W_neg S hq hn hmin.1 hWT
  have hsign := (Paper9.criterion_actual_rho S hq).mp ⟨hmin.1, hWT⟩
  exact ⟨hp.1, hp.2, hsign.1, hsign.2⟩

/-- Assemble search admissibility from the pairwise (N5) cap.  This helper
keeps the only remaining analytic ingredient explicit and local. -/
theorem searchN1toN5At_of_N5 (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (S : NS) (hmin : IsMinimalCounterexample S)
    (hq47 : S.q = 4 ∨ S.q = 5 ∨ S.q = 6 ∨ S.q = 7) (hq : 4 ≤ S.q)
    (hN5 : (∀ s, 2 ≤ s → s ≤ S.q - 1 → S.alpha s - S.p s ≤ capNS S s) ∧
      S.alpha S.q ≤ capNS S S.q) : SearchN1toN5At S hq := by
  obtain ⟨hN1, hN2, hN3⟩ := necessary_N1N3 hK hE hSvoray h3 S hmin hq47
  have hn2 : 2 ≤ S.Pleft.card := by
    have hn := hN1.1
    unfold nLeft at hn
    omega
  obtain ⟨hpmin, hpmax, hB, hA⟩ := criterion_inequalities S hq hmin hn2
  have hrhoM : (S.rho : ℤ) ≤ (S.mult : ℤ) - 2 := by
    have hnat : S.rho + 2 ≤ S.mult := by
      have hr := hN1.2.2.2
      have hm := hN1.2.1
      omega
    have hnatZ : (S.rho : ℤ) + 2 ≤ (S.mult : ℤ) := by exact_mod_cast hnat
    linarith
  exact ⟨hN1.1, hN1.2.1, hN1.2.2.1, hN1.2.2.2, hN2.1, hN2.2,
    (hN3 hq).1, (hN3 hq).2, hpmin, hpmax, by positivity, hB, hA, hrhoM,
    hN5.1, hN5.2⟩

/-- Unconditional admissibility of a local minimal-depth counterexample at
depths four through seven, using the proved pairwise capacity theorem. -/
theorem minimalDepth_searchN1toN5 (hK : Paper31.RecKliem)
    (hE : Paper31.RecEliahou) (hSvoray : Paper31.RecSvoray)
    (h3 : Paper7.RecQ3W0Nonneg) (S : NS)
    (hmin : IsMinimalCounterexample S)
    (hq47 : S.q = 4 ∨ S.q = 5 ∨ S.q = 6 ∨ S.q = 7) : SearchN1toN5 S := by
  refine ⟨hmin.2.choose, ?_⟩
  apply searchN1toN5At_of_N5 hK hE hSvoray h3 S hmin hq47 hmin.2.choose
  exact FrontierCapacity.prop_N5 S (by omega)

/-- At depths five and six this is exactly the core (N1)--(N5) predicate. -/
theorem minimalDepth_N1toN5 (hK : Paper31.RecKliem)
    (hE : Paper31.RecEliahou) (hSvoray : Paper31.RecSvoray)
    (h3 : Paper7.RecQ3W0Nonneg) (S : NS)
    (hmin : IsMinimalCounterexample S) (hq56 : S.q = 5 ∨ S.q = 6) :
    N1toN5 S := by
  have h47 : S.q = 4 ∨ S.q = 5 ∨ S.q = 6 ∨ S.q = 7 := by omega
  obtain ⟨hq, hN⟩ := minimalDepth_searchN1toN5 hK hE hSvoray h3 S hmin h47
  refine ⟨hq, ?_⟩
  exact (searchN1toN5At_eq_core_of_ne_four S hq (by omega)).mp hN

/-- Existentially packaged form of `searchN1toN5At_of_N5`. -/
theorem searchN1toN5_of_N5 (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (S : NS) (hmin : IsMinimalCounterexample S)
    (hq47 : S.q = 4 ∨ S.q = 5 ∨ S.q = 6 ∨ S.q = 7)
    (hN5 : ∀ hq : 4 ≤ S.q,
      (∀ s, 2 ≤ s → s ≤ S.q - 1 → S.alpha s - S.p s ≤ capNS S s) ∧
        S.alpha S.q ≤ capNS S S.q) : SearchN1toN5 S := by
  exact ⟨hmin.2.choose, searchN1toN5At_of_N5 hK hE hSvoray h3 S hmin hq47
    hmin.2.choose (hN5 hmin.2.choose)⟩

end

end Frontier
end Paper15
end NumericalSemigroup
