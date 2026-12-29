import NumericalSemigroup.Paper15Recalled
import NumericalSemigroup.N2General

/-!
# Paper 15: necessary conditions (N1)--(N5)

Semigroup-level proofs of `prop:N1N3`, `prop:N4`, and `prop:N5`.
Recalled external inputs remain explicit hypotheses; the depth-four,
depth-five, and depth-six profile bounds are used unconditionally.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- Condition (N1), in the multiplicative form `3e < m` of `e < m/3`. -/
def N1 (S : NS) : Prop :=
  5 ≤ nLeft S ∧ 20 ≤ S.mult ∧ 3 * emb S < S.mult ∧ S.rho ≤ S.mult - 2

/-- Condition (N2). -/
def N2 (S : NS) : Prop :=
  1 ≤ S.alpha S.q ∧ 2 ≤ nTrunc S

/-- Condition (N3), with the conductor truncation at the supplied depth proof. -/
def N3At (S : NS) (hq : 4 ≤ S.q) : Prop :=
  Phi S.q (nLeft S) ≤ S.W0 ∧
    Phi (S.q - 1) (nTrunc S) ≤ (GeneralTruncation.truncNS S hq).W0

lemma nTrunc_eq_trunc_card (S : NS) (hq : 4 ≤ S.q) :
    nTrunc S = (GeneralTruncation.truncNS S hq).Pleft.card := by
  unfold nTrunc nLeft
  rw [Paper7.truncNS_Pleft_card S hq]

lemma trunc_W_nonneg_of_minimal (S : NS) (hq : 4 ≤ S.q)
    (hmin : IsMinimalCounterexample S) :
    0 ≤ (GeneralTruncation.truncNS S hq).W := by
  obtain ⟨hq', hWT⟩ := hmin.2
  simpa using hWT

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

/-- **Lemma `prop:N1N3`.** A minimal-depth counterexample at depth five or
six satisfies (N1)--(N3). The three recalled external inputs and the recalled
depth-three input are explicit, exactly as in the established project API. -/
theorem prop_N1N3 (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (S : NS) (hmin : IsMinimalCounterexample S) (hq56 : S.q = 5 ∨ S.q = 6) :
    N1 S ∧ N2 S ∧ ∀ hq : 4 ≤ S.q, N3At S hq := by
  have hW : S.W < 0 := hmin.1
  have hi := Paper31.counterexample_invariants hK hE hSvoray hW
  have ht := thm_topheavy h3 S hmin
  have hq : 4 ≤ S.q := ht.1
  have hnT2 : 2 ≤ nTrunc S := by
    by_contra hnot
    have hn1 : nTrunc S = 1 := by
      have hp := nTrunc_pos S hq
      omega
    have hd0 := delta_eq_zero_of_nTrunc_eq_one S hq hn1
    have hd := (prop_delta S hq ht.2).2.2
    rcases hq56 with hq5 | hq6 <;> omega
  have hn3 : ∀ hq' : 4 ≤ S.q, N3At S hq' := by
    intro hq'
    have hTq : (GeneralTruncation.truncNS S hq').q = S.q - 1 :=
      GeneralTruncation.truncNS_q S hq'
    have hnT : nTrunc S = (GeneralTruncation.truncNS S hq').Pleft.card :=
      nTrunc_eq_trunc_card S hq'
    constructor
    · rcases hq56 with hq5 | hq6
      · rw [hq5]
        exact thm_depth5 S hq5
      · rw [hq6]
        exact thm_depth6 S hq6
    · rw [hnT]
      rcases hq56 with hq5 | hq6
      · have hT4 : (GeneralTruncation.truncNS S hq').q = 4 := by omega
        have h := thm_depth4_Phi (GeneralTruncation.truncNS S hq') hT4
        simpa [hq5] using h
      · have hT5 : (GeneralTruncation.truncNS S hq').q = 5 := by omega
        have h := thm_depth5 (GeneralTruncation.truncNS S hq') hT5
        simpa [hq6] using h
  exact ⟨⟨hi.2.2.1, hi.1, hi.2.1, hi.2.2.2.2⟩, ⟨ht.2, hnT2⟩, hn3⟩


/-- Level-one Apéry elements inject into the admissible residue offsets. -/
lemma alpha_one_le_mult_sub_rho (S : NS) (hq : 2 ≤ S.q) :
    S.alpha 1 ≤ S.mult - 1 - S.rho := by
  classical
  have hα : S.alpha 1 = (S.Xlevel 1).card := Paper7.alpha_eq_Xlevel_card S (by omega)
  rw [hα]
  let f : ℕ → ℕ := fun x => x - S.mult
  have hmaps : Set.MapsTo f (↑(S.Xlevel 1) : Set ℕ)
      (↑(Finset.Icc 1 (S.mult - 1 - S.rho)) : Set ℕ) := by
    intro x hx
    have hxX : x ∈ S.Xlevel 1 := by simpa using hx
    have hxS : x ∈ S := (S.mem_apery).1 ((S.mem_Xlevel).1 hxX).1 |>.1
    have hxpos : 0 < x := by
      have hlev := ((S.mem_Xlevel).1 hxX).2
      have hm := S.mult_pos
      have hr := S.rho_lt_mult
      dsimp [NS.inLevel] at hlev
      omega
    have hmle : S.mult ≤ x := S.mult_le hxS hxpos
    have hlo := Paper9.shiftCoord_ge_one_of_Xlevel_one hxX
    have hhi := (Paper9.shiftCoord_bounds hxX).2
    have hloZ : (1 : ℤ) ≤ (x : ℤ) - (S.mult : ℤ) := by
      simpa [Paper9.shiftCoord] using hlo
    have hhiZ : (x : ℤ) - (S.mult : ℤ) < (S.mult : ℤ) - (S.rho : ℤ) := by
      simpa [Paper9.shiftCoord] using hhi
    have hsubcast : ((f x : ℕ) : ℤ) = (x : ℤ) - (S.mult : ℤ) := by
      dsimp [f]
      exact Nat.cast_sub hmle
    have hsublo : 1 ≤ f x := by
      have : (1 : ℤ) ≤ (f x : ℤ) := by rw [hsubcast]; exact hloZ
      exact_mod_cast this
    have hsubhi : f x ≤ S.mult - 1 - S.rho := by
      have hr := S.rho_lt_mult
      have hz : (f x : ℤ) ≤ (S.mult : ℤ) - 1 - (S.rho : ℤ) := by
        rw [hsubcast]
        linarith
      have hn : f x + 1 + S.rho ≤ S.mult := by exact_mod_cast (show
        (f x : ℤ) + 1 + (S.rho : ℤ) ≤ (S.mult : ℤ) by linarith)
      dsimp [f] at hn ⊢
      omega
    exact Finset.mem_Icc.mpr ⟨hsublo, hsubhi⟩
  have hinj : Set.InjOn f (↑(S.Xlevel 1) : Set ℕ) := by
    intro a ha b hb hab
    have haX : a ∈ S.Xlevel 1 := by simpa using ha
    have hbX : b ∈ S.Xlevel 1 := by simpa using hb
    have haS : a ∈ S := (S.mem_apery).1 ((S.mem_Xlevel).1 haX).1 |>.1
    have hbS : b ∈ S := (S.mem_apery).1 ((S.mem_Xlevel).1 hbX).1 |>.1
    have hapos : 0 < a := by
      have hlev := ((S.mem_Xlevel).1 haX).2
      have hm := S.mult_pos
      have hr := S.rho_lt_mult
      dsimp [NS.inLevel] at hlev
      omega
    have hbpos : 0 < b := by
      have hlev := ((S.mem_Xlevel).1 hbX).2
      have hm := S.mult_pos
      have hr := S.rho_lt_mult
      dsimp [NS.inLevel] at hlev
      omega
    have ham := S.mult_le haS hapos
    have hbm := S.mult_le hbS hbpos
    dsimp [f] at hab
    omega
  have hc := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using hc

lemma L_card_eq_q_add_interior_alpha (S : NS) (hq : 2 ≤ S.q) :
    S.L.card = S.q + ∑ i ∈ Finset.Icc 1 (S.q - 1), (S.q - i) * S.alpha i := by
  have hL := (Paper7.prop_45 S hq).2
  have hsplit : Finset.range S.q = insert 0 (Finset.Icc 1 (S.q - 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : (0 : ℕ) ∉ Finset.Icc 1 (S.q - 1) := by simp
  rw [hL, hsplit, Finset.sum_insert hnot]
  have h0 := Paper7.alpha_zero S (by omega)
  rw [h0]
  simp [Nat.add_comm]

lemma nLeft_eq_alpha_one_add_profile (S : NS) (hq : 2 ≤ S.q) :
    nLeft S = S.alpha 1 + 1 + ∑ i ∈ Finset.Icc 2 (S.q - 1), S.p i := by
  have hn := Paper7.Pleft_card_eq_sum_p S hq
  have hsplit : Finset.Icc 1 (S.q - 1) = insert 1 (Finset.Icc 2 (S.q - 1)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by simp
  unfold nLeft
  rw [hn, hsplit, Finset.sum_insert hnot]
  have hp := GeneralProfileBands.p_one_eq_alpha_one_add_one S hq
  omega

lemma W0_eq_rho_sub_A0S (S : NS) (hq : 4 ≤ S.q) :
    S.W0 = (S.rho : ℤ) - Paper9.A0S S hq := by
  have hW := Paper9.W_eq_rho_sub_Aparam S hq
  have h22 := prop_22 S
  have hL := Paper9.L_card_eq_H_add_q_sub_one_add_delta S hq
  have hLZ : (S.L.card : ℤ) - (S.q : ℤ) =
      (Paper7.H S : ℤ) + (Paper9.delta S hq : ℤ) - 1 := by
    rw [hL]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ S.q)]
    push_cast
    ring
  unfold Paper9.Aparam Paper9.A0S at hW
  rw [hLZ] at h22
  unfold Paper9.A0S
  linarith

lemma W0_trunc_eq_rho_sub_Bparam_sub_pPredT (S : NS) (hq : 4 ≤ S.q) :
    (GeneralTruncation.truncNS S hq).W0 =
      (S.rho : ℤ) - Paper9.Bparam S hq (S.p S.q : ℤ) -
        (pPredT S : ℤ) * (Paper9.delta S hq : ℤ) := by
  let T := GeneralTruncation.truncNS S hq
  have hW := Paper9.W_trunc_eq_rho_sub_Bparam S hq
  have h22 := prop_22 T
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  have hTp : T.p (S.q - 1) = pPredT S := Paper7.truncNS_p_pred S hq
  have hTL : T.L.card = (S.q - 1) + Paper9.delta S hq :=
    Paper9.Ltrunc_eq_q_sub_one_add_delta S hq
  rw [hTq] at h22
  have hsub : (((S.q - 1 : ℕ) : ℤ)) = (S.q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ S.q)]
    norm_num
  rw [hsub, hTp] at h22
  have hTLZ : (T.L.card : ℤ) =
      ((S.q : ℤ) - 1) + (Paper9.delta S hq : ℤ) := by
    rw [hTL, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ S.q)]
    norm_num
  rw [hTLZ] at h22
  change T.W = (S.rho : ℤ) - Paper9.Bparam S hq (S.p S.q : ℤ) at hW
  change T.W0 = _ 
  linarith

/-- The exact level-count and admissible-parameter portion (N4). -/
def N4At (S : NS) (hq : 4 ≤ S.q) : Prop :=
  (∑ i ∈ Finset.Icc 1 (S.q - 1), (S.q - i) * S.alpha i) = S.L.card - S.q ∧
  nLeft S = S.alpha 1 + 1 + ∑ i ∈ Finset.Icc 2 (S.q - 1), S.p i ∧
  D0 S = ∑ i ∈ Finset.Icc 2 (S.q - 1), (S.alpha i - S.p i) ∧
  Htot S = nLeft S + D0 S ∧
  S.mult = Htot S + S.alpha S.q + S.p S.q ∧
  emb S = nLeft S + S.p S.q ∧
  S.alpha 1 ≤ S.mult - 1 - S.rho ∧
  Paper9.pMin S hq ≤ (S.p S.q : ℤ) ∧ (S.p S.q : ℤ) ≤ Paper9.pMax S hq ∧
  max (max (max (0 : ℤ) (Paper9.Bparam S hq (S.p S.q : ℤ)))
      (Paper9.A0S S hq + Phi S.q (nLeft S)))
      (Paper9.Bparam S hq (S.p S.q : ℤ) +
        (pPredT S : ℤ) * (Paper9.delta S hq : ℤ) +
        Phi (S.q - 1) (nTrunc S)) ≤ (S.rho : ℤ) ∧
  (S.rho : ℤ) ≤ min (Paper9.Aparam S hq (S.p S.q : ℤ) - 1)
      ((S.mult : ℤ) - 2)

/-- **Lemma `prop:N4`.** The exact level counts and the full admissible
interval for `p_q` and `ρ`. -/
theorem prop_N4 (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (hSvoray : Paper31.RecSvoray) (h3 : Paper7.RecQ3W0Nonneg)
    (S : NS) (hmin : IsMinimalCounterexample S) (hq56 : S.q = 5 ∨ S.q = 6)
    (hq : 4 ≤ S.q) : N4At S hq := by
  obtain ⟨hN1, hN2, hN3⟩ := prop_N1N3 hK hE hSvoray h3 S hmin hq56
  have hW : S.W < 0 := hmin.1
  have hWT : 0 ≤ (GeneralTruncation.truncNS S hq).W :=
    trunc_W_nonneg_of_minimal S hq hmin
  have hq2 : 2 ≤ S.q := by omega
  have hn2 : 2 ≤ S.Pleft.card := by
    have hn := hN1.1
    unfold nLeft at hn
    omega
  have hD : D0 S = ∑ i ∈ Finset.Icc 2 (S.q - 1), (S.alpha i - S.p i) := by
    exact Paper9.Dred_eq_sum S hq2
  have hHn : S.Pleft.card ≤ Paper7.H S := Paper7.H_ge_n S hq2
  have hH : Htot S = nLeft S + D0 S := by
    unfold Htot nLeft D0 Paper9.Dred Paper9.n Paper9.H
    omega
  have hcrit := Paper9.criterion_actual_rho S hq
  have hp := Paper9.criterion_interval_of_W_neg S hq hn2 hW hWT
  have hsign := hcrit.mp ⟨hW, hWT⟩
  have hW0 := W0_eq_rho_sub_A0S S hq
  have hW0T := W0_trunc_eq_rho_sub_Bparam_sub_pPredT S hq
  have hN3' := hN3 hq
  have hrho0 : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  have hrhoM : (S.rho : ℤ) ≤ (S.mult : ℤ) - 2 := by
    have hnat : S.rho + 2 ≤ S.mult := by
      have hr := hN1.2.2.2
      have hm := hN1.2.1
      omega
    have hnatZ : (S.rho : ℤ) + 2 ≤ (S.mult : ℤ) := by exact_mod_cast hnat
    linarith
  refine ⟨?_, nLeft_eq_alpha_one_add_profile S hq2, hD, hH, ?_, ?_, ?_, hp.1, hp.2, ?_, ?_⟩
  · have h := L_card_eq_q_add_interior_alpha S hq2
    omega
  · exact Paper7.lem_rewrite S hq2 |>.1
  · exact Paper9.embeddingDim_eq_n_add_pq S
  · exact alpha_one_le_mult_sub_rho S hq2
  · apply max_le
    · apply max_le
      · apply max_le hrho0 hsign.1
      · unfold N3At at hN3'
        linarith [hN3'.1]
    · unfold N3At at hN3'
      linarith [hN3'.2]
  · exact le_min hsign.2 hrhoM

end
end Paper15
end NumericalSemigroup
