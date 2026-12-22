import Mathlib
import STFamily
import NumericalSemigroup.AperyDiagram

open NumericalSemigroup
open scoped BigOperators

namespace STBridge

/-- Level of the Apéry representative of residue `i`:
`ℓ_i = (w_i + ρ) / m`. -/
noncomputable def nsLev (S : NS) (i : Fin S.mult) : ℕ :=
  (S.aperyRep i + S.rho) / S.mult

lemma sum_apery_reindex (S : NS) (f : ℕ → ℤ) :
    (∑ a ∈ S.apery, f a) = ∑ i : Fin S.mult, f (S.aperyRep i) := by
  rw [← Finset.sum_attach S.apery f]
  rw [← Finset.sum_coe_sort_eq_attach S.apery (fun y : ↥S.apery => f y.1)]
  symm
  exact Fintype.sum_equiv S.aperyEquiv (fun i => f (S.aperyRep i))
    (fun y : ↥S.apery => f y.1) (fun i => rfl)

/-- Depth-level identity: the `L`-count contribution of an Apéry representative
is `q - ℓ_i`. -/
lemma depth_level_nat (S : NS) (i : Fin S.mult) :
    (S.frob + S.mult - S.aperyRep i) / S.mult = S.q - nsLev S i := by
  have hm : 0 < S.mult := S.mult_pos
  have hwle : S.aperyRep i ≤ S.frob + S.mult :=
    S.apery_le_frob_add_mult (S.mem_apery.2 (S.aperyRep_apery i))
  have hc : S.frob + 1 + S.rho = S.q * S.mult := S.conductor_add_rho
  let l := (S.aperyRep i + S.rho) / S.mult
  let θ := (S.aperyRep i + S.rho) % S.mult
  have hdiv : S.mult * l + θ = S.aperyRep i + S.rho := Nat.div_add_mod _ _
  have hθ : θ < S.mult := Nat.mod_lt _ hm
  have hlq : l ≤ S.q := by
    have h1 : S.aperyRep i + S.rho ≤ (S.q + 1) * S.mult - 1 := by
      have h2 : S.frob + S.mult + S.rho = (S.q + 1) * S.mult - 1 := by
        have h3 : (S.q + 1) * S.mult = S.q * S.mult + S.mult := by ring
        omega
      omega
    have h2 : (S.q + 1) * S.mult - 1 < (S.q + 1) * S.mult := by
      have : 0 < (S.q + 1) * S.mult := by positivity
      omega
    have h3 : S.aperyRep i + S.rho < (S.q + 1) * S.mult := lt_of_le_of_lt h1 h2
    have h4 : l < S.q + 1 := (Nat.div_lt_iff_lt_mul hm).mpr h3
    omega
  have hsplit : (S.q + 1) * S.mult
      = (S.q - l) * S.mult + l * S.mult + S.mult := by
    have hq : S.q + 1 = (S.q - l) + (l + 1) := by omega
    rw [hq, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    ring
  have htop : S.frob + S.mult + S.rho = (S.q + 1) * S.mult - 1 := by
    have h3 : (S.q + 1) * S.mult = S.q * S.mult + S.mult := by ring
    omega
  have hD : S.frob + S.mult - S.aperyRep i
      = (S.q - l) * S.mult + (S.mult - 1 - θ) := by
    have hsum : (S.frob + S.mult - S.aperyRep i) + (S.aperyRep i + S.rho)
        = S.frob + S.mult + S.rho := by omega
    rw [← hdiv, htop, hsplit] at hsum
    have hcomm : S.mult * l = l * S.mult := Nat.mul_comm _ _
    rw [hcomm] at hsum
    have hθle : θ ≤ S.mult - 1 := by omega
    omega
  show (S.frob + S.mult - S.aperyRep i) / S.mult = S.q - l
  rw [hD]
  apply Nat.div_eq_of_lt_le
  · omega
  · have h1 : (S.q - l + 1) * S.mult = (S.q - l) * S.mult + S.mult := by ring
    omega


lemma nsLev_le_q (S : NS) (i : Fin S.mult) : nsLev S i ≤ S.q := by
  have hm : 0 < S.mult := S.mult_pos
  have hwle : S.aperyRep i ≤ S.frob + S.mult :=
    S.apery_le_frob_add_mult (S.mem_apery.2 (S.aperyRep_apery i))
  have hc : S.frob + 1 + S.rho = S.q * S.mult := S.conductor_add_rho
  have htop : S.frob + S.mult + S.rho = (S.q + 1) * S.mult - 1 := by
    have h3 : (S.q + 1) * S.mult = S.q * S.mult + S.mult := by ring
    omega
  have h1 : S.aperyRep i + S.rho < (S.q + 1) * S.mult := by
    have h2 : (S.q + 1) * S.mult - 1 < (S.q + 1) * S.mult := by
      have : 0 < (S.q + 1) * S.mult := by positivity
      omega
    omega
  have h3 : nsLev S i < S.q + 1 := by
    unfold nsLev
    exact (Nat.div_lt_iff_lt_mul hm).mpr h1
  omega

/-- `|L| = Σ_i (q - ℓ_i)` for every numerical semigroup. -/
theorem L_card_eq_sum_levels (S : NS) :
    (S.L.card : ℤ) = ∑ i : Fin S.mult, ((S.q : ℤ) - (nsLev S i : ℤ)) := by
  have hdepth := L_card_eq_sum_depth S
  have hcast : (S.L.card : ℤ)
      = ∑ a ∈ S.apery, (((S.frob + S.mult - a) / S.mult : ℕ) : ℤ) := by
    rw [hdepth, Nat.cast_sum]
  rw [hcast, sum_apery_reindex S
    (fun a => (((S.frob + S.mult - a) / S.mult : ℕ) : ℤ))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [depth_level_nat S i]
  have hle := nsLev_le_q S i
  rw [Nat.cast_sub hle]

/-- Conditional `W_0` formula for a numerical semigroup with `n = 3`,
`q = 2T-2`, `ρ = 6T+1`, `|L| = Lsum T`, and `2 d_q = (T+1)(T+2)`. -/
theorem W0_formula_of_counts (S : NS) (T : ℕ) (hT : 3 ≤ T)
    (hL : (S.L.card : ℤ) = STFamily.Lsum T)
    (hdq : 2 * (S.dq : ℤ) = ((T : ℤ) + 1) * ((T : ℤ) + 2))
    (hn : (S.Pleft.card : ℤ) = 3)
    (hq : (S.q : ℤ) = 2 * (T : ℤ) - 2)
    (hrho : (S.rho : ℤ) = 6 * (T : ℤ) + 1) :
    2 * S.W0 = -((T : ℤ) ^ 2 - 15 * (T : ℤ) + 6) := by
  have hL6 : 6 * (S.L.card : ℤ) = (T : ℤ) * ((T : ℤ) + 1) * (2 * (T : ℤ) + 1) - 12 := by
    rw [hL, STFamily.Lsum_six T hT]
  have h := STFamily.W0_formula_general (T : ℤ) (S.L.card : ℤ) (S.dq : ℤ) hL6 hdq
  unfold NS.W0
  rw [hn, hq, hrho]
  exact h

theorem W0_neg_of_counts (S : NS) (T : ℕ) (hT : 15 ≤ T)
    (hL : (S.L.card : ℤ) = STFamily.Lsum T)
    (hdq : 2 * (S.dq : ℤ) = ((T : ℤ) + 1) * ((T : ℤ) + 2))
    (hn : (S.Pleft.card : ℤ) = 3)
    (hq : (S.q : ℤ) = 2 * (T : ℤ) - 2)
    (hrho : (S.rho : ℤ) = 6 * (T : ℤ) + 1) :
    S.W0 < 0 := by
  have h := W0_formula_of_counts S T (by omega) hL hdq hn hq hrho
  have hpos : 0 < (T : ℤ) ^ 2 - 15 * (T : ℤ) + 6 := by
    have hTz : (15 : ℤ) ≤ T := by exact_mod_cast hT
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ T) (by linarith : (0 : ℤ) ≤ T - 15)]
  linarith


/-- Level-count form: `|L| = Σ_{j<q} (q-j) · #{i : ℓ_i = j}`. -/
theorem L_card_eq_sum_levelCount (S : NS) :
    (S.L.card : ℤ) = ∑ j ∈ Finset.range S.q,
      ((S.q : ℤ) - (j : ℤ)) *
        ((Finset.univ.filter (fun i : Fin S.mult => nsLev S i = j)).card : ℤ) := by
  rw [L_card_eq_sum_levels S]
  have hpoint : ∀ i : Fin S.mult, (S.q : ℤ) - (nsLev S i : ℤ)
      = ∑ j ∈ Finset.range S.q,
          (((S.q : ℤ) - (j : ℤ)) * (if nsLev S i = j then (1 : ℤ) else 0)) := by
    intro i
    by_cases hq : nsLev S i = S.q
    · rw [hq]
      have hzero : ∀ j ∈ Finset.range S.q, (if S.q = j then (1 : ℤ) else 0) = 0 := by
        intro j hj
        have hjlt : j < S.q := Finset.mem_range.mp hj
        have hne : S.q ≠ j := by omega
        simp [hne]
      rw [Finset.sum_eq_zero (fun j hj => by
        rw [hzero j hj]; ring)]
      simp
    · have hlt : nsLev S i < S.q := by
        have := nsLev_le_q S i; omega
      rw [Finset.sum_eq_single (nsLev S i)]
      · simp
      · intro j hj hne
        have hne' : nsLev S i ≠ j := fun h => hne h.symm
        simp [hne']
      · intro hnot; exact (hnot (Finset.mem_range.mpr hlt)).elim
  rw [Finset.sum_congr rfl (fun i hi => hpoint i)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum]
  congr 1
  have hcard : ((Finset.univ.filter (fun i : Fin S.mult => nsLev S i = j)).card : ℤ)
      = ∑ i : Fin S.mult, (if nsLev S i = j then (1 : ℤ) else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp
  rw [hcard]


lemma inLevel_aperyRep_iff (S : NS) (j : ℕ) (hj : j < S.q) (i : Fin S.mult) :
    S.inLevel j (S.aperyRep i) ↔ nsLev S i = j := by
  have hm : 0 < S.mult := S.mult_pos
  have hr : S.rho < S.mult := S.rho_lt_mult
  constructor
  · intro h
    unfold NS.inLevel at h
    have h1 : j * S.mult ≤ S.aperyRep i + S.rho := by
      by_cases hj0 : j = 0
      · subst hj0; omega
      · have hjm : S.rho ≤ j * S.mult := by
          have hj1 : 1 ≤ j := by omega
          have : S.mult ≤ j * S.mult := by
            calc S.mult = 1 * S.mult := by ring
              _ ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj1
          omega
        omega
    have h2 : S.aperyRep i + S.rho < (j + 1) * S.mult := by
      have : S.rho ≤ (j + 1) * S.mult := by
        have h1 : S.mult ≤ (j + 1) * S.mult := by
          calc S.mult = 1 * S.mult := by ring
            _ ≤ (j + 1) * S.mult := Nat.mul_le_mul_right S.mult (by omega)
        omega
      omega
    unfold nsLev
    exact Nat.div_eq_of_lt_le h1 h2
  · intro h
    unfold NS.inLevel
    unfold nsLev at h
    have hdiv : S.mult * j + (S.aperyRep i + S.rho) % S.mult = S.aperyRep i + S.rho := by
      rw [← h]
      exact Nat.div_add_mod _ _
    have hθ : (S.aperyRep i + S.rho) % S.mult < S.mult := Nat.mod_lt _ hm
    have h1 : j * S.mult ≤ S.aperyRep i + S.rho := by
      have : S.mult * j = j * S.mult := Nat.mul_comm _ _
      omega
    have h2 : S.aperyRep i + S.rho < (j + 1) * S.mult := by
      have hcomm : S.mult * j = j * S.mult := Nat.mul_comm _ _
      have : (j + 1) * S.mult = S.mult * j + S.mult := by ring
      omega
    constructor
    · by_cases hj0 : j = 0
      · subst hj0; omega
      · have hjm : S.rho ≤ j * S.mult := by
          have hj1 : 1 ≤ j := by omega
          have : S.mult ≤ j * S.mult := by
            calc S.mult = 1 * S.mult := by ring
              _ ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj1
          omega
        omega
    · have : S.rho ≤ (j + 1) * S.mult := by
        have h1 : S.mult ≤ (j + 1) * S.mult := by
          calc S.mult = 1 * S.mult := by ring
            _ ≤ (j + 1) * S.mult := Nat.mul_le_mul_right S.mult (by omega)
        omega
      omega

/-- `S.alpha j` equals the number of Apéry levels equal to `j`, for `j < q`. -/
theorem alpha_eq_levelCount (S : NS) (j : ℕ) (hj : j < S.q) :
    (S.alpha j : ℤ) = ((Finset.univ.filter (fun i : Fin S.mult => nsLev S i = j)).card : ℤ) := by
  classical
  have halpha : S.alpha j = (S.Xlevel j).card := by
    unfold NS.alpha; rw [if_pos hj]
  rw [halpha]
  have hX : S.Xlevel j = S.apery.filter (fun a => S.inLevel j a) := rfl
  rw [hX]
  have h1 : (((S.apery.filter (fun a => S.inLevel j a)).card : ℕ) : ℤ)
      = ∑ a ∈ S.apery, (if S.inLevel j a then (1 : ℤ) else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp
  rw [h1, sum_apery_reindex S (fun a => if S.inLevel j a then (1 : ℤ) else 0)]
  have h2 : ∑ i : Fin S.mult, (if S.inLevel j (S.aperyRep i) then (1 : ℤ) else 0)
      = ∑ i : Fin S.mult, (if nsLev S i = j then (1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [inLevel_aperyRep_iff S j hj i]
  rw [h2]
  have hcard : ((Finset.univ.filter (fun i : Fin S.mult => nsLev S i = j)).card : ℤ)
      = ∑ i : Fin S.mult, (if nsLev S i = j then (1 : ℤ) else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp
  rw [hcard]

/-- Level-count form in terms of Eliahou's `alpha`: `|L| = Σ_{j<q} (q-j) alpha_j`. -/
theorem L_card_eq_sum_alpha (S : NS) :
    (S.L.card : ℤ) = ∑ j ∈ Finset.range S.q, ((S.q : ℤ) - (j : ℤ)) * (S.alpha j : ℤ) := by
  rw [L_card_eq_sum_levelCount S]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < S.q := Finset.mem_range.mp hj
  rw [← alpha_eq_levelCount S j hjlt]


/-- S_T `W_0` formula from the `alpha`-sum and `d_q` hypotheses. -/
theorem W0_formula_of_alpha_sum (S : NS) (T : ℕ) (hT : 3 ≤ T)
    (hLsum : ∑ j ∈ Finset.range S.q, ((S.q : ℤ) - (j : ℤ)) * (S.alpha j : ℤ)
      = STFamily.Lsum T)
    (hdq : 2 * (S.dq : ℤ) = ((T : ℤ) + 1) * ((T : ℤ) + 2))
    (hn : (S.Pleft.card : ℤ) = 3)
    (hq : (S.q : ℤ) = 2 * (T : ℤ) - 2)
    (hrho : (S.rho : ℤ) = 6 * (T : ℤ) + 1) :
    2 * S.W0 = -((T : ℤ) ^ 2 - 15 * (T : ℤ) + 6) := by
  apply W0_formula_of_counts S T hT ?_ hdq hn hq hrho
  rw [L_card_eq_sum_alpha S, hLsum]

theorem W0_neg_of_alpha_sum (S : NS) (T : ℕ) (hT : 15 ≤ T)
    (hLsum : ∑ j ∈ Finset.range S.q, ((S.q : ℤ) - (j : ℤ)) * (S.alpha j : ℤ)
      = STFamily.Lsum T)
    (hdq : 2 * (S.dq : ℤ) = ((T : ℤ) + 1) * ((T : ℤ) + 2))
    (hn : (S.Pleft.card : ℤ) = 3)
    (hq : (S.q : ℤ) = 2 * (T : ℤ) - 2)
    (hrho : (S.rho : ℤ) = 6 * (T : ℤ) + 1) :
    S.W0 < 0 := by
  have h := W0_formula_of_alpha_sum S T (by omega) hLsum hdq hn hq hrho
  have hTz : (15 : ℤ) ≤ T := by exact_mod_cast hT
  have hpos : 0 < (T : ℤ) ^ 2 - 15 * (T : ℤ) + 6 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ T) (by linarith : (0 : ℤ) ≤ T - 15)]
  linarith

end STBridge

/-! ## Axiom audit -/

#print axioms STBridge.sum_apery_reindex
#print axioms STBridge.depth_level_nat
#print axioms STBridge.nsLev_le_q
#print axioms STBridge.L_card_eq_sum_levels
#print axioms STBridge.L_card_eq_sum_levelCount
#print axioms STBridge.inLevel_aperyRep_iff
#print axioms STBridge.alpha_eq_levelCount
#print axioms STBridge.L_card_eq_sum_alpha
#print axioms STBridge.W0_formula_of_counts
#print axioms STBridge.W0_neg_of_counts
#print axioms STBridge.W0_formula_of_alpha_sum
#print axioms STBridge.W0_neg_of_alpha_sum
