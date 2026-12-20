import NumericalSemigroup.N2Assembly

/-!
# Final conditional Wilf theorem and completion hypotheses

The Key Lemma in its concentrated `Phi_q(n)` form is false in the open range
`q >= 8, 3 <= n < q` (see `KeyLemmaRangeWitness.lean`).  The exact remaining
input needed to deduce `W(S) >= 0` is the completion inequality
`p_q (|L| - q) >= -W0` when `W0 < 0`; the theorems below state this
explicitly on the project `NS` base and on the TauCeti `AddSubmonoid ℕ` base.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace FinalConditional

open Section5 N2Assembly

variable {S : NS}

/-- `|L| >= q` for every numerical semigroup. -/
lemma L_card_ge_q (S : NS) : S.q ≤ S.L.card := by
  by_cases hq : 2 ≤ S.q
  · have hL := L_card_eq_sum_alpha S hq
    have h0 := alpha_zero_NS S (by omega)
    rw [hL]
    have hmem : 0 ∈ Finset.range S.q := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ i ∈ Finset.range S.q, 0 ≤ (S.q - i) * S.alpha i :=
      fun i _ => Nat.zero_le _
    have hle := Finset.single_le_sum (f := fun i => (S.q - i) * S.alpha i)
      hnonneg hmem
    simpa [h0] using hle
  · have hq1 : S.q = 1 := by
      have := S.q_pos
      omega
    have hcard : S.L.card = 1 := by
      have hsub : S.L ⊆ {0} := by
        intro n hn
        rw [NS.mem_L] at hn
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp
        · exfalso
          have hmn : S.mult ≤ n := S.mult_le hn.1 hpos
          have hnc : n < S.conductor := hn.2
          have hcle : S.conductor ≤ S.q * S.mult := S.conductor_le_q_mul
          rw [hq1, one_mul] at hcle
          omega
      have h0mem : 0 ∈ S.L := (NS.mem_L).2 ⟨S.zero_mem, S.conductor_pos⟩
      have hss : S.L = {0} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h0mem)
      rw [hss]
      simp
    omega

/-- If `W0 >= 0` then `W >= 0` (because `W = p_q (|L|-q) + W0` and `|L| >= q`). -/
theorem W_nonneg_of_W0_nonneg (S : NS) (hW0 : 0 ≤ S.W0) : 0 ≤ S.W := by
  have hL := L_card_ge_q S
  have hnonneg : 0 ≤ (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
    apply mul_nonneg (by positivity)
    have hle : (S.q : ℤ) ≤ (S.L.card : ℤ) := by exact_mod_cast hL
    linarith
  rw [S.wilf_eq_pq_add_W0]
  linarith

/-- **Final conditional theorem (completion form) on the `NS` base.**  The sole
hypothesis is the completion inequality `p_q (|L|-q) >= -W0` whenever `W0 < 0`. -/
theorem wilf_nonneg_of_completion (S : NS)
    (hcomp : S.W0 < 0 →
      (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) ≥ -S.W0) :
    0 ≤ S.W := by
  by_cases hW0 : 0 ≤ S.W0
  · exact W_nonneg_of_W0_nonneg S hW0
  · have hlt : S.W0 < 0 := by omega
    have hc := hcomp hlt
    rw [S.wilf_eq_pq_add_W0]
    linarith

/-- The shifted-family bound `Phi_q(n)` in integer binomial form. -/
def Phi (q n : ℕ) : ℤ :=
  -(n.choose 3 : ℤ) - ∑ r ∈ Finset.Ico 4 q, ((n + r - 2).choose r : ℤ)

/-- **Conditional threshold form**: the Key Lemma bound plus the completion
threshold imply Wilf's inequality. -/
theorem wilf_nonneg_of_key_lemma_and_threshold (S : NS)
    (hkey : Phi S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ))
    (hthresh : (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) ≥
      -Phi S.q S.Pleft.card) :
    0 ≤ S.W := by
  rw [S.wilf_eq_pq_add_W0]
  linarith

/-! ## Transport to the TauCeti `AddSubmonoid ℕ` base -/

open TauCetiPath

lemma L_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hproper).L = TauCetiPath.L S := by
  classical
  ext n
  rw [NS.mem_L, TauCetiPath.mem_L_iff]
  have hc : (TauCetiPath.toNS S hS hproper).conductor =
      TauCetiPath.conductor S := by
    rw [← NS.conductor_toAddSubmonoid (TauCetiPath.toNS S hS hproper),
      TauCetiPath.toAddSubmonoid_toNS]
  rw [hc]
  rfl

lemma dq_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hproper).dq = TauCetiPath.dq S := by
  rw [← NS.dq_toAddSubmonoid (TauCetiPath.toNS S hS hproper),
    TauCetiPath.toAddSubmonoid_toNS]

lemma W_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hproper).W = TauCetiPath.W S := by
  rw [← NS.W_toAddSubmonoid (TauCetiPath.toNS S hS hproper),
    TauCetiPath.toAddSubmonoid_toNS]

lemma p_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (j : ℕ) :
    TauCetiPath.p S j = (TauCetiPath.toNS S hS hproper).p j := by
  have h := NS.Plevel_toAddSubmonoid (TauCetiPath.toNS S hS hproper) j
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  unfold TauCetiPath.p NS.p
  rw [h]

/-- **Final conditional theorem (completion form) on the TauCeti base.** -/
theorem wilf_nonneg_of_completion_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤)
    (hcomp : TauCetiPath.W0 S < 0 →
      (TauCetiPath.p S (TauCetiPath.q S) : ℤ) *
        ((TauCetiPath.L S).card - TauCetiPath.q S : ℤ) ≥
        -TauCetiPath.W0 S) :
    0 ≤ TauCetiPath.W S := by
  let T := TauCetiPath.toNS S hS hproper
  have hpT : T.p T.q = TauCetiPath.p S (TauCetiPath.q S) := by
    rw [TauCetiPath.q_toNS S hS hproper]
    exact (p_toNS S hS hproper (TauCetiPath.q S)).symm
  have hcompT : T.W0 < 0 →
      (T.p T.q : ℤ) * ((T.L.card : ℤ) - (T.q : ℤ)) ≥ -T.W0 := by
    intro hlt
    rw [TauCetiPath.W0_toNS] at hlt
    have h := hcomp hlt
    rw [TauCetiPath.W0_toNS, hpT, L_toNS S hS hproper,
      TauCetiPath.q_toNS S hS hproper]
    exact h
  have hW := wilf_nonneg_of_completion T hcompT
  rwa [W_toNS S hS hproper] at hW

/-- **Conditional threshold form on the TauCeti base.** -/
theorem wilf_nonneg_of_key_lemma_and_threshold_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤)
    (hkey : Phi (TauCetiPath.q S) (TauCetiPath.Pleft S).card ≤
      TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ))
    (hthresh : (TauCetiPath.p S (TauCetiPath.q S) : ℤ) *
        ((TauCetiPath.L S).card - TauCetiPath.q S : ℤ) ≥
      -Phi (TauCetiPath.q S) (TauCetiPath.Pleft S).card) :
    0 ≤ TauCetiPath.W S := by
  let T := TauCetiPath.toNS S hS hproper
  have hpT : T.p T.q = TauCetiPath.p S (TauCetiPath.q S) := by
    rw [TauCetiPath.q_toNS S hS hproper]
    exact (p_toNS S hS hproper (TauCetiPath.q S)).symm
  have hkeyT : Phi T.q T.Pleft.card ≤ T.W0 - (T.rho : ℤ) := by
    rw [TauCetiPath.q_toNS, TauCetiPath.Pleft_toNS, TauCetiPath.W0_toNS,
      TauCetiPath.rho_toNS]
    exact hkey
  have hthreshT : (T.p T.q : ℤ) * ((T.L.card : ℤ) - (T.q : ℤ)) ≥
      -Phi T.q T.Pleft.card := by
    rw [hpT, L_toNS S hS hproper, TauCetiPath.q_toNS,
      TauCetiPath.Pleft_toNS]
    exact hthresh
  have hW := wilf_nonneg_of_key_lemma_and_threshold T hkeyT hthreshT
  rwa [W_toNS S hS hproper] at hW

#print axioms L_card_ge_q
#print axioms W_nonneg_of_W0_nonneg
#print axioms wilf_nonneg_of_completion
#print axioms wilf_nonneg_of_key_lemma_and_threshold
#print axioms wilf_nonneg_of_completion_tauCeti
#print axioms wilf_nonneg_of_key_lemma_and_threshold_tauCeti


lemma W_top : TauCetiPath.W (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold TauCetiPath.W TauCetiPath.primitives TauCetiPath.L TauCetiPath.conductor
  rw [AddSubmonoid.numericalConductor_top]
  simp [TauCetiPath.IsPrimitive]

/-- Properness-free completion form on the TauCeti base (`⊤` is trivial). -/
theorem wilf_nonneg_of_completion_tauCeti_all (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup)
    (hcomp : TauCetiPath.W0 S < 0 →
      (TauCetiPath.p S (TauCetiPath.q S) : ℤ) *
        ((TauCetiPath.L S).card - TauCetiPath.q S : ℤ) ≥
        -TauCetiPath.W0 S) :
    0 ≤ TauCetiPath.W S := by
  by_cases htop : S = ⊤
  · subst S
    rw [W_top]
  · exact wilf_nonneg_of_completion_tauCeti S hS htop hcomp

/-- Properness-free threshold form on the TauCeti base. -/
theorem wilf_nonneg_of_key_lemma_and_threshold_tauCeti_all
    (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hkey : Phi (TauCetiPath.q S) (TauCetiPath.Pleft S).card ≤
      TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ))
    (hthresh : (TauCetiPath.p S (TauCetiPath.q S) : ℤ) *
        ((TauCetiPath.L S).card - TauCetiPath.q S : ℤ) ≥
      -Phi (TauCetiPath.q S) (TauCetiPath.Pleft S).card) :
    0 ≤ TauCetiPath.W S := by
  by_cases htop : S = ⊤
  · subst S
    rw [W_top]
  · exact wilf_nonneg_of_key_lemma_and_threshold_tauCeti S hS htop hkey hthresh

#print axioms W_top
#print axioms wilf_nonneg_of_completion_tauCeti_all
#print axioms wilf_nonneg_of_key_lemma_and_threshold_tauCeti_all

end FinalConditional
end NumericalSemigroup
