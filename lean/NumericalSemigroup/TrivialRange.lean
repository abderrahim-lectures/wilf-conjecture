import NumericalSemigroup.Basic
import NumericalSemigroup.Section5
import NumericalSemigroup.N2Assembly
import NumericalSemigroup.GeneralQ4Reductions

/-!
# The minimal-left-part range `|L| = q`: unconditional Wilf and completion

If a numerical semigroup has `|L| = q` (the smallest possible value),
then `P ∩ L = {m}`, `d_q ≤ 1`, `W₀ ≥ 0`, `W ≥ 0`, and the completion
inequality holds pointwise.
-/

namespace NumericalSemigroup
namespace FinalPackage

open Section5

variable {S : NS}

lemma alpha_eq_zero_of_L_card_eq_q (hq2 : 2 ≤ S.q) (hL : S.L.card = S.q) :
    ∀ i, 1 ≤ i → i < S.q → S.alpha i = 0 := by
  intro i hi1 hiq
  have hsum := N2Assembly.L_card_eq_sum_alpha S hq2
  have ha0 : S.alpha 0 = 1 := N2Assembly.alpha_zero_NS S (by omega)
  have hnonneg : ∀ j ∈ Finset.range S.q, 0 ≤ (S.q - j) * S.alpha j :=
    fun j _ => Nat.zero_le _
  have hsumq : ∑ j ∈ Finset.range S.q, (S.q - j) * S.alpha j = S.q := by
    rw [← hsum, hL]
  have hpair : (S.q - i) * S.alpha i + (S.q - 0) * S.alpha 0 ≤
      ∑ j ∈ Finset.range S.q, (S.q - j) * S.alpha j := by
    have hsub : ({0, i} : Finset ℕ) ⊆ Finset.range S.q := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Finset.mem_range] <;> omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({0, i} : Finset ℕ)) (t := Finset.range S.q)
      (f := fun j => (S.q - j) * S.alpha j) hsub (fun x _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ i)] at hle
    simpa [add_comm] using hle
  have h0term : (S.q - 0) * S.alpha 0 = S.q := by simp [ha0]
  rw [hsumq, h0term] at hpair
  have hmul : (S.q - i) * S.alpha i = 0 := by omega
  exact (Nat.mul_eq_zero.mp hmul).resolve_left (by omega)

lemma Xlevel_eq_empty_of_L_card_eq_q (hq2 : 2 ≤ S.q) (hL : S.L.card = S.q) :
    ∀ i, 1 ≤ i → i < S.q → S.Xlevel i = ∅ := by
  intro i hi1 hiq
  have hα := alpha_eq_zero_of_L_card_eq_q hq2 hL i hi1 hiq
  have hcard : (S.Xlevel i).card = 0 := by
    unfold NS.alpha at hα
    rw [if_pos hiq] at hα
    exact hα
  exact Finset.card_eq_zero.mp hcard

lemma L_subset_multiples_of_L_card_eq_q (hq2 : 2 ≤ S.q) (hL : S.L.card = S.q) :
    ∀ x ∈ S.L, S.mult ∣ x := by
  intro x hxL
  have hx' := (S.mem_L).1 hxL
  rcases hx' with ⟨hxS, hxc⟩
  let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
  let a := S.aperyRep r
  have haS : a ∈ S := (S.aperyRep_spec r).1
  have hamod : a % S.mult = x % S.mult := by
    have h := S.aperyRep_mod r
    simpa [a, r] using h
  have hax : a ≤ x := S.aperyRep_le r hxS (by simp [r])
  have hap : S.IsApery a := S.aperyRep_apery r
  have hamem : a ∈ S.apery := (S.mem_apery).2 hap
  have hac : a < S.conductor := lt_of_le_of_lt hax hxc
  let j := N2Assembly.levelOf S a
  have haj : S.inLevel j a := N2Assembly.inLevel_levelOf hamem
  have hjlt : j < S.q := by
    by_contra hge
    push_neg at hge
    unfold NS.inLevel at haj
    have hle : S.q * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hge
    have h1 : S.q * S.mult - S.rho ≤ j * S.mult - S.rho :=
      Nat.sub_le_sub_right hle S.rho
    have h2 : j * S.mult - S.rho ≤ a := haj.1
    have h3 : a < S.conductor := hac
    have h4 : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
    omega
  have ha0 : a = 0 := by
    by_cases hj0 : j = 0
    · unfold N2Assembly.levelOf at hj0
      have hlt : a < S.mult := by
        have hj0' : (a + S.rho) / S.mult = 0 := by simpa [j, N2Assembly.levelOf] using hj0
        rw [Nat.div_eq_zero_iff] at hj0'
        rcases hj0' with h | h
        · exact absurd h (Nat.ne_of_gt S.mult_pos)
        · exact lt_of_le_of_lt (Nat.le_add_right a S.rho) h
      exact S.eq_zero_of_mem_lt_mult haS hlt
    · exfalso
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hmemX : a ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨hamem, haj⟩
      have hempty := Xlevel_eq_empty_of_L_card_eq_q hq2 hL j hj1 hjlt
      rw [hempty] at hmemX
      exact Finset.notMem_empty _ hmemX
  rw [ha0] at hamod
  exact Nat.dvd_of_mod_eq_zero (by simpa using hamod.symm)

lemma Dq_subset_of_L_card_eq_q (hq2 : 2 ≤ S.q) (hL : S.L.card = S.q) :
    ∀ t ∈ S.Dq, t = S.q * S.mult := by
  intro t ht
  rcases (S.mem_Dq).1 ht with ⟨htS, htlev, htnotprim⟩
  have htpos : 0 < t := by
    unfold NS.inLevel at htlev
    have h1 : S.conductor ≤ t := by
      rw [S.conductor_eq_q_mul_sub_rho]
      exact htlev.1
    exact lt_of_lt_of_le S.conductor_pos h1
  have hdec : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ t = y + z := by
    by_contra h
    apply htnotprim
    rw [S.mem_primitives]
    refine ⟨htS, htpos, ?_⟩
    intro y z hy hz hypos hzpos heq
    exact h ⟨y, z, hy, hz, hypos, hzpos, heq⟩
  rcases hdec with ⟨y, z, hyS, hzS, hypos, hzpos, hsum⟩
  have hlev := htlev
  unfold NS.inLevel at hlev
  have htup : t < S.conductor + S.mult := by
    rw [← S.q_succ_mul_sub_rho]
    exact hlev.2
  have hylt : y < S.conductor := by
    have hzge : S.mult ≤ z := S.mult_le hzS hzpos
    omega
  have hzlt : z < S.conductor := by
    have hyge : S.mult ≤ y := S.mult_le hyS hypos
    omega
  have hyL : y ∈ S.L := (S.mem_L).2 ⟨hyS, hylt⟩
  have hzL : z ∈ S.L := (S.mem_L).2 ⟨hzS, hzlt⟩
  have hdy : S.mult ∣ y := L_subset_multiples_of_L_card_eq_q hq2 hL y hyL
  have hdz : S.mult ∣ z := L_subset_multiples_of_L_card_eq_q hq2 hL z hzL
  have hdt : S.mult ∣ t := by
    rcases hdy with ⟨a, rfl⟩
    rcases hdz with ⟨b, rfl⟩
    rw [hsum]
    exact ⟨a + b, by ring⟩
  rcases hdt with ⟨k, rfl⟩
  have hlow : S.q * S.mult - S.rho ≤ S.mult * k := hlev.1
  have hup : S.mult * k < (S.q + 1) * S.mult - S.rho := hlev.2
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hkq : k = S.q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hkq1 : k ≤ S.q - 1 := by omega
      have hkm : S.mult * k ≤ (S.q - 1) * S.mult := by
        rw [Nat.mul_comm S.mult k]
        exact Nat.mul_le_mul_right _ hkq1
      have hqeq : (S.q - 1) * S.mult + S.mult = S.q * S.mult := by
        have h : S.q - 1 + 1 = S.q := by omega
        calc (S.q - 1) * S.mult + S.mult = (S.q - 1 + 1) * S.mult :=
              (Nat.succ_mul (S.q - 1) S.mult).symm
          _ = S.q * S.mult := by rw [h]
      omega
    · have hkq1 : S.q + 1 ≤ k := by omega
      have hkm : (S.q + 1) * S.mult ≤ S.mult * k := by
        rw [Nat.mul_comm S.mult k]
        exact Nat.mul_le_mul_right _ hkq1
      omega
  rw [hkq, Nat.mul_comm]

lemma dq_le_one_of_L_card_eq_q (hq2 : 2 ≤ S.q) (hL : S.L.card = S.q) :
    S.dq ≤ 1 := by
  have hsub : S.Dq ⊆ {S.q * S.mult} := by
    intro t ht
    rw [Finset.mem_singleton]
    exact Dq_subset_of_L_card_eq_q hq2 hL t ht
  unfold NS.dq
  have h := Finset.card_le_card hsub
  simpa using h

lemma Pleft_card_eq_one_of_L_card_eq_q (hq2 : 2 ≤ S.q) (hL : S.L.card = S.q) :
    S.Pleft.card = 1 := by
  have hsub : S.Pleft ⊆ {S.mult} := by
    intro x hx
    rw [Finset.mem_singleton]
    rcases (S.mem_Pleft).1 hx with ⟨hxprim, hxc⟩
    rcases (S.mem_primitives).1 hxprim with ⟨hxS, hxpos, hxnotsum⟩
    by_cases hxm : x = S.mult
    · exact hxm
    · exfalso
      have hxmge : S.mult ≤ x := S.mult_le hxS hxpos
      have hxgt : S.mult < x := lt_of_le_of_ne hxmge (Ne.symm hxm)
      have hxap : S.IsApery x := by
        refine ⟨hxS, Or.inr ?_⟩
        intro hsubmem
        have hpos : 0 < x - S.mult := by omega
        exact hxnotsum S.mult (x - S.mult) S.mult_mem hsubmem S.mult_pos hpos (by omega)
      have hmemap : x ∈ S.apery := (S.mem_apery).2 hxap
      let j := N2Assembly.levelOf S x
      have hxj : S.inLevel j x := N2Assembly.inLevel_levelOf hmemap
      have hjlt : j < S.q := by
        by_contra hge
        push_neg at hge
        unfold NS.inLevel at hxj
        have hle : S.q * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hge
        have h1 : S.q * S.mult - S.rho ≤ j * S.mult - S.rho :=
          Nat.sub_le_sub_right hle S.rho
        have h2 : j * S.mult - S.rho ≤ x := hxj.1
        have h3 : x < S.conductor := hxc
        have h4 : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
        omega
      have hj1 : 1 ≤ j := by
        have hj1' : 1 ≤ (x + S.rho) / S.mult := by
          apply (Nat.le_div_iff_mul_le S.mult_pos).mpr
          have hle : S.mult ≤ x + S.rho := by omega
          simpa using hle
        simpa [j, N2Assembly.levelOf] using hj1'
      have hmemX : x ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨hmemap, hxj⟩
      have hempty := Xlevel_eq_empty_of_L_card_eq_q hq2 hL j hj1 hjlt
      rw [hempty] at hmemX
      exact Finset.notMem_empty _ hmemX
  have hcard : S.Pleft.card ≤ 1 := by
    have := Finset.card_le_card hsub
    simpa using this
  have hmem : S.mult ∈ S.Pleft := by
    rw [S.mem_Pleft]
    refine ⟨(S.mem_primitives).2 (GeneralQ4Reductions.mult_isPrimitive S), ?_⟩
    have hc := S.conductor_eq_q_mul_sub_rho
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    have hqm : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right _ hq2
    omega
  have hpos : 1 ≤ S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, hmem⟩
  omega

/-- **Minimal left part**: if `|L| = q` then `W₀ ≥ 0`. -/
theorem W0_nonneg_of_L_card_eq_q (hq2 : 2 ≤ S.q) (hL : S.L.card = S.q) :
    0 ≤ S.W0 := by
  have hdq := dq_le_one_of_L_card_eq_q hq2 hL
  have hP := Pleft_card_eq_one_of_L_card_eq_q hq2 hL
  have hdqZ : (S.dq : ℤ) ≤ 1 := by exact_mod_cast hdq
  have hqZ : (0 : ℤ) ≤ (S.q : ℤ) := by positivity
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  have hqd : (S.q : ℤ) * (S.dq : ℤ) ≤ (S.q : ℤ) := by
    simpa using mul_le_mul_of_nonneg_left hdqZ hqZ
  unfold NS.W0
  rw [hP, hL]
  simp only [Int.natCast_one, one_mul]
  linarith

/-- **Minimal left part**: if `|L| = q` then `W ≥ 0`. -/
theorem W_nonneg_of_L_card_eq_q (hq2 : 2 ≤ S.q) (hL : S.L.card = S.q) :
    0 ≤ S.W := by
  have hW0 := W0_nonneg_of_L_card_eq_q hq2 hL
  have h := S.wilf_eq_pq_add_W0
  rw [hL] at h
  simp at h
  linarith

/-- **Minimal left part**: if `|L| = q` then the pointwise completion
inequality holds. -/
theorem completion_of_L_card_eq_q (hq2 : 2 ≤ S.q) (hL : S.L.card = S.q) :
    S.W0 < 0 → -(S.W0) ≤ (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
  intro hneg
  have h := W0_nonneg_of_L_card_eq_q hq2 hL
  exact absurd h (not_le.mpr hneg)

/-- TauCeti form of the minimal-left-part theorem. -/
theorem W_nonneg_of_L_card_eq_q_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq2 : 2 ≤ TauCetiPath.q S)
    (hL : (TauCetiPath.L S).card = TauCetiPath.q S) :
    0 ≤ TauCetiPath.W S := by
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S hq2
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS hproper
  have hLT : T.L = TauCetiPath.L S := by
    rw [← NS.L_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS]
  have hL' : T.L.card = T.q := by rw [hLT, hqT, hL]
  have hq2' : 2 ≤ T.q := by rw [hqT]; exact hq2
  have hW := W_nonneg_of_L_card_eq_q hq2' hL'
  rwa [← NS.W_toAddSubmonoid T, TauCetiPath.toAddSubmonoid_toNS] at hW

#print axioms alpha_eq_zero_of_L_card_eq_q
#print axioms Xlevel_eq_empty_of_L_card_eq_q
#print axioms L_subset_multiples_of_L_card_eq_q
#print axioms Dq_subset_of_L_card_eq_q
#print axioms dq_le_one_of_L_card_eq_q
#print axioms Pleft_card_eq_one_of_L_card_eq_q
#print axioms W0_nonneg_of_L_card_eq_q
#print axioms W_nonneg_of_L_card_eq_q
#print axioms completion_of_L_card_eq_q
#print axioms W_nonneg_of_L_card_eq_q_tauCeti

end FinalPackage
end NumericalSemigroup
