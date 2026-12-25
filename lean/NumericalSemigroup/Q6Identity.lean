import NumericalSemigroup.Q6Strata

/-!
# Depth-six general-profile identities on `NS`

Transfers the `q = 5` general-profile identities of `Depth5GenIdentity`
to `q = 6`, and relates `W_0 - rho` to the exact-length strata over
`B = Pleft \ {m}`.
-/

namespace NumericalSemigroup
namespace Q6

open scoped BigOperators
open Section5
open Depth5Gen

noncomputable section

/-- The paper's bound `Φ_q(n) = -C(n,3) - Σ_{r=4}^{q-1} C(n+r-2,r)`. -/
def Phi (q n : ℕ) : ℤ :=
  -(Nat.choose n 3 : ℤ) -
    ∑ r ∈ Finset.range q,
      if 4 ≤ r then (Nat.choose (n + r - 2) r : ℤ) else 0

/-- The generator set `B = Pleft \ {m}`. -/
def Bset (S : NS) : Finset ℕ := S.Pleft.erase S.mult

lemma Bset_subset_Pleft (S : NS) : Bset S ⊆ S.Pleft := Finset.erase_subset _ _

lemma Bset_subset_S (S : NS) : ∀ a ∈ Bset S, a ∈ S :=
  fun a ha => Pleft_subset_S S a (Bset_subset_Pleft S ha)

lemma Bset_ge_mult (S : NS) : ∀ a ∈ Bset S, S.mult ≤ a :=
  fun a ha => Pleft_ge_mult S a (Bset_subset_Pleft S ha)

/-- For an Apéry element, exact sums and bounded sums over `Pleft` and over
`B = Pleft \ {m}` agree. -/
lemma sumExact_Pleft_iff_Bset {S : NS} {x r : ℕ} (hx : x ∈ S.apery) :
    x ∈ sumExact S.Pleft r ↔ x ∈ sumExact (Bset S) r := by
  constructor
  · intro h
    have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      rintro ⟨hmle, hsub⟩
      rcases ((S.mem_apery).1 hx).2 with hlt | hnot
      · omega
      · exact hnot hsub
    exact sumExact_erase_mult (Pleft_subset_S S) h hnot
  · intro h
    exact sumExact_mono_subset (Bset_subset_Pleft S) h

lemma sumLe_Pleft_iff_Bset {S : NS} {x k : ℕ} (hx : x ∈ S.apery) :
    x ∈ sumLe S.Pleft k ↔ x ∈ sumLe (Bset S) k := by
  constructor
  · intro h
    rw [mem_sumLe] at h ⊢
    rcases h with ⟨r, hr, hxr⟩
    exact ⟨r, hr, (sumExact_Pleft_iff_Bset hx).1 hxr⟩
  · intro h
    rw [mem_sumLe] at h ⊢
    rcases h with ⟨r, hr, hxr⟩
    exact ⟨r, hr, (sumExact_Pleft_iff_Bset hx).2 hxr⟩

/-- The exact-length strata over `Pleft` and over `Bset` coincide. -/
lemma gStratum_Pleft_eq_Bset {S : NS} {j r : ℕ} :
    gStratum S S.Pleft j r = gStratum S (Bset S) j r := by
  ext x
  rw [mem_gStratum, mem_gStratum]
  constructor
  · rintro ⟨hxa, hxr, hshort⟩
    have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
    have hap : x ∈ S.apery := (S.mem_apery).2 (Xlevel_isApery hxX)
    refine ⟨hxa, (sumExact_Pleft_iff_Bset hap).1 hxr, ?_⟩
    rcases hshort with h0 | hs
    · exact Or.inl h0
    · exact Or.inr (fun h => hs ((sumLe_Pleft_iff_Bset hap).2 h))
  · rintro ⟨hxa, hxr, hshort⟩
    have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
    have hap : x ∈ S.apery := (S.mem_apery).2 (Xlevel_isApery hxX)
    refine ⟨hxa, (sumExact_Pleft_iff_Bset hap).2 hxr, ?_⟩
    rcases hshort with h0 | hs
    · exact Or.inl h0
    · exact Or.inr (fun h => hs ((sumLe_Pleft_iff_Bset hap).1 h))

lemma gbeta_Pleft_eq_Bset {S : NS} {j r : ℕ} :
    gbeta S S.Pleft j r = gbeta S (Bset S) j r := by
  unfold gbeta
  rw [gStratum_Pleft_eq_Bset]

/-- Total decomposable exact-strata count in level `j`. -/
def Dlevel (S : NS) (j : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 2 j, gbeta S S.Pleft j r

/-- Total number of decomposable Apéry elements. -/
def Dtot (S : NS) : ℕ :=
  ∑ j ∈ Finset.Icc 2 6, Dlevel S j

/-- Level-weighted total `J = ∑ j * Dlevel j`. -/
def Jtot (S : NS) : ℕ :=
  ∑ j ∈ Finset.Icc 2 6, j * Dlevel S j

/-- `L_p = ∑_{j=1}^{4} (j-1) p_j`. -/
def Lp (S : NS) : ℕ := S.p 2 + 2 * S.p 3 + 3 * S.p 4

/-! ## Eliahou's identities at depth six -/

lemma alpha_zero_NS (S : NS) (hq : S.q = 6) : S.alpha 0 = 1 := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have h := TauCetiPath.alpha_zero S.toAddSubmonoid hS
    (by rw [NS.q_toAddSubmonoid, hq]; norm_num)
  rwa [NS.alpha_toAddSubmonoid] at h

theorem q6_dq (S : NS) (hq : S.q = 6) :
    S.dq = 1 + S.alpha 1 + S.alpha 2 + S.alpha 3 + S.alpha 4 + S.alpha 5 + S.alpha 6 := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have h := TauCetiPath.proposition_4_5_dq_for_W0 S.toAddSubmonoid hS
    (by rw [NS.q_toAddSubmonoid, hq]; norm_num)
  rw [NS.q_toAddSubmonoid, hq] at h
  rw [NS.dq_toAddSubmonoid] at h
  simp only [NS.alpha_toAddSubmonoid] at h
  rw [show Finset.range (6 + 1) = Finset.range 7 by rfl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h0 := alpha_zero_NS S hq
  rw [h0] at h
  omega

theorem q6_L_card (S : NS) (hq : S.q = 6) :
    S.L.card = 6 + 5 * S.alpha 1 + 4 * S.alpha 2 + 3 * S.alpha 3 +
      2 * S.alpha 4 + S.alpha 5 := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have h := TauCetiPath.proposition_4_5_L_card S.toAddSubmonoid hS
    (by rw [NS.q_toAddSubmonoid, hq]; norm_num)
  rw [NS.q_toAddSubmonoid, hq, NS.L_toAddSubmonoid] at h
  simp only [NS.alpha_toAddSubmonoid] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h0 := alpha_zero_NS S hq
  rw [h0] at h
  omega

/-- The depth-six expansion of `W_0 - rho` in the Apéry counts `α_i`. -/
theorem q6_W0_sub_rho (S : NS) (hq : S.q = 6) :
    S.W0 - (S.rho : ℤ) =
      6 * ((S.Pleft.card : ℤ) - 1) +
        (5 * (S.Pleft.card : ℤ) - 6) * (S.alpha 1 : ℤ) +
        (4 * (S.Pleft.card : ℤ) - 6) * (S.alpha 2 : ℤ) +
        (3 * (S.Pleft.card : ℤ) - 6) * (S.alpha 3 : ℤ) +
        (2 * (S.Pleft.card : ℤ) - 6) * (S.alpha 4 : ℤ) +
        ((S.Pleft.card : ℤ) - 6) * (S.alpha 5 : ℤ) -
        6 * (S.alpha 6 : ℤ) := by
  have hdq := q6_dq S hq
  have hL := q6_L_card S hq
  unfold NS.W0
  rw [hq, hdq, hL]
  push_cast
  ring

lemma alpha_one_eq (S : NS) (hq : S.q = 6) : S.alpha 1 = S.p 1 - 1 := by
  have h := alpha_eq_sum_gbeta hq (j := 1) (by norm_num) (by omega)
  have hsum : (∑ r ∈ Finset.Icc 1 1, gbeta S S.Pleft 1 r) = gbeta S S.Pleft 1 1 := by
    simp
  rw [h, hsum, gbeta_one_eq_one hq]

/-- For `2 ≤ j ≤ 5`, `α_j = p_j + Dlevel j`. -/
lemma alpha_eq_p_add_Dlevel (S : NS) (hq : S.q = 6) {j : ℕ}
    (hj2 : 2 ≤ j) (hj5 : j ≤ 5) :
    S.alpha j = S.p j + Dlevel S j := by
  have h := alpha_eq_sum_gbeta hq (j := j) (by omega) (by omega)
  have hsplit : Finset.Icc 1 j = insert 1 (Finset.Icc 2 j) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 j := by simp
  rw [h, hsplit, Finset.sum_insert h1not]
  have h1 := gbeta_one_eq_level hq hj2 hj5
  unfold Dlevel
  rw [h1]

/-- `α_6 = Dlevel 6`. -/
lemma alpha_six_eq_Dlevel (S : NS) (hq : S.q = 6) :
    S.alpha 6 = Dlevel S 6 := by
  have h := alpha_eq_sum_gbeta hq (j := 6) (by norm_num) (by omega)
  have hsplit : Finset.Icc 1 6 = insert 1 (Finset.Icc 2 6) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 6 := by simp
  have hb6 : gbeta S S.Pleft 6 1 = 0 := by
    rw [show (6 : ℕ) = S.q by omega]
    exact gbeta_one_eq_top_zero
  rw [h, hsplit, Finset.sum_insert h1not, hb6]
  unfold Dlevel
  simp

/-- `W_0 - rho` in terms of the profile and the exact-strata counts `Dlevel`. -/
theorem q6_W0_sub_rho_expansion (S : NS) (hq : S.q = 6) (hp5 : S.p 5 = 0) :
    S.W0 - (S.rho : ℤ) =
      5 * (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) -
        (S.Pleft.card : ℤ) * (Lp S : ℤ) +
        ∑ j ∈ (Finset.Icc 2 6 : Finset ℕ),
          ((S.Pleft.card : ℤ) * (6 - Int.ofNat j) - 6) * ((Dlevel S j) : ℤ) := by
  classical
  have hn : (S.Pleft.card : ℤ) = (S.p 1 : ℤ) + S.p 2 + S.p 3 + S.p 4 := by
    exact_mod_cast Pleft_card_eq_profile hq hp5
  have h1 := alpha_one_eq S hq
  have h2 := alpha_eq_p_add_Dlevel S hq (j := 2) (by norm_num) (by norm_num)
  have h3 := alpha_eq_p_add_Dlevel S hq (j := 3) (by norm_num) (by norm_num)
  have h4 := alpha_eq_p_add_Dlevel S hq (j := 4) (by norm_num) (by norm_num)
  have h5 := alpha_eq_p_add_Dlevel S hq (j := 5) (by norm_num) (by norm_num)
  have h6 := alpha_six_eq_Dlevel S hq
  have hD2 : (S.p 5 : ℤ) = 0 := by exact_mod_cast hp5
  have hW := q6_W0_sub_rho S hq
  rw [h1, h2, h3, h4, h5, h6] at hW
  have hsum : (∑ j ∈ (Finset.Icc 2 6 : Finset ℕ),
        ((S.Pleft.card : ℤ) * (6 - Int.ofNat j) - 6) * ((Dlevel S j) : ℤ)) =
      (4 * (S.Pleft.card : ℤ) - 6) * ((Dlevel S 2) : ℤ) +
      (3 * (S.Pleft.card : ℤ) - 6) * ((Dlevel S 3) : ℤ) +
      (2 * (S.Pleft.card : ℤ) - 6) * ((Dlevel S 4) : ℤ) +
      ((S.Pleft.card : ℤ) - 6) * ((Dlevel S 5) : ℤ) +
      (-6 : ℤ) * ((Dlevel S 6) : ℤ) := by
    norm_num [Finset.sum_Icc_succ_top, add_assoc]
    ring
  have hp1pos : 1 ≤ S.p 1 := by
    have hp1 : S.p 1 = (S.Xlevel 1).card + 1 := by
      unfold NS.p
      rw [Plevel_one_eq (by omega : 2 ≤ S.q),
        Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]
    omega
  have hp1sub : ((S.p 1 - 1 : ℕ) : ℤ) = (S.p 1 : ℤ) - 1 := by
    rw [Nat.cast_sub hp1pos]
    norm_num
  have hWR := hW
  push_cast at hWR
  rw [hD2, hp1sub] at hWR
  rw [hWR, hsum]
  unfold Lp
  rw [hn]
  push_cast
  ring

/-! ## Apéry cardinality `m = n + D + p_6` -/

lemma Xlevel_zero_eq (S : NS) : S.Xlevel 0 = {0} := by
  ext x
  rw [S.mem_Xlevel]
  constructor
  · rintro ⟨hxAp, hlev⟩
    have hxS := ((S.mem_apery).1 hxAp).1
    have hxlt : x < S.mult - S.rho := by
      simpa using hlev.2
    by_contra hx0
    have hxne : x ≠ 0 := by
      intro h
      exact hx0 (Finset.mem_singleton.mpr h)
    have hxpos : 0 < x := Nat.pos_of_ne_zero hxne
    have hxge := S.mult_le hxS hxpos
    have := S.rho_lt_mult
    omega
  · intro hx
    have hx0 : x = 0 := Finset.mem_singleton.mp hx
    subst hx0
    refine ⟨(S.mem_apery).2 (S.isApery_zero), ?_⟩
    unfold NS.inLevel
    have := S.rho_lt_mult
    have := S.mult_pos
    omega

lemma Xlevel_six_filter_prim (S : NS) (hq : S.q = 6) :
    (S.Xlevel 6).filter (fun x => x ∈ S.primitives) = S.Plevel 6 := by
  ext x
  simp only [Finset.mem_filter, NS.mem_Plevel]
  constructor
  · rintro ⟨hxX, hxprim⟩
    exact ⟨Xlevel_mem_S hxX, ((S.mem_Xlevel).1 hxX).2, hxprim⟩
  · rintro ⟨hxS, hlev, hxprim⟩
    refine ⟨(S.mem_Xlevel).2 ⟨(S.mem_apery).2 ⟨hxS, ?_⟩, hlev⟩, hxprim⟩
    by_cases hlt : x < S.mult
    · exact Or.inl hlt
    · right
      intro hsub
      have hxprim' := (S.mem_primitives).1 hxprim
      have hlev1 : S.inLevel 1 S.mult := by
        unfold NS.inLevel
        have := S.rho_lt_mult
        have := S.mult_pos
        omega
      have hxm : x ≠ S.mult := by
        intro h
        have hqlev : S.inLevel 6 S.mult := by
          rw [h] at hlev
          exact hlev
        exact absurd (inLevel_unique hlev1 hqlev) (by norm_num)
      have hxge : S.mult ≤ x :=
        S.mult_le hxS (level_lower_pos (by norm_num) hlev)
      have hpos : 0 < x - S.mult := by omega
      exact hxprim'.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos
        (by omega : x = S.mult + (x - S.mult))

lemma Xlevel_six_filter_not_prim (S : NS) (hq : S.q = 6) :
    (S.Xlevel 6).filter (fun x => x ∉ S.primitives) = S.XqMinusP := by
  ext x
  unfold NS.XqMinusP
  rw [← hq]

lemma Xlevel6_card_eq (S : NS) (hq : S.q = 6) :
    (S.Xlevel 6).card = S.alpha 6 + S.p 6 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S.Xlevel 6) (p := fun x => x ∈ S.primitives)
  have h1 := Xlevel_six_filter_prim S hq
  have h2 := Xlevel_six_filter_not_prim S hq
  have hα6 : S.alpha 6 = S.XqMinusP.card := by
    unfold NS.alpha
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [h1, h2, ← hα6] at hsplit
  unfold NS.p
  omega

lemma apery_eq_biUnion_Xlevel (S : NS) (hq : S.q = 6) :
    S.apery = (Finset.range 7).biUnion S.Xlevel := by
  ext x
  constructor
  · intro hx
    have hap := (S.mem_apery).1 hx
    obtain ⟨j, hj6, hlev⟩ := Depth5Bands.exists_level_of_apery (S := S) hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
      (S.mem_Xlevel).2 ⟨hx, hlev⟩⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, -, hxj⟩
    exact ((S.mem_Xlevel).1 hxj).1

lemma apery_card_eq_sum_Xlevel (S : NS) (hq : S.q = 6) :
    S.mult = ∑ j ∈ Finset.range 7, (S.Xlevel j).card := by
  rw [← S.apery_card, apery_eq_biUnion_Xlevel S hq, Finset.card_biUnion]
  intro i hi j hj hij
  exact Finset.disjoint_left.mpr (fun x hxi hxj =>
    hij (inLevel_unique ((S.mem_Xlevel).1 hxi).2 ((S.mem_Xlevel).1 hxj).2))

/-- Apéry cardinality at depth six: `m = 1 + ∑_{i=1}^6 α_i + p_6`. -/
lemma mult_eq_sum_alpha_p6 (S : NS) (hq : S.q = 6) :
    S.mult = 1 + S.alpha 1 + S.alpha 2 + S.alpha 3 +
      S.alpha 4 + S.alpha 5 + S.alpha 6 + S.p 6 := by
  have hap := apery_card_eq_sum_Xlevel S hq
  have hsum : (∑ j ∈ Finset.range 7, (S.Xlevel j).card) =
      (S.Xlevel 0).card + (S.Xlevel 1).card + (S.Xlevel 2).card +
        (S.Xlevel 3).card + (S.Xlevel 4).card + (S.Xlevel 5).card +
        (S.Xlevel 6).card := by
    norm_num [Finset.sum_range_succ, add_assoc]
  rw [hsum] at hap
  have h0 : (S.Xlevel 0).card = 1 := by rw [Xlevel_zero_eq]; simp
  have h1 : S.alpha 1 = (S.Xlevel 1).card := by unfold NS.alpha; rw [ite_eq_left (by omega)]
  have h2 : S.alpha 2 = (S.Xlevel 2).card := by unfold NS.alpha; rw [ite_eq_left (by omega)]
  have h3 : S.alpha 3 = (S.Xlevel 3).card := by unfold NS.alpha; rw [ite_eq_left (by omega)]
  have h4 : S.alpha 4 = (S.Xlevel 4).card := by unfold NS.alpha; rw [ite_eq_left (by omega)]
  have h5 : S.alpha 5 = (S.Xlevel 5).card := by unfold NS.alpha; rw [ite_eq_left (by omega)]
  have h6 := Xlevel6_card_eq S hq
  rw [h0, ← h1, ← h2, ← h3, ← h4, ← h5, h6] at hap
  omega

/-- `m = n + D + p_6`, where `D = ∑_{j=2}^6 Dlevel j`. -/
theorem mult_eq_n_add_Dtrace (S : NS) (hq : S.q = 6) (hp5 : S.p 5 = 0) :
    S.mult = S.Pleft.card + Dtot S + S.p 6 := by
  classical
  have hap := mult_eq_sum_alpha_p6 S hq
  have hn := Pleft_card_eq_profile hq hp5
  have h1 := alpha_one_eq S hq
  have h2 := alpha_eq_p_add_Dlevel S hq (j := 2) (by norm_num) (by norm_num)
  have h3 := alpha_eq_p_add_Dlevel S hq (j := 3) (by norm_num) (by norm_num)
  have h4 := alpha_eq_p_add_Dlevel S hq (j := 4) (by norm_num) (by norm_num)
  have h5 := alpha_eq_p_add_Dlevel S hq (j := 5) (by norm_num) (by norm_num)
  have h6 := alpha_six_eq_Dlevel S hq
  have hDsum : Dtot S = Dlevel S 2 + Dlevel S 3 + Dlevel S 4 + Dlevel S 5 + Dlevel S 6 := by
    unfold Dtot
    norm_num [Finset.sum_Icc_succ_top, add_assoc]
  rw [h1, h2, h3, h4, h5, h6] at hap
  have hp5' := hp5
  rw [hp5'] at hap
  have hp1pos : 1 ≤ S.p 1 := by
    have hp1 : S.p 1 = (S.Xlevel 1).card + 1 := by
      unfold NS.p
      rw [Plevel_one_eq (by omega : 2 ≤ S.q),
        Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]
    omega
  rw [hDsum]
  omega

lemma mult_ge_n_add_Dtrace (S : NS) (hq : S.q = 6) (hp5 : S.p 5 = 0) :
    S.Pleft.card + Dtot S ≤ S.mult := by
  have h := mult_eq_n_add_Dtrace S hq hp5
  omega

end

end Q6
end NumericalSemigroup
