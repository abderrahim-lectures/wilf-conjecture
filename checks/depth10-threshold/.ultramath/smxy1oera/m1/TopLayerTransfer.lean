import NumericalSemigroup.GeneralQ4Reductions

/-!
# Semigroup-level top-layer transfer (Theorem 4.2 of general-profiles)

For a numerical semigroup `S` of depth `q ≥ 4` and top-layer primitive count
`s = p_{q-1} > 0`, we construct the cutoff semigroup

  U = <P_1 ∪ ... ∪ P_{q-2}> ∪ [c, ∞)

and prove that `U` has the same `m, c, q, rho`, profile
`(p_1, ..., p_{q-2}, 0)`, `n_U = n - s`, and the exact transfer identity

  W_0(S) - W_0(U) = s (|L(U)| + n) - q (d_q(S) - d_q(U)),

with `0 ≤ d_q(S) - d_q(U) ≤ s (p_1 + p_2)` and the chain bound

  |L(U)| ≥ 1 + ∑_{j=1}^{q-2} (q-j) p_j.

No `sorry`, `admit`, `native_decide`, or added axioms.
-/

namespace NumericalSemigroup
namespace TopLayerTransfer

open scoped BigOperators
open Section5
open GeneralQ4Reductions

noncomputable section

variable {S : NS}

/-- The left primitives except the top level `P_{q-1}`. -/
noncomputable def topA (S : NS) : Finset ℕ :=
  S.Pleft \ S.Plevel (S.q - 1)

lemma mem_topA {x : ℕ} :
    x ∈ topA S ↔ x ∈ S.Pleft ∧ x ∉ S.Plevel (S.q - 1) := by
  unfold topA
  exact Finset.mem_sdiff

lemma Plevel_subset_Pleft_aux (S : NS) {j x : ℕ} (hj1 : 1 ≤ j)
    (hjq : j ≤ S.q - 1) (hx : x ∈ S.Plevel j) : x ∈ S.Pleft := by
  have hx' := (S.mem_Plevel).1 hx
  have hprim : x ∈ S.primitives := hx'.2.2
  have hxc : x < S.conductor := by
    have hlev := hx'.2.1
    unfold NS.inLevel at hlev
    have hstep : j + 1 ≤ S.q := by omega
    have hle : (j + 1) * S.mult ≤ S.q * S.mult :=
      Nat.mul_le_mul_right S.mult hstep
    have hsub : (j + 1) * S.mult - S.rho ≤ S.q * S.mult - S.rho :=
      Nat.sub_le_sub_right hle S.rho
    have hc := S.conductor_eq_q_mul_sub_rho
    omega
  exact (S.mem_Pleft).2 ⟨hprim, hxc⟩

lemma Plevel_qminus1_subset_Pleft (S : NS) (hq : 2 ≤ S.q) :
    S.Plevel (S.q - 1) ⊆ S.Pleft := by
  intro x hx
  exact Plevel_subset_Pleft_aux S (by omega) (by omega) hx

lemma topA_subset_S (S : NS) : ∀ a ∈ topA S, a ∈ S := by
  intro a ha
  have ha' := (mem_topA).1 ha
  exact (S.mem_primitives).1 ((S.mem_Pleft).1 ha'.1).1 |>.1

lemma topA_ge_mult (S : NS) : ∀ a ∈ topA S, S.mult ≤ a := by
  intro a ha
  have ha' := (mem_topA).1 ha
  have hprim := (S.mem_primitives).1 ((S.mem_Pleft).1 ha'.1).1
  exact S.mult_le hprim.1 hprim.2.1

lemma mult_mem_topA (S : NS) (hq : 3 ≤ S.q) : S.mult ∈ topA S := by
  rw [mem_topA]
  refine ⟨?_, ?_⟩
  · have hm1 : S.mult ∈ S.Plevel 1 := mult_mem_Plevel_one S S.q_pos
    exact Plevel_subset_Pleft_aux S (by omega) (by omega) hm1
  · intro hmem
    have h1 : S.mult ∈ S.Plevel 1 := mult_mem_Plevel_one S S.q_pos
    have hneq : (1 : ℕ) ≠ S.q - 1 := by omega
    exact (Finset.disjoint_left.mp (Plevel_disjoint_levels S hneq)) h1 hmem

/-- The top-layer cutoff semigroup `U = <P_1 ∪ ... ∪ P_{q-2}> ∪ [c,∞)`. -/
noncomputable def topDelete (S : NS) (hq : 4 ≤ S.q) : NS :=
  cutoffNS S (topA S) (topA_subset_S S) (topA_ge_mult S)

lemma topDelete_conductor (hq : 4 ≤ S.q) :
    (topDelete S hq).conductor = S.conductor :=
  cutoffNS_conductor S (topA S) (topA_subset_S S) (topA_ge_mult S)

lemma topDelete_mult (hq : 4 ≤ S.q) :
    (topDelete S hq).mult = S.mult := by
  apply cutoffNS_mult S (topA S) (topA_subset_S S) (topA_ge_mult S)
  exact mult_mem_topA S (by omega)

lemma topDelete_q (hq : 4 ≤ S.q) :
    (topDelete S hq).q = S.q :=
  cutoffNS_q S (topA S) (topA_subset_S S) (topA_ge_mult S) (mult_mem_topA S (by omega))

lemma topDelete_rho (hq : 4 ≤ S.q) :
    (topDelete S hq).rho = S.rho :=
  cutoffNS_rho S (topA S) (topA_subset_S S) (topA_ge_mult S) (mult_mem_topA S (by omega))

lemma topDelete_inLevel (hq : 4 ≤ S.q) (j x : ℕ) :
    (topDelete S hq).inLevel j x ↔ S.inLevel j x := by
  unfold NS.inLevel
  rw [topDelete_mult hq, topDelete_rho hq]

lemma topDelete_Pleft (hq : 4 ≤ S.q) :
    (topDelete S hq).Pleft = topA S := by
  apply cutoffNS_Pleft_eq S (topA S) (topA_subset_S S) (topA_ge_mult S)
  · intro a ha
    exact ((S.mem_Pleft).1 ((mem_topA).1 ha).1).2
  · intro a ha
    exact (S.mem_primitives).1 ((S.mem_Pleft).1 ((mem_topA).1 ha).1).1

lemma list_sum_mem_S_of_prim {l : List ℕ} (hl : ∀ p ∈ l, S.IsPrimitive p) : l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons a t ih =>
      have ha : a ∈ S := (hl a (by simp)).1
      have ht : ∀ p ∈ t, S.IsPrimitive p := fun p hp => hl p (by simp [hp])
      rw [List.sum_cons]
      exact S.add_mem ha (ih ht)

lemma list_sum_pos_of_prim {l : List ℕ} (hl : ∀ p ∈ l, S.IsPrimitive p)
    (hne : l ≠ []) : 0 < l.sum := by
  cases l with
  | nil => contradiction
  | cons a t =>
      have hapos : 0 < a := (hl a (by simp)).2.1
      have hsum_nonneg : 0 ≤ t.sum := Nat.zero_le _
      rw [List.sum_cons]
      omega

lemma S_cases_U_or_topP (hq : 4 ≤ S.q) :
    ∀ x < S.conductor, x ∈ S → x ∈ topDelete S hq ∨ x ∈ S.Plevel (S.q - 1) := by
  intro x hxc hxS
  by_cases hx0 : x = 0
  · subst hx0
    left
    exact (topDelete S hq).zero_mem
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    obtain ⟨l, hprim, hsum⟩ := exists_list_primitives S hxS
    by_cases hallA : ∀ p ∈ l, p ∈ topA S
    · left
      have hmem : l.sum ∈ sumExact (topA S) l.length :=
        list_sum_mem_sumExact (A := topA S) hallA
      have hxU : x ∈ topDelete S hq := by
        change x ∈ cutoffCarrier S (topA S)
        exact Or.inr ⟨l.length, by simpa [hsum] using hmem⟩
      exact hxU
    · right
      simp only [not_forall, not_imp, not_not] at hallA
      obtain ⟨p, hp, hpA⟩ := hallA
      have hpS : p ∈ S := (hprim p hp).1
      have hppos : 0 < p := (hprim p hp).2.1
      have hpPleft : p ∈ S.Pleft := by
        refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 (hprim p hp), ?_⟩
        have hple : p ≤ x := by
          have := List.le_sum_of_mem hp
          omega
        omega
      have hpTopP : p ∈ S.Plevel (S.q - 1) := by
        have hpnotA : p ∉ topA S := hpA
        rw [mem_topA] at hpnotA
        push Not at hpnotA
        exact hpnotA hpPleft
      cases l with
      | nil => simp at hp
      | cons a t =>
          cases t with
          | nil =>
              have hxa : x = a := by simpa using hsum.symm
              have hp_eq : p = a := by simpa using hp
              have hap : a = p := hp_eq.symm
              rw [hxa, hap]
              exact hpTopP
          | cons b t' =>
              -- l has at least two elements; split p out and bound the rest
              have hl_ne : (a :: b :: t') ≠ [] := by simp
              have hrest_mem : ((a :: b :: t').erase p).sum ∈ S := by
                apply list_sum_mem_S_of_prim
                intro q hq
                exact hprim q (List.mem_of_mem_erase hq)
              have hrest_pos : 0 < ((a :: b :: t').erase p).sum := by
                apply list_sum_pos_of_prim
                · intro q hq
                  exact hprim q (List.mem_of_mem_erase hq)
                · apply List.ne_nil_of_length_pos
                  have hlen := List.length_erase_of_mem hp
                  have hlen2 : 2 ≤ (a :: b :: t').length := by simp
                  omega
              have hrest_ge : S.mult ≤ ((a :: b :: t').erase p).sum :=
                S.mult_le hrest_mem hrest_pos
              have hsum_split : p + ((a :: b :: t').erase p).sum = x := by
                have := sum_eq_add_sum_erase (a :: b :: t') p hp
                rw [← hsum]
                exact this.symm
              have hp_ge : (S.q - 1) * S.mult - S.rho ≤ p := by
                have := ((S.mem_Plevel).1 hpTopP).2.1
                exact this.1
              have hc := S.conductor_eq_q_mul_sub_rho
              have hq1 : 1 ≤ S.q := by omega
              have hmul : (S.q - 1) * S.mult + S.mult = S.q * S.mult := by
                calc (S.q - 1) * S.mult + S.mult
                    = (S.q - 1) * S.mult + 1 * S.mult := by ring
                  _ = (S.q - 1 + 1) * S.mult := by rw [Nat.add_mul]
                  _ = S.q * S.mult := by rw [show S.q - 1 + 1 = S.q by omega]
              omega

lemma topDelete_Plevel_eq (hq : 4 ≤ S.q) {j : ℕ} (hj1 : 1 ≤ j) (hjq : j ≤ S.q - 2) :
    (topDelete S hq).Plevel j = S.Plevel j := by
  classical
  ext x
  rw [NS.mem_Plevel, NS.mem_Plevel]
  constructor
  · rintro ⟨hxU, hxlevU, hxprimU⟩
    have hxlevS : S.inLevel j x := (topDelete_inLevel hq j x).mp hxlevU
    have hxS : x ∈ S := cutoffNS_subset S (topA S) (topA_subset_S S) (topA_ge_mult S) hxU
    have hxprimS : x ∈ S.primitives := by
      rw [NS.mem_primitives]
      have hxprimU' := (NS.mem_primitives).1 hxprimU
      refine ⟨hxS, hxprimU'.2.1, ?_⟩
      intro y z hy hz hypos hzpos heq
      have hxc : x < S.conductor := by
        have hlev := hxlevS
        unfold NS.inLevel at hlev
        have hstep : j + 1 ≤ S.q := by omega
        have hle : (j + 1) * S.mult ≤ S.q * S.mult :=
          Nat.mul_le_mul_right S.mult hstep
        have hsub : (j + 1) * S.mult - S.rho ≤ S.q * S.mult - S.rho :=
          Nat.sub_le_sub_right hle S.rho
        have hc := S.conductor_eq_q_mul_sub_rho
        omega
      have hyc : y < S.conductor := by omega
      have hzc : z < S.conductor := by omega
      have hyU : y ∈ topDelete S hq := by
        rcases S_cases_U_or_topP hq y hyc hy with hU | hP
        · exact hU
        · exfalso
          have hyge := ((S.mem_Plevel).1 hP).2.1.1
          have hxlt : x < (S.q - 1) * S.mult - S.rho := by
            have hlev := hxlevS
            unfold NS.inLevel at hlev
            have hstep : (j + 1) * S.mult ≤ (S.q - 1) * S.mult :=
              Nat.mul_le_mul_right S.mult (by omega)
            have hsub : (j + 1) * S.mult - S.rho ≤ (S.q - 1) * S.mult - S.rho :=
              Nat.sub_le_sub_right hstep S.rho
            omega
          omega
      have hzU : z ∈ topDelete S hq := by
        rcases S_cases_U_or_topP hq z hzc hz with hU | hP
        · exact hU
        · exfalso
          have hzge := ((S.mem_Plevel).1 hP).2.1.1
          have hxlt : x < (S.q - 1) * S.mult - S.rho := by
            have hlev := hxlevS
            unfold NS.inLevel at hlev
            have hstep : (j + 1) * S.mult ≤ (S.q - 1) * S.mult :=
              Nat.mul_le_mul_right S.mult (by omega)
            have hsub : (j + 1) * S.mult - S.rho ≤ (S.q - 1) * S.mult - S.rho :=
              Nat.sub_le_sub_right hstep S.rho
            omega
          omega
      exact hxprimU'.2.2 y z hyU hzU hypos hzpos heq
    refine ⟨hxS, hxlevS, hxprimS⟩
  · rintro ⟨hxS, hxlevS, hxprimS⟩
    have hxP : x ∈ S.Pleft :=
      Plevel_subset_Pleft_aux S hj1 (by omega) ((S.mem_Plevel).2 ⟨hxS, hxlevS, hxprimS⟩)
    have hxnotTop : x ∉ S.Plevel (S.q - 1) := by
      intro hmem
      have hdisj : Disjoint (S.Plevel j) (S.Plevel (S.q - 1)) :=
        Plevel_disjoint_levels S (show j ≠ S.q - 1 by omega)
      exact (Finset.disjoint_left.mp hdisj) ((S.mem_Plevel).2 ⟨hxS, hxlevS, hxprimS⟩) hmem
    have hxA : x ∈ topA S := (mem_topA).2 ⟨hxP, hxnotTop⟩
    have hxU : x ∈ topDelete S hq := by
      change x ∈ cutoffCarrier S (topA S)
      exact Or.inr ⟨1, mem_sumExact_one.mpr hxA⟩
    have hxlevU : (topDelete S hq).inLevel j x := (topDelete_inLevel hq j x).mpr hxlevS
    have hxprimU : x ∈ (topDelete S hq).primitives := by
      rw [NS.mem_primitives]
      have hxprim := (S.mem_primitives).1 hxprimS
      refine ⟨hxU, hxprim.2.1, ?_⟩
      intro y z hy hz hypos hzpos heq
      exact hxprim.2.2 y z
        (cutoffNS_subset S (topA S) (topA_subset_S S) (topA_ge_mult S) hy)
        (cutoffNS_subset S (topA S) (topA_subset_S S) (topA_ge_mult S) hz)
        hypos hzpos heq
    exact ⟨hxU, hxlevU, hxprimU⟩


/-- Primitive elements in levels `1,...,q-1` lie below the conductor. -/
lemma Plevel_lt_conductor_aux (S : NS) {j : ℕ}
    (hj1 : 1 ≤ j) (hjq : j ≤ S.q - 1) {x : ℕ} (hx : x ∈ S.Plevel j) :
    x < S.conductor := by
  have hlev := ((S.mem_Plevel).1 hx).2.1
  have hup := hlev.2
  have hc := S.conductor_eq_q_mul_sub_rho
  have hstep : j + 1 ≤ S.q := by omega
  have hmul : (j + 1) * S.mult ≤ S.q * S.mult :=
    Nat.mul_le_mul_right S.mult hstep
  omega

/-- The left primitive set is the disjoint union of levels `1,...,q-1`. -/
lemma Pleft_eq_biUnion_Plevel_aux (S : NS) (hq : 2 ≤ S.q) :
    S.Pleft = (Finset.Icc 1 (S.q - 1)).biUnion S.Plevel := by
  ext x
  constructor
  · intro hx
    rcases (S.mem_Pleft).1 hx with ⟨hxprimMem, hxltc⟩
    have hxprim := (S.mem_primitives).1 hxprimMem
    have hxS := hxprim.1
    have hxpos := hxprim.2.1
    let j := (x + S.rho) / S.mult
    have hm := S.mult_pos
    have hdiv := Nat.div_add_mod (x + S.rho) S.mult
    have hmod := Nat.mod_lt (x + S.rho) hm
    have hj : j * S.mult + (x + S.rho) % S.mult = x + S.rho := by
      simpa [j, Nat.mul_comm] using hdiv
    have hxceq : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
    have hjlt : j < S.q := by
      rw [Nat.div_lt_iff_lt_mul hm]
      omega
    have hj1 : 1 ≤ j := by
      rw [Nat.le_div_iff_mul_le hm]
      have hmx : S.mult ≤ x := S.mult_le hxS hxpos
      simp only [one_mul]
      omega
    have hin : S.inLevel j x := by
      unfold NS.inLevel
      have := S.rho_lt_mult
      have hstep : (j + 1) * S.mult = j * S.mult + S.mult := by ring
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩,
      (S.mem_Plevel).2 ⟨hxS, hin, hxprimMem⟩⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hj' := Finset.mem_Icc.mp hj
    exact (S.mem_Pleft).2 ⟨(S.mem_Plevel).1 hxj |>.2.2,
      Plevel_lt_conductor_aux S hj'.1 hj'.2 hxj⟩

lemma topDelete_Plevel_top_eq_empty (hq : 4 ≤ S.q) :
    (topDelete S hq).Plevel (S.q - 1) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hx' := ((topDelete S hq).mem_Plevel).1 hx
  have hxU : x ∈ topDelete S hq := hx'.1
  have hxlevU : (topDelete S hq).inLevel (S.q - 1) x := hx'.2.1
  have hxprimU : x ∈ (topDelete S hq).primitives := hx'.2.2
  have hxlevS : S.inLevel (S.q - 1) x := (topDelete_inLevel hq (S.q - 1) x).mp hxlevU
  have hxc : x < S.conductor := by
    have hup := hxlevS.2
    have hc := S.conductor_eq_q_mul_sub_rho
    have hq1 : 1 ≤ S.q := by omega
    have hmul : (S.q - 1 + 1) * S.mult = S.q * S.mult := by
      rw [show S.q - 1 + 1 = S.q by omega]
    rw [hmul] at hup
    omega
  have hxPU : x ∈ (topDelete S hq).Pleft :=
    ((topDelete S hq).mem_Pleft).2 ⟨hxprimU, by rwa [topDelete_conductor hq]⟩
  rw [topDelete_Pleft hq] at hxPU
  have hxPleft : x ∈ S.Pleft := ((mem_topA).1 hxPU).1
  have hxnot : x ∉ S.Plevel (S.q - 1) := ((mem_topA).1 hxPU).2
  have hmem := hxPleft
  rw [Pleft_eq_biUnion_Plevel_aux S (by omega)] at hmem
  rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hxj⟩
  have hj' := Finset.mem_Icc.mp hj
  have hxjlev : S.inLevel j x := ((S.mem_Plevel).1 hxj).2.1
  have hjeq : j = S.q - 1 := inLevel_unique hxjlev hxlevS
  rw [hjeq] at hxj
  exact hxnot hxj

lemma topDelete_Pleft_card (hq : 4 ≤ S.q) :
    (topDelete S hq).Pleft.card = S.Pleft.card - S.p (S.q - 1) := by
  rw [topDelete_Pleft hq]
  exact Finset.card_sdiff_of_subset (Plevel_qminus1_subset_Pleft S (by omega))

lemma topDelete_Pleft_eq_sum (hq : 4 ≤ S.q) :
    (topDelete S hq).Pleft.card = ∑ j ∈ Finset.Icc 1 (S.q - 2), S.p j := by
  rw [topDelete_Pleft hq]
  unfold topA
  rw [Finset.card_sdiff_of_subset (Plevel_qminus1_subset_Pleft S (by omega))]
  have hP := Pleft_eq_biUnion_Plevel_aux S (by omega)
  have hsum : S.Pleft.card = ∑ j ∈ Finset.Icc 1 (S.q - 1), S.p j := by
    conv_lhs => rw [hP]
    rw [Finset.card_biUnion]
    · rfl
    · intro i hi j hj hij
      exact Finset.disjoint_left.mpr (fun x hxi hxj =>
        hij (inLevel_unique ((S.mem_Plevel).1 hxi).2.1 ((S.mem_Plevel).1 hxj).2.1))
  rw [hsum]
  have hpc : (S.Plevel (S.q - 1)).card = S.p (S.q - 1) := rfl
  rw [hpc]
  have hq3 : S.q - 1 = S.q - 2 + 1 := by omega
  have hIcc : Finset.Icc 1 (S.q - 1) = Finset.Icc 1 (S.q - 2 + 1) := by rw [hq3]
  rw [hIcc, Finset.sum_Icc_succ_top (by omega : 1 ≤ S.q - 2 + 1)]
  have hp : S.p (S.q - 2 + 1) = S.p (S.q - 1) := by rw [← hq3]
  rw [hp]
  omega

lemma topDelete_L_eq (hq : 4 ≤ S.q) :
    S.L = (topDelete S hq).L ∪ S.Plevel (S.q - 1) ∧
      Disjoint (topDelete S hq).L (S.Plevel (S.q - 1)) := by
  constructor
  · ext x
    constructor
    · intro hxL
      have hx' := (S.mem_L).1 hxL
      rcases S_cases_U_or_topP hq x hx'.2 hx'.1 with hU | hP
      · exact Finset.mem_union_left _ (((topDelete S hq).mem_L).2 ⟨hU, by
          rw [topDelete_conductor hq]; exact hx'.2⟩)
      · exact Finset.mem_union_right _ hP
    · intro hx
      rcases Finset.mem_union.mp hx with hxU | hxP
      · have h := ((topDelete S hq).mem_L).1 hxU
        have hlt : x < S.conductor := by
          rw [← topDelete_conductor hq]
          exact h.2
        exact (S.mem_L).2 ⟨cutoffNS_subset S (topA S) (topA_subset_S S) (topA_ge_mult S) h.1, hlt⟩
      · have h := (S.mem_Plevel).1 hxP
        exact (S.mem_L).2 ⟨h.1, Plevel_lt_conductor_aux S (by omega) (by omega) hxP⟩
  · rw [Finset.disjoint_left]
    intro x hxU hxP
    have hxU' := ((topDelete S hq).mem_L).1 hxU
    have hxprimS := ((S.mem_Plevel).1 hxP).2.2
    have hxprim := (S.mem_primitives).1 hxprimS
    have hxPU : x ∈ (topDelete S hq).Pleft := by
      apply ((topDelete S hq).mem_Pleft).2
      refine ⟨?_, ?_⟩
      · rw [NS.mem_primitives]
        refine ⟨hxU'.1, hxprim.2.1, ?_⟩
        intro y z hy hz hypos hzpos heq
        exact hxprim.2.2 y z
          (cutoffNS_subset S (topA S) (topA_subset_S S) (topA_ge_mult S) hy)
          (cutoffNS_subset S (topA S) (topA_subset_S S) (topA_ge_mult S) hz)
          hypos hzpos heq
      · rw [topDelete_conductor hq]
        exact Plevel_lt_conductor_aux S (by omega) (by omega) hxP
    rw [topDelete_Pleft hq] at hxPU
    exact ((mem_topA).1 hxPU).2 hxP

lemma topDelete_L_card (hq : 4 ≤ S.q) :
    S.L.card = (topDelete S hq).L.card + S.p (S.q - 1) := by
  have h := topDelete_L_eq hq
  have hcard := congrArg Finset.card h.1
  rw [Finset.card_union_of_disjoint h.2] at hcard
  simpa [NS.p] using hcard

lemma topDelete_Dq_subset (hq : 4 ≤ S.q) :
    (topDelete S hq).Dq ⊆ S.Dq := by
  intro x hx
  have hx' := ((topDelete S hq).mem_Dq).1 hx
  have hxU : x ∈ topDelete S hq := hx'.1
  have hxlevU : (topDelete S hq).inLevel (topDelete S hq).q x := hx'.2.1
  have hxnotprimU : x ∉ (topDelete S hq).primitives := hx'.2.2
  have hxS : x ∈ S := cutoffNS_subset S (topA S) (topA_subset_S S) (topA_ge_mult S) hxU
  have hxlevS : S.inLevel S.q x := by
    rw [topDelete_q hq] at hxlevU
    exact (topDelete_inLevel hq S.q x).mp hxlevU
  have hxnotprimS : x ∉ S.primitives := by
    intro hxprimS
    apply hxnotprimU
    rw [NS.mem_primitives]
    have hxprim := (S.mem_primitives).1 hxprimS
    refine ⟨hxU, hxprim.2.1, ?_⟩
    intro y z hy hz hypos hzpos heq
    exact hxprim.2.2 y z
      (cutoffNS_subset S (topA S) (topA_subset_S S) (topA_ge_mult S) hy)
      (cutoffNS_subset S (topA S) (topA_subset_S S) (topA_ge_mult S) hz)
      hypos hzpos heq
  exact (S.mem_Dq).2 ⟨hxS, hxlevS, hxnotprimS⟩

lemma Plevel_qminus1_ge (hq : 4 ≤ S.q) {x : ℕ} (hx : x ∈ S.Plevel (S.q - 1)) :
    (S.q - 1) * S.mult - S.rho ≤ x :=
  ((S.mem_Plevel).1 hx).2.1.1

lemma Plevel_qminus2_lt_conductor_sub_mult (hq : 4 ≤ S.q) {x : ℕ}
    (hx : x ∈ S.Plevel (S.q - 1)) : x < S.conductor :=
  Plevel_lt_conductor_aux S (by omega) (by omega) hx

lemma topDelete_Dq_subset_sumset (hq : 4 ≤ S.q) :
    S.Dq \ (topDelete S hq).Dq ⊆
      sumset (S.Plevel (S.q - 1)) (S.Plevel 1 ∪ S.Plevel 2) := by
  intro x hx
  rw [Finset.mem_sdiff] at hx
  rcases hx with ⟨hxDqS, hxnotU⟩
  have hxDq := (S.mem_Dq).1 hxDqS
  have hxS : x ∈ S := hxDq.1
  have hxlev : S.inLevel S.q x := hxDq.2.1
  have hxnotprim : x ∉ S.primitives := hxDq.2.2
  have hxpos : 0 < x := by
    have hlow : S.conductor ≤ x := by
      have := hxlev.1
      rw [S.conductor_eq_q_mul_sub_rho]
      exact this
    have hcpos := S.conductor_pos
    omega
  have hdec : ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
    by_contra hno
    apply hxnotprim
    rw [NS.mem_primitives]
    refine ⟨hxS, hxpos, ?_⟩
    intro y z hy hz hypos hzpos heq
    exact hno ⟨y, z, hy, hz, hypos, hzpos, heq⟩
  rcases hdec with ⟨y, z, hyS, hzS, hypos, hzpos, hxeq⟩
  have hupper : x < S.conductor + S.mult := by
    have hup := hxlev.2
    have hqsucc := S.q_succ_mul_sub_rho
    rw [← hqsucc]
    exact hup
  have hxU : x ∈ topDelete S hq := by
    change x ∈ cutoffCarrier S (topA S)
    exact Or.inl (by rw [S.conductor_eq_q_mul_sub_rho]; exact hxlev.1)
  have hxprimU : x ∈ (topDelete S hq).primitives := by
    by_contra hxnotprimU
    apply hxnotU
    rw [NS.mem_Dq]
    refine ⟨hxU, ?_, hxnotprimU⟩
    rw [topDelete_q hq]
    exact (topDelete_inLevel hq S.q x).mpr hxlev
  have hsome : y ∉ topDelete S hq ∨ z ∉ topDelete S hq := by
    by_contra h
    push Not at h
    have hxU' : x ∈ topDelete S hq := by
      change x ∈ cutoffCarrier S (topA S)
      rw [hxeq]
      exact cutoffCarrier_add h.1 h.2
    have hxprimU' := (NS.mem_primitives).1 hxprimU
    exact hxprimU'.2.2 y z h.1 h.2 hypos hzpos hxeq
  have hc_sub : S.conductor - S.mult = (S.q - 1) * S.mult - S.rho := by
    have hc := S.conductor_eq_q_mul_sub_rho
    have hqeq : S.q = (S.q - 1) + 1 := by omega
    have hrho := S.rho_lt_mult
    have hm := S.mult_pos
    rw [hc]
    conv_lhs => rw [hqeq, Nat.add_mul]
    omega
  -- A positive element of S strictly below 2m is primitive and lies in P1 ∪ P2.
  have small_prim : ∀ w : ℕ, w ∈ S → 0 < w → w < 2 * S.mult →
      w ∈ S.primitives ∧ w ∈ S.Plevel 1 ∪ S.Plevel 2 := by
    intro w hwS hwpos hw2m
    have hwprim : w ∈ S.primitives := by
      rw [NS.mem_primitives]
      refine ⟨hwS, hwpos, ?_⟩
      intro a b ha hb hapos hbpos heq
      have ham := S.mult_le ha hapos
      have hbm := S.mult_le hb hbpos
      omega
    refine ⟨hwprim, ?_⟩
    have hwc : w < S.conductor := by
      have hc := S.conductor_eq_q_mul_sub_rho
      have hmul : 4 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      have hcge : 3 * S.mult + 1 ≤ S.conductor := by
        have hqm : (3 * S.mult + 1) + S.rho ≤ S.q * S.mult := by
          have h1 : (3 * S.mult + 1) + S.rho ≤ 4 * S.mult := by omega
          exact le_trans h1 hmul
        rw [hc]
        omega
      omega
    have hwPleft : w ∈ S.Pleft := (S.mem_Pleft).2 ⟨hwprim, hwc⟩
    -- locate the unique level of w
    have hmem := hwPleft
    rw [Pleft_eq_biUnion_Plevel_aux S (by omega)] at hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hwj⟩
    have hj' := Finset.mem_Icc.mp hj
    have hwlev : S.inLevel j w := ((S.mem_Plevel).1 hwj).2.1
    have hjle : j ≤ 2 := by
      by_contra hgt
      have hj3 : 3 ≤ j := by omega
      have hlow := hwlev.1
      have hmul : 3 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj3
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
    have hj12 : j = 1 ∨ j = 2 := by omega
    rcases hj12 with rfl | rfl
    · exact Finset.mem_union_left _ hwj
    · exact Finset.mem_union_right _ hwj
  rcases hsome with hyU | hzU
  · -- y not in U
    have hyc : y < S.conductor := by
      have hzm : S.mult ≤ z := S.mult_le hzS hzpos
      have hcs := hc_sub
      omega
    have hyTop : y ∈ S.Plevel (S.q - 1) := by
      rcases S_cases_U_or_topP hq y hyc hyS with h | h
      · exact absurd h hyU
      · exact h
    have hz2m : z < 2 * S.mult := by
      have hyge := Plevel_qminus1_ge hq hyTop
      have hcs := hc_sub
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
    obtain ⟨hzprim, hzP12⟩ := small_prim z hzS hzpos hz2m
    rw [mem_sumset]
    exact ⟨y, hyTop, z, hzP12, hxeq.symm⟩
  · -- z not in U
    have hzc : z < S.conductor := by
      have hym : S.mult ≤ y := S.mult_le hyS hypos
      have hcs := hc_sub
      omega
    have hzTop : z ∈ S.Plevel (S.q - 1) := by
      rcases S_cases_U_or_topP hq z hzc hzS with h | h
      · exact absurd h hzU
      · exact h
    have hy2m : y < 2 * S.mult := by
      have hzge := Plevel_qminus1_ge hq hzTop
      have hcs := hc_sub
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
    obtain ⟨hyprim, hyP12⟩ := small_prim y hyS hypos hy2m
    rw [mem_sumset]
    exact ⟨z, hzTop, y, hyP12, by omega⟩

lemma topDelete_dq_le (hq : 4 ≤ S.q) :
    S.dq - (topDelete S hq).dq ≤ S.p (S.q - 1) * (S.p 1 + S.p 2) := by
  have hsub := topDelete_Dq_subset (S := S) hq
  have hcard : S.dq - (topDelete S hq).dq = (S.Dq \ (topDelete S hq).Dq).card := by
    unfold NS.dq
    rw [Finset.card_sdiff_of_subset hsub]
  rw [hcard]
  have hsubimg := topDelete_Dq_subset_sumset (S := S) hq
  have h1 : (S.Dq \ (topDelete S hq).Dq).card ≤
      (sumset (S.Plevel (S.q - 1)) (S.Plevel 1 ∪ S.Plevel 2)).card :=
    Finset.card_le_card hsubimg
  have h2 : (sumset (S.Plevel (S.q - 1)) (S.Plevel 1 ∪ S.Plevel 2)).card ≤
      S.p (S.q - 1) * (S.p 1 + S.p 2) := by
    unfold sumset
    have hdisj12 : Disjoint (S.Plevel 1) (S.Plevel 2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (show (1 : ℕ) ≠ 2 by norm_num)
        (inLevel_unique ((S.mem_Plevel).1 hx1).2.1 ((S.mem_Plevel).1 hx2).2.1)
    have hcard12 : (S.Plevel 1 ∪ S.Plevel 2).card = S.p 1 + S.p 2 := by
      rw [Finset.card_union_of_disjoint hdisj12]
      rfl
    have himgcard : (((S.Plevel (S.q - 1)) ×ˢ (S.Plevel 1 ∪ S.Plevel 2)).image
        (fun p : ℕ × ℕ => p.1 + p.2)).card ≤
        ((S.Plevel (S.q - 1)) ×ˢ (S.Plevel 1 ∪ S.Plevel 2)).card :=
      Finset.card_image_le
    have hprod : ((S.Plevel (S.q - 1)) ×ˢ (S.Plevel 1 ∪ S.Plevel 2)).card =
        S.p (S.q - 1) * (S.p 1 + S.p 2) := by
      rw [Finset.card_product, hcard12]
      rfl
    exact le_trans himgcard (le_of_eq hprod)
  exact le_trans h1 h2

/-- The chain `a, a+m, ..., a+(q-j-1)m` for `a ∈ P_j`, `1 ≤ j ≤ q-2`. -/
noncomputable def chainTop (S : NS) (j : ℕ) : Finset ℕ :=
  ((S.Plevel j) ×ˢ (Finset.range (S.q - j))).image
    (fun p : ℕ × ℕ => p.1 + p.2 * S.mult)

lemma chainTop_eq_imp (hq : 4 ≤ S.q) {j1 j2 a1 a2 t1 t2 : ℕ}
    (ha1 : a1 ∈ S.Plevel j1) (ha2 : a2 ∈ S.Plevel j2)
    (heq : a1 + t1 * S.mult = a2 + t2 * S.mult) :
    a1 = a2 ∧ t1 = t2 ∧ j1 = j2 := by
  have ha1S : a1 ∈ S := ((S.mem_Plevel).1 ha1).1
  have ha2S : a2 ∈ S := ((S.mem_Plevel).1 ha2).1
  have ha1pos : 0 < a1 := ((S.mem_primitives).1 ((S.mem_Plevel).1 ha1).2.2).2.1
  have ha2prim : S.IsPrimitive a2 := (S.mem_primitives).1 ((S.mem_Plevel).1 ha2).2.2
  have ha1prim : S.IsPrimitive a1 := (S.mem_primitives).1 ((S.mem_Plevel).1 ha1).2.2
  have haeq : a1 = a2 := by
    rcases lt_trichotomy a1 a2 with hlt | heq' | hgt
    · exfalso
      have ht12 : t2 < t1 := by
        by_contra hle
        have hle' : t1 ≤ t2 := by omega
        have hm := Nat.mul_le_mul_right S.mult hle'
        omega
      have hd : 0 < t1 - t2 := by omega
      have hnat : a2 = a1 + (t1 - t2) * S.mult := by
        have : t1 * S.mult = t2 * S.mult + (t1 - t2) * S.mult := by
          rw [← Nat.add_mul]
          congr 1
          omega
        omega
      have hzS : (t1 - t2) * S.mult ∈ S := S.mul_mult_mem (t1 - t2)
      have hzpos : 0 < (t1 - t2) * S.mult := Nat.mul_pos hd S.mult_pos
      exact ha2prim.2.2 a1 ((t1 - t2) * S.mult) ha1S hzS ha1pos hzpos hnat
    · exact heq'
    · exfalso
      have ht12 : t1 < t2 := by
        by_contra hle
        have hle' : t2 ≤ t1 := by omega
        have hm := Nat.mul_le_mul_right S.mult hle'
        omega
      have hd : 0 < t2 - t1 := by omega
      have hnat : a1 = a2 + (t2 - t1) * S.mult := by
        have : t2 * S.mult = t1 * S.mult + (t2 - t1) * S.mult := by
          rw [← Nat.add_mul]
          congr 1
          omega
        omega
      have hzS : (t2 - t1) * S.mult ∈ S := S.mul_mult_mem (t2 - t1)
      have hzpos : 0 < (t2 - t1) * S.mult := Nat.mul_pos hd S.mult_pos
      have ha2pos : 0 < a2 := ((S.mem_primitives).1 ((S.mem_Plevel).1 ha2).2.2).2.1
      exact ha1prim.2.2 a2 ((t2 - t1) * S.mult) ha2S hzS ha2pos hzpos hnat
  have hteq : t1 = t2 := by
    subst haeq
    have hmul : t1 * S.mult = t2 * S.mult := Nat.add_left_cancel heq
    exact Nat.mul_right_cancel S.mult_pos hmul
  have hjeq : j1 = j2 := by
    subst haeq
    exact inLevel_unique ((S.mem_Plevel).1 ha1).2.1 ((S.mem_Plevel).1 ha2).2.1
  exact ⟨haeq, hteq, hjeq⟩

lemma chainTop_card (hq : 4 ≤ S.q) {j : ℕ} (hj1 : 1 ≤ j) (hjq : j ≤ S.q - 2) :
    (chainTop S j).card = S.p j * (S.q - j) := by
  unfold chainTop
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_range]
    rfl
  · intro p hp q hqmem heq
    rcases p with ⟨a1, t1⟩
    rcases q with ⟨a2, t2⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp hqmem
    rcases hp with ⟨ha1, ht1⟩
    rcases hqmem with ⟨ha2, ht2⟩
    have heq' : a1 + t1 * S.mult = a2 + t2 * S.mult := heq
    have hres := chainTop_eq_imp hq ha1 ha2 heq'
    exact Prod.ext hres.1 hres.2.1

lemma chainTop_subset_L (hq : 4 ≤ S.q) {j : ℕ} (hj1 : 1 ≤ j) (hjq : j ≤ S.q - 2) :
    chainTop S j ⊆ (topDelete S hq).L := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨⟨a, t⟩, hp, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range] at hp
  simp only [Prod.fst, Prod.snd]
  rcases hp with ⟨ha, ht⟩
  have haTop : a ∈ topA S := by
    rw [mem_topA]
    refine ⟨Plevel_subset_Pleft_aux S hj1 (by omega) ha, ?_⟩
    intro hmem
    have hdisj : Disjoint (S.Plevel j) (S.Plevel (S.q - 1)) :=
      Plevel_disjoint_levels S (by omega)
    exact (Finset.disjoint_left.mp hdisj) ha hmem
  have hmTop : S.mult ∈ topA S := mult_mem_topA S (by omega)
  have haU : a ∈ topDelete S hq := by
    change a ∈ cutoffCarrier S (topA S)
    exact Or.inr ⟨1, mem_sumExact_one.mpr haTop⟩
  have hmU : S.mult ∈ topDelete S hq := by
    change S.mult ∈ cutoffCarrier S (topA S)
    exact Or.inr ⟨1, mem_sumExact_one.mpr hmTop⟩
  have hmulU : ∀ d : ℕ, d * S.mult ∈ topDelete S hq := by
    intro d
    induction d with
    | zero =>
        rw [zero_mul]
        exact (topDelete S hq).zero_mem
    | succ d ih =>
        change (d + 1) * S.mult ∈ cutoffCarrier S (topA S)
        rw [Nat.succ_mul, add_comm]
        exact cutoffCarrier_add hmU ih
  have hxU : a + t * S.mult ∈ topDelete S hq := by
    change a + t * S.mult ∈ cutoffCarrier S (topA S)
    exact cutoffCarrier_add haU (hmulU t)
  rw [NS.mem_L]
  refine ⟨hxU, ?_⟩
  rw [topDelete_conductor hq]
  have hlev := ((S.mem_Plevel).1 ha).2.1
  unfold NS.inLevel at hlev
  have htle : t ≤ S.q - j - 1 := by omega
  have hmul : t * S.mult ≤ (S.q - j - 1) * S.mult :=
    Nat.mul_le_mul_right S.mult htle
  have hc := S.conductor_eq_q_mul_sub_rho
  have hsum : ((j + 1) * S.mult - S.rho) + (S.q - j - 1) * S.mult = S.q * S.mult - S.rho := by
    have h1 : (j + 1) * S.mult + (S.q - j - 1) * S.mult = S.q * S.mult := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    omega
  have hle := Nat.add_le_add (Nat.succ_le_of_lt hlev.2) hmul
  rw [hsum] at hle
  rw [hc]
  omega

lemma chainTop_disjoint (hq : 4 ≤ S.q) {j1 j2 : ℕ} (hne : j1 ≠ j2) :
    Disjoint (chainTop S j1) (chainTop S j2) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨⟨a1, t1⟩, hp1, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨⟨a2, t2⟩, hp2, heq2⟩
  simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
  have heq : a1 + t1 * S.mult = a2 + t2 * S.mult := by
    rw [← heq2]
  have hres := chainTop_eq_imp hq hp1.1 hp2.1 heq
  exact hne hres.2.2

lemma topDelete_L_card_ge (hq : 4 ≤ S.q) :
    1 + ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - j) * S.p j ≤
      (topDelete S hq).L.card := by
  classical
  let C : Finset ℕ := insert 0 ((Finset.Icc 1 (S.q - 2)).biUnion (chainTop S))
  have hCsub : C ⊆ (topDelete S hq).L := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ((topDelete S hq).mem_L).2 ⟨(topDelete S hq).zero_mem, by
        rw [topDelete_conductor hq]; exact S.conductor_pos⟩
    · rcases Finset.mem_biUnion.mp hx' with ⟨j, hj, hxj⟩
      have hj' := Finset.mem_Icc.mp hj
      exact chainTop_subset_L hq hj'.1 hj'.2 hxj
  have h0not : (0 : ℕ) ∉ (Finset.Icc 1 (S.q - 2)).biUnion (chainTop S) := by
    intro h0
    rcases Finset.mem_biUnion.mp h0 with ⟨j, hj, hxj⟩
    have hj' := Finset.mem_Icc.mp hj
    rcases Finset.mem_image.mp hxj with ⟨⟨a, t⟩, hp, haeq⟩
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have hapos := ((S.mem_primitives).1 ((S.mem_Plevel).1 hp.1).2.2).2.1
    have : 0 < a + t * S.mult := by
      have : 0 ≤ t * S.mult := Nat.zero_le _
      omega
    omega
  have hcardC : C.card = 1 + ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - j) * S.p j := by
    rw [Finset.card_insert_of_notMem h0not]
    rw [Finset.card_biUnion (fun i hi j hj hij => chainTop_disjoint hq hij)]
    have hsum : (∑ u ∈ Finset.Icc 1 (S.q - 2), (chainTop S u).card) =
        ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - j) * S.p j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      rw [chainTop_card hq hj'.1 hj'.2]
      ring
    rw [hsum]
    omega
  rw [← hcardC]
  exact Finset.card_le_card hCsub

lemma topDelete_Pleft_card_add (hq : 4 ≤ S.q) :
    (topDelete S hq).Pleft.card + S.p (S.q - 1) = S.Pleft.card := by
  have hsub := Plevel_qminus1_subset_Pleft S (by omega)
  have h := Finset.card_sdiff_add_card_eq_card hsub
  change (topA S).card + (S.Plevel (S.q - 1)).card = S.Pleft.card at h
  rw [← topDelete_Pleft hq] at h
  simpa [NS.p] using h

/-- Exact top-layer transfer identity for `W_0`. -/
theorem topDelete_W0_sub (hq : 4 ≤ S.q) :
    S.W0 - (topDelete S hq).W0 =
      (S.p (S.q - 1) : ℤ) *
          (((topDelete S hq).L.card : ℤ) + (S.Pleft.card : ℤ))
        - (S.q : ℤ) * ((S.dq : ℤ) - ((topDelete S hq).dq : ℤ)) := by
  have hlc : S.L.card = (topDelete S hq).L.card + S.p (S.q - 1) :=
    topDelete_L_card hq
  have hpc : (topDelete S hq).Pleft.card + S.p (S.q - 1) = S.Pleft.card :=
    topDelete_Pleft_card_add hq
  have hlcZ : (S.L.card : ℤ) =
      ((topDelete S hq).L.card : ℤ) + (S.p (S.q - 1) : ℤ) := by
    exact_mod_cast hlc
  have hpcZ : (S.Pleft.card : ℤ) =
      ((topDelete S hq).Pleft.card : ℤ) + (S.p (S.q - 1) : ℤ) := by
    exact_mod_cast hpc.symm
  unfold NS.W0
  rw [topDelete_q hq, topDelete_rho hq, hlcZ, hpcZ]
  ring

/-- The chain bound `|L(U)| ≥ 1 + ∑_{j=1}^{q-2} (q-j) p_j` and the
`d_q` comparison `d_q(S) - d_q(U) ≤ s(p_1+p_2)` yield the explicit
top-layer lower bound. -/
theorem topDelete_W0_sub_ge (hq : 4 ≤ S.q) :
    (S.p (S.q - 1) : ℤ) *
        (1 + (∑ j ∈ Finset.Icc 1 (S.q - 2),
          ((S.q - j : ℕ) : ℤ) * (S.p j : ℤ)) + (S.Pleft.card : ℤ))
      - (S.q : ℤ) * ((S.p (S.q - 1) * (S.p 1 + S.p 2) : ℕ) : ℤ)
    ≤ S.W0 - (topDelete S hq).W0 := by
  have hid := topDelete_W0_sub hq
  have hchain := topDelete_L_card_ge hq
  have hdq := topDelete_dq_le hq
  have hchainZ : (1 : ℤ) +
      (∑ j ∈ Finset.Icc 1 (S.q - 2),
        ((S.q - j : ℕ) : ℤ) * (S.p j : ℤ)) ≤
      ((topDelete S hq).L.card : ℤ) := by
    exact_mod_cast hchain
  have hdqZ : ((S.dq : ℤ) - ((topDelete S hq).dq : ℤ)) ≤
      ((S.p (S.q - 1) * (S.p 1 + S.p 2) : ℕ) : ℤ) := by
    have := hdq
    have hle : (topDelete S hq).dq ≤ S.dq := by
      unfold NS.dq
      exact Finset.card_le_card (topDelete_Dq_subset hq)
    have hnat : S.dq - (topDelete S hq).dq ≤ S.p (S.q - 1) * (S.p 1 + S.p 2) := hdq
    omega
  have hqnon : (0 : ℤ) ≤ (S.q : ℤ) := by positivity
  have hspos : (0 : ℤ) ≤ (S.p (S.q - 1) : ℤ) := by positivity
  have hnnon : (0 : ℤ) ≤ (S.Pleft.card : ℤ) := by positivity
  nlinarith [hid, hchainZ, hdqZ, hqnon, hspos, hnnon]

end

end TopLayerTransfer
end NumericalSemigroup
