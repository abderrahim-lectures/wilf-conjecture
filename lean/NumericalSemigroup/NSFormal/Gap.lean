import NSFormal.Core

/-!
# Completion inequality: gap and conditional Wilf theorem

On top of `NSFormal.Core` this module defines the completion inequality in its
completion, deficit and `|L| W₀` forms, proves the lossless equivalence with
Wilf's inequality `∀ S, IsNumericalSemigroup S → 0 ≤ W S`, and derives
`wilf_nonneg_of_completion`.  All helper lemmas are private to this module so
that it can be integrated beside the Basic/Levels/Identities modules without
name clashes.
-/

namespace NSFormal

open AddSubmonoid

/-! ## Private helper lemmas -/

private lemma gap_mult_mem (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    mult S ∈ S :=
  AddSubmonoid.numericalMultiplicity_mem hS

private lemma gap_mult_pos (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    0 < mult S :=
  AddSubmonoid.numericalMultiplicity_pos hS

private lemma gap_mem_of_cond_le (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    {n : ℕ} (hn : cond S ≤ n) : n ∈ S :=
  AddSubmonoid.mem_of_numericalConductor_le hS hn

private lemma gap_divider_add_mod (S : AddSubmonoid ℕ) :
    depth S * mult S + (cond S + mult S - 1) % mult S = cond S + mult S - 1 := by
  unfold depth
  rw [Nat.mul_comm]
  exact Nat.div_add_mod (cond S + mult S - 1) (mult S)

private lemma gap_cond_le_depth_mul (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    cond S ≤ depth S * mult S := by
  let r := (cond S + mult S - 1) % mult S
  have hdiv := gap_divider_add_mod S
  have hm := gap_mult_pos S hS
  have hr : r < mult S := Nat.mod_lt _ hm
  have hm1 : 1 ≤ mult S := Nat.succ_le_of_lt hm
  have hsub : cond S + mult S - 1 = cond S + (mult S - 1) :=
    Nat.add_sub_assoc hm1 (cond S)
  have hdiv' : depth S * mult S + r = cond S + (mult S - 1) := by
    rw [← hsub]
    exact hdiv
  have hrle : r ≤ mult S - 1 := Nat.le_sub_one_of_lt hr
  have hcr : cond S + r ≤ cond S + (mult S - 1) :=
    Nat.add_le_add_left hrle (cond S)
  have hcr' : cond S + r ≤ depth S * mult S + r := by
    rw [hdiv']
    exact hcr
  exact Nat.le_of_add_le_add_right hcr'

private lemma gap_cond_add_rho (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    cond S + rho S = depth S * mult S := by
  unfold rho
  exact Nat.add_sub_cancel' (gap_cond_le_depth_mul S hS)

private lemma gap_rho_lt_mult (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    rho S < mult S := by
  let r := (cond S + mult S - 1) % mult S
  have hdiv := gap_divider_add_mod S
  have hm := gap_mult_pos S hS
  have hm1 : 1 ≤ mult S := Nat.succ_le_of_lt hm
  have hsub : cond S + mult S - 1 = cond S + (mult S - 1) :=
    Nat.add_sub_assoc hm1 (cond S)
  have hdiv' : depth S * mult S + r = cond S + (mult S - 1) := by
    rw [← hsub]
    exact hdiv
  have hsum : cond S + rho S = depth S * mult S := gap_cond_add_rho S hS
  have hsumr : cond S + rho S + r = cond S + (mult S - 1) := by
    rw [hsum]
    exact hdiv'
  have hcancel : rho S + r = mult S - 1 := by
    apply Nat.add_left_cancel (n := cond S)
    calc
      cond S + (rho S + r) = cond S + rho S + r :=
        (Nat.add_assoc (cond S) (rho S) r).symm
      _ = cond S + (mult S - 1) := hsumr
  have hle : rho S ≤ mult S - 1 := by
    rw [← hcancel]
    exact Nat.le_add_right (rho S) r
  have hlt : mult S - 1 < mult S :=
    Nat.sub_lt_self (a := 1) (b := mult S) Nat.zero_lt_one hm
  exact Nat.lt_of_le_of_lt hle hlt

private lemma gap_cond_eq_depth_mul_sub_rho (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) :
    cond S = depth S * mult S - rho S :=
  (Nat.sub_eq_of_eq_add (gap_cond_add_rho S hS).symm).symm

private lemma gap_cond_top : cond (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold cond
  exact AddSubmonoid.numericalConductor_top

private lemma gap_q_top : depth (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold depth cond mult
  rw [AddSubmonoid.numericalConductor_top, AddSubmonoid.numericalMultiplicity_top]

private lemma gap_rho_top : rho (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold rho
  rw [gap_q_top]
  unfold mult cond
  rw [AddSubmonoid.numericalMultiplicity_top, AddSubmonoid.numericalConductor_top]

private lemma gap_L_top : L (⊤ : AddSubmonoid ℕ) = ∅ := by
  unfold L
  rw [gap_cond_top, Finset.range_zero, Finset.filter_empty]

private lemma gap_W_top : W (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold W
  rw [gap_L_top, gap_cond_top, Finset.card_empty]
  ring

private lemma gap_W0_top : W0 (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold W0
  rw [gap_L_top, gap_q_top, gap_rho_top, Finset.card_empty]
  ring

private lemma gap_cond_pos (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) : 0 < cond S := by
  by_contra hnot
  have hle : cond S ≤ 0 := Nat.le_of_not_gt hnot
  have hzero : cond S = 0 := Nat.le_zero.mp hle
  exact hproper ((AddSubmonoid.numericalConductor_eq_zero_iff hS).mp hzero)

private lemma gap_primitive_lt_cond_add_mult (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) {x : ℕ}
    (hx : IsPrimitive S x) : x < cond S + mult S := by
  by_contra hnot
  have hge : cond S + mult S ≤ x := Nat.le_of_not_gt hnot
  have hm := gap_mult_pos S hS
  have hcpos := gap_cond_pos S hS hproper
  have hmle : mult S ≤ x :=
    Nat.le_trans (Nat.le_add_left (mult S) (cond S)) hge
  have hge_comm : mult S + cond S ≤ x := by
    rw [Nat.add_comm]
    exact hge
  have hcy : cond S ≤ x - mult S := Nat.le_sub_of_add_le' hge_comm
  have hymem : x - mult S ∈ S := gap_mem_of_cond_le S hS hcy
  have hypos : 0 < x - mult S := Nat.lt_of_lt_of_le hcpos hcy
  have hdecomp : x = mult S + (x - mult S) := (Nat.add_sub_cancel' hmle).symm
  exact hx.2.2 (mult S) (x - mult S) (gap_mult_mem S hS) hymem hm hypos hdecomp

private lemma gap_mem_primitives (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) {x : ℕ} :
    x ∈ primitives S ↔ IsPrimitive S x := by
  classical
  unfold primitives
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    exact h.2
  · intro hx
    exact ⟨gap_primitive_lt_cond_add_mult S hS hproper hx, hx⟩

private lemma gap_mem_L_iff (S : AddSubmonoid ℕ) {n : ℕ} :
    n ∈ L S ↔ n ∈ S ∧ n < cond S := by
  classical
  unfold L
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩

private lemma gap_mem_levelIco (S : AddSubmonoid ℕ) {j x : ℕ} :
    x ∈ levelIco S j ↔ inLevel S j x := by
  unfold levelIco inLevel
  rw [Finset.mem_Ico]

private lemma gap_mem_Slevel (S : AddSubmonoid ℕ) {j x : ℕ} :
    x ∈ Slevel S j ↔ x ∈ S ∧ inLevel S j x := by
  classical
  unfold Slevel
  constructor
  · intro h
    rw [Finset.mem_filter] at h
    exact ⟨h.2, (gap_mem_levelIco S).mp h.1⟩
  · intro h
    rw [Finset.mem_filter]
    exact ⟨(gap_mem_levelIco S).mpr h.2, h.1⟩

private lemma gap_mem_Plevel (S : AddSubmonoid ℕ) {j x : ℕ} :
    x ∈ Plevel S j ↔ x ∈ Slevel S j ∧ IsPrimitive S x := by
  classical
  unfold Plevel
  exact Finset.mem_filter

private lemma gap_mem_Dq (S : AddSubmonoid ℕ) {x : ℕ} :
    x ∈ Dq S ↔ x ∈ Slevel S (depth S) ∧ ¬ IsPrimitive S x := by
  classical
  unfold Dq
  exact Finset.mem_filter

private lemma gap_succ_depth_mul_sub_rho (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) :
    (depth S + 1) * mult S - rho S = cond S + mult S := by
  have hsum := gap_cond_add_rho S hS
  have hq : (depth S + 1) * mult S = cond S + rho S + mult S := by
    rw [Nat.succ_mul, ← hsum, Nat.add_assoc]
  rw [hq]
  have hcomm : cond S + rho S + mult S = cond S + mult S + rho S := by
    rw [Nat.add_assoc, Nat.add_comm (rho S) (mult S), ← Nat.add_assoc]
  rw [hcomm, Nat.add_sub_cancel]

private lemma gap_inLevel_q_iff (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    {n : ℕ} :
    inLevel S (depth S) n ↔ cond S ≤ n ∧ n < cond S + mult S := by
  unfold inLevel
  rw [← gap_cond_eq_depth_mul_sub_rho S hS, gap_succ_depth_mul_sub_rho S hS]

private lemma gap_levelIco_q_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    levelIco S (depth S) = Finset.Ico (cond S) (cond S + mult S) := by
  ext x
  rw [gap_mem_levelIco, gap_inLevel_q_iff S hS, Finset.mem_Ico]

private lemma gap_Slevel_q_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    Slevel S (depth S) = Finset.Ico (cond S) (cond S + mult S) := by
  classical
  ext x
  rw [gap_mem_Slevel, gap_inLevel_q_iff S hS, Finset.mem_Ico]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨gap_mem_of_cond_le S hS h.1, h⟩

private lemma gap_card_Slevel_q (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    (Slevel S (depth S)).card = mult S := by
  rw [gap_Slevel_q_eq S hS, Nat.card_Ico]
  exact Nat.add_sub_cancel_left (cond S) (mult S)

private lemma gap_pq_add_dq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    pq S + dq S = mult S := by
  classical
  unfold pq p Plevel
  unfold dq
  unfold Dq
  have h := Finset.card_filter_add_card_filter_not
    (s := Slevel S (depth S)) (p := fun x => IsPrimitive S x)
  rw [gap_card_Slevel_q S hS] at h
  exact h

private lemma gap_disjoint_Pleft_Plevel_q (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) :
    Disjoint (Pleft S) (Plevel S (depth S)) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  unfold Pleft at hx1
  rw [Finset.mem_filter] at hx1
  have hlt : x < cond S := hx1.2
  have hSlev : x ∈ Slevel S (depth S) := ((gap_mem_Plevel S).mp hx2).1
  have hlev : inLevel S (depth S) x := ((gap_mem_Slevel S).mp hSlev).2
  have hc : cond S ≤ x := ((gap_inLevel_q_iff S hS).mp hlev).1
  exact (Nat.not_lt_of_ge hc) hlt

private lemma gap_primitives_eq_Pleft_union_Plevel_q (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    primitives S = Pleft S ∪ Plevel S (depth S) := by
  classical
  ext x
  constructor
  · intro hx
    have hxprim := (gap_mem_primitives S hS hproper).mp hx
    by_cases hlt : x < cond S
    · apply Finset.mem_union_left
      unfold Pleft
      rw [Finset.mem_filter]
      exact ⟨hx, hlt⟩
    · have hc : cond S ≤ x := Nat.le_of_not_gt hlt
      have hltcm : x < cond S + mult S :=
        gap_primitive_lt_cond_add_mult S hS hproper hxprim
      have hlev : inLevel S (depth S) x := (gap_inLevel_q_iff S hS).mpr ⟨hc, hltcm⟩
      apply Finset.mem_union_right
      rw [gap_mem_Plevel]
      constructor
      · rw [gap_mem_Slevel]
        exact ⟨hxprim.1, hlev⟩
      · exact hxprim
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · unfold Pleft at h
      rw [Finset.mem_filter] at h
      exact h.1
    · have h' := (gap_mem_Plevel S).mp h
      exact (gap_mem_primitives S hS hproper).mpr h'.2

private lemma gap_embDim_eq_nLeft_add_pq (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    embDim S = nLeft S + pq S := by
  classical
  unfold embDim nLeft pq p
  rw [gap_primitives_eq_Pleft_union_Plevel_q S hS hproper,
      Finset.card_union_of_disjoint (gap_disjoint_Pleft_Plevel_q S hS)]

private lemma gap_cond_add_rho_int (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    (cond S : ℤ) + (rho S : ℤ) = (depth S : ℤ) * (mult S : ℤ) := by
  have hc := gap_cond_add_rho S hS
  rw [← Int.natCast_add, hc, Nat.cast_mul]

private lemma gap_pq_add_dq_int (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    (pq S : ℤ) + (dq S : ℤ) = (mult S : ℤ) := by
  have hm := gap_pq_add_dq S hS
  rw [← Int.natCast_add, hm]

private lemma gap_wilf_eq_pq_add_W0_proper (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤) :
    W S = (pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ)) + W0 S := by
  have he : embDim S = nLeft S + pq S := gap_embDim_eq_nLeft_add_pq S hS hproper
  have hmZ := gap_pq_add_dq_int S hS
  have hcZ := gap_cond_add_rho_int S hS
  have hc_eq : (cond S : ℤ) =
      (depth S : ℤ) * (mult S : ℤ) - (rho S : ℤ) :=
    eq_sub_of_add_eq hcZ
  unfold W W0
  rw [he, Int.natCast_add, hc_eq, ← hmZ]
  ring

private lemma gap_wilf_eq_pq_add_W0 (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    W S = (pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ)) + W0 S := by
  by_cases htop : S = ⊤
  · subst S
    rw [gap_W_top, gap_W0_top, gap_L_top, gap_q_top, Finset.card_empty]
    ring
  · exact gap_wilf_eq_pq_add_W0_proper S hS htop

private lemma gap_mul_mult_mem (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (j : ℕ) : j * mult S ∈ S := by
  induction j with
  | zero =>
      rw [Nat.zero_mul]
      exact S.zero_mem
  | succ j ih =>
      rw [Nat.succ_mul]
      exact S.add_mem ih (gap_mult_mem S hS)

private lemma gap_L_card_ge_q (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    depth S ≤ (L S).card := by
  classical
  let f : ℕ → ℕ := fun j => j * mult S
  have hm := gap_mult_pos S hS
  have hf : Set.MapsTo f ↑(Finset.range (depth S)) ↑(L S) := by
    intro j hj
    rw [Finset.coe_range, Set.mem_Iio] at hj
    rw [Finset.mem_coe]
    change j * mult S ∈ L S
    rw [gap_mem_L_iff]
    constructor
    · exact gap_mul_mult_mem S hS j
    · have hj1 : j + 1 ≤ depth S := Nat.succ_le_of_lt hj
      have hle : (j + 1) * mult S ≤ depth S * mult S :=
        Nat.mul_le_mul_right (mult S) hj1
      have hstep : (j + 1) * mult S = j * mult S + mult S := by ring
      have hqeq : cond S + rho S = depth S * mult S := gap_cond_add_rho S hS
      have hle' : (j + 1) * mult S ≤ cond S + rho S := by
        rw [hqeq]
        exact hle
      have h1 : j * mult S + mult S ≤ cond S + rho S := by
        rw [← hstep]
        exact hle'
      have hr := gap_rho_lt_mult S hS
      have h2 : cond S + rho S < cond S + mult S :=
        Nat.add_lt_add_left hr (cond S)
      have h3 : j * mult S + mult S < cond S + mult S :=
        Nat.lt_of_le_of_lt h1 h2
      exact (Nat.add_lt_add_iff_right (k := mult S)).mp h3
  have hinj : Set.InjOn f ↑(Finset.range (depth S)) := by
    intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_right hm hab
  have hcard := Finset.card_le_card_of_injOn f hf hinj
  rw [Finset.card_range] at hcard
  exact hcard

private lemma gap_W0_eq_nL_sub_c_add_qp (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) :
    W0 S = (nLeft S : ℤ) * ((L S).card : ℤ) - (cond S : ℤ) +
      (depth S : ℤ) * (pq S : ℤ) := by
  have hmZ := gap_pq_add_dq_int S hS
  have hcZ := gap_cond_add_rho_int S hS
  have hd : (dq S : ℤ) = (mult S : ℤ) - (pq S : ℤ) := by
    have hmZ' : (dq S : ℤ) + (pq S : ℤ) = (mult S : ℤ) := by
      rw [add_comm]
      exact hmZ
    exact eq_sub_of_add_eq hmZ'
  have hr : (rho S : ℤ) =
      (depth S : ℤ) * (mult S : ℤ) - (cond S : ℤ) := by
    have hcZ' : (rho S : ℤ) + (cond S : ℤ) =
        (depth S : ℤ) * (mult S : ℤ) := by
      rw [add_comm]
      exact hcZ
    exact eq_sub_of_add_eq hcZ'
  unfold W0
  rw [hd, hr]
  ring

private lemma gap_W_eq_pqL_sub_deficit (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) :
    W S = (pq S : ℤ) * ((L S).card : ℤ) -
      ((cond S : ℤ) - (nLeft S : ℤ) * ((L S).card : ℤ)) := by
  by_cases htop : S = ⊤
  · subst S
    rw [gap_W_top, gap_L_top, gap_cond_top, Finset.card_empty]
    ring
  · have he : embDim S = nLeft S + pq S := gap_embDim_eq_nLeft_add_pq S hS htop
    unfold W
    rw [he, Int.natCast_add]
    ring

private lemma gap_q_mul_W_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    (depth S : ℤ) * W S =
      ((L S).card : ℤ) * W0 S -
        (((L S).card : ℤ) - (depth S : ℤ)) *
          ((nLeft S : ℤ) * ((L S).card : ℤ) - (cond S : ℤ)) := by
  rw [gap_W_eq_pqL_sub_deficit S hS, gap_W0_eq_nL_sub_c_add_qp S hS]
  ring

private lemma gap_q_pos_of_ne_top (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) : 0 < depth S := by
  have hcpos := gap_cond_pos S hS hproper
  have hc1 : 1 ≤ cond S := Nat.succ_le_of_lt hcpos
  unfold depth
  apply Nat.div_pos
  · have hm := gap_mult_pos S hS
    have hcm : cond S + mult S - 1 = mult S + (cond S - 1) := by
      rw [Nat.add_comm (cond S) (mult S)]
      exact Nat.add_sub_assoc hc1 (mult S)
    rw [hcm]
    exact Nat.le_add_right (mult S) (cond S - 1)
  · exact gap_mult_pos S hS

private lemma gap_cond_eq_zero_of_depth_eq_zero (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : depth S = 0) : cond S = 0 := by
  by_contra hne
  have hproper : S ≠ ⊤ := by
    intro htop
    subst S
    exact hne gap_cond_top
  have hqpos := gap_q_pos_of_ne_top S hS hproper
  rw [hq] at hqpos
  exact Nat.lt_irrefl 0 hqpos

private lemma gap_int_natCast_nonneg (n : ℕ) : (0 : ℤ) ≤ (n : ℤ) :=
  Int.natCast_nonneg n

/-! ## The completion inequality and its equivalent forms -/

/-- The completion inequality on the new API: whenever `W₀(S) < 0`,
`-W₀(S) ≤ p_q(S) (|L(S)| - q(S))`. -/
def CompletionInequality : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → W0 S < 0 →
    -(W0 S) ≤ (pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ))

/-- The deficit form of the completion inequality. -/
def CompletionInequalityDeficit : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    (nLeft S : ℤ) * ((L S).card : ℤ) < (cond S : ℤ) →
      ((L S).card : ℤ) * (pq S : ℤ) ≥
        (cond S : ℤ) - (nLeft S : ℤ) * ((L S).card : ℤ)

/-- The `|L| W₀` form of the completion inequality. -/
def CompletionInequalityEllW0 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    ((L S).card : ℤ) * W0 S ≥
      (((L S).card : ℤ) - (depth S : ℤ)) *
        ((nLeft S : ℤ) * ((L S).card : ℤ) - (cond S : ℤ))

/-- **Final conditional theorem**: the completion inequality implies Wilf's
inequality `W(S) ≥ 0` for every numerical semigroup. -/
theorem wilf_nonneg_of_completion (hcomp : CompletionInequality) :
    ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → 0 ≤ W S := by
  intro S hS
  have hdec := gap_wilf_eq_pq_add_W0 S hS
  have hL := gap_L_card_ge_q S hS
  have hLZ : (depth S : ℤ) ≤ ((L S).card : ℤ) := by
    exact_mod_cast hL
  by_cases hW0 : 0 ≤ W0 S
  · have hpq : (0 : ℤ) ≤ (pq S : ℤ) := gap_int_natCast_nonneg (pq S)
    have hdiff : (0 : ℤ) ≤ ((L S).card : ℤ) - (depth S : ℤ) :=
      sub_nonneg.mpr hLZ
    have hprod : 0 ≤ (pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ)) :=
      mul_nonneg hpq hdiff
    rw [hdec]
    exact add_nonneg hprod hW0
  · have hneg : W0 S < 0 := lt_of_not_ge hW0
    have hc := hcomp S hS hneg
    rw [hdec]
    have h1 : W0 S + (-(W0 S)) ≤
        W0 S + ((pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ))) :=
      add_le_add_right hc (W0 S)
    rw [add_neg_cancel] at h1
    rw [add_comm (W0 S)] at h1
    exact h1

/-- Pointwise completion form: `W(S) ≥ 0` iff the completion bound holds at
`S`. -/
theorem wilf_nonneg_iff_completion (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    0 ≤ W S ↔
      (W0 S < 0 → -(W0 S) ≤
        (pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ))) := by
  constructor
  · intro hW hneg
    have hdec := gap_wilf_eq_pq_add_W0 S hS
    rw [hdec] at hW
    have h1 : 0 + (-(W0 S)) ≤
        ((pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ)) + W0 S) +
          (-(W0 S)) :=
      add_le_add_left hW (-(W0 S))
    rw [zero_add, add_assoc, add_neg_cancel, add_zero] at h1
    exact h1
  · intro h
    by_cases hneg : W0 S < 0
    · have h1 := h hneg
      have hdec := gap_wilf_eq_pq_add_W0 S hS
      rw [hdec]
      have h2 : -(W0 S) + W0 S ≤
          (pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ)) + W0 S :=
        add_le_add_left h1 (W0 S)
      rw [neg_add_cancel] at h2
      exact h2
    · have hW0 : 0 ≤ W0 S := le_of_not_gt hneg
      have hL := gap_L_card_ge_q S hS
      have hLZ : (depth S : ℤ) ≤ ((L S).card : ℤ) := by
        exact_mod_cast hL
      have hpq : (0 : ℤ) ≤ (pq S : ℤ) := gap_int_natCast_nonneg (pq S)
      have hdiff : (0 : ℤ) ≤ ((L S).card : ℤ) - (depth S : ℤ) :=
        sub_nonneg.mpr hLZ
      have hprod : 0 ≤ (pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ)) :=
        mul_nonneg hpq hdiff
      have hdec := gap_wilf_eq_pq_add_W0 S hS
      rw [hdec]
      exact add_nonneg hprod hW0

/-- **Losslessness of the reduction**: the completion inequality is equivalent
to Wilf's conjecture `∀ S, IsNumericalSemigroup S → 0 ≤ W S`. -/
theorem completionInequality_iff_wilf :
    CompletionInequality ↔
      ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → 0 ≤ W S := by
  constructor
  · exact wilf_nonneg_of_completion
  · intro hwall S hS hneg
    have hW := hwall S hS
    have hdec := gap_wilf_eq_pq_add_W0 S hS
    rw [hdec] at hW
    have h1 : 0 + (-(W0 S)) ≤
        ((pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ)) + W0 S) +
          (-(W0 S)) :=
      add_le_add_left hW (-(W0 S))
    rw [zero_add, add_assoc, add_neg_cancel, add_zero] at h1
    exact h1

/-- Pointwise deficit form: `W(S) ≥ 0` iff `n|L| < c` forces
`|L| p_q ≥ c - n|L|`. -/
theorem wilf_nonneg_iff_deficit (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    0 ≤ W S ↔
      ((nLeft S : ℤ) * ((L S).card : ℤ) < (cond S : ℤ) →
        ((L S).card : ℤ) * (pq S : ℤ) ≥
          (cond S : ℤ) - (nLeft S : ℤ) * ((L S).card : ℤ)) := by
  rw [gap_W_eq_pqL_sub_deficit S hS]
  constructor
  · intro hW hlt
    have hsub : 0 ≤ (pq S : ℤ) * ((L S).card : ℤ) -
        ((cond S : ℤ) - (nLeft S : ℤ) * ((L S).card : ℤ)) := hW
    have hle := sub_nonneg.mp hsub
    rw [mul_comm (pq S : ℤ) ((L S).card : ℤ)] at hle
    exact hle
  · intro h
    by_cases hlt : (nLeft S : ℤ) * ((L S).card : ℤ) < (cond S : ℤ)
    · have hres := h hlt
      apply sub_nonneg.mpr
      rw [mul_comm (pq S : ℤ) ((L S).card : ℤ)]
      exact hres
    · have hle : (cond S : ℤ) ≤ (nLeft S : ℤ) * ((L S).card : ℤ) :=
        le_of_not_gt hlt
      have hB : (cond S : ℤ) - (nLeft S : ℤ) * ((L S).card : ℤ) ≤ 0 :=
        sub_nonpos.mpr hle
      have hA : (0 : ℤ) ≤ (pq S : ℤ) * ((L S).card : ℤ) :=
        mul_nonneg (gap_int_natCast_nonneg (pq S))
          (gap_int_natCast_nonneg ((L S).card))
      exact sub_nonneg.mpr (le_trans hB hA)

/-- Deficit form is equivalent to Wilf's inequality. -/
theorem completionInequalityDeficit_iff_wilf :
    CompletionInequalityDeficit ↔
      ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → 0 ≤ W S := by
  constructor
  · intro h S hS
    exact (wilf_nonneg_iff_deficit S hS).mpr (h S hS)
  · intro h S hS
    exact (wilf_nonneg_iff_deficit S hS).mp (h S hS)

/-- Pointwise `|L| W₀` form: `W(S) ≥ 0` iff
`|L| W₀ ≥ (|L| - q)(n|L| - c)`. -/
theorem wilf_nonneg_iff_ellW0 (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    0 ≤ W S ↔
      ((L S).card : ℤ) * W0 S ≥
        (((L S).card : ℤ) - (depth S : ℤ)) *
          ((nLeft S : ℤ) * ((L S).card : ℤ) - (cond S : ℤ)) := by
  by_cases hq0 : depth S = 0
  · have hc0 := gap_cond_eq_zero_of_depth_eq_zero S hS hq0
    have htop : S = ⊤ := (AddSubmonoid.numericalConductor_eq_zero_iff hS).mp hc0
    rw [htop, gap_W_top, gap_W0_top, gap_L_top, gap_cond_top, gap_q_top,
        Finset.card_empty]
    simp only [Int.natCast_zero, sub_zero, mul_zero]
  · have hqpos : 0 < depth S := Nat.pos_of_ne_zero hq0
    have hqZ : (0 : ℤ) < (depth S : ℤ) := by exact_mod_cast hqpos
    have hmul : 0 ≤ W S ↔ 0 ≤ (depth S : ℤ) * W S := by
      constructor
      · intro hW
        exact mul_nonneg (le_of_lt hqZ) hW
      · intro h
        by_cases hW : 0 ≤ W S
        · exact hW
        · exfalso
          have hneg : W S < 0 := lt_of_not_ge hW
          have hprod : (depth S : ℤ) * W S < 0 :=
            mul_neg_of_pos_of_neg hqZ hneg
          exact (not_lt_of_ge h) hprod
    have hsub : 0 ≤ (depth S : ℤ) * W S ↔
        0 ≤ ((L S).card : ℤ) * W0 S -
          (((L S).card : ℤ) - (depth S : ℤ)) *
            ((nLeft S : ℤ) * ((L S).card : ℤ) - (cond S : ℤ)) := by
      rw [gap_q_mul_W_eq S hS]
    exact hmul.trans (hsub.trans sub_nonneg)

/-- The `|L| W₀` form is equivalent to Wilf's inequality. -/
theorem completionInequalityEllW0_iff_wilf :
    CompletionInequalityEllW0 ↔
      ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → 0 ≤ W S := by
  constructor
  · intro h S hS
    exact (wilf_nonneg_iff_ellW0 S hS).mpr (h S hS)
  · intro h S hS
    exact (wilf_nonneg_iff_ellW0 S hS).mp (h S hS)


/-- The completion form, deficit form and `|L| W₀` form are all equivalent. -/
theorem completionInequality_iff_deficit :
    CompletionInequality ↔ CompletionInequalityDeficit := by
  rw [completionInequality_iff_wilf, completionInequalityDeficit_iff_wilf]

theorem completionInequality_iff_ellW0 :
    CompletionInequality ↔ CompletionInequalityEllW0 := by
  rw [completionInequality_iff_wilf, completionInequalityEllW0_iff_wilf]

theorem completionInequalityDeficit_iff_ellW0 :
    CompletionInequalityDeficit ↔ CompletionInequalityEllW0 := by
  rw [completionInequalityDeficit_iff_wilf, completionInequalityEllW0_iff_wilf]

end NSFormal
