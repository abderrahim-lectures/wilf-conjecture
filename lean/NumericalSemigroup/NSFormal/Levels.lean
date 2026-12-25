import NSFormal.Core

/-!
# Level and profile API for numerical semigroups

This module builds the level-interval layer used by Eliahou's partition and
the Wilf completion argument, on top of the definitions of `NSFormal.Core`.
All base notions (`numericalMultiplicity`, `numericalConductor`, `aperySet`,
`IsNumericalSemigroup`) are TauCeti's; no base definition is restated.
-/

namespace NSFormal

open AddSubmonoid

variable (S : AddSubmonoid ℕ)

/-! ## Multiplicity and conductor helpers -/

private lemma mult_pos (hS : S.IsNumericalSemigroup) : 0 < mult S :=
  AddSubmonoid.numericalMultiplicity_pos hS

private lemma mult_mem (hS : S.IsNumericalSemigroup) : mult S ∈ S :=
  AddSubmonoid.numericalMultiplicity_mem hS

private lemma mem_of_cond_le (hS : S.IsNumericalSemigroup) {n : ℕ} (hn : cond S ≤ n) : n ∈ S :=
  AddSubmonoid.mem_of_numericalConductor_le hS hn

private lemma cond_eq_zero_iff (hS : S.IsNumericalSemigroup) : cond S = 0 ↔ S = ⊤ :=
  AddSubmonoid.numericalConductor_eq_zero_iff hS

lemma cond_pos (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) : 0 < cond S := by
  have hne0 : cond S ≠ 0 := fun h => hne ((cond_eq_zero_iff S hS).mp h)
  exact Nat.pos_of_ne_zero hne0

/-! ## Depth and rho arithmetic -/

lemma depth_pos (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) : 0 < depth S := by
  unfold depth
  apply Nat.div_pos
  · have hc : 0 < cond S := cond_pos S hS hne
    have hc1 : 1 ≤ cond S := hc
    have hcomm : cond S + mult S - 1 = mult S + (cond S - 1) := by
      rw [Nat.add_comm (cond S) (mult S)]
      exact Nat.add_sub_assoc hc1 (mult S)
    rw [hcomm]
    exact Nat.le_add_right (mult S) (cond S - 1)
  · exact mult_pos S hS

lemma depth_eq_zero_iff (hS : S.IsNumericalSemigroup) : depth S = 0 ↔ S = ⊤ := by
  constructor
  · intro hq
    have hc0 : cond S = 0 := by
      by_contra hcne
      have hcpos : 0 < cond S := Nat.pos_of_ne_zero hcne
      have hmpos : 0 < mult S := mult_pos S hS
      have hle : mult S ≤ cond S + mult S - 1 := by
        have hc1 : 1 ≤ cond S := hcpos
        have hcomm : cond S + mult S - 1 = mult S + (cond S - 1) := by
          rw [Nat.add_comm (cond S) (mult S)]
          exact Nat.add_sub_assoc hc1 (mult S)
        rw [hcomm]
        exact Nat.le_add_right (mult S) (cond S - 1)
      have hdivpos : 0 < depth S := by
        unfold depth
        exact Nat.div_pos hle hmpos
      exact (Nat.lt_irrefl 0) (hq ▸ hdivpos)
    exact (cond_eq_zero_iff S hS).mp hc0
  · intro htop
    subst htop
    unfold depth mult cond
    rw [AddSubmonoid.numericalConductor_top, AddSubmonoid.numericalMultiplicity_top]

lemma conductor_add_mult_sub_one_eq :
    depth S * mult S + (cond S + mult S - 1) % mult S = cond S + mult S - 1 := by
  unfold depth
  rw [Nat.mul_comm]
  exact Nat.div_add_mod (cond S + mult S - 1) (mult S)

lemma cond_le_depth_mul (hS : S.IsNumericalSemigroup) : cond S ≤ depth S * mult S := by
  let r := (cond S + mult S - 1) % mult S
  have hdiv := conductor_add_mult_sub_one_eq S
  have hm1 : 1 ≤ mult S := Nat.succ_le_iff.mpr (mult_pos S hS)
  have hdiv' : depth S * mult S + r = cond S + (mult S - 1) := by
    rw [hdiv, Nat.add_sub_assoc hm1]
  have hr : r < mult S := Nat.mod_lt _ (mult_pos S hS)
  have hsr : r + 1 ≤ mult S := by
    rw [← Nat.succ_eq_add_one]
    exact Nat.succ_le_iff.mpr hr
  have hrle : r ≤ mult S - 1 := Nat.le_sub_of_add_le hsr
  have hcr : cond S + r ≤ cond S + (mult S - 1) :=
    Nat.add_le_add_left hrle (cond S)
  have hcr' : cond S + r ≤ depth S * mult S + r := by
    rw [hdiv']
    exact hcr
  exact Nat.le_of_add_le_add_right hcr'

lemma cond_add_rho (hS : S.IsNumericalSemigroup) : cond S + rho S = depth S * mult S := by
  unfold rho
  exact Nat.add_sub_cancel' (cond_le_depth_mul S hS)

lemma cond_eq_depth_mul_sub_rho (hS : S.IsNumericalSemigroup) :
    cond S = depth S * mult S - rho S := by
  exact (Nat.sub_eq_of_eq_add (cond_add_rho S hS).symm).symm

lemma rho_lt_mult (hS : S.IsNumericalSemigroup) : rho S < mult S := by
  let r := (cond S + mult S - 1) % mult S
  have hdiv := conductor_add_mult_sub_one_eq S
  have hm1 : 1 ≤ mult S := Nat.succ_le_iff.mpr (mult_pos S hS)
  have hdiv' : depth S * mult S + r = cond S + (mult S - 1) := by
    rw [hdiv, Nat.add_sub_assoc hm1]
  have hsum : cond S + rho S = depth S * mult S := cond_add_rho S hS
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
  exact Nat.lt_of_le_of_lt hle
    (Nat.sub_lt_self (a := 1) (b := mult S) Nat.zero_lt_one hm1)

lemma q_succ_mul_sub_rho (hS : S.IsNumericalSemigroup) :
    (depth S + 1) * mult S - rho S = cond S + mult S := by
  have hsum := cond_add_rho S hS
  have hq : (depth S + 1) * mult S = cond S + rho S + mult S := by
    rw [Nat.succ_mul, ← hsum]
  rw [hq]
  have hcomm : cond S + rho S + mult S = cond S + mult S + rho S := by
    rw [Nat.add_assoc, Nat.add_comm (rho S) (mult S)]
    exact (Nat.add_assoc (cond S) (mult S) (rho S)).symm
  rw [hcomm, Nat.add_sub_cancel]

/-! ## Level intervals: membership, disjointness, and the top level -/

lemma inLevel_zero_iff {n : ℕ} : inLevel S 0 n ↔ n < mult S - rho S := by
  unfold inLevel
  rw [Nat.zero_mul, Nat.zero_sub, Nat.zero_add, Nat.one_mul]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨Nat.zero_le n, h⟩

lemma mem_levelIco {j n : ℕ} : n ∈ levelIco S j ↔ inLevel S j n := by
  unfold levelIco inLevel
  rw [Finset.mem_Ico]

lemma mem_Slevel {j n : ℕ} : n ∈ Slevel S j ↔ inLevel S j n ∧ n ∈ S := by
  classical
  unfold Slevel
  rw [Finset.mem_filter, mem_levelIco]

lemma mem_Plevel {j x : ℕ} :
    x ∈ Plevel S j ↔ inLevel S j x ∧ x ∈ S ∧ IsPrimitive S x := by
  classical
  unfold Plevel
  rw [Finset.mem_filter, mem_Slevel]
  constructor
  · intro h; exact ⟨h.1.1, h.1.2, h.2⟩
  · intro h; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

lemma upper_mono {i j : ℕ} (hij : i ≤ j) :
    (i + 1) * mult S - rho S ≤ (j + 1) * mult S - rho S :=
  Nat.sub_le_sub_right
    (Nat.mul_le_mul_right (mult S) (Nat.succ_le_succ hij)) (rho S)

lemma lower_mono {i j : ℕ} (hij : i ≤ j) :
    i * mult S - rho S ≤ j * mult S - rho S :=
  Nat.sub_le_sub_right
    (Nat.mul_le_mul_right (mult S) hij) (rho S)

lemma inLevel_unique {i j n : ℕ} (hi : inLevel S i n) (hj : inLevel S j n) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · have hlow : (i + 1) * mult S - rho S ≤ j * mult S - rho S :=
      Nat.sub_le_sub_right
        (Nat.mul_le_mul_right (mult S) (Nat.succ_le_of_lt hij)) (rho S)
    have hlt : n < j * mult S - rho S :=
      Nat.lt_of_lt_of_le hi.2 hlow
    exact (Nat.not_lt_of_ge hj.1) hlt
  · have hlow : (j + 1) * mult S - rho S ≤ i * mult S - rho S :=
      Nat.sub_le_sub_right
        (Nat.mul_le_mul_right (mult S) (Nat.succ_le_of_lt hji)) (rho S)
    have hlt : n < i * mult S - rho S :=
      Nat.lt_of_lt_of_le hj.2 hlow
    exact (Nat.not_lt_of_ge hi.1) hlt

lemma levelIco_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (levelIco S i) (levelIco S j) := by
  rw [Finset.disjoint_left]
  intro n hni hnj
  have hi : inLevel S i n := (mem_levelIco S).mp hni
  have hj : inLevel S j n := (mem_levelIco S).mp hnj
  exact hij (inLevel_unique S hi hj)

lemma inLevel_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint {n : ℕ | inLevel S i n} {n : ℕ | inLevel S j n} := by
  rw [Set.disjoint_left]
  intro n hi hj
  exact hij (inLevel_unique S hi hj)

lemma upper_le_cond (hS : S.IsNumericalSemigroup) {j : ℕ} (hj : j < depth S) :
    (j + 1) * mult S - rho S ≤ cond S := by
  have hle : (j + 1) * mult S - rho S ≤ depth S * mult S - rho S :=
    lower_mono S (Nat.succ_le_of_lt hj)
  rw [cond_eq_depth_mul_sub_rho S hS]
  exact hle

lemma lower_ge_cond_add_mult (hS : S.IsNumericalSemigroup) {j : ℕ} (hj : depth S < j) :
    cond S + mult S ≤ j * mult S - rho S := by
  have hle : (depth S + 1) * mult S - rho S ≤ j * mult S - rho S :=
    Nat.sub_le_sub_right
      (Nat.mul_le_mul_right (mult S) (Nat.succ_le_of_lt hj)) (rho S)
  rw [q_succ_mul_sub_rho S hS] at hle
  exact hle

lemma levelIco_subset_range (hS : S.IsNumericalSemigroup) {j : ℕ} (hj : j < depth S) :
    levelIco S j ⊆ Finset.range (cond S) := by
  intro n hn
  rw [Finset.mem_range]
  have hlt : n < (j + 1) * mult S - rho S := ((mem_levelIco S).mp hn).2
  exact Nat.lt_of_lt_of_le hlt (upper_le_cond S hS hj)

lemma Slevel_subset_L (hS : S.IsNumericalSemigroup) {j : ℕ} (hj : j < depth S) :
    Slevel S j ⊆ L S := by
  intro x hx
  have h := (mem_Slevel S).mp hx
  classical
  unfold L
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, h.2⟩
  have hlt : x < (j + 1) * mult S - rho S := h.1.2
  exact Nat.lt_of_lt_of_le hlt (upper_le_cond S hS hj)

lemma inLevel_q_iff (hS : S.IsNumericalSemigroup) {n : ℕ} :
    inLevel S (depth S) n ↔ cond S ≤ n ∧ n < cond S + mult S := by
  unfold inLevel
  have h1 : depth S * mult S - rho S = cond S :=
    (cond_eq_depth_mul_sub_rho S hS).symm
  have h2 : (depth S + 1) * mult S - rho S = cond S + mult S :=
    q_succ_mul_sub_rho S hS
  rw [h1, h2]

lemma levelIco_q_eq (hS : S.IsNumericalSemigroup) :
    levelIco S (depth S) = Finset.Ico (cond S) (cond S + mult S) := by
  ext n
  rw [mem_levelIco S, Finset.mem_Ico, inLevel_q_iff S hS]

lemma Slevel_q_eq (hS : S.IsNumericalSemigroup) :
    Slevel S (depth S) = Finset.Ico (cond S) (cond S + mult S) := by
  classical
  unfold Slevel
  rw [levelIco_q_eq S hS]
  exact Finset.filter_true_of_mem
    (fun n hn => mem_of_cond_le S hS (Finset.mem_Ico.mp hn).1)

lemma card_Slevel_q (hS : S.IsNumericalSemigroup) :
    (Slevel S (depth S)).card = mult S := by
  rw [Slevel_q_eq S hS, Nat.card_Ico]
  exact Nat.add_sub_cancel_left (cond S) (mult S)

lemma exists_inLevel_of_lt (hS : S.IsNumericalSemigroup) {x : ℕ}
    (hx : x < cond S + mult S) :
    ∃ j : ℕ, j ≤ depth S ∧ inLevel S j x := by
  classical
  let P : ℕ → Prop := fun j => x < (j + 1) * mult S - rho S
  have hPq : P (depth S) := by
    unfold P
    rw [q_succ_mul_sub_rho S hS]
    exact hx
  have hex : ∃ j, P j := ⟨depth S, hPq⟩
  let j := Nat.find hex
  have hjP : P j := Nat.find_spec hex
  have hjle : j ≤ depth S := Nat.find_min' hex hPq
  refine ⟨j, hjle, ?_, hjP⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · rw [hj0]
    have hz : 0 * mult S - rho S = 0 := by
      rw [Nat.zero_mul, Nat.zero_sub]
    rw [hz]
    exact Nat.zero_le x
  · have hlt : j - 1 < j := Nat.sub_lt hjpos Nat.zero_lt_one
    have hnot : ¬ P (j - 1) := Nat.find_min hex hlt
    have hge : (j - 1 + 1) * mult S - rho S ≤ x := Nat.le_of_not_gt hnot
    have hsimp : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)
    rwa [hsimp] at hge

lemma existsUnique_inLevel_of_lt (hS : S.IsNumericalSemigroup) {x : ℕ}
    (hx : x < cond S + mult S) :
    ∃! j : ℕ, inLevel S j x := by
  obtain ⟨j, -, hj⟩ := exists_inLevel_of_lt S hS hx
  exact ⟨j, hj, fun i hi => inLevel_unique S hi hj⟩

/-! ## Primitive elements and the profile decomposition -/

lemma mem_primitives {x : ℕ} :
    x ∈ primitives S ↔ x < cond S + mult S ∧ IsPrimitive S x := by
  classical
  unfold primitives
  rw [Finset.mem_filter, Finset.mem_range]

lemma mem_L {x : ℕ} : x ∈ L S ↔ x < cond S ∧ x ∈ S := by
  classical
  unfold L
  rw [Finset.mem_filter, Finset.mem_range]

lemma mem_Pleft {x : ℕ} : x ∈ Pleft S ↔ IsPrimitive S x ∧ x < cond S := by
  classical
  unfold Pleft
  rw [Finset.mem_filter, mem_primitives]
  constructor
  · intro h; exact ⟨h.1.2, h.2⟩
  · intro h
    refine ⟨⟨?_, h.1⟩, h.2⟩
    exact Nat.lt_of_lt_of_le h.2 (Nat.le_add_right (cond S) (mult S))

lemma Pleft_subset_primitives : Pleft S ⊆ primitives S := by
  classical
  unfold Pleft
  exact Finset.filter_subset _ _

lemma Pleft_subset_L (_hS : S.IsNumericalSemigroup) : Pleft S ⊆ L S := by
  intro x hx
  have h := (mem_Pleft S).mp hx
  rw [mem_L]
  exact ⟨h.2, h.1.1⟩

lemma nLeft_le_embDim (_hS : S.IsNumericalSemigroup) : nLeft S ≤ embDim S := by
  unfold nLeft embDim
  exact Finset.card_le_card (Pleft_subset_primitives S)

lemma nLeft_le_L_card (hS : S.IsNumericalSemigroup) : nLeft S ≤ (L S).card := by
  unfold nLeft
  exact Finset.card_le_card (Pleft_subset_L S hS)

lemma primitive_le_cond_add_mult (hS : S.IsNumericalSemigroup) {x : ℕ}
    (hx : IsPrimitive S x) : x ≤ cond S + mult S := by
  by_contra hle
  have hge : cond S + mult S < x := Nat.lt_of_not_ge hle
  have hge' : cond S + mult S ≤ x := Nat.le_of_lt hge
  have hge_succ : cond S + mult S + 1 ≤ x := Nat.succ_le_of_lt hge
  have hcomm : mult S + (cond S + 1) = cond S + mult S + 1 := by
    rw [Nat.add_comm (mult S) (cond S + 1), Nat.add_assoc, Nat.add_comm 1 (mult S),
      ← Nat.add_assoc]
  have hsub_succ : cond S + 1 ≤ x - mult S :=
    Nat.le_sub_of_add_le' (by rw [hcomm]; exact hge_succ)
  have hpos_xm : 0 < x - mult S :=
    Nat.lt_of_lt_of_le (Nat.succ_pos (cond S)) hsub_succ
  have hsub_ge : cond S ≤ x - mult S :=
    Nat.le_trans (Nat.le_succ (cond S)) hsub_succ
  have hxm_mem : x - mult S ∈ S := mem_of_cond_le S hS hsub_ge
  have hm_le : mult S ≤ x :=
    Nat.le_trans (Nat.le_add_left (mult S) (cond S)) hge'
  have hdecomp : x = mult S + (x - mult S) := (Nat.add_sub_cancel' hm_le).symm
  exact hx.2.2 (mult S) (x - mult S) (mult_mem S hS) hxm_mem
    (mult_pos S hS) hpos_xm hdecomp

lemma primitive_lt_cond_add_mult (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    {x : ℕ} (hx : IsPrimitive S x) : x < cond S + mult S := by
  have hle := primitive_le_cond_add_mult S hS hx
  rcases Nat.lt_or_ge x (cond S + mult S) with hlt | hge
  · exact hlt
  · exfalso
    have heq : x = cond S + mult S := Nat.le_antisymm hle hge
    have hm_le : mult S ≤ x := by
      rw [heq]
      exact Nat.le_add_left (mult S) (cond S)
    have hsub : x - mult S = cond S := by
      rw [heq, Nat.add_sub_cancel]
    have hxm_mem : x - mult S ∈ S := by
      rw [hsub]
      exact mem_of_cond_le S hS (Nat.le_refl (cond S))
    have hpos_xm : 0 < x - mult S := by
      rw [hsub]
      exact cond_pos S hS hne
    have hdecomp : x = mult S + (x - mult S) := (Nat.add_sub_cancel' hm_le).symm
    exact hx.2.2 (mult S) (x - mult S) (mult_mem S hS) hxm_mem
      (mult_pos S hS) hpos_xm hdecomp

lemma Plevel_subset_primitives (hS : S.IsNumericalSemigroup) {j : ℕ}
    (hj : j ≤ depth S) : Plevel S j ⊆ primitives S := by
  intro x hx
  have h := (mem_Plevel S).mp hx
  have hltU : x < (j + 1) * mult S - rho S := h.1.2
  have hleU : (j + 1) * mult S - rho S ≤ (depth S + 1) * mult S - rho S :=
    upper_mono S hj
  have hltUq : x < (depth S + 1) * mult S - rho S :=
    Nat.lt_of_lt_of_le hltU hleU
  rw [q_succ_mul_sub_rho S hS] at hltUq
  rw [mem_primitives]
  exact ⟨hltUq, h.2.2⟩

lemma Plevel_eq_empty_of_depth_lt (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    {j : ℕ} (hj : depth S < j) : Plevel S j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h := (mem_Plevel S).mp hx
  have hlow : cond S + mult S ≤ j * mult S - rho S :=
    lower_ge_cond_add_mult S hS hj
  have hxge : cond S + mult S ≤ x := Nat.le_trans hlow h.1.1
  have hxlt : x < cond S + mult S :=
    primitive_lt_cond_add_mult S hS hne h.2.2
  exact (Nat.not_lt_of_ge hxge) hxlt

lemma primitives_eq_Pleft_union_Plevel (hS : S.IsNumericalSemigroup) :
    primitives S = Pleft S ∪ Plevel S (depth S) := by
  ext x
  constructor
  · intro hx
    have hp := (mem_primitives S).mp hx
    have hltcm : x < cond S + mult S := hp.1
    have hprim : IsPrimitive S x := hp.2
    by_cases hxc : x < cond S
    · rw [Finset.mem_union]
      left
      rw [mem_Pleft]
      exact ⟨hprim, hxc⟩
    · have hc : cond S ≤ x := Nat.le_of_not_gt hxc
      obtain ⟨j, hjle, hj⟩ := exists_inLevel_of_lt S hS hltcm
      have hjq : j = depth S := by
        by_contra hne
        have hjlt : j < depth S := Nat.lt_of_le_of_ne hjle hne
        have hxlt : x < cond S :=
          Nat.lt_of_lt_of_le hj.2 (upper_le_cond S hS hjlt)
        exact (Nat.not_lt_of_ge hc) hxlt
      rw [Finset.mem_union]
      right
      rw [hjq] at hj
      rw [mem_Plevel]
      exact ⟨hj, hprim.1, hprim⟩
  · intro hx
    rw [Finset.mem_union] at hx
    rcases hx with h | h
    · rw [mem_Pleft] at h
      rw [mem_primitives]
      refine ⟨?_, h.1⟩
      exact Nat.lt_of_lt_of_le h.2 (Nat.le_add_right (cond S) (mult S))
    · exact Plevel_subset_primitives S hS (Nat.le_refl (depth S)) h

lemma disjoint_Pleft_Plevel (hS : S.IsNumericalSemigroup) :
    Disjoint (Pleft S) (Plevel S (depth S)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have h1 := (mem_Pleft S).mp hx1
  have h2 := (mem_Plevel S).mp hx2
  have hc : cond S ≤ x := ((inLevel_q_iff S hS).mp h2.1).1
  exact (Nat.not_lt_of_ge hc) h1.2

lemma embDim_eq_nLeft_add_pq (hS : S.IsNumericalSemigroup) :
    embDim S = nLeft S + pq S := by
  unfold embDim nLeft pq p
  rw [primitives_eq_Pleft_union_Plevel S hS]
  rw [Finset.card_union_of_disjoint (disjoint_Pleft_Plevel S hS)]

/-! ## Apéry levels, alpha_0, and the corrected inclusion P_j ⊆ X_j -/

lemma mem_X_aperySet_iff (hS : S.IsNumericalSemigroup) {x : ℕ} :
    x ∈ X S ↔ x ∈ S.aperySet (mult S) := by
  classical
  unfold X
  rw [dite_eq_left (hS.finite_aperySet (n := mult S))]
  exact Set.Finite.mem_toFinset _

lemma mem_Xlevel (hS : S.IsNumericalSemigroup) {j x : ℕ} :
    x ∈ Xlevel S j ↔ x ∈ S.aperySet (mult S) ∧ inLevel S j x := by
  classical
  unfold Xlevel
  rw [Finset.mem_filter, mem_X_aperySet_iff S hS]

lemma mem_X_of_isPrimitive_of_ne_mult (hS : S.IsNumericalSemigroup) {x : ℕ}
    (hx : IsPrimitive S x) (hne : x ≠ mult S) :
    x ∈ S.aperySet (mult S) := by
  rw [AddSubmonoid.mem_aperySet]
  refine ⟨hx.1, ?_⟩
  intro t ht hsum
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with ht0 | hpos
    · subst ht0
      rw [Nat.zero_add] at hsum
      exact (hne hsum.symm).elim
    · exact hpos
  exact hx.2.2 t (mult S) ht (mult_mem S hS) htpos (mult_pos S hS) hsum.symm

lemma Plevel_sdiff_mult_subset_Xlevel (hS : S.IsNumericalSemigroup) {j : ℕ} :
    Plevel S j \ {mult S} ⊆ Xlevel S j := by
  intro x hx
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
  have hp := (mem_Plevel S).mp hx.1
  rw [mem_Xlevel S hS]
  exact ⟨mem_X_of_isPrimitive_of_ne_mult S hS hp.2.2 hx.2, hp.1⟩

lemma Plevel_subset_Xlevel_of_two_le (hS : S.IsNumericalSemigroup) {j : ℕ} (hj : 2 ≤ j) :
    Plevel S j ⊆ Xlevel S j := by
  intro x hx
  have hp := (mem_Plevel S).mp hx
  have hne : x ≠ mult S := by
    intro hxm
    have hle : j * mult S - rho S ≤ mult S := by
      have h := hp.1.1
      rw [hxm] at h
      exact h
    have hrho := rho_lt_mult S hS
    have hmul : 2 * mult S ≤ j * mult S :=
      Nat.mul_le_mul_right (mult S) hj
    have hlow2 : 2 * mult S - rho S ≤ j * mult S - rho S :=
      Nat.sub_le_sub_right hmul (rho S)
    have hmlow : mult S < 2 * mult S - rho S := by
      have h2 : 2 * mult S = mult S + mult S := Nat.two_mul (mult S)
      rw [h2, Nat.add_sub_assoc (Nat.le_of_lt hrho) (mult S)]
      exact Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hrho)
    have hlt : mult S < j * mult S - rho S :=
      Nat.lt_of_lt_of_le hmlow hlow2
    exact (Nat.not_lt_of_ge hle) hlt
  apply Plevel_sdiff_mult_subset_Xlevel S hS
  rw [Finset.mem_sdiff, Finset.mem_singleton]
  exact ⟨hx, hne⟩

lemma Plevel_subset_Xlevel_union (hS : S.IsNumericalSemigroup) {j : ℕ} :
    Plevel S j ⊆ Xlevel S j ∪ {mult S} := by
  intro x hx
  by_cases h : x = mult S
  · rw [Finset.mem_union]
    right
    exact Finset.mem_singleton.mpr h
  · rw [Finset.mem_union]
    left
    apply Plevel_sdiff_mult_subset_Xlevel S hS
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨hx, h⟩

lemma isPrimitive_mult (hS : S.IsNumericalSemigroup) : IsPrimitive S (mult S) := by
  refine ⟨mult_mem S hS, mult_pos S hS, ?_⟩
  intro y z hy hz hypos hzpos hsum
  have hym : mult S ≤ y := AddSubmonoid.numericalMultiplicity_le hy hypos
  have hzm : mult S ≤ z := AddSubmonoid.numericalMultiplicity_le hz hzpos
  have h2m : mult S + mult S ≤ y + z := Nat.add_le_add hym hzm
  have hm2 : mult S < mult S + mult S :=
    Nat.lt_add_of_pos_right (mult_pos S hS)
  rw [← hsum] at h2m
  exact (Nat.not_lt_of_ge h2m) hm2

lemma mult_mem_Plevel_one (hS : S.IsNumericalSemigroup) :
    mult S ∈ Plevel S 1 := by
  rw [mem_Plevel]
  refine ⟨?_, mult_mem S hS, isPrimitive_mult S hS⟩
  constructor
  · rw [Nat.one_mul]
    exact Nat.sub_le (mult S) (rho S)
  · have hrho : rho S ≤ mult S := Nat.le_of_lt (rho_lt_mult S hS)
    have h2 : (1 + 1) * mult S = mult S + mult S := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h2, Nat.add_sub_assoc hrho (mult S)]
    exact Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt (rho_lt_mult S hS))

lemma mult_notMem_Xlevel_one (hS : S.IsNumericalSemigroup) :
    mult S ∉ Xlevel S 1 := by
  intro h
  have happ := ((mem_Xlevel S hS).mp h).1
  exact AddSubmonoid.self_notMem_aperySet (S := S) (n := mult S) happ

lemma Plevel_one_not_subset_Xlevel (hS : S.IsNumericalSemigroup) :
    ¬ Plevel S 1 ⊆ Xlevel S 1 := by
  intro hsub
  exact mult_notMem_Xlevel_one S hS (hsub (mult_mem_Plevel_one S hS))

lemma Xlevel_zero_eq_singleton (hS : S.IsNumericalSemigroup) :
    Xlevel S 0 = {0} := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_singleton]
    have h := (mem_Xlevel S hS).mp hx
    have hxS : x ∈ S := (AddSubmonoid.mem_aperySet.mp h.1).1
    have hxlt0 : x < mult S - rho S := (inLevel_zero_iff S).mp h.2
    have hxlt : x < mult S := Nat.lt_of_lt_of_le hxlt0 (Nat.sub_le (mult S) (rho S))
    by_contra hx0
    have hpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hmle : mult S ≤ x := AddSubmonoid.numericalMultiplicity_le hxS hpos
    exact (Nat.not_lt_of_ge hmle) hxlt
  · intro hx
    rw [Finset.mem_singleton] at hx
    rw [hx]
    rw [mem_Xlevel S hS]
    constructor
    · exact AddSubmonoid.zero_mem_aperySet (mult_pos S hS).ne'
    · rw [inLevel_zero_iff]
      exact Nat.sub_pos_of_lt (rho_lt_mult S hS)

lemma alpha_zero_eq_one (hS : S.IsNumericalSemigroup) : alpha S 0 = 1 := by
  classical
  unfold alpha
  rcases Nat.eq_zero_or_pos (depth S) with hq0 | hqpos
  · have hnot : ¬ 0 < depth S := by
      rw [hq0]
      exact Nat.lt_irrefl 0
    rw [ite_eq_right hnot]
    have hzeq : (0 : ℕ) = depth S := hq0.symm
    rw [ite_eq_left hzeq]
    have hXq : XqDec S = {0} := by
      ext x
      rw [XqDec, Finset.mem_filter, Finset.mem_singleton]
      rw [hq0, Xlevel_zero_eq_singleton S hS, Finset.mem_singleton]
      constructor
      · intro h; exact h.1
      · intro hx
        refine ⟨hx, ?_⟩
        rw [hx]
        intro hprim
        exact (Nat.lt_irrefl 0) hprim.2.1
    rw [hXq, Finset.card_singleton]
  · rw [ite_eq_left hqpos]
    rw [Xlevel_zero_eq_singleton S hS, Finset.card_singleton]

end NSFormal
