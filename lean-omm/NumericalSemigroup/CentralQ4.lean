import NumericalSemigroup.GeneralQ4
import NumericalSemigroup.MonomialQuotient
import NumericalSemigroup.NSBridge
import NumericalSemigroup.ValueBand
import NumericalSemigroup.LowDegreeBounds

/-!
# Central case of the all-profile depth-four theorem (Section 7 of
`results/general-q4-complete.md`)

Formalization of the central case `p₁ ≥ 2`, `p₂ ≥ 1`, `p₃ = 0`.
-/

namespace NumericalSemigroup
namespace GeneralQ4Central

open Section5
open GeneralQ4
open GeneralQ4Infrastructure

/-! ## 0. Helper arithmetic and level facts -/

lemma conductor_eq_four_mul_sub_rho {S : NS} (hq : S.q = 4) :
    S.conductor = 4 * S.mult - S.rho := by
  rw [S.conductor_eq_q_mul_sub_rho, hq]

lemma c_add_m_eq_five_mul_sub_rho {S : NS} (hq : S.q = 4) :
    S.conductor + S.mult = 5 * S.mult - S.rho := by
  have h := S.q_succ_mul_sub_rho
  rw [hq] at h
  simpa using h.symm

/-- Every `x < (J+1)m - ρ` lies in a level `j ≤ J`. -/
lemma exists_inLevel_le {S : NS} {x J : ℕ}
    (hx : x < (J + 1) * S.mult - S.rho) :
    ∃ j ≤ J, S.inLevel j x := by
  induction J generalizing x with
  | zero =>
      refine ⟨0, le_rfl, ?_⟩
      unfold NS.inLevel
      simp only [zero_mul, Nat.zero_sub]
      exact ⟨Nat.zero_le x, by simpa using hx⟩
  | succ J ih =>
      by_cases h : x < (J + 1) * S.mult - S.rho
      · obtain ⟨j, hj, hlev⟩ := ih h
        exact ⟨j, by omega, hlev⟩
      · have hge : (J + 1) * S.mult - S.rho ≤ x := Nat.le_of_not_gt h
        refine ⟨J + 1, le_rfl, ?_⟩
        unfold NS.inLevel
        refine ⟨hge, ?_⟩
        have hx' : x < ((J + 1) + 1) * S.mult - S.rho := by
          simpa [Nat.succ_eq_add_one] using hx
        exact hx'

lemma mem_apery_iff_eq_zero_or_Xlevel {S : NS} (hq : S.q = 4) {x : ℕ} :
    x ∈ S.apery ↔ x = 0 ∨ x ∈ S.Xlevel 1 ∨ x ∈ S.Xlevel 2 ∨
      x ∈ S.Xlevel 3 ∨ x ∈ S.Xlevel 4 := by
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    right
    have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxS : x ∈ S := ((S.mem_apery).1 hx).1
    have hxge : S.mult ≤ x := S.mult_le hxS hxpos
    have hxlt : x < 5 * S.mult - S.rho :=
      apery_lt_five_mul_sub_rho hq ((S.mem_apery).1 hx)
    have hxlt' : x < (4 + 1) * S.mult - S.rho := by simpa using hxlt
    obtain ⟨j, hj4, hlev⟩ := exists_inLevel_le hxlt'
    have hj0 : j ≠ 0 := by
      intro hj
      subst hj
      unfold NS.inLevel at hlev
      simp only [zero_mul, Nat.zero_sub] at hlev
      have hupper : x < S.mult - S.rho := by simpa using hlev.2
      omega
    have hxX : x ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨hx, hlev⟩
    have hjcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hjcases with rfl | rfl | rfl | rfl
    · exact Or.inl hxX
    · exact Or.inr (Or.inl hxX)
    · exact Or.inr (Or.inr (Or.inl hxX))
    · exact Or.inr (Or.inr (Or.inr hxX))
  · rintro (rfl | h1 | h2 | h3 | h4)
    · exact (S.mem_apery).2 S.isApery_zero
    · exact ((S.mem_Xlevel).1 h1).1
    · exact ((S.mem_Xlevel).1 h2).1
    · exact ((S.mem_Xlevel).1 h3).1
    · exact ((S.mem_Xlevel).1 h4).1

/-! ## 1. Level / primitive structure -/

lemma Xlevel_one_subset_primitives (S : NS) :
    S.Xlevel 1 ⊆ S.primitives := by
  intro x hx
  rw [S.mem_primitives]
  have hxS : x ∈ S := Xlevel_mem_S hx
  have hxpos : 0 < x := Xlevel_pos (by norm_num) hx
  refine ⟨hxS, hxpos, ?_⟩
  intro y z hy hz hypos hzpos hxyz
  have hyge : S.mult ≤ y := S.mult_le hy hypos
  have hzge : S.mult ≤ z := S.mult_le hz hzpos
  have hup : x < 2 * S.mult - S.rho := by
    simpa using Xlevel_lt_upper hx
  have hm := S.mult_pos
  omega

lemma Pleft_subset_S (S : NS) : ∀ x ∈ S.Pleft, x ∈ S := by
  intro x hx
  exact ((S.mem_primitives).1 ((S.mem_Pleft).1 hx).1).1

lemma Pleft_ge_mult (S : NS) : ∀ x ∈ S.Pleft, S.mult ≤ x := by
  intro x hx
  have hprim := (S.mem_primitives).1 ((S.mem_Pleft).1 hx).1
  exact S.mult_le hprim.1 hprim.2.1

lemma Pleft_pos (S : NS) : ∀ x ∈ S.Pleft, 0 < x := by
  intro x hx
  exact ((S.mem_primitives).1 ((S.mem_Pleft).1 hx).1).2.1

lemma Pleft_subset_primitives (S : NS) : S.Pleft ⊆ S.primitives := by
  intro x hx
  exact ((S.mem_Pleft).1 hx).1

/-- Every primitive summand of a decomposition of a nonprimitive level-`j`
Apéry element (`j ≥ 1`) lies in `Pleft`. -/
lemma primitive_mem_Pleft_of_Xlevel_nonprim {S : NS} {j x p : ℕ} (hj : 1 ≤ j)
    (hx : x ∈ S.Xlevel j) (hnon : x ∉ S.primitives)
    {l : List ℕ} (hprim : ∀ q ∈ l, S.IsPrimitive q) (hsum : l.sum = x)
    (hp : p ∈ l) : p ∈ S.Pleft := by
  have hxpos : 0 < x := Xlevel_pos hj hx
  have hxS : x ∈ S := Xlevel_mem_S hx
  have hxltcm : x < S.conductor + S.mult := Xlevel_lt_conductor_add_mult hx
  have hlen : 2 ≤ l.length := by
    by_contra hlt
    have hle1 : l.length ≤ 1 := by omega
    have hne : l ≠ [] := by
      intro hnil
      subst hnil
      simp at hsum
      omega
    have hlenpos : 0 < l.length := List.length_pos_of_ne_nil hne
    have hlen1 : l.length = 1 := by omega
    rcases l with _ | ⟨a, t⟩
    · simp at hlen1
    · cases t with
      | nil =>
          have hpprim : S.IsPrimitive a := hprim a (by simp)
          have hax : a = x := by simpa using hsum
          subst hax
          exact hnon ((S.mem_primitives).2 hpprim)
      | cons b u => simp at hlen1
  have hpS : p ∈ S := (hprim p hp).1
  have hppos : 0 < p := (hprim p hp).2.1
  have hpm : S.mult ≤ p := S.mult_le hpS hppos
  have herase_nonempty : l.erase p ≠ [] := by
    intro hnil
    have hlen0 : (l.erase p).length = 0 := by simp [hnil]
    have := length_erase_eq l p hp
    omega
  have hrest_mem : ∀ q ∈ l.erase p, q ∈ S := by
    intro q hq
    exact (hprim q (List.mem_of_mem_erase hq)).1
  have hrest_pos : ∀ q ∈ l.erase p, 0 < q := by
    intro q hq
    exact (hprim q (List.mem_of_mem_erase hq)).2.1
  have hrest_ge : S.mult ≤ (l.erase p).sum :=
    list_sum_ge_mult hrest_mem hrest_pos herase_nonempty
  have hsplit := sum_eq_add_sum_erase l p hp
  have hpx : p + S.mult ≤ x := by
    rw [← hsum, hsplit]
    exact Nat.add_le_add_left hrest_ge p
  have hpc : p < S.conductor := by omega
  have hpprim : p ∈ S.primitives := (S.mem_primitives).2 (hprim p hp)
  exact (S.mem_Pleft).2 ⟨hpprim, hpc⟩

/-- A nonprimitive level-`j` Apéry element (`2 ≤ j ≤ 4`) is an exact sum of
`r` elements of `Pleft` with `2 ≤ r ≤ j`. -/
lemma exists_sumExact_of_Xlevel_nonprim {S : NS} {j x : ℕ}
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) (hx : x ∈ S.Xlevel j)
    (hnon : x ∉ S.primitives) :
    ∃ r, 2 ≤ r ∧ r ≤ j ∧ x ∈ sumExact (S.Pleft) r := by
  have hj1 : 1 ≤ j := by omega
  have hxS : x ∈ S := Xlevel_mem_S hx
  obtain ⟨l, hprim, hsum⟩ := exists_list_primitives S hxS
  have hmemA : ∀ p ∈ l, p ∈ S.Pleft := fun p hp =>
    primitive_mem_Pleft_of_Xlevel_nonprim hj1 hx hnon hprim hsum hp
  have hxmem_len : x ∈ sumExact (S.Pleft) l.length := by
    have := list_sum_mem_sumExact (A := S.Pleft) (l := l) hmemA
    rwa [hsum] at this
  have hlen2 : 2 ≤ l.length := by
    by_contra hlt
    have hle1 : l.length ≤ 1 := by omega
    have hxpos : 0 < x := Xlevel_pos hj1 hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hl : l = [] := List.eq_nil_of_length_eq_zero h0
      subst hl
      simp at hsum
      omega
    · rcases l with _ | ⟨a, t⟩
      · simp at h1
      · cases t with
        | nil =>
            have hpprim : S.IsPrimitive a := hprim a (by simp)
            have hax : a = x := by simpa using hsum
            subst hax
            exact hnon ((S.mem_primitives).2 hpprim)
        | cons b u => simp at h1
  have hlenle : l.length ≤ j := by
    have hge : l.length * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hxmem_len
    have hupper : x < (j + 1) * S.mult - S.rho := Xlevel_lt_upper hx
    by_contra hgt
    have hstep : j + 1 ≤ l.length := by omega
    have hmul : (j + 1) * S.mult ≤ l.length * S.mult :=
      Nat.mul_le_mul_right S.mult hstep
    have : x < (j + 1) * S.mult := lt_of_lt_of_le hupper (Nat.sub_le _ _)
    omega
  exact ⟨l.length, hlen2, hlenle, hxmem_len⟩

lemma mult_mem_Pleft {S : NS} (hq : S.q = 4) : S.mult ∈ S.Pleft := by
  rw [S.mem_Pleft]
  refine ⟨?_, ?_⟩
  · rw [S.mem_primitives]
    refine ⟨S.mult_mem, S.mult_pos, ?_⟩
    intro y z hy hz hypos hzpos hxyz
    have hyge : S.mult ≤ y := S.mult_le hy hypos
    have hzge : S.mult ≤ z := S.mult_le hz hzpos
    omega
  · have hc := conductor_eq_four_mul_sub_rho hq
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    omega

lemma mem_Plevel_one_iff (S : NS) (hq : S.q = 4) {x : ℕ} :
    x ∈ S.Plevel 1 ↔ x = S.mult ∨ x ∈ S.Xlevel 1 := by
  constructor
  · intro hx
    rcases (S.mem_Plevel).1 hx with ⟨hxS, hxlev, hxprimMem⟩
    have hxprim : S.IsPrimitive x := (S.mem_primitives).1 hxprimMem
    have hxpos : 0 < x := hxprim.2.1
    have hxge : S.mult ≤ x := S.mult_le hxS hxpos
    by_cases hxm : x = S.mult
    · exact Or.inl hxm
    · right
      rw [S.mem_Xlevel]
      refine ⟨?_, hxlev⟩
      refine (S.mem_apery).2 ⟨hxS, Or.inr ?_⟩
      intro hsub
      have hsubpos : 0 < x - S.mult := by omega
      have hdecomp : x = S.mult + (x - S.mult) := by omega
      exact hxprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hsubpos hdecomp
  · rintro (rfl | hx)
    · refine (S.mem_Plevel).2 ⟨S.mult_mem, ?_, ?_⟩
      · unfold NS.inLevel
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        constructor <;> omega
      · rw [S.mem_primitives]
        refine ⟨S.mult_mem, S.mult_pos, ?_⟩
        intro y z hy hz hypos hzpos hxyz
        have hyge : S.mult ≤ y := S.mult_le hy hypos
        have hzge : S.mult ≤ z := S.mult_le hz hzpos
        omega
    · have hxS : x ∈ S := Xlevel_mem_S hx
      have hxlev : S.inLevel 1 x := ((S.mem_Xlevel).1 hx).2
      refine (S.mem_Plevel).2 ⟨hxS, hxlev, ?_⟩
      exact Xlevel_one_subset_primitives S hx

lemma Plevel_one_eq_insert_mult_Xlevel_one (S : NS) (hq : S.q = 4) :
    S.Plevel 1 = insert S.mult (S.Xlevel 1) := by
  ext x
  rw [Finset.mem_insert, mem_Plevel_one_iff S hq]

lemma mult_not_mem_Xlevel_one (S : NS) : S.mult ∉ S.Xlevel 1 :=
  Section5.mult_not_mem_Xlevel_one S

lemma card_Plevel_one (S : NS) (hq : S.q = 4) :
    S.p 1 = (S.Xlevel 1).card + 1 := by
  unfold NS.p
  rw [Plevel_one_eq_insert_mult_Xlevel_one S hq,
    Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]

lemma Plevel_three_eq_empty_iff_p_three_eq_zero (S : NS) :
    S.Plevel 3 = ∅ ↔ S.p 3 = 0 := by
  unfold NS.p
  exact (Finset.card_eq_zero).symm

/-- Under `p₃ = 0` and `q = 4`, `Pleft = Plevel 1 ∪ Plevel 2`. -/
lemma Pleft_eq_Plevel_one_union_Plevel_two {S : NS} (hq : S.q = 4)
    (hP3 : S.Plevel 3 = ∅) :
    S.Pleft = S.Plevel 1 ∪ S.Plevel 2 := by
  ext x
  constructor
  · intro hx
    rcases (S.mem_Pleft).1 hx with ⟨hxprim, hxc⟩
    have hxS : x ∈ S := ((S.mem_primitives).1 hxprim).1
    have hxpos : 0 < x := ((S.mem_primitives).1 hxprim).2.1
    have hxge : S.mult ≤ x := S.mult_le hxS hxpos
    have hxc' : x < 4 * S.mult - S.rho := by
      rw [← conductor_eq_four_mul_sub_rho hq]; exact hxc
    have hxlt : x < (3 + 1) * S.mult - S.rho := by simpa using hxc'
    obtain ⟨j, hj3, hlev⟩ := exists_inLevel_le hxlt
    have hj0 : j ≠ 0 := by
      intro hj
      subst hj
      unfold NS.inLevel at hlev
      simp only [zero_mul, Nat.zero_sub] at hlev
      have : x < S.mult - S.rho := by simpa using hlev.2
      omega
    have hjcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hjcases with rfl | rfl | rfl
    · exact Finset.mem_union_left _ ((S.mem_Plevel).2 ⟨hxS, hlev, hxprim⟩)
    · exact Finset.mem_union_right _ ((S.mem_Plevel).2 ⟨hxS, hlev, hxprim⟩)
    · exfalso
      have hmem : x ∈ S.Plevel 3 := (S.mem_Plevel).2 ⟨hxS, hlev, hxprim⟩
      rw [hP3] at hmem
      exact Finset.notMem_empty x hmem
  · intro hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases (S.mem_Plevel).1 h1 with ⟨hxS, hlev, hxprim⟩
      rw [S.mem_Pleft]
      refine ⟨hxprim, ?_⟩
      have hup : x < 2 * S.mult - S.rho := by simpa using hlev.2
      rw [conductor_eq_four_mul_sub_rho hq]
      have hm := S.mult_pos
      omega
    · rcases (S.mem_Plevel).1 h2 with ⟨hxS, hlev, hxprim⟩
      rw [S.mem_Pleft]
      refine ⟨hxprim, ?_⟩
      have hup : x < 3 * S.mult - S.rho := by simpa using hlev.2
      rw [conductor_eq_four_mul_sub_rho hq]
      have hm := S.mult_pos
      omega

lemma card_Pleft_eq_p_one_add_p_two {S : NS} (hq : S.q = 4)
    (hP3 : S.Plevel 3 = ∅) :
    S.Pleft.card = S.p 1 + S.p 2 := by
  rw [Pleft_eq_Plevel_one_union_Plevel_two hq hP3]
  have hdisj : Disjoint (S.Plevel 1) (S.Plevel 2) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hlev1 := ((S.mem_Plevel).1 h1).2.1
    have hlev2 := ((S.mem_Plevel).1 h2).2.1
    have := inLevel_unique hlev1 hlev2
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  rfl

lemma Plevel_two_subset_Xlevel_two (S : NS) :
    S.Plevel 2 ⊆ S.Xlevel 2 := by
  intro x hx
  rcases (S.mem_Plevel).1 hx with ⟨hxS, hlev, hxprimMem⟩
  have hxprim : S.IsPrimitive x := (S.mem_primitives).1 hxprimMem
  rw [S.mem_Xlevel]
  refine ⟨?_, hlev⟩
  refine (S.mem_apery).2 ⟨hxS, Or.inr ?_⟩
  intro hsub
  have hxpos : 0 < x := hxprim.2.1
  have hxge : S.mult ≤ x := S.mult_le hxS hxpos
  have hsubpos : 0 < x - S.mult := by
    unfold NS.inLevel at hlev
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    omega
  have hdecomp : x = S.mult + (x - S.mult) := by omega
  exact hxprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hsubpos hdecomp

lemma Xlevel_two_subset_Plevel_two_or_sumExact (S : NS) {x : ℕ}
    (hx : x ∈ S.Xlevel 2) :
    x ∈ S.Plevel 2 ∨ x ∈ sumExact (S.Pleft) 2 := by
  by_cases hprim : x ∈ S.primitives
  · left
    exact (S.mem_Plevel).2 ⟨Xlevel_mem_S hx, ((S.mem_Xlevel).1 hx).2, hprim⟩
  · right
    obtain ⟨r, hr2, hrle, hsum⟩ :=
      exists_sumExact_of_Xlevel_nonprim (S := S) (j := 2)
        (by omega) (by omega) hx hprim
    have hr : r = 2 := by omega
    simpa [hr] using hsum

/-! ## 2. Central-case invariants attached to `A = Pleft` -/

/-- `a = |X₂ ∩ 2A|`. -/
noncomputable def aC (S : NS) : ℕ :=
  (S.Xlevel 2 ∩ sumExact (S.Pleft) 2).card

/-- `u = |X₃ ∩ 2A|`. -/
noncomputable def uC (S : NS) : ℕ :=
  (S.Xlevel 3 ∩ sumExact (S.Pleft) 2).card

/-- `r = |X₃ ∩ (3A \ 2A)|`. -/
noncomputable def rC (S : NS) : ℕ :=
  (S.Xlevel 3 ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2)).card

/-- `b₂ = |Y ∩ 2A|`, where `Y = X₄ \ P = X4D`. -/
noncomputable def b2C (S : NS) : ℕ :=
  (X4D S ∩ sumExact (S.Pleft) 2).card

/-- `b₃ = |Y ∩ (3A \ 2A)|`. -/
noncomputable def b3C (S : NS) : ℕ :=
  (X4D S ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2)).card

/-- `b₄ = |Y ∩ (4A \ 3Ã)|`, where `3Ã = sumLe A 3`. -/
noncomputable def b4C (S : NS) : ℕ :=
  (X4D S ∩ (sumExact (S.Pleft) 4 \ sumLe (S.Pleft) 3)).card

/-- `v = |X₃ ∩ 3A|`. -/
noncomputable def vC (S : NS) : ℕ :=
  (S.Xlevel 3 ∩ sumExact (S.Pleft) 3).card

/-- `w = |Y ∩ 3A|`. -/
noncomputable def wC (S : NS) : ℕ :=
  (X4D S ∩ sumExact (S.Pleft) 3).card

/-- `z = |Y ∩ 4A|`. -/
noncomputable def zC (S : NS) : ℕ :=
  (X4D S ∩ sumExact (S.Pleft) 4).card

/-- `ov₃ = |X₃ ∩ 2A ∩ 3A|`. -/
noncomputable def ov3C (S : NS) : ℕ :=
  (S.Xlevel 3 ∩ sumExact (S.Pleft) 2 ∩ sumExact (S.Pleft) 3).card

/-- `o = |Y ∩ 2A ∩ 3A|`. -/
noncomputable def oC (S : NS) : ℕ :=
  (X4D S ∩ sumExact (S.Pleft) 2 ∩ sumExact (S.Pleft) 3).card

lemma mult_mem_Plevel_one {S : NS} (hq : S.q = 4) : S.mult ∈ S.Plevel 1 := by
  rw [Plevel_one_eq_insert_mult_Xlevel_one S hq]
  exact Finset.mem_insert_self _ _

lemma Pleft_erase_mult_eq {S : NS} (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    (S.Pleft).erase S.mult = S.Xlevel 1 ∪ S.Plevel 2 := by
  ext x
  simp only [Finset.mem_erase, Pleft_eq_Plevel_one_union_Plevel_two hq hP3,
    Plevel_one_eq_insert_mult_Xlevel_one S hq, Finset.mem_insert,
    Finset.mem_union]
  constructor
  · rintro ⟨hne, h | hP2⟩
    · rcases h with hxm | hX1
      · exact absurd hxm hne
      · exact Or.inl hX1
    · exact Or.inr hP2
  · rintro (hX1 | hP2)
    · refine ⟨?_, Or.inl (Or.inr hX1)⟩
      intro hxm
      subst hxm
      exact mult_not_mem_Xlevel_one S hX1
    · refine ⟨?_, Or.inr hP2⟩
      intro hxm
      subst hxm
      have hlev1 : S.inLevel 1 S.mult :=
        ((S.mem_Plevel).1 (mult_mem_Plevel_one (S := S) hq)).2.1
      have hlev2 : S.inLevel 2 S.mult := ((S.mem_Plevel).1 hP2).2.1
      have := inLevel_unique hlev1 hlev2
      omega

lemma Plevel_two_disjoint_Xlevel_two_sumExact (S : NS) :
    Disjoint (S.Plevel 2) (S.Xlevel 2 ∩ sumExact (S.Pleft) 2) := by
  rw [Finset.disjoint_left]
  intro x hP2 hInter
  have hxprim : S.IsPrimitive x :=
    (S.mem_primitives).1 ((S.mem_Plevel).1 hP2).2.2
  have hxsum : x ∈ sumExact (S.Pleft) 2 := (Finset.mem_inter.mp hInter).2
  exact sumExact_not_primitive (Pleft_pos S) (Pleft_subset_S S) (by omega) hxsum hxprim

lemma Xlevel_two_eq_Plevel_two_union (S : NS) :
    S.Xlevel 2 = S.Plevel 2 ∪ (S.Xlevel 2 ∩ sumExact (S.Pleft) 2) := by
  ext x
  constructor
  · intro hx
    rcases Xlevel_two_subset_Plevel_two_or_sumExact S hx with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Plevel_two_subset_Xlevel_two S h
    · exact (Finset.mem_inter.mp h).1

lemma Plevel_three_empty_of_p_three_zero {S : NS} (h : S.p 3 = 0) :
    S.Plevel 3 = ∅ :=
  (Plevel_three_eq_empty_iff_p_three_eq_zero S).2 h

lemma Xlevel_three_eq_union {S : NS} (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    S.Xlevel 3 =
      (S.Xlevel 3 ∩ sumExact (S.Pleft) 2) ∪
        (S.Xlevel 3 ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2)) := by
  ext x
  constructor
  · intro hx
    have hnon : x ∉ S.primitives := by
      intro hp
      have hmem : x ∈ S.Plevel 3 :=
        (S.mem_Plevel).2 ⟨Xlevel_mem_S hx, ((S.mem_Xlevel).1 hx).2, hp⟩
      rw [hP3] at hmem
      exact Finset.notMem_empty x hmem
    obtain ⟨r, hr2, hrle, hsum⟩ :=
      exists_sumExact_of_Xlevel_nonprim (S := S) (j := 3)
        (by omega) (by omega) hx hnon
    have hcases : r = 2 ∨ r = 3 := by omega
    rcases hcases with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hsum⟩)
    · by_cases h2 : x ∈ sumExact (S.Pleft) 2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hsum, h2⟩⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_inter.mp h).1
    · exact (Finset.mem_inter.mp h).1

lemma X4D_subset_union (S : NS) :
    X4D S ⊆
      (X4D S ∩ sumExact (S.Pleft) 2) ∪
        (X4D S ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2)) ∪
          (X4D S ∩ (sumExact (S.Pleft) 4 \ sumLe (S.Pleft) 3)) := by
  intro x hx
  obtain ⟨hxX4, hxnon⟩ := (mem_X4D).1 hx
  obtain ⟨r, hr2, hrle, hsum⟩ :=
    exists_sumExact_of_Xlevel_nonprim (S := S) (j := 4)
      (by omega) (by omega) hxX4 hxnon
  have hcases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_inter.mpr ⟨hx, hsum⟩))
  · by_cases h2 : x ∈ sumExact (S.Pleft) 2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hx, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hsum, h2⟩⟩))
  · by_cases h2 : x ∈ sumExact (S.Pleft) 2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hx, h2⟩))
    · by_cases h3 : x ∈ sumExact (S.Pleft) 3
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨h3, h2⟩⟩))
      · have hnotLe : x ∉ sumLe (S.Pleft) 3 := by
          intro hle
          rw [mem_sumLe] at hle
          rcases hle with ⟨s, hs3, hxs⟩
          have hscases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
          rcases hscases with rfl | rfl | rfl | rfl
          · rw [mem_sumExact_zero] at hxs
            subst hxs
            have hpos := Xlevel_pos (by norm_num : 1 ≤ 4) hxX4
            omega
          · rw [mem_sumExact_one] at hxs
            exact hxnon (Pleft_subset_primitives S hxs)
          · exact h2 hxs
          · exact h3 hxs
        exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hsum, hnotLe⟩⟩)

lemma X4D_eq_union {S : NS} :
    X4D S =
      (X4D S ∩ sumExact (S.Pleft) 2) ∪
        (X4D S ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2)) ∪
          (X4D S ∩ (sumExact (S.Pleft) 4 \ sumLe (S.Pleft) 3)) := by
  apply Finset.Subset.antisymm (X4D_subset_union S)
  intro x hx
  simp only [Finset.mem_union, Finset.mem_inter] at hx ⊢
  rcases hx with (h | h) | h
  · exact h.1
  · exact h.1
  · exact h.1

/-! ## 3. Survivor counts for `H₁, H₁', H₂` (identifications (7.1)–(7.3)) -/

lemma Xlevel_one_subset_Pleft {S : NS} (hq : S.q = 4) :
    S.Xlevel 1 ⊆ S.Pleft := by
  intro x hx
  rw [S.mem_Pleft]
  refine ⟨?_, ?_⟩
  · exact Xlevel_one_subset_primitives S hx
  · have hup : x < 2 * S.mult - S.rho := by simpa using Xlevel_lt_upper hx
    rw [conductor_eq_four_mul_sub_rho hq]
    have hm := S.mult_pos
    omega

lemma Xlevel_three_not_primitive {S : NS} (hP3 : S.Plevel 3 = ∅) {x : ℕ}
    (hx : x ∈ S.Xlevel 3) : x ∉ S.primitives := by
  intro hp
  have hmem : x ∈ S.Plevel 3 :=
    (S.mem_Plevel).2 ⟨Xlevel_mem_S hx, ((S.mem_Xlevel).1 hx).2, hp⟩
  rw [hP3] at hmem
  exact Finset.notMem_empty x hmem

lemma sumExact_two_apery_mem {S : NS} (hq : S.q = 4) {x : ℕ}
    (hx : x ∈ sumExact (S.Pleft) 2) (hAp : S.IsApery x) :
    x ∈ S.Xlevel 2 ∨ x ∈ S.Xlevel 3 ∨ x ∈ X4D S := by
  have hxS : x ∈ S := sumExact_subset_of_subset (Pleft_subset_S S) hx
  have hxge : 2 * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hx
  have hxlt : x < 5 * S.mult - S.rho := apery_lt_five_mul_sub_rho hq hAp
  have hxlt' : x < (4 + 1) * S.mult - S.rho := by simpa using hxlt
  obtain ⟨j, hj4, hlev⟩ := exists_inLevel_le hxlt'
  have hjge : 2 ≤ j := by
    by_contra hlt
    have hjle : j ≤ 1 := by omega
    have hup : x < (j + 1) * S.mult - S.rho := hlev.2
    have hmul : (j + 1) * S.mult ≤ 2 * S.mult :=
      Nat.mul_le_mul_right S.mult (by omega)
    have hsub : (j + 1) * S.mult - S.rho ≤ 2 * S.mult - S.rho :=
      Nat.sub_le_sub_right hmul S.rho
    omega
  have hxX : x ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hAp, hlev⟩
  have hcases : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl hxX
  · exact Or.inr (Or.inl hxX)
  · right; right
    rw [mem_X4D]
    refine ⟨hxX, ?_⟩
    intro hmem
    exact sumExact_not_primitive (Pleft_pos S) (Pleft_subset_S S) (by omega) hx
      ((S.mem_primitives).1 hmem)

lemma sumExact_three_apery_mem {S : NS} (hq : S.q = 4) {x : ℕ}
    (hx : x ∈ sumExact (S.Pleft) 3) (hAp : S.IsApery x) :
    x ∈ S.Xlevel 3 ∨ x ∈ X4D S := by
  have hxS : x ∈ S := sumExact_subset_of_subset (Pleft_subset_S S) hx
  have hxge : 3 * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hx
  have hxlt : x < 5 * S.mult - S.rho := apery_lt_five_mul_sub_rho hq hAp
  have hxlt' : x < (4 + 1) * S.mult - S.rho := by simpa using hxlt
  obtain ⟨j, hj4, hlev⟩ := exists_inLevel_le hxlt'
  have hjge : 3 ≤ j := by
    by_contra hlt
    have hjle : j ≤ 2 := by omega
    have hup : x < (j + 1) * S.mult - S.rho := hlev.2
    have hmul : (j + 1) * S.mult ≤ 3 * S.mult :=
      Nat.mul_le_mul_right S.mult (by omega)
    have hsub : (j + 1) * S.mult - S.rho ≤ 3 * S.mult - S.rho :=
      Nat.sub_le_sub_right hmul S.rho
    omega
  have hxX : x ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hAp, hlev⟩
  have hcases : j = 3 ∨ j = 4 := by omega
  rcases hcases with rfl | rfl
  · exact Or.inl hxX
  · right
    rw [mem_X4D]
    refine ⟨hxX, ?_⟩
    intro hmem
    exact sumExact_not_primitive (Pleft_pos S) (Pleft_subset_S S) (by omega) hx
      ((S.mem_primitives).1 hmem)

lemma sumExact_four_apery_mem {S : NS} (hq : S.q = 4) {x : ℕ}
    (hx : x ∈ sumExact (S.Pleft) 4) (hAp : S.IsApery x) :
    x ∈ X4D S := by
  have hxS : x ∈ S := sumExact_subset_of_subset (Pleft_subset_S S) hx
  have hxge : 4 * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hx
  have hxlt : x < 5 * S.mult - S.rho := apery_lt_five_mul_sub_rho hq hAp
  have hxlt' : x < (4 + 1) * S.mult - S.rho := by simpa using hxlt
  obtain ⟨j, hj4, hlev⟩ := exists_inLevel_le hxlt'
  have hjge : 4 ≤ j := by
    by_contra hlt
    have hjle : j ≤ 3 := by omega
    have hup : x < (j + 1) * S.mult - S.rho := hlev.2
    have hmul : (j + 1) * S.mult ≤ 4 * S.mult :=
      Nat.mul_le_mul_right S.mult (by omega)
    have hsub : (j + 1) * S.mult - S.rho ≤ 4 * S.mult - S.rho :=
      Nat.sub_le_sub_right hmul S.rho
    omega
  have hj4eq : j = 4 := by omega
  subst hj4eq
  have hxX : x ∈ S.Xlevel 4 := (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hAp, hlev⟩
  rw [mem_X4D]
  refine ⟨hxX, ?_⟩
  intro hmem
  exact sumExact_not_primitive (Pleft_pos S) (Pleft_subset_S S) (by omega) hx
    ((S.mem_primitives).1 hmem)

lemma Xlevel_disjoint {S : NS} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (S.Xlevel i) (S.Xlevel j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  exact hij (inLevel_unique ((S.mem_Xlevel).1 hi).2 ((S.mem_Xlevel).1 hj).2)

lemma ordinarySurvivors_one_eq_erase (S : NS) (hq : S.q = 4)
    (hP3 : S.Plevel 3 = ∅) :
    ordinarySurvivors S S.Pleft 1 = (S.Pleft).erase S.mult := by
  ext x
  simp only [ordinarySurvivors, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hx, hAp⟩
    rw [mem_sumExact_one] at hx
    refine ⟨?_, hx⟩
    intro hxm
    subst hxm
    exact not_isApery_mult S hAp
  · rintro ⟨hne, hx⟩
    rw [mem_sumExact_one]
    refine ⟨hx, ?_⟩
    have hP := (S.mem_Pleft).1 hx
    have hxS : x ∈ S := ((S.mem_primitives).1 hP.1).1
    have hxpos : 0 < x := ((S.mem_primitives).1 hP.1).2.1
    have hxge : S.mult ≤ x := S.mult_le hxS hxpos
    refine ⟨hxS, Or.inr ?_⟩
    intro hsub
    have hsubpos : 0 < x - S.mult := by omega
    have hdecomp : x = S.mult + (x - S.mult) := by omega
    have hprim := (S.mem_primitives).1 hP.1
    exact hprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hsubpos hdecomp

lemma H1Card_one_eq (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    H1Card S S.Pleft 1 = S.Pleft.card - 1 := by
  rw [H1Card, ordinarySurvivors_one_eq_erase S hq hP3,
    Finset.card_erase_of_mem (mult_mem_Pleft hq)]

lemma H1Card_two_eq (S : NS) (hq : S.q = 4) :
    H1Card S S.Pleft 2 = aC S + uC S + b2C S := by
  have hset : ordinarySurvivors S S.Pleft 2 =
      (S.Xlevel 2 ∩ sumExact (S.Pleft) 2) ∪
      (S.Xlevel 3 ∩ sumExact (S.Pleft) 2) ∪
      (X4D S ∩ sumExact (S.Pleft) 2) := by
    ext x
    simp only [ordinarySurvivors, Finset.mem_filter, Finset.mem_union,
      Finset.mem_inter]
    constructor
    · rintro ⟨hx, hAp⟩
      rcases sumExact_two_apery_mem hq hx hAp with h2 | h3 | h4
      · exact Or.inl (Or.inl ⟨h2, hx⟩)
      · exact Or.inl (Or.inr ⟨h3, hx⟩)
      · exact Or.inr ⟨h4, hx⟩
    · rintro ((⟨h2, hx⟩ | ⟨h3, hx⟩) | ⟨h4, hx⟩)
      · exact ⟨hx, Xlevel_isApery h2⟩
      · exact ⟨hx, Xlevel_isApery h3⟩
      · exact ⟨hx, Xlevel_isApery ((mem_X4D).1 h4).1⟩
  have hd12 : Disjoint (S.Xlevel 2 ∩ sumExact (S.Pleft) 2)
      (S.Xlevel 3 ∩ sumExact (S.Pleft) 2) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.disjoint_left.mp (Xlevel_disjoint (by norm_num : (2:ℕ) ≠ 3))
      (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1)
  have hd123 : Disjoint
      ((S.Xlevel 2 ∩ sumExact (S.Pleft) 2) ∪
        (S.Xlevel 3 ∩ sumExact (S.Pleft) 2))
      (X4D S ∩ sumExact (S.Pleft) 2) := by
    rw [Finset.disjoint_left]
    intro x hx h4
    rcases Finset.mem_union.mp hx with h2 | h3
    · exact Finset.disjoint_left.mp (Xlevel_disjoint (by norm_num : (2:ℕ) ≠ 4))
        (Finset.mem_inter.mp h2).1 ((mem_X4D).1 (Finset.mem_inter.mp h4).1).1
    · exact Finset.disjoint_left.mp (Xlevel_disjoint (by norm_num : (3:ℕ) ≠ 4))
        (Finset.mem_inter.mp h3).1 ((mem_X4D).1 (Finset.mem_inter.mp h4).1).1
  rw [H1Card, hset, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12]
  rfl

lemma H1Card_three_eq (S : NS) (hq : S.q = 4) :
    H1Card S S.Pleft 3 = vC S + wC S := by
  have hset : ordinarySurvivors S S.Pleft 3 =
      (S.Xlevel 3 ∩ sumExact (S.Pleft) 3) ∪
      (X4D S ∩ sumExact (S.Pleft) 3) := by
    ext x
    simp only [ordinarySurvivors, Finset.mem_filter, Finset.mem_union,
      Finset.mem_inter]
    constructor
    · rintro ⟨hx, hAp⟩
      rcases sumExact_three_apery_mem hq hx hAp with h3 | h4
      · exact Or.inl ⟨h3, hx⟩
      · exact Or.inr ⟨h4, hx⟩
    · rintro (⟨h3, hx⟩ | ⟨h4, hx⟩)
      · exact ⟨hx, Xlevel_isApery h3⟩
      · exact ⟨hx, Xlevel_isApery ((mem_X4D).1 h4).1⟩
  have hd : Disjoint (S.Xlevel 3 ∩ sumExact (S.Pleft) 3)
      (X4D S ∩ sumExact (S.Pleft) 3) := by
    rw [Finset.disjoint_left]
    intro x h3 h4
    exact Finset.disjoint_left.mp (Xlevel_disjoint (by norm_num : (3:ℕ) ≠ 4))
      (Finset.mem_inter.mp h3).1 ((mem_X4D).1 (Finset.mem_inter.mp h4).1).1
  rw [H1Card, hset, Finset.card_union_of_disjoint hd]
  rfl

lemma H1Card_four_eq (S : NS) (hq : S.q = 4) :
    H1Card S S.Pleft 4 = zC S := by
  have hset : ordinarySurvivors S S.Pleft 4 = X4D S ∩ sumExact (S.Pleft) 4 := by
    ext x
    simp only [ordinarySurvivors, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hx, hAp⟩
      exact ⟨sumExact_four_apery_mem hq hx hAp, hx⟩
    · rintro ⟨h4, hx⟩
      exact ⟨hx, Xlevel_isApery ((mem_X4D).1 h4).1⟩
  rw [H1Card, hset]
  rfl

lemma highTwoMultiple_two_iff (S : NS) (A : Finset ℕ) {x : ℕ} :
    highTwoMultiple S A 2 x ↔ x ∈ sumExact A 2 ∧ S.conductor ≤ x := by
  unfold highTwoMultiple
  constructor
  · rintro ⟨-, μ, hμ, hc, γ, hγ, hsum⟩
    rw [show (2 : ℕ) - 2 = 0 by norm_num, mem_sumExact_zero] at hγ
    subst hγ
    have : μ = x := by omega
    exact ⟨this ▸ hμ, this ▸ hc⟩
  · rintro ⟨hx, hc⟩
    refine ⟨by norm_num, x, hx, hc, 0, ?_, by simp⟩
    rw [show (2 : ℕ) - 2 = 0 by norm_num]
    exact mem_sumExact_zero.mpr rfl

lemma H1'Card_one_eq (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    H1'Card S S.Pleft 1 = S.Pleft.card - 1 := by
  classical
  have h : (ordinarySurvivors S S.Pleft 1).filter
      (fun ν => ¬ highTwoMultiple S S.Pleft 1 ν) = ordinarySurvivors S S.Pleft 1 := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    intro hht
    unfold highTwoMultiple at hht
    omega
  rw [H1'Card, h]
  exact H1Card_one_eq S hq hP3

lemma H1'Card_two_eq (S : NS) (hq : S.q = 4) :
    H1'Card S S.Pleft 2 = aC S + uC S := by
  classical
  have hset : (ordinarySurvivors S S.Pleft 2).filter
      (fun ν => ¬ highTwoMultiple S S.Pleft 2 ν) =
      (S.Xlevel 2 ∩ sumExact (S.Pleft) 2) ∪
        (S.Xlevel 3 ∩ sumExact (S.Pleft) 2) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter,
      ordinarySurvivors]
    constructor
    · rintro ⟨⟨hx, hAp⟩, hnot⟩
      rcases sumExact_two_apery_mem hq hx hAp with h2 | h3 | h4
      · exact Or.inl ⟨h2, hx⟩
      · exact Or.inr ⟨h3, hx⟩
      · exfalso
        apply hnot
        rw [highTwoMultiple_two_iff]
        refine ⟨hx, ?_⟩
        have hlev := ((S.mem_Xlevel).1 ((mem_X4D).1 h4).1).2
        have hc := conductor_eq_four_mul_sub_rho hq
        unfold NS.inLevel at hlev
        omega
    · rintro (⟨h2, hx⟩ | ⟨h3, hx⟩)
      · refine ⟨⟨hx, Xlevel_isApery h2⟩, ?_⟩
        intro hht
        rw [highTwoMultiple_two_iff] at hht
        have hup : x < 3 * S.mult - S.rho := by simpa using Xlevel_lt_upper h2
        have hc := conductor_eq_four_mul_sub_rho hq
        have hm := S.mult_pos
        omega
      · refine ⟨⟨hx, Xlevel_isApery h3⟩, ?_⟩
        intro hht
        rw [highTwoMultiple_two_iff] at hht
        have hup : x < 4 * S.mult - S.rho := by simpa using Xlevel_lt_upper h3
        have hc := conductor_eq_four_mul_sub_rho hq
        omega
  have hd : Disjoint (S.Xlevel 2 ∩ sumExact (S.Pleft) 2)
      (S.Xlevel 3 ∩ sumExact (S.Pleft) 2) := by
    rw [Finset.disjoint_left]
    intro x h2 h3
    exact Finset.disjoint_left.mp (Xlevel_disjoint (by norm_num : (2:ℕ) ≠ 3))
      (Finset.mem_inter.mp h2).1 (Finset.mem_inter.mp h3).1
  rw [H1'Card, hset, Finset.card_union_of_disjoint hd]
  rfl

lemma H1'Card_three_eq (S : NS) (hq : S.q = 4) :
    H1'Card S S.Pleft 3 = vC S + wC S := by
  classical
  have hfilter : (ordinarySurvivors S S.Pleft 3).filter
      (fun ν => ¬ highTwoMultiple S S.Pleft 3 ν) = ordinarySurvivors S S.Pleft 3 := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    intro hht
    rw [ordinarySurvivors, Finset.mem_filter] at hx
    unfold highTwoMultiple at hht
    rcases hht with ⟨-, μ, hμ, hc, γ, hγ, hsum⟩
    rw [show (3 : ℕ) - 2 = 1 by norm_num, mem_sumExact_one] at hγ
    have hγge : S.mult ≤ γ := Pleft_ge_mult S γ hγ
    have hxlt := S.apery_lt_conductor_add_mult hx.2
    omega
  rw [H1'Card, hfilter]
  exact H1Card_three_eq S hq

lemma H1'Card_four_eq (S : NS) (hq : S.q = 4) :
    H1'Card S S.Pleft 4 = zC S := by
  classical
  have hfilter : (ordinarySurvivors S S.Pleft 4).filter
      (fun ν => ¬ highTwoMultiple S S.Pleft 4 ν) = ordinarySurvivors S S.Pleft 4 := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    intro hht
    rw [ordinarySurvivors, Finset.mem_filter] at hx
    unfold highTwoMultiple at hht
    rcases hht with ⟨-, μ, hμ, hc, γ, hγ, hsum⟩
    rw [show (4 : ℕ) - 2 = 2 by norm_num] at hγ
    have hγge : 2 * S.mult ≤ γ := sumExact_ge (Pleft_ge_mult S) hγ
    have hxlt := S.apery_lt_conductor_add_mult hx.2
    have hm := S.mult_pos
    omega
  rw [H1'Card, hfilter]
  exact H1Card_four_eq S hq

/-! ### Cumulative survivors `H₂` -/

lemma cumSurvivors_one_eq_Xlevel_one_general {S : NS} (hq : S.q = 4)
    (hP3 : S.Plevel 3 = ∅) :
    cumSurvivors S S.Pleft 1 = S.Xlevel 1 := by
  ext x
  rw [mem_cumSurvivors]
  constructor
  · rintro ⟨hle, hnotbad⟩
    rw [mem_sumLe] at hle
    rcases hle with ⟨r, hr1, hxr⟩
    have hxrA : x ∈ S.Pleft := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with rfl | rfl
      · rw [mem_sumExact_zero] at hxr
        subst hxr
        exfalso
        apply hnotbad
        left
        refine ⟨by norm_num, ?_⟩
        rw [mem_sumLe]
        exact ⟨0, le_rfl, mem_sumExact_zero.mpr rfl⟩
      · rwa [mem_sumExact_one] at hxr
    have hAp : S.IsApery x := by
      refine ⟨Pleft_subset_S S x hxrA, Or.inr ?_⟩
      intro hsub
      apply hnotbad
      right; left
      exact ⟨Pleft_ge_mult S x hxrA, hsub⟩
    have hxlt : x < 2 * S.mult - S.rho := by
      by_contra hge
      apply hnotbad
      right; right
      refine ⟨by norm_num, ?_, ?_⟩
      · rw [mem_sumExact_one]; exact hxrA
      · have heq : 1 * S.mult + (S.mult - S.rho) = 2 * S.mult - S.rho := by
          have hr := S.rho_lt_mult
          have hm := S.mult_pos
          omega
        omega
    have hxge : S.mult ≤ x := Pleft_ge_mult S x hxrA
    rw [S.mem_Xlevel]
    refine ⟨(S.mem_apery).2 hAp, ?_⟩
    unfold NS.inLevel
    constructor
    · have : 1 * S.mult - S.rho ≤ S.mult := by
        have hr := S.rho_lt_mult
        omega
      omega
    · simpa using hxlt
  · intro hx
    have hxP := Xlevel_one_subset_Pleft hq hx
    have hxle : x ∈ sumLe (S.Pleft) 1 := by
      rw [mem_sumLe]
      refine ⟨1, le_rfl, ?_⟩
      rwa [mem_sumExact_one]
    refine ⟨hxle, ?_⟩
    intro hbad
    rcases hbad with ⟨-, ha⟩ | ⟨hm, hsub⟩ | ⟨-, hc, hcut⟩
    · have hx0 := mem_sumLe_zero.mp ha
      have hxpos : 0 < x := Xlevel_pos (by norm_num) hx
      omega
    · have hxAp := Xlevel_isApery hx
      rcases hxAp.2 with hlt | hnot
      · have hxge := Xlevel_ge_mult (by norm_num : 1 ≤ 1) hx
        omega
      · exact hnot hsub
    · have hup : x < 2 * S.mult - S.rho := by simpa using Xlevel_lt_upper hx
      have heq : 1 * S.mult + (S.mult - S.rho) = 2 * S.mult - S.rho := by
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
      omega

lemma cumSurvivors_two_eq_Xlevel_two_inter {S : NS} (hq : S.q = 4)
    (hP3 : S.Plevel 3 = ∅) :
    cumSurvivors S S.Pleft 2 = S.Xlevel 2 ∩ sumExact (S.Pleft) 2 := by
  ext x
  rw [mem_cumSurvivors, Finset.mem_inter]
  constructor
  · rintro ⟨hle, hnotbad⟩
    have hnota : ¬ (1 ≤ 2 ∧ x ∈ sumLe (S.Pleft) (2 - 1)) :=
      fun h => hnotbad (Or.inl h)
    have hnotb : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) :=
      fun h => hnotbad (Or.inr (Or.inl h))
    have hnotc : ¬ (1 ≤ 2 ∧ x ∈ sumExact (S.Pleft) 2 ∧
        2 * S.mult + (S.mult - S.rho) ≤ x) :=
      fun h => hnotbad (Or.inr (Or.inr h))
    rw [mem_sumLe] at hle
    rcases hle with ⟨r, hr2, hxr⟩
    have hr2eq : r = 2 := by
      by_contra hne
      have hrle1 : r ≤ 1 := by omega
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [mem_sumLe]
      exact ⟨r, hrle1, hxr⟩
    subst hr2eq
    have hxge : 2 * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hxr
    have hxS : x ∈ S := sumExact_subset_of_subset (Pleft_subset_S S) hxr
    have hAp : S.IsApery x := by
      refine ⟨hxS, Or.inr ?_⟩
      intro hsub
      exact hnotb ⟨by omega, hsub⟩
    have hxlt : x < 3 * S.mult - S.rho := by
      by_contra hge
      apply hnotc
      refine ⟨by norm_num, hxr, ?_⟩
      have heq : 2 * S.mult + (S.mult - S.rho) = 3 * S.mult - S.rho := by
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
      omega
    refine ⟨?_, hxr⟩
    rw [S.mem_Xlevel]
    refine ⟨(S.mem_apery).2 hAp, ?_⟩
    unfold NS.inLevel
    constructor
    · have hr := S.rho_lt_mult
      omega
    · simpa using hxlt
  · rintro ⟨hX2, hx2⟩
    have hxAp := Xlevel_isApery hX2
    have hxS := Xlevel_mem_S hX2
    have hxge : 2 * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hx2
    have hlev := ((S.mem_Xlevel).1 hX2).2
    have hxlt : x < 3 * S.mult - S.rho := by
      unfold NS.inLevel at hlev
      exact hlev.2
    have hle : x ∈ sumLe (S.Pleft) 2 := by
      rw [mem_sumLe]
      exact ⟨2, le_rfl, hx2⟩
    refine ⟨hle, ?_⟩
    intro hbad
    rcases hbad with ⟨-, ha⟩ | ⟨hm, hsub⟩ | ⟨-, hc, hcut⟩
    · rw [mem_sumLe] at ha
      rcases ha with ⟨r, hr1, hxr⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with rfl | rfl
      · rw [mem_sumExact_zero] at hxr
        subst hxr
        omega
      · rw [mem_sumExact_one] at hxr
        have hprim : x ∈ S.primitives := Pleft_subset_primitives S hxr
        have hnon := sumExact_not_primitive (Pleft_pos S) (Pleft_subset_S S)
          (by norm_num : 2 ≤ (2:ℕ)) hx2
        exact hnon ((S.mem_primitives).1 hprim)
    · rcases hxAp.2 with hlt | hnot
      · omega
      · exact hnot hsub
    · have heq : 2 * S.mult + (S.mult - S.rho) = 3 * S.mult - S.rho := by
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
      omega

lemma cumSurvivors_three_eq_Xlevel_three_sdiff {S : NS} (hq : S.q = 4)
    (hP3 : S.Plevel 3 = ∅) :
    cumSurvivors S S.Pleft 3 =
      S.Xlevel 3 ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2) := by
  ext x
  rw [mem_cumSurvivors, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hle, hnotbad⟩
    have hnota : ¬ (1 ≤ 3 ∧ x ∈ sumLe (S.Pleft) (3 - 1)) :=
      fun h => hnotbad (Or.inl h)
    have hnotb : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) :=
      fun h => hnotbad (Or.inr (Or.inl h))
    have hnotc : ¬ (1 ≤ 3 ∧ x ∈ sumExact (S.Pleft) 3 ∧
        3 * S.mult + (S.mult - S.rho) ≤ x) :=
      fun h => hnotbad (Or.inr (Or.inr h))
    rw [mem_sumLe] at hle
    rcases hle with ⟨r, hr3, hxr⟩
    have hr3eq : r = 3 := by
      by_contra hne
      have hrle2 : r ≤ 2 := by omega
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [mem_sumLe]
      exact ⟨r, hrle2, hxr⟩
    subst hr3eq
    have hxge : 3 * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hxr
    have hxS : x ∈ S := sumExact_subset_of_subset (Pleft_subset_S S) hxr
    have hAp : S.IsApery x := by
      refine ⟨hxS, Or.inr ?_⟩
      intro hsub
      exact hnotb ⟨by omega, hsub⟩
    have hxlt : x < 4 * S.mult - S.rho := by
      by_contra hge
      apply hnotc
      refine ⟨by norm_num, hxr, ?_⟩
      have heq : 3 * S.mult + (S.mult - S.rho) = 4 * S.mult - S.rho := by
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
      omega
    have hxnot2 : x ∉ sumExact (S.Pleft) 2 := by
      intro h2
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [mem_sumLe]
      exact ⟨2, le_rfl, h2⟩
    have hxX3 : x ∈ S.Xlevel 3 := by
      rw [S.mem_Xlevel]
      refine ⟨(S.mem_apery).2 hAp, ?_⟩
      unfold NS.inLevel
      constructor
      · have hr := S.rho_lt_mult
        omega
      · simpa using hxlt
    exact ⟨hxX3, hxr, hxnot2⟩
  · rintro ⟨hX3, hx3, hxnot2⟩
    have hxAp := Xlevel_isApery hX3
    have hxge : 3 * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hx3
    have hlev := ((S.mem_Xlevel).1 hX3).2
    have hxlt : x < 4 * S.mult - S.rho := by
      unfold NS.inLevel at hlev
      exact hlev.2
    have hle : x ∈ sumLe (S.Pleft) 3 := by
      rw [mem_sumLe]
      exact ⟨3, le_rfl, hx3⟩
    refine ⟨hle, ?_⟩
    intro hbad
    rcases hbad with ⟨-, ha⟩ | ⟨hm, hsub⟩ | ⟨-, hc, hcut⟩
    · rw [mem_sumLe] at ha
      rcases ha with ⟨r, hr2, hxr⟩
      have hrcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hrcases with rfl | rfl | rfl
      · rw [mem_sumExact_zero] at hxr
        subst hxr
        have hpos := Xlevel_pos (by norm_num : 1 ≤ 3) hX3
        omega
      · rw [mem_sumExact_one] at hxr
        exact hxnot2 (by
          -- x ∈ A implies x ∈ 2A? no: but x∈A and X3 nonprimitive?
          -- impossible because x∈3A has x≥3m > c? Actually x∈A⊆primitives vs nonprim
          exact absurd hxr (by
            intro hxA
            have hprim := Pleft_subset_primitives S hxA
            exact Xlevel_three_not_primitive hP3 hX3 hprim))
      · exact hxnot2 hxr
    · rcases hxAp.2 with hlt | hnot
      · omega
      · exact hnot hsub
    · have heq : 3 * S.mult + (S.mult - S.rho) = 4 * S.mult - S.rho := by
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
      omega

lemma cumSurvivors_four_eq_X4D_sdiff {S : NS} (hq : S.q = 4) :
    cumSurvivors S S.Pleft 4 =
      X4D S ∩ (sumExact (S.Pleft) 4 \ sumLe (S.Pleft) 3) := by
  ext x
  rw [mem_cumSurvivors, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hle, hnotbad⟩
    have hnota : ¬ (1 ≤ 4 ∧ x ∈ sumLe (S.Pleft) (4 - 1)) :=
      fun h => hnotbad (Or.inl h)
    have hnotb : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) :=
      fun h => hnotbad (Or.inr (Or.inl h))
    have hnotc : ¬ (1 ≤ 4 ∧ x ∈ sumExact (S.Pleft) 4 ∧
        4 * S.mult + (S.mult - S.rho) ≤ x) :=
      fun h => hnotbad (Or.inr (Or.inr h))
    rw [mem_sumLe] at hle
    rcases hle with ⟨r, hr4, hxr⟩
    have hr4eq : r = 4 := by
      by_contra hne
      have hrle3 : r ≤ 3 := by omega
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [mem_sumLe]
      exact ⟨r, hrle3, hxr⟩
    subst hr4eq
    have hxge : 4 * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hxr
    have hxS : x ∈ S := sumExact_subset_of_subset (Pleft_subset_S S) hxr
    have hAp : S.IsApery x := by
      refine ⟨hxS, Or.inr ?_⟩
      intro hsub
      exact hnotb ⟨by omega, hsub⟩
    have hxlt : x < 5 * S.mult - S.rho := by
      by_contra hge
      apply hnotc
      refine ⟨by norm_num, hxr, ?_⟩
      have heq : 4 * S.mult + (S.mult - S.rho) = 5 * S.mult - S.rho := by
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
      omega
    have hxnot3 : x ∉ sumLe (S.Pleft) 3 := by
      intro h3
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [show (4 : ℕ) - 1 = 3 by norm_num]
      exact h3
    have hxX4 : x ∈ S.Xlevel 4 := by
      rw [S.mem_Xlevel]
      refine ⟨(S.mem_apery).2 hAp, ?_⟩
      unfold NS.inLevel
      constructor
      · have hr := S.rho_lt_mult
        omega
      · simpa using hxlt
    have hxnon : x ∉ S.primitives := by
      intro hp
      exact sumExact_not_primitive (Pleft_pos S) (Pleft_subset_S S)
        (by norm_num : 2 ≤ (4:ℕ)) hxr ((S.mem_primitives).1 hp)
    exact ⟨(mem_X4D).2 ⟨hxX4, hxnon⟩, hxr, hxnot3⟩
  · rintro ⟨hX4D, hx4, hxnot3⟩
    have hxX4 := (mem_X4D).1 hX4D
    have hxAp := Xlevel_isApery hxX4.1
    have hxge : 4 * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hx4
    have hle : x ∈ sumLe (S.Pleft) 4 := by
      rw [mem_sumLe]
      exact ⟨4, le_rfl, hx4⟩
    refine ⟨hle, ?_⟩
    intro hbad
    rcases hbad with ⟨-, ha⟩ | ⟨hm, hsub⟩ | ⟨-, hc, hcut⟩
    · exact hxnot3 ha
    · rcases hxAp.2 with hlt | hnot
      · omega
      · exact hnot hsub
    · have hxlt : x < 5 * S.mult - S.rho := apery_lt_five_mul_sub_rho hq hxAp
      have heq : 4 * S.mult + (S.mult - S.rho) = 5 * S.mult - S.rho := by
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
      omega

lemma H2Card_one_eq (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    H2Card S S.Pleft 1 = S.p 1 - 1 := by
  rw [H2Card, cumSurvivors_one_eq_Xlevel_one_general hq hP3]
  have h := card_Plevel_one S hq
  omega

lemma H2Card_two_eq (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    H2Card S S.Pleft 2 = aC S := by
  rw [H2Card, cumSurvivors_two_eq_Xlevel_two_inter hq hP3]
  rfl

lemma H2Card_three_eq (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    H2Card S S.Pleft 3 = rC S := by
  rw [H2Card, cumSurvivors_three_eq_Xlevel_three_sdiff hq hP3]
  rfl

lemma H2Card_four_eq (S : NS) (hq : S.q = 4) :
    H2Card S S.Pleft 4 = b4C S := by
  rw [H2Card, cumSurvivors_four_eq_X4D_sdiff hq]
  rfl

/-! ## 4. Alpha identities, Apéry cardinality, and the `W` identities -/

lemma alpha_zero_eq_one (S : NS) (hq : S.q = 4) : S.alpha 0 = 1 := by
  unfold NS.alpha
  rw [if_pos (by omega)]
  have hset : S.Xlevel 0 = {0} := by
    ext x
    rw [S.mem_Xlevel]
    constructor
    · rintro ⟨hAp, hlev⟩
      unfold NS.inLevel at hlev
      simp only [zero_mul, Nat.zero_sub] at hlev
      have hxS : x ∈ S := ((S.mem_apery).1 hAp).1
      have hlt : x < S.mult := by
        have hr := S.rho_lt_mult
        omega
      exact Finset.mem_singleton.mpr (S.eq_zero_of_mem_lt_mult hxS hlt)
    · intro hx
      have hx0 : x = 0 := Finset.mem_singleton.mp hx
      subst hx0
      refine ⟨(S.mem_apery).2 S.isApery_zero, ?_⟩
      unfold NS.inLevel
      simp only [zero_mul, Nat.zero_sub]
      constructor
      · exact Nat.zero_le 0
      · have hr := S.rho_lt_mult
        omega
  rw [hset]
  simp

lemma alpha_one_eq (S : NS) (hq : S.q = 4) :
    S.alpha 1 = S.p 1 - 1 := by
  unfold NS.alpha
  rw [if_pos (by omega)]
  have h := card_Plevel_one S hq
  omega

lemma alpha_two_central (S : NS) (hq : S.q = 4) :
    S.alpha 2 = S.p 2 + aC S := by
  unfold NS.alpha
  rw [if_pos (by omega)]
  rw [Xlevel_two_eq_Plevel_two_union,
    Finset.card_union_of_disjoint (Plevel_two_disjoint_Xlevel_two_sumExact S)]
  rfl

lemma alpha_three_central (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    S.alpha 3 = uC S + rC S := by
  unfold NS.alpha
  rw [if_pos (by omega)]
  rw [Xlevel_three_eq_union hq hP3]
  have hd : Disjoint (S.Xlevel 3 ∩ sumExact (S.Pleft) 2)
      (S.Xlevel 3 ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hx2 := (Finset.mem_inter.mp h1).2
    have hxnot2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
    exact hxnot2 hx2
  rw [Finset.card_union_of_disjoint hd]
  rfl

lemma alpha_four_central (S : NS) (hq : S.q = 4) :
    S.alpha 4 = b2C S + b3C S + b4C S := by
  have hX4D : S.alpha 4 = (X4D S).card := by
    unfold NS.alpha NS.XqMinusP X4D
    rw [if_neg (by omega : ¬ (4 < S.q)), if_pos (by omega : (4 : ℕ) = S.q)]
    rw [hq]
  rw [hX4D, X4D_eq_union]
  have hd1 : Disjoint (X4D S ∩ sumExact (S.Pleft) 2)
      (X4D S ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hx2 := (Finset.mem_inter.mp h1).2
    have hxnot2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
    exact hxnot2 hx2
  have hd2 : Disjoint
      ((X4D S ∩ sumExact (S.Pleft) 2) ∪
        (X4D S ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2)))
      (X4D S ∩ (sumExact (S.Pleft) 4 \ sumLe (S.Pleft) 3)) := by
    rw [Finset.disjoint_left]
    intro x hx h3
    have hxnotLe := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h3).2).2
    rcases Finset.mem_union.mp hx with h1 | h2
    · have hx2 := (Finset.mem_inter.mp h1).2
      exact hxnotLe (by
        rw [mem_sumLe]
        exact ⟨2, by norm_num, hx2⟩)
    · have hx3 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1
      exact hxnotLe (by
        rw [mem_sumLe]
        exact ⟨3, by norm_num, hx3⟩)
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rfl

lemma vC_eq_rC_add_ov3C (S : NS) :
    vC S = rC S + ov3C S := by
  unfold vC rC ov3C
  have hset : S.Xlevel 3 ∩ sumExact (S.Pleft) 3 =
      (S.Xlevel 3 ∩ sumExact (S.Pleft) 2 ∩ sumExact (S.Pleft) 3) ∪
        (S.Xlevel 3 ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h3, hx3⟩
      by_cases h2 : x ∈ sumExact (S.Pleft) 2
      · left; exact ⟨⟨h3, h2⟩, hx3⟩
      · right; exact ⟨h3, hx3, h2⟩
    · rintro (⟨⟨h3, h2⟩, hx3⟩ | ⟨h3, hx3, h2⟩)
      · exact ⟨h3, hx3⟩
      · exact ⟨h3, hx3⟩
  have hd : Disjoint (S.Xlevel 3 ∩ sumExact (S.Pleft) 2 ∩ sumExact (S.Pleft) 3)
      (S.Xlevel 3 ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hx2 := (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2
    have hxnot2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
    exact hxnot2 hx2
  rw [hset, Finset.card_union_of_disjoint hd]
  omega

lemma wC_eq_b3C_add_oC (S : NS) :
    wC S = b3C S + oC S := by
  unfold wC b3C oC
  have hset : X4D S ∩ sumExact (S.Pleft) 3 =
      (X4D S ∩ sumExact (S.Pleft) 2 ∩ sumExact (S.Pleft) 3) ∪
        (X4D S ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h3, hx3⟩
      by_cases h2 : x ∈ sumExact (S.Pleft) 2
      · left; exact ⟨⟨h3, h2⟩, hx3⟩
      · right; exact ⟨h3, hx3, h2⟩
    · rintro (⟨⟨h3, h2⟩, hx3⟩ | ⟨h3, hx3, h2⟩)
      · exact ⟨h3, hx3⟩
      · exact ⟨h3, hx3⟩
  have hd : Disjoint (X4D S ∩ sumExact (S.Pleft) 2 ∩ sumExact (S.Pleft) 3)
      (X4D S ∩ (sumExact (S.Pleft) 3 \ sumExact (S.Pleft) 2)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hx2 := (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2
    have hxnot2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
    exact hxnot2 hx2
  rw [hset, Finset.card_union_of_disjoint hd]
  omega

lemma h3_eq_components (S : NS) :
    vC S + wC S = rC S + b3C S + ov3C S + oC S := by
  have hv := vC_eq_rC_add_ov3C S
  have hw := wC_eq_b3C_add_oC S
  omega

/-! ### Proposition 4.5 on the project base, and `q = 4` specializations -/

lemma proposition_4_5_dq_NS (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have h := TauCetiPath.proposition_4_5_dq S.toAddSubmonoid hS (by simpa using hq)
  rw [TauCetiPath.dqT_eq_dq] at h
  rw [← NS.dq_toAddSubmonoid, ← NS.q_toAddSubmonoid]
  simpa [NS.alpha_toAddSubmonoid] using h

lemma dq_q4 (S : NS) (hq : S.q = 4) :
    S.dq = 1 + S.alpha 1 + S.alpha 2 + S.alpha 3 + S.alpha 4 := by
  have h := proposition_4_5_dq_NS S (by omega)
  rw [hq] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [alpha_zero_eq_one S hq]

lemma proposition_4_5_L_card_NS (S : NS) (hq : 2 ≤ S.q) :
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have h := TauCetiPath.proposition_4_5_L_card S.toAddSubmonoid hS (by simpa using hq)
  rw [NS.L_toAddSubmonoid] at h
  simpa [NS.q_toAddSubmonoid, NS.alpha_toAddSubmonoid] using h

lemma L_card_q4 (S : NS) (hq : S.q = 4) :
    S.L.card = 4 + 3 * S.alpha 1 + 2 * S.alpha 2 + S.alpha 3 := by
  have h := proposition_4_5_L_card_NS S (by omega)
  rw [hq] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [alpha_zero_eq_one S hq]
  ring

lemma mult_eq_central_apery_count (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    S.mult = S.Pleft.card + (aC S + uC S) + rC S +
      (b2C S + b3C S + b4C S) + S.p 4 := by
  have hp := S.p_q_add_dq
  rw [hq] at hp
  have hdq := dq_q4 S hq
  have h1 := alpha_one_eq S hq
  have h2 := alpha_two_central S hq
  have h3 := alpha_three_central S hq hP3
  have h4 := alpha_four_central S hq
  have hn := card_Pleft_eq_p_one_add_p_two hq hP3
  have hp1pos : 1 ≤ S.p 1 := by
    have := card_Plevel_one S hq
    omega
  rw [← hp, hdq, h1, h2, h3, h4, hn]
  omega

lemma W0_sub_rho_central (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    S.W0 - (S.rho : ℤ) =
      4 * ((S.Pleft.card : ℤ) - 1) +
      (3 * (S.Pleft.card : ℤ) - 4) * ((S.p 1 : ℤ) - 1) +
      (2 * (S.Pleft.card : ℤ) - 4) * ((S.p 2 : ℤ) + (aC S : ℤ)) +
      ((S.Pleft.card : ℤ) - 4) * ((uC S : ℤ) + (rC S : ℤ)) -
      4 * ((b2C S : ℤ) + (b3C S : ℤ) + (b4C S : ℤ)) := by
  have hW0 : S.W0 = (S.Pleft.card : ℤ) * (S.L.card : ℤ) -
      4 * (S.dq : ℤ) + (S.rho : ℤ) := by
    unfold NS.W0
    rw [hq]
    norm_num
  have hL := L_card_q4 S hq
  have hdq := dq_q4 S hq
  have h1 := alpha_one_eq S hq
  have h2 := alpha_two_central S hq
  have h3 := alpha_three_central S hq hP3
  have h4 := alpha_four_central S hq
  have hn := card_Pleft_eq_p_one_add_p_two hq hP3
  have hp1 : 1 ≤ S.p 1 := by
    have := card_Plevel_one S hq
    omega
  have hLz : (S.L.card : ℤ) =
      4 + 3 * (S.alpha 1 : ℤ) + 2 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) := by
    exact_mod_cast hL
  have hdqz : (S.dq : ℤ) =
      1 + (S.alpha 1 : ℤ) + (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) + (S.alpha 4 : ℤ) := by
    exact_mod_cast hdq
  have h1z : (S.alpha 1 : ℤ) = (S.p 1 : ℤ) - 1 := by
    rw [h1, Nat.cast_sub hp1]
    simp
  have h2z : (S.alpha 2 : ℤ) = (S.p 2 : ℤ) + (aC S : ℤ) := by
    rw [h2]; push_cast; ring
  have h3z : (S.alpha 3 : ℤ) = (uC S : ℤ) + (rC S : ℤ) := by
    rw [h3]; push_cast; ring
  have h4z : (S.alpha 4 : ℤ) = (b2C S : ℤ) + (b3C S : ℤ) + (b4C S : ℤ) := by
    rw [h4]; push_cast; ring
  have hnz : (S.Pleft.card : ℤ) = (S.p 1 : ℤ) + (S.p 2 : ℤ) := by
    exact_mod_cast hn
  rw [hW0, hLz, hdqz, h1z, h2z, h3z, h4z, hnz]
  ring

lemma natCast_choose_three_Q (n : ℕ) (hn : 3 ≤ n) :
    ((n.choose 3 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  have hd := Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial, Nat.factorial] at hd
  have hd' : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hd.symm
  have hc := congrArg (fun m : ℕ => (m : ℚ)) hd'
  push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hc
  rw [eq_div_iff (by norm_num : (6 : ℚ) ≠ 0)]
  linarith

lemma directG_identity_Q (p1 p2 a u r b2 b3 b4 : ℚ) :
    (4 * (p1 + p2 - 1) + (3 * (p1 + p2) - 4) * (p1 - 1) +
      (2 * (p1 + p2) - 4) * (p2 + a) +
      (p1 + p2 - 4) * (u + r) - 4 * (b2 + b3 + b4)) +
      (p1 + p2) * (p1 + p2 - 1) * (p1 + p2 - 2) / 6 =
    directG p1 p2 0 a u r b2 b3 b4 := by
  unfold directG Rq C3
  ring

lemma Wslack_eq_rho_add_directG (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅)
    (hp1 : 2 ≤ S.p 1) (hp2 : 1 ≤ S.p 2) :
    (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) =
      (S.rho : ℚ) + directG (S.p 1) (S.p 2) 0 (aC S) (uC S) (rC S)
        (b2C S) (b3C S) (b4C S) := by
  have hsub := W0_sub_rho_central S hq hP3
  have hsubQ : (S.W0 : ℚ) - (S.rho : ℚ) =
      4 * ((S.Pleft.card : ℚ) - 1) +
      (3 * (S.Pleft.card : ℚ) - 4) * ((S.p 1 : ℚ) - 1) +
      (2 * (S.Pleft.card : ℚ) - 4) * ((S.p 2 : ℚ) + (aC S : ℚ)) +
      ((S.Pleft.card : ℚ) - 4) * ((uC S : ℚ) + (rC S : ℚ)) -
      4 * ((b2C S : ℚ) + (b3C S : ℚ) + (b4C S : ℚ)) := by
    exact_mod_cast hsub
  have hn := card_Pleft_eq_p_one_add_p_two hq hP3
  have hn3 : 3 ≤ S.Pleft.card := by omega
  have hchoose := natCast_choose_three_Q S.Pleft.card hn3
  have hnQ : (S.Pleft.card : ℚ) = (S.p 1 : ℚ) + (S.p 2 : ℚ) := by
    exact_mod_cast hn
  have hsubQ' : (S.W0 : ℚ) - (S.rho : ℚ) =
      4 * ((S.p 1 : ℚ) + (S.p 2 : ℚ) - 1) +
      (3 * ((S.p 1 : ℚ) + (S.p 2 : ℚ)) - 4) * ((S.p 1 : ℚ) - 1) +
      (2 * ((S.p 1 : ℚ) + (S.p 2 : ℚ)) - 4) * ((S.p 2 : ℚ) + (aC S : ℚ)) +
      ((S.p 1 : ℚ) + (S.p 2 : ℚ) - 4) * ((uC S : ℚ) + (rC S : ℚ)) -
      4 * ((b2C S : ℚ) + (b3C S : ℚ) + (b4C S : ℚ)) := by
    simpa [hnQ] using hsubQ
  have hchoose' : (Nat.choose S.Pleft.card 3 : ℚ) =
      ((S.p 1 : ℚ) + (S.p 2 : ℚ)) * ((S.p 1 : ℚ) + (S.p 2 : ℚ) - 1) *
        ((S.p 1 : ℚ) + (S.p 2 : ℚ) - 2) / 6 := by
    rw [hchoose, hnQ]
  have hid := directG_identity_Q (S.p 1 : ℚ) (S.p 2 : ℚ) (aC S : ℚ) (uC S : ℚ)
    (rC S : ℚ) (b2C S : ℚ) (b3C S : ℚ) (b4C S : ℚ)
  rw [hchoose']
  linarith [hsubQ', hid]

/-! ## 5. Consequences (7.4)–(7.6) of condensed Macaulay -/

theorem central_hilbert_bounds
    (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) (hp1 : 2 ≤ S.p 1)
    (M1 : CondensedMacaulay (fun r => (H1Card S S.Pleft r : ℝ)))
    (N1 : BinomialNormalForms (fun r => (H1Card S S.Pleft r : ℝ)))
    (M2 : CondensedMacaulay (fun r => (H1'Card S S.Pleft r : ℝ)))
    (N2 : BinomialNormalForms (fun r => (H1'Card S S.Pleft r : ℝ)))
    (M3 : CondensedMacaulay (fun r => (H2Card S S.Pleft r : ℝ)))
    (N3 : BinomialNormalForms (fun r => (H2Card S S.Pleft r : ℝ))) :
    (aC S + uC S + b2C S ≤ Nat.choose S.Pleft.card 2) ∧
    (3 * (vC S + wC S) ≤ (S.Pleft.card + 1) * (aC S + uC S)) ∧
    (4 * b4C S ≤ S.p 1 * (aC S + rC S)) := by
  have hn := card_Pleft_eq_p_one_add_p_two hq hP3
  have hn1 : 1 ≤ S.Pleft.card := by omega
  have hp1pos : 1 ≤ S.p 1 := by omega
  constructor
  · -- (7.4): h + b₂ ≤ C(n,2)
    have h2 := two_mul_degree_two_le (H1Card S S.Pleft) M1
    rw [H1Card_two_eq S hq, H1Card_one_eq S hq hP3] at h2
    have h2' : 2 * (aC S + uC S + b2C S) ≤
        (S.Pleft.card - 1) * ((S.Pleft.card - 1) + 1) := h2
    have hsimp : (S.Pleft.card - 1) + 1 = S.Pleft.card := by omega
    rw [hsimp] at h2'
    have hchoose : Nat.choose S.Pleft.card 2 = S.Pleft.card * (S.Pleft.card - 1) / 2 := by
      rw [Nat.choose_two_right]
    rw [hchoose]
    have hmul : 2 * (aC S + uC S + b2C S) ≤ S.Pleft.card * (S.Pleft.card - 1) := by
      simpa [Nat.mul_comm] using h2'
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    simpa [Nat.mul_comm] using hmul
  constructor
  · -- (7.5)
    have hh1 : ((H1'Card S S.Pleft 1 : ℕ) : ℝ) = (S.Pleft.card : ℝ) - 1 := by
      rw [H1'Card_one_eq S hq hP3]
      have := Nat.cast_sub (R := ℝ) hn1
      simpa using this
    have h3 := three_mul_le_shifted (H1'Card S S.Pleft) S.Pleft.card M2 N2 hh1
    rw [H1'Card_three_eq S hq, H1'Card_two_eq S hq] at h3
    exact h3
  · -- (7.6)
    have hh1 : ((H2Card S S.Pleft 1 : ℕ) : ℝ) = (S.p 1 : ℝ) - 1 := by
      rw [H2Card_one_eq S hq hP3]
      have := Nat.cast_sub (R := ℝ) hp1pos
      simpa using this
    have h4 := four_mul_le_shifted_auto (H2Card S S.Pleft) (S.p 1) M3 N3 hp1 hh1
    rw [H2Card_four_eq S hq, H2Card_two_eq S hq hP3, H2Card_three_eq S hq hP3] at h4
    exact h4

/-! ## 6. Counting helpers and the low-`ρ` triple bound -/

lemma map_incl_pmap (C B : Finset ℕ) (hCB : C ⊆ B) :
    ∀ (m : Multiset ↥B) (H : ∀ b ∈ m, (b:ℕ)∈C),
    Multiset.map (fun c : ↥C => (⟨c.1, hCB c.2⟩ : ↥B))
      (Multiset.pmap (fun (b : ↥B) (hb : (b:ℕ)∈C) => (⟨b.1, hb⟩ : ↥C)) m H) = m := by
  intro m
  induction m using Multiset.induction_on with
  | empty =>
      intro H
      simp
  | cons b m ih =>
      intro H
      simp only [Multiset.pmap_cons, Multiset.map_cons]
      rw [ih]

lemma card_sym_three (B : Finset ℕ) :
    Fintype.card (Sym ↥B 3) = (B.card + 2).choose 3 := by
  rw [Sym.card_sym_eq_choose]
  simp [Fintype.card_coe]

lemma card_sym_subtype_eq (C B : Finset ℕ) (hCB : C ⊆ B) (n : ℕ) :
    Fintype.card {s : Sym ↥B n // ∀ b ∈ (s : Multiset ↥B), (b : ℕ) ∈ C} =
      Fintype.card (Sym ↥C n) := by
  let incl : ↥C → ↥B := fun c => ⟨c.1, hCB c.2⟩
  have hincl : Function.Injective incl := fun a b h => Subtype.ext (by simpa [incl] using congrArg Subtype.val h)
  let toFun : Sym ↥C n → {s : Sym ↥B n // ∀ b ∈ (s : Multiset ↥B), (b : ℕ) ∈ C} :=
    fun t => ⟨Sym.map incl t, by
      intro b hb
      change b ∈ Multiset.map incl (t : Multiset ↥C) at hb
      rw [Multiset.mem_map] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      exact c.2⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro t1 t2 h
      have h' : Sym.map incl t1 = Sym.map incl t2 := congrArg Subtype.val h
      exact Sym.map_injective hincl n h'
    · intro s
      let H : ∀ b ∈ (s.1 : Multiset ↥B), (b : ℕ) ∈ C := s.2
      let t : Sym ↥C n := ⟨Multiset.pmap (fun (b : ↥B) (hb : (b:ℕ)∈C) => (⟨b.1, hb⟩ : ↥C))
        (s.1 : Multiset ↥B) H, by
          rw [Multiset.card_pmap]
          exact s.1.2⟩
      refine ⟨t, ?_⟩
      apply Subtype.ext
      apply Sym.ext
      change Multiset.map incl (Multiset.pmap (fun (b : ↥B) (hb : (b:ℕ)∈C) => (⟨b.1, hb⟩ : ↥C))
        (s.1 : Multiset ↥B) H) = (s.1 : Multiset ↥B)
      exact map_incl_pmap C B hCB (s.1 : Multiset ↥B) H
  exact Fintype.card_congr (Equiv.ofBijective toFun hbij).symm

lemma card_allP2_type (C B : Finset ℕ) (hCB : C ⊆ B) :
    Fintype.card {s : Sym ↥B 3 // ∀ b ∈ (s : Multiset ↥B), (b:ℕ) ∈ C} =
      (C.card + 2).choose 3 := by
  rw [card_sym_subtype_eq C B hCB 3, card_sym_three C]

lemma twoP2_injection (X1 P2 B : Finset ℕ) (hX1B : X1 ⊆ B) (hP2B : P2 ⊆ B)
    (hdisj : Disjoint X1 P2) :
    let inclX : ↥X1 → ↥B := fun x => ⟨x.1, hX1B x.2⟩
    let inclP : ↥P2 → ↥B := fun x => ⟨x.1, hP2B x.2⟩
    Fintype.card (↥X1 × Sym ↥P2 2) ≤
      Fintype.card {s : Sym ↥B 3 //
        ((s : Multiset ↥B).countP (fun b : ↥B => b.1 ∈ P2)) = 2} := by
  intro inclX inclP
  let φ : ↥X1 × Sym ↥P2 2 → {s : Sym ↥B 3 //
        ((s : Multiset ↥B).countP (fun b : ↥B => b.1 ∈ P2)) = 2} :=
    fun p => ⟨Sym.cons (inclX p.1) (Sym.map inclP p.2), by
      have hxnot : ¬ (inclX p.1).1 ∈ P2 := by
        intro h
        exact Finset.disjoint_left.mp hdisj p.1.2 h
      have hfilter : Multiset.filter (fun a : ↥P2 => (inclP a).1 ∈ P2) (p.2 : Multiset ↥P2) =
          (p.2 : Multiset ↥P2) := by
        apply Multiset.filter_eq_self.mpr
        intro a ha
        exact a.2
      rw [Sym.coe_cons, Sym.coe_map, Multiset.countP_cons, Multiset.countP_map]
      simp [hxnot, hfilter, p.2.2]⟩
  have hinj : Function.Injective φ := by
    intro p q hpq
    have hval : ((Sym.cons (inclX p.1) (Sym.map inclP p.2) : Sym ↥B 3) : Multiset ↥B) =
        ((Sym.cons (inclX q.1) (Sym.map inclP q.2) : Sym ↥B 3) : Multiset ↥B) := by
      exact congrArg (fun z => (z.1 : Multiset ↥B)) hpq
    rw [Sym.coe_cons, Sym.coe_cons, Sym.coe_map, Sym.coe_map] at hval
    rcases Multiset.cons_eq_cons.mp hval with ⟨hhead, htail⟩ | ⟨hne, cs, h1, h2⟩
    · apply Prod.ext
      · exact Subtype.ext (by simpa [inclX] using congrArg Subtype.val hhead)
      · have htailSym : Sym.map inclP p.2 = Sym.map inclP q.2 := by
          apply Sym.ext
          simpa [Sym.coe_map] using htail
        exact Sym.map_injective (f := inclP) (fun a b hab =>
          Subtype.ext (by simpa [inclP] using congrArg Subtype.val hab)) 2 htailSym
    · exfalso
      have hmem : inclX p.1 ∈ Multiset.map inclP (q.2 : Multiset ↥P2) := by
        rw [h2]
        exact Multiset.mem_cons_self _ _
      rw [Multiset.mem_map] at hmem
      obtain ⟨a, ha, haeq⟩ := hmem
      have hP : (inclX p.1).1 ∈ P2 := by
        rw [← haeq]; exact a.2
      exact Finset.disjoint_left.mp hdisj p.1.2 hP
  exact Fintype.card_le_of_injective φ hinj

noncomputable def symSum (B : Finset ℕ) {n : ℕ} (s : Sym ↥B n) : ℕ :=
  ((s : Multiset ↥B).map (fun b : ↥B => b.1)).sum

lemma symSum_cons (B : Finset ℕ) {n : ℕ} (a : ↥B) (s : Sym ↥B n) :
    symSum B (Sym.cons a s) = a.1 + symSum B s := by
  unfold symSum
  rw [Sym.coe_cons, Multiset.map_cons, Multiset.sum_cons]

lemma exists_sym_sum (A : Finset ℕ) :
    ∀ {j x : ℕ}, x ∈ sumExact A j → ∃ s : Sym ↥A j, symSum A s = x := by
  intro j
  induction j with
  | zero =>
      intro x hx
      rw [mem_sumExact_zero] at hx
      subst hx
      refine ⟨Sym.nil, ?_⟩
      simp [symSum]
  | succ j ih =>
      intro x hx
      rw [mem_sumExact_succ] at hx
      rcases hx with ⟨y, hy, a, ha, rfl⟩
      obtain ⟨s, hs⟩ := ih hy
      refine ⟨Sym.cons ⟨a, ha⟩ s, ?_⟩
      unfold symSum
      rw [Sym.coe_cons, Multiset.map_cons, Multiset.sum_cons]
      change a + ((s : Multiset ↥A).map (fun x : ↥A => x.1)).sum = y + a
      have hs' : ((s : Multiset ↥A).map (fun x : ↥A => x.1)).sum = y := hs
      rw [hs']
      omega

lemma mul_card_sum_ge {α : Type*} (f : α → ℕ) (m : Multiset α) (a : ℕ)
    (h : ∀ x ∈ m, a ≤ f x) : m.card * a ≤ (m.map f).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      have hx : a ≤ f x := h x (by simp)
      have ht : ∀ y ∈ t, a ≤ f y := fun y hy => h y (by simp [hy])
      have hi := ih ht
      rw [Nat.add_mul, Nat.one_mul]
      omega

lemma symSum_ge_allP2 {B P2 : Finset ℕ} {s : Sym ↥B 3}
    (h : ∀ b ∈ (s : Multiset ↥B), b.1 ∈ P2) {a : ℕ}
    (hP2ge : ∀ b ∈ P2, a ≤ b) :
    3 * a ≤ symSum B s := by
  have hm := mul_card_sum_ge (fun b : ↥B => b.1) (s : Multiset ↥B) a
    (fun b hb => hP2ge b.1 (h b hb))
  have hsc : (s : Multiset ↥B).card = 3 := s.2
  rw [hsc] at hm
  simpa [symSum, Nat.mul_comm] using hm

lemma symSum_ge_twoP2 {B X1 P2 : Finset ℕ} {s : Sym ↥B 3}
    (hB : B = X1 ∪ P2)
    {m q : ℕ} (hX1ge : ∀ x ∈ X1, m ≤ x) (hP2ge : ∀ x ∈ P2, q ≤ x)
    (hcount : ((s : Multiset ↥B).countP (fun b : ↥B => b.1 ∈ P2)) = 2) :
    2 * q + m ≤ symSum B s := by
  classical
  let p : ↥B → Prop := fun b => b.1 ∈ P2
  let ms : Multiset ↥B := (s : Multiset ↥B)
  have hsplit := Multiset.filter_add_not p ms
  have hsum : symSum B s =
      (Multiset.map (fun b : ↥B => b.1) (Multiset.filter p ms)).sum +
      (Multiset.map (fun b : ↥B => b.1) (Multiset.filter (fun b => ¬ p b) ms)).sum := by
    unfold symSum
    have := congrArg (fun t : Multiset ↥B =>
      (Multiset.map (fun b : ↥B => b.1) t).sum) hsplit
    simpa [ms, Multiset.map_add, Multiset.sum_add] using this.symm
  have hcardP : (Multiset.filter p ms).card = 2 := by
    rw [← Multiset.countP_eq_card_filter]
    exact hcount
  have hcardQ : (Multiset.filter (fun b => ¬ p b) ms).card = 1 := by
    rw [← Multiset.countP_eq_card_filter]
    have hc := Multiset.card_eq_countP_add_countP p ms
    have hcount' : Multiset.countP p ms = 2 := hcount
    have hmscard : ms.card = 3 := s.2
    omega
  have h1 : 2 * q ≤ (Multiset.map (fun b : ↥B => b.1) (Multiset.filter p ms)).sum := by
    have hm := mul_card_sum_ge (fun b : ↥B => b.1) (Multiset.filter p ms) q
      (fun b hb => by
        have hpb : p b := (Multiset.mem_filter.mp hb).2
        exact hP2ge b.1 hpb)
    rw [hcardP] at hm
    simpa [Nat.mul_comm] using hm
  have h2 : m ≤ (Multiset.map (fun b : ↥B => b.1) (Multiset.filter (fun b => ¬ p b) ms)).sum := by
    have hm := mul_card_sum_ge (fun b : ↥B => b.1) (Multiset.filter (fun b => ¬ p b) ms) m
      (fun b hb => by
        have hnb : ¬ p b := (Multiset.mem_filter.mp hb).2
        have hbB : b.1 ∈ X1 ∪ P2 := by
          rw [← hB]
          exact b.2
        rcases Finset.mem_union.mp hbB with hX1 | hP2
        · exact hX1ge b.1 hX1
        · exact absurd hP2 hnb)
    rw [hcardQ] at hm
    simpa using hm
  rw [hsum]
  omega

lemma Plevel_two_ge {S : NS} {x : ℕ} (hx : x ∈ S.Plevel 2) :
    2 * S.mult - S.rho ≤ x := by
  have hX := Plevel_two_subset_Xlevel_two S hx
  exact ((S.mem_Xlevel).1 hX).2.1

lemma Xlevel_one_ge_mult {S : NS} {x : ℕ} (hx : x ∈ S.Xlevel 1) :
    S.mult ≤ x := Xlevel_ge_mult (by norm_num) hx

lemma card_filter_univ_eq_subtype {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = Fintype.card {x : α // p x} := by
  classical
  have e : {x : α // p x} ≃ ↥(Finset.univ.filter p) :=
    { toFun := fun x => ⟨x.1, by simp [x.2]⟩
      invFun := fun x => ⟨x.1, by simpa using (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun x => rfl
      right_inv := fun x => by ext; rfl }
  rw [← Fintype.card_coe (Finset.univ.filter p)]
  exact (Fintype.card_congr e).symm

lemma card_sym_ge_twoP2_type (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    ((S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 : ℤ) ≤
      (Fintype.card {s : Sym ↥((S.Pleft).erase S.mult) 3 //
        ((s : Multiset ↥((S.Pleft).erase S.mult)).countP
          (fun b : ↥((S.Pleft).erase S.mult) => b.1 ∈ S.Plevel 2)) = 2} : ℤ) := by
  classical
  let A := S.Pleft
  let B := A.erase S.mult
  let X1 := S.Xlevel 1
  let P2 := S.Plevel 2
  have hBeq : B = X1 ∪ P2 := Pleft_erase_mult_eq hq hP3
  have hX1B : X1 ⊆ B := by rw [hBeq]; exact Finset.subset_union_left
  have hP2B : P2 ⊆ B := by rw [hBeq]; exact Finset.subset_union_right
  have hdisj : Disjoint X1 P2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hP2
    have hx2 : x ∈ S.Xlevel 2 := Plevel_two_subset_Xlevel_two S hP2
    exact Finset.disjoint_left.mp (Xlevel_disjoint (S := S) (i := 1) (j := 2) (by norm_num)) hx1 hx2
  have h := twoP2_injection X1 P2 B hX1B hP2B hdisj
  -- h : Fintype.card (↥X1 × Sym ↥P2 2) ≤ Fintype.card subtype
  have hcardX1 : Fintype.card ↥X1 = S.p 1 - 1 := by
    rw [Fintype.card_coe]
    change (S.Xlevel 1).card = S.p 1 - 1
    have hp := card_Plevel_one S hq
    omega
  have hcardP2 : Fintype.card ↥P2 = S.p 2 := by
    rw [Fintype.card_coe]
    rfl
  have hcardSym : Fintype.card (Sym ↥P2 2) = Nat.choose (S.p 2 + 1) 2 := by
    rw [Sym.card_sym_eq_choose]
    simp [Fintype.card_coe, hcardP2]
  have hprod : Fintype.card (↥X1 × Sym ↥P2 2) =
      (S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 := by
    rw [Fintype.card_prod, hcardX1, hcardSym]
  have hnat : Fintype.card (↥X1 × Sym ↥P2 2) ≤
      Fintype.card {s : Sym ↥B 3 //
        ((s : Multiset ↥B).countP (fun b : ↥B => b.1 ∈ P2)) = 2} := h
  rw [hprod] at hnat
  have hz : (((S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 : ℕ) : ℤ) ≤
      (Fintype.card {s : Sym ↥B 3 //
        ((s : Multiset ↥B).countP (fun b : ↥B => b.1 ∈ P2)) = 2} : ℤ) := by
    exact_mod_cast hnat
  have hp1pos : 1 ≤ S.p 1 := by
    have := card_Plevel_one S hq
    omega
  have hcast : ((S.p 1 - 1 : ℕ) : ℤ) = (S.p 1 : ℤ) - 1 := by
    exact_mod_cast (Nat.sub_eq_iff_eq_add hp1pos).2 (by omega)
  simpa [A, B, P2, X1, hcast] using hz

set_option maxHeartbeats 2000000 in
/-- Low-`ρ` triple bound (Section 7.4): under `2ρ ≤ m`, the number
`h₃ = |X ∩ 3A| = v + w` is at most `C(n+1,3) - (K₃+K₂-min(ρ,K₂))`. -/
theorem low_rho_h3_bound (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅)
    (h2rho : 2 * S.rho ≤ S.mult) :
    ((vC S + wC S : ℕ) : ℤ) ≤
      (Nat.choose (S.Pleft.card + 1) 3 : ℤ) -
        ((Nat.choose (S.p 2 + 2) 3 : ℤ) +
          (((S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 : ℕ) : ℤ) -
          min (S.rho : ℤ) ((((S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 : ℕ)) : ℤ)) := by
  classical
  let A := S.Pleft
  let B := A.erase S.mult
  let X1 := S.Xlevel 1
  let P2 := S.Plevel 2
  let Tgt := ordinarySurvivors S S.Pleft 3
  have hBeq : B = X1 ∪ P2 := Pleft_erase_mult_eq hq hP3
  have hX1B : X1 ⊆ B := by rw [hBeq]; exact Finset.subset_union_left
  have hP2B : P2 ⊆ B := by rw [hBeq]; exact Finset.subset_union_right
  have hX1P2 : Disjoint X1 P2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hP2
    have hx2 : x ∈ S.Xlevel 2 := Plevel_two_subset_Xlevel_two S hP2
    exact Finset.disjoint_left.mp (Xlevel_disjoint (S := S) (i := 1) (j := 2)
      (by norm_num)) hx1 hx2
  have hTgtcard : Tgt.card = vC S + wC S := by
    simpa [Tgt, H1Card, A] using H1Card_three_eq S hq
  have hex : ∀ x : {x // x ∈ Tgt}, ∃ s : Sym ↥B 3, symSum B s = x.1 := by
    intro x
    have hx := x.2
    simp only [Tgt, ordinarySurvivors, Finset.mem_filter] at hx
    rcases hx with ⟨hx3, hAp⟩
    have hnot : ¬ (S.mult ≤ x.1 ∧ x.1 - S.mult ∈ S) := by
      rintro ⟨hm, hsub⟩
      rcases hAp.2 with hlt | hnot
      · have hge : 3 * S.mult ≤ x.1 := sumExact_ge (Pleft_ge_mult S) hx3
        have hmul := S.mult_pos
        omega
      · exact hnot hsub
    have hxer : x.1 ∈ sumExact (S.Pleft.erase S.mult) 3 :=
      sumExact_erase_mult (Pleft_subset_S S) hx3 hnot
    have hxB : x.1 ∈ sumExact B 3 := by simpa [B, A] using hxer
    exact exists_sym_sum B hxB
  let rep : {x // x ∈ Tgt} → Sym ↥B 3 := fun x => Classical.choose (hex x)
  have rep_spec : ∀ x, symSum B (rep x) = x.1 := fun x => Classical.choose_spec (hex x)
  have rep_inj : Function.Injective rep := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg (symSum B) hxy
    rw [rep_spec x, rep_spec y] at this
    exact this
  let I : Finset (Sym ↥B 3) := Finset.univ.image rep
  have hIcard : I.card = Tgt.card := by
    rw [Finset.card_image_of_injective _ rep_inj]
    simp
  let allP2 : Sym ↥B 3 → Prop := fun s => ∀ b ∈ (s : Multiset ↥B), b.1 ∈ P2
  let twoP2 : Sym ↥B 3 → Prop := fun s =>
    ((s : Multiset ↥B).countP (fun b : ↥B => b.1 ∈ P2)) = 2
  let I3 : Finset (Sym ↥B 3) := I.filter allP2
  let I2 : Finset (Sym ↥B 3) := I.filter twoP2
  let Ir : Finset (Sym ↥B 3) := I.filter (fun s => ¬ allP2 s ∧ ¬ twoP2 s)
  have hI3empty : I3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    rw [Finset.mem_filter] at hs
    rcases hs with ⟨hsI, hall⟩
    rw [Finset.mem_image] at hsI
    obtain ⟨x, -, rfl⟩ := hsI
    have hxT : x.1 ∈ Tgt := x.2
    simp only [Tgt, ordinarySurvivors, Finset.mem_filter] at hxT
    have hlt : x.1 < 5 * S.mult - S.rho := apery_lt_five_mul_sub_rho hq hxT.2
    have hP2ge : ∀ b ∈ P2, 2 * S.mult - S.rho ≤ b := fun b hb => Plevel_two_ge hb
    have hge := symSum_ge_allP2 (B := B) (P2 := P2) (s := rep x) hall hP2ge
    have hsum := rep_spec x
    have h3ge : 5 * S.mult - S.rho ≤ 3 * (2 * S.mult - S.rho) := by
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
    omega
  have hI_eq : I = I2 ∪ Ir := by
    ext s
    simp only [I2, Ir, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      by_cases h2 : twoP2 s
      · exact Or.inl ⟨hs, h2⟩
      · right
        refine ⟨hs, ?_, h2⟩
        intro hall
        have hmem : s ∈ I3 := Finset.mem_filter.mpr ⟨hs, hall⟩
        rw [hI3empty] at hmem
        exact Finset.notMem_empty s hmem
    · rintro (⟨hs, -⟩ | ⟨hs, -, -⟩) <;> exact hs
  have hI2IrDisj : Disjoint I2 Ir := by
    rw [Finset.disjoint_left]
    intro s h2 hr
    exact (Finset.mem_filter.mp hr).2.2 (Finset.mem_filter.mp h2).2
  have hcardSplit : I.card = I2.card + Ir.card := by
    rw [hI_eq, Finset.card_union_of_disjoint hI2IrDisj]
  have hsymInjOn : Set.InjOn (symSum B) (↑I : Set (Sym ↥B 3)) := by
    intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_image] at hs ht
    obtain ⟨x, -, rfl⟩ := hs
    obtain ⟨y, -, rfl⟩ := ht
    have hxy : x = y := by
      apply Subtype.ext
      rw [← rep_spec x, ← rep_spec y, hst]
    rw [hxy]
  have hI2leR : (I2.card : ℤ) ≤ (S.rho : ℤ) := by
    let J := I2.image (symSum B)
    have hJcard : J.card = I2.card := by
      apply Finset.card_image_of_injOn
      apply hsymInjOn.mono
      intro s hs
      exact (Finset.mem_filter.mp hs).1
    have hJsub : J ⊆ Finset.Ico (5 * S.mult - 2 * S.rho) (5 * S.mult - S.rho) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨s, hsI2, rfl⟩ := hx
      rw [Finset.mem_filter] at hsI2
      rcases hsI2 with ⟨hsI, htwo⟩
      rw [Finset.mem_image] at hsI
      obtain ⟨y, -, rfl⟩ := hsI
      rw [Finset.mem_Ico]
      constructor
      · have hP2ge : ∀ b ∈ P2, 2 * S.mult - S.rho ≤ b := fun b hb => Plevel_two_ge hb
        have hX1ge : ∀ b ∈ X1, S.mult ≤ b := fun b hb => Xlevel_one_ge_mult hb
        have hge := symSum_ge_twoP2 (B := B) (X1 := X1) (P2 := P2) hBeq hX1ge hP2ge htwo
        have hsum := rep_spec y
        have heq : 2 * (2 * S.mult - S.rho) + S.mult = 5 * S.mult - 2 * S.rho := by
          have hr := S.rho_lt_mult
          have hm := S.mult_pos
          omega
        omega
      · have hyT : y.1 ∈ Tgt := y.2
        simp only [Tgt, ordinarySurvivors, Finset.mem_filter] at hyT
        have hlt := apery_lt_five_mul_sub_rho hq hyT.2
        have hsum := rep_spec y
        omega
    have hIcoCard : (Finset.Ico (5 * S.mult - 2 * S.rho) (5 * S.mult - S.rho)).card = S.rho := by
      rw [Nat.card_Ico]
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
    have hJcardle : J.card ≤ S.rho := by
      have hle := Finset.card_le_card hJsub
      rwa [hIcoCard] at hle
    calc (I2.card : ℤ) = J.card := by rw [hJcard]
      _ ≤ S.rho := by exact_mod_cast hJcardle
  let T2type := {s : Sym ↥B 3 // twoP2 s}
  have hI2leT : (I2.card : ℤ) ≤ (Fintype.card T2type : ℤ) := by
    have hsub : I2 ⊆ Finset.univ.filter twoP2 := by
      intro s hs
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
    have hle := Finset.card_le_card hsub
    rw [card_filter_univ_eq_subtype] at hle
    exact_mod_cast hle
  have htK2 : (((S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 : ℕ) : ℤ) ≤
      (Fintype.card T2type : ℤ) := by
    have h := card_sym_ge_twoP2_type S hq hP3
    have hp1pos : 1 ≤ S.p 1 := by
      have := card_Plevel_one S hq
      omega
    have hcast : ((S.p 1 - 1 : ℕ) : ℤ) = (S.p 1 : ℤ) - 1 := by
      exact_mod_cast (Nat.sub_eq_iff_eq_add hp1pos).2 (by omega)
    have h' : (((S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 : ℕ) : ℤ) ≤
        (Fintype.card {s : Sym ↥B 3 // twoP2 s} : ℤ) := by
      simpa [T2type, twoP2, B, P2, A, X1, hcast] using h
    exact h' 
  have hIrle : (Ir.card : ℤ) ≤
      (Nat.choose (S.Pleft.card + 1) 3 : ℤ) -
        (Nat.choose (S.p 2 + 2) 3 : ℤ) - (Fintype.card T2type : ℤ) := by
    let Ω := Sym ↥B 3
    let T3f : Finset Ω := Finset.univ.filter allP2
    let T2f : Finset Ω := Finset.univ.filter twoP2
    have hT3card : T3f.card = Nat.choose (S.p 2 + 2) 3 := by
      change (Finset.univ.filter allP2).card = _
      rw [card_filter_univ_eq_subtype]
      have h := card_allP2_type P2 B hP2B
      have hP2card : P2.card = S.p 2 := rfl
      simpa [allP2, P2, B, X1, A, hP2card] using h
    have hT2card : T2f.card = Fintype.card T2type := by
      change (Finset.univ.filter twoP2).card = _
      rw [card_filter_univ_eq_subtype]
    have hTdisj : Disjoint T3f T2f := by
      rw [Finset.disjoint_left]
      intro s h3 h2
      have hall : allP2 s := (Finset.mem_filter.mp h3).2
      have hcnt : ((s : Multiset ↥B).countP (fun b : ↥B => b.1 ∈ P2)) = 2 :=
        (Finset.mem_filter.mp h2).2
      have hcount3 : ((s : Multiset ↥B).countP (fun b : ↥B => b.1 ∈ P2)) = 3 := by
        rw [Multiset.countP_eq_card.mpr hall]
        exact s.2
      omega
    have hIrsub : Ir ⊆ (T3f ∪ T2f)ᶜ := by
      intro s hs
      rw [Finset.mem_compl]
      rw [Finset.mem_filter] at hs
      rcases hs with ⟨hsI, hna, hnt⟩
      intro hmem
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hmem
      rcases hmem with h3 | h2
      · exact hna h3.2
      · exact hnt h2.2
    have hBcard : B.card + 1 = S.Pleft.card := by
      unfold B A
      have hm := mult_mem_Pleft hq
      have hcard := Finset.card_erase_of_mem (s := S.Pleft) (a := S.mult) hm
      have hpos : 0 < S.Pleft.card := by
        have : S.Pleft.Nonempty := ⟨S.mult, hm⟩
        exact this.card_pos
      omega
    have hMcard : Fintype.card Ω = Nat.choose (S.Pleft.card + 1) 3 := by
      change Fintype.card (Sym ↥B 3) = _
      rw [card_sym_three B]
      have : B.card + 2 = S.Pleft.card + 1 := by omega
      rw [this]
    have hcompcard : ((T3f ∪ T2f)ᶜ).card =
        Nat.choose (S.Pleft.card + 1) 3 -
          (Nat.choose (S.p 2 + 2) 3 + Fintype.card T2type) := by
      rw [Finset.card_compl, Finset.card_union_of_disjoint hTdisj, hT3card, hT2card, hMcard]
    have hMge : Nat.choose (S.p 2 + 2) 3 + Fintype.card T2type ≤
        Nat.choose (S.Pleft.card + 1) 3 := by
      have hle := Finset.card_le_card (Finset.subset_univ (T3f ∪ T2f))
      rw [Finset.card_union_of_disjoint hTdisj, hT3card, hT2card, Finset.card_univ,
        hMcard] at hle
      exact hle
    have hIrleNat : Ir.card ≤ Nat.choose (S.Pleft.card + 1) 3 -
        (Nat.choose (S.p 2 + 2) 3 + Fintype.card T2type) := by
      rw [← hcompcard]
      exact Finset.card_le_card hIrsub
    have hcast : ((Nat.choose (S.Pleft.card + 1) 3 -
        (Nat.choose (S.p 2 + 2) 3 + Fintype.card T2type) : ℕ) : ℤ) =
        (Nat.choose (S.Pleft.card + 1) 3 : ℤ) -
          ((Nat.choose (S.p 2 + 2) 3 : ℤ) + (Fintype.card T2type : ℤ)) := by
      rw [Nat.cast_sub hMge]
      push_cast
      ring
    have hIrZ0 : (Ir.card : ℤ) ≤ ((Nat.choose (S.Pleft.card + 1) 3 -
        (Nat.choose (S.p 2 + 2) 3 + Fintype.card T2type) : ℕ) : ℤ) := by
      exact_mod_cast hIrleNat
    rw [hcast] at hIrZ0
    linarith
  have hTgtZ : ((vC S + wC S : ℕ) : ℤ) = (Tgt.card : ℤ) := by rw [hTgtcard]
  rw [hTgtZ]
  have hsumcard : (Tgt.card : ℤ) = (I2.card : ℤ) + (Ir.card : ℤ) := by
    rw [← hIcard, hcardSplit]
    push_cast
    ring
  by_cases hcase : (S.rho : ℤ) ≤ ((((S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 : ℕ)) : ℤ)
  · have hmin : min (S.rho : ℤ) ((((S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 : ℕ)) : ℤ) =
        (S.rho : ℤ) := min_eq_left hcase
    rw [hmin]
    have hIr2 := hIrle
    -- use htK2 to replace t
    have hstep : (Ir.card : ℤ) ≤ (Nat.choose (S.Pleft.card + 1) 3 : ℤ) -
        (Nat.choose (S.p 2 + 2) 3 : ℤ) -
        ((((S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 : ℕ)) : ℤ) := by
      linarith
    linarith
  · have hcase' : ((((S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 : ℕ)) : ℤ) ≤ (S.rho : ℤ) := by
      linarith
    have hmin : min (S.rho : ℤ) ((((S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 : ℕ)) : ℤ) =
        ((((S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2 : ℕ)) : ℤ) := min_eq_right hcase'
    rw [hmin]
    linarith

/-! ## 7. Low-`ρ` arithmetic assembly -/

lemma natCast_choose_two_Q (n : ℕ) (hn : 1 ≤ n) :
    ((n.choose 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  have hd := Nat.descFactorial_eq_factorial_mul_choose n 2
  norm_num [Nat.descFactorial, Nat.factorial] at hd
  have hd' : 2 * n.choose 2 = n * (n - 1) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hd.symm
  have hc := congrArg (fun m : ℕ => (m : ℚ)) hd'
  have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn]; simp
  simp only [Nat.cast_mul, Nat.cast_ofNat, hsub] at hc
  rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)]
  linarith

noncomputable def K2r (p1 p2 : ℚ) : ℚ := (p1 - 1) * (p2 + 1) * p2 / 2
noncomputable def K3r (p2 : ℚ) : ℚ := (p2 + 2) * (p2 + 1) * p2 / 6
noncomputable def Mr (n : ℚ) : ℚ := (n + 1) * n * (n - 1) / 6
noncomputable def lamr (n : ℚ) : ℚ := (n + 4) / (n + 1)

lemma K2nat_cast_Q (p1 p2 : ℕ) (hp1 : 2 ≤ p1) :
    (((p1 - 1) * Nat.choose (p2 + 1) 2 : ℕ) : ℚ) = K2r (p1 : ℚ) (p2 : ℚ) := by
  unfold K2r
  have hp1' : 1 ≤ p1 := by omega
  have h1 : ((p1 - 1 : ℕ) : ℚ) = (p1 : ℚ) - 1 := by
    rw [Nat.cast_sub hp1']; simp
  have hc := natCast_choose_two_Q (p2 + 1) (by omega : 1 ≤ p2 + 1)
  push_cast at hc
  have hcast : (((p1 - 1) * Nat.choose (p2 + 1) 2 : ℕ) : ℚ) =
      ((p1 - 1 : ℕ) : ℚ) * ((Nat.choose (p2 + 1) 2 : ℕ) : ℚ) := by
    push_cast
    ring
  rw [hcast, h1, hc]
  push_cast
  ring

lemma K3nat_cast_Q (p2 : ℕ) :
    ((Nat.choose (p2 + 2) 3 : ℕ) : ℚ) = K3r (p2 : ℚ) := by
  unfold K3r
  by_cases h0 : p2 = 0
  · subst h0; norm_num
  · have hp2 : 1 ≤ p2 := by omega
    have hn : 3 ≤ p2 + 2 := by omega
    have hc := natCast_choose_three_Q (p2 + 2) hn
    push_cast at hc
    rw [hc]
    ring

lemma Mnat_cast_Q (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.choose (n + 1) 3 : ℕ) : ℚ) = Mr (n : ℚ) := by
  unfold Mr
  by_cases h1 : n = 1
  · subst h1; norm_num
  · have hn2 : 2 ≤ n := by omega
    have hn3 : 3 ≤ n + 1 := by omega
    have hc := natCast_choose_three_Q (n + 1) hn3
    push_cast at hc
    rw [hc]
    have h1' : ((n : ℚ) + 1 - 1) = (n : ℚ) := by ring
    have h2' : ((n : ℚ) + 1 - 2) = (n : ℚ) - 1 := by ring
    rw [h1', h2']

lemma intCast_min_Q (a b : ℤ) : ((min a b : ℤ) : ℚ) = min (a : ℚ) (b : ℚ) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (by exact_mod_cast h')]

lemma low_rho_intermediate_arith
    (p1 p2 a u r b2 b3 b4 ov3 o rho : ℚ)
    (hp1 : 2 ≤ p1) (hp2 : 1 ≤ p2)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hr : 0 ≤ r) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hb4 : 0 ≤ b4) (hov : 0 ≤ ov3) (hoo : 0 ≤ o)
    (h74 : a + u + b2 ≤ (p1 + p2) * ((p1 + p2) - 1) / 2)
    (h75 : 3 * (r + b3 + ov3 + o) ≤ ((p1 + p2) + 1) * (a + u))
    (h76 : 4 * b4 ≤ p1 * (a + r))
    (hC : r + b3 + ov3 + o ≤ Mr (p1 + p2) -
      (K3r p2 + K2r p1 p2 - min rho (K2r p1 p2)))
    : K2r p1 p2 + lamr (p1 + p2) * K3r p2 - (p1 + p2) * p2 ≤
        rho + directG p1 p2 0 a u r b2 b3 b4 := by
  set n : ℚ := p1 + p2
  set hv : ℚ := a + u
  set h3 : ℚ := r + b3 + ov3 + o
  set U : ℚ := n * (n - 1) / 2
  set K2 : ℚ := K2r p1 p2
  set K3 : ℚ := K3r p2
  set M : ℚ := Mr n
  set lam : ℚ := lamr n
  set C : ℚ := M - (K3 + K2 - min rho K2)
  set D : ℚ := n * (n - 1) + C3 n
  have hnpos : 0 < n := by
    simp [n]; linarith
  have hn1 : n + 1 ≠ 0 := by positivity
  have hDM : D = lam * M := by
    change n * (n - 1) + C3 n = lamr n * Mr n
    rw [D_lambda_M n hn1]
    simp only [lamr, Mr]
    ring
  have hDval : D = Rq n - 4 * U := by
    simp [D, Rq, C3, U]
    ring
  have h74' : hv + b2 ≤ U := by simpa [hv, U] using h74
  have h75' : 3 * h3 ≤ (n + 1) * hv := by simpa [h3, hv, n] using h75
  have hC' : h3 ≤ C := by simpa [h3, C, M, Mr, K3, K2] using hC
  have hGs := slack_decomposition p1 p2 0 a u r b2 b3 b4 ov3 o
  dsimp only at hGs
  have hG : directG p1 p2 0 a u r b2 b3 b4 =
      Rq n + (n - 4) * hv - 4 * h3 + (p1 * (a + r) - 4 * b4) +
        p2 * (a + r) + 4 * ov3 + 4 * o - n * p2 - 4 * b2 := by
    rw [hGs]
    simp [n, hv, h3]
  have hS3 : 0 ≤ p1 * (a + r) - 4 * b4 := by linarith
  have hpa : 0 ≤ p2 * (a + r) := by positivity
  have hb2le : b2 ≤ U - hv := by linarith
  have hh3_le_min : h3 ≤ min ((n + 1) / 3 * hv) C := by
    apply le_min
    · nlinarith [h75']
    · exact hC'
  have hstep1 : directG p1 p2 0 a u r b2 b3 b4 ≥
      D - n * p2 + n * hv - 4 * min ((n + 1) / 3 * hv) C := by
    rw [hG]
    have hupper : n * hv - 4 * h3 ≥ n * hv - 4 * min ((n + 1) / 3 * hv) C := by
      have := mul_le_mul_of_nonneg_left hh3_le_min (by norm_num : (0:ℚ) ≤ 4)
      linarith
    have hb2' : -4 * b2 ≥ -4 * U + 4 * hv := by linarith
    have hD' : D = Rq n - 4 * U := hDval
    nlinarith [hS3, hpa, hov, hoo, hupper, hb2']
  have hstep2 : D - n * p2 + n * hv - 4 * min ((n + 1) / 3 * hv) C ≥
      D - lam * C - n * p2 := by
    have hminlow := low_rho_h_minimum n hv C D hnpos
    have : lam = (n + 4) / (n + 1) := rfl
    rw [this]
    linarith [hminlow]
  have hstep3 : D - lam * C = lam * (K3 + K2 - min rho K2) := by
    have hDM' := hDM
    simp [C] at hDM' ⊢
    have : D = lam * M := hDM
    rw [this]; ring
  have hGbound : directG p1 p2 0 a u r b2 b3 b4 ≥
      lam * (K3 + K2 - min rho K2) - n * p2 := by
    linarith [hstep1, hstep2, hstep3]
  have hWbound : rho + directG p1 p2 0 a u r b2 b3 b4 ≥
      rho + lam * (K3 + K2 - min rho K2) - n * p2 := by linarith
  have hrho := low_rho_rho_minimum n rho K2 K3 hnpos
  have hlam : lam = (n + 4) / (n + 1) := rfl
  rw [hlam] at hWbound
  change K2 + lam * K3 - n * p2 ≤ rho + directG p1 p2 0 a u r b2 b3 b4
  rw [hlam]
  linarith [hWbound, hrho]

lemma boundary_p2_one_R (p1 : ℕ) (hp1 : 2 ≤ p1) :
    -1 < K2r (p1 : ℚ) 1 + lamr ((p1 : ℚ) + 1) * K3r 1 -
      ((p1 : ℚ) + 1) * 1 := by
  unfold K2r K3r lamr
  have hp1q : (2 : ℚ) ≤ (p1 : ℚ) := by exact_mod_cast hp1
  have hden : (0 : ℚ) < (p1 : ℚ) + 2 := by linarith
  field_simp
  ring_nf
  nlinarith [hp1q]

lemma boundary_p2_two_p1_ge_three_R (p1 : ℕ) (hp1 : 3 ≤ p1) :
    0 ≤ K2r (p1 : ℚ) 2 + lamr ((p1 : ℚ) + 2) * K3r 2 -
      ((p1 : ℚ) + 2) * 2 := by
  unfold K2r K3r lamr
  have hp1q : (3 : ℚ) ≤ (p1 : ℚ) := by exact_mod_cast hp1
  have hden : (0 : ℚ) < (p1 : ℚ) + 3 := by linarith
  field_simp
  ring_nf
  nlinarith [hp1q]

lemma boundary_p2_two_p1_two_R :
    0 ≤ K2r 2 2 + lamr (2 + 2) * K3r 2 - (2 + 2) * 2 := by
  unfold K2r K3r lamr
  norm_num

lemma boundary_p2_ge_three_R (p1 p2 : ℕ) (hp1 : 2 ≤ p1) (hp2 : 3 ≤ p2) :
    0 ≤ K2r (p1 : ℚ) (p2 : ℚ) + lamr ((p1 : ℚ) + (p2 : ℚ)) * K3r (p2 : ℚ) -
      ((p1 : ℚ) + (p2 : ℚ)) * (p2 : ℚ) := by
  unfold K2r K3r lamr
  have hp1q : (2 : ℚ) ≤ (p1 : ℚ) := by exact_mod_cast hp1
  have hp2q : (3 : ℚ) ≤ (p2 : ℚ) := by exact_mod_cast hp2
  set x : ℚ := (p1 : ℚ)
  set y : ℚ := (p2 : ℚ)
  have hlam : 1 ≤ (x + y + 4) / (x + y + 1) := by
    have hn : (0 : ℚ) < x + y + 1 := by linarith
    rw [le_div_iff₀ hn]
    linarith
  have hK3nonneg : 0 ≤ (y + 2) * (y + 1) * y / 6 := by positivity
  have hbase : 0 ≤ (x - 1) * (y + 1) * y / 2 + (y + 2) * (y + 1) * y / 6 -
      (x + y) * y := by
    have hA : 0 ≤ x * (y - 1) - y - 1 := by nlinarith
    have hB : 0 ≤ (y - 1) * (y - 2) := by nlinarith
    have hid : (x - 1) * (y + 1) * y / 2 + (y + 2) * (y + 1) * y / 6 -
        (x + y) * y = y * (3 * (x * (y - 1) - y - 1) + (y - 1) * (y - 2)) / 6 := by
      ring
    rw [hid]
    have hy0 : 0 ≤ y := by linarith
    have hsum : 0 ≤ 3 * (x * (y - 1) - y - 1) + (y - 1) * (y - 2) := by
      have h3 : 0 ≤ 3 * (x * (y - 1) - y - 1) := by positivity
      linarith
    exact div_nonneg (mul_nonneg hy0 hsum) (by norm_num)
  have hlam' : 0 ≤ ((x + y + 4) / (x + y + 1) - 1) * ((y + 2) * (y + 1) * y / 6) := by
    have : 0 ≤ (x + y + 4) / (x + y + 1) - 1 := by linarith
    positivity
  have hrewrite : (x - 1) * (y + 1) * y / 2 +
        (x + y + 4) / (x + y + 1) * ((y + 2) * (y + 1) * y / 6) - (x + y) * y =
      ((x - 1) * (y + 1) * y / 2 + (y + 2) * (y + 1) * y / 6 - (x + y) * y) +
        ((x + y + 4) / (x + y + 1) - 1) * ((y + 2) * (y + 1) * y / 6) := by
    ring
  rw [hrewrite]
  linarith

set_option maxHeartbeats 1000000 in
/-- Central case, low-`ρ` regime `2ρ ≤ m`: `W₀(S) + C(n,3) ≥ 0`. -/
theorem central_low_rho_nonneg
    (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅)
    (hp1 : 2 ≤ S.p 1) (hp2 : 1 ≤ S.p 2)
    (h2rho : 2 * S.rho ≤ S.mult)
    (M1 : CondensedMacaulay (fun r => (H1Card S S.Pleft r : ℝ)))
    (N1 : BinomialNormalForms (fun r => (H1Card S S.Pleft r : ℝ)))
    (M2 : CondensedMacaulay (fun r => (H1'Card S S.Pleft r : ℝ)))
    (N2 : BinomialNormalForms (fun r => (H1'Card S S.Pleft r : ℝ)))
    (M3 : CondensedMacaulay (fun r => (H2Card S S.Pleft r : ℝ)))
    (N3 : BinomialNormalForms (fun r => (H2Card S S.Pleft r : ℝ))) :
    0 ≤ (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by
  classical
  have hbounds := central_hilbert_bounds S hq hP3 hp1 M1 N1 M2 N2 M3 N3
  rcases hbounds with ⟨h74n, h75n, h76n⟩
  have hncard := card_Pleft_eq_p_one_add_p_two hq hP3
  have hn1nat : 1 ≤ S.Pleft.card := by omega
  let p1 : ℚ := (S.p 1 : ℚ)
  let p2 : ℚ := (S.p 2 : ℚ)
  let a : ℚ := (aC S : ℚ)
  let u : ℚ := (uC S : ℚ)
  let r : ℚ := (rC S : ℚ)
  let b2 : ℚ := (b2C S : ℚ)
  let b3 : ℚ := (b3C S : ℚ)
  let b4 : ℚ := (b4C S : ℚ)
  let ov : ℚ := (ov3C S : ℚ)
  let o : ℚ := (oC S : ℚ)
  let rho : ℚ := (S.rho : ℚ)
  have hnq : p1 + p2 = (S.Pleft.card : ℚ) := by
    simp [p1, p2]
    exact_mod_cast hncard.symm
  have h3eqQ : (vC S : ℚ) + (wC S : ℚ) = r + b3 + ov + o := by
    have := congrArg (fun n : ℕ => (n : ℚ)) (h3_eq_components S)
    push_cast at this
    simpa [r, b3, ov, o] using this
  have h74 : a + u + b2 ≤ (p1 + p2) * ((p1 + p2) - 1) / 2 := by
    have hq' : ((aC S + uC S + b2C S : ℕ) : ℚ) ≤
        ((Nat.choose S.Pleft.card 2 : ℕ) : ℚ) := by exact_mod_cast h74n
    push_cast at hq'
    rw [natCast_choose_two_Q S.Pleft.card hn1nat] at hq'
    rw [hnq]
    simpa [a, u, b2] using hq'
  have h75 : 3 * (r + b3 + ov + o) ≤ ((p1 + p2) + 1) * (a + u) := by
    have hq' : ((3 * (vC S + wC S) : ℕ) : ℚ) ≤
        (((S.Pleft.card + 1) * (aC S + uC S) : ℕ) : ℚ) := by exact_mod_cast h75n
    push_cast at hq'
    rw [← hnq] at hq'
    rw [h3eqQ] at hq'
    simpa [a, u] using hq'
  have h76 : 4 * b4 ≤ p1 * (a + r) := by
    have hq' : ((4 * b4C S : ℕ) : ℚ) ≤ ((S.p 1 * (aC S + rC S) : ℕ) : ℚ) := by
      exact_mod_cast h76n
    push_cast at hq'
    simpa [a, r, b4, p1] using hq'
  have hC : r + b3 + ov + o ≤ Mr (p1 + p2) -
      (K3r p2 + K2r p1 p2 - min rho (K2r p1 p2)) := by
    let Mnat := Nat.choose (S.Pleft.card + 1) 3
    let K3nat := Nat.choose (S.p 2 + 2) 3
    let K2nat := (S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2
    have hZ := low_rho_h3_bound S hq hP3 h2rho
    have hZ' : ((vC S + wC S : ℕ) : ℤ) ≤
        (Mnat : ℤ) - ((K3nat : ℤ) + (K2nat : ℤ) -
          min (S.rho : ℤ) (K2nat : ℤ)) := by
      simpa [Mnat, K3nat, K2nat] using hZ
    have hZq0 : (((vC S + wC S : ℕ) : ℤ) : ℚ) ≤
        (((Mnat : ℤ) - ((K3nat : ℤ) + (K2nat : ℤ) -
          min (S.rho : ℤ) (K2nat : ℤ))) : ℚ) := by
      exact_mod_cast hZ'
    push_cast at hZq0
    have hM := Mnat_cast_Q S.Pleft.card hn1nat
    have hK3 := K3nat_cast_Q (S.p 2)
    have hK2 := K2nat_cast_Q (S.p 1) (S.p 2) hp1
    simp only [Mnat, K3nat, K2nat] at hZq0
    rw [hM, hK3, hK2] at hZq0
    rw [h3eqQ] at hZq0
    rw [← hnq] at hZq0
    simpa [p1, p2, rho, Mr, K3r, K2r, r, b3, ov, o] using hZq0
  have harith := low_rho_intermediate_arith p1 p2 a u r b2 b3 b4 ov o rho
    (by simpa [p1] using (by exact_mod_cast hp1 : (2 : ℚ) ≤ (S.p 1 : ℚ)))
    (by simpa [p2] using (by exact_mod_cast hp2 : (1 : ℚ) ≤ (S.p 2 : ℚ)))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by simpa [p1, p2, a, u, b2] using h74)
    (by simpa [p1, p2, r, b3, ov, o, a, u] using h75)
    (by simpa [p1, p2, a, r, b4] using h76)
    (by simpa [p1, p2, r, b3, ov, o, rho] using hC)
  have hWid := Wslack_eq_rho_add_directG S hq hP3 hp1 hp2
  have hWge : K2r p1 p2 + lamr (p1 + p2) * K3r p2 - (p1 + p2) * p2 ≤
      (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by
    have hρ : (S.rho : ℚ) = rho := rfl
    rw [hWid]
    rw [← hρ] at harith
    exact harith
  -- integrality bridge
  have hconv : ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) =
      (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by push_cast; ring
  have hWint : 0 ≤ (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by
    by_cases h2one : S.p 2 = 1
    · have hb := boundary_p2_one_R (S.p 1) hp1
      have hb' : -1 < K2r p1 p2 + lamr (p1 + p2) * K3r p2 - (p1 + p2) * p2 := by
        have : p2 = 1 := by simp [p2, h2one]
        rw [this]
        have hp1' : p1 + 1 = (S.p 1 : ℚ) + 1 := rfl
        simpa [p1, p2] using hb
      have hbound : -1 < (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by linarith
      by_contra hneg
      have hzneg : S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) < 0 := by
        by_contra hz
        have hz0 : 0 ≤ S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) := by omega
        have : (0 : ℚ) ≤ ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) := by
          exact_mod_cast hz0
        rw [hconv] at this
        linarith
      have hle : S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) ≤ -1 := by omega
      have hleq : ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) ≤ -1 := by
        exact_mod_cast hle
      rw [hconv] at hleq
      linarith
    · have h2ge : 2 ≤ S.p 2 := by omega
      by_cases h2eq2 : S.p 2 = 2
      · by_cases h1eq2 : S.p 1 = 2
        · have hb := boundary_p2_two_p1_two_R
          have hb' : 0 ≤ K2r p1 p2 + lamr (p1 + p2) * K3r p2 - (p1 + p2) * p2 := by
            have hp1e : p1 = 2 := by simp [p1, h1eq2]
            have hp2e : p2 = 2 := by simp [p2, h2eq2]
            rw [hp1e, hp2e]
            exact hb
          linarith
        · have h1ge3 : 3 ≤ S.p 1 := by omega
          have hb := boundary_p2_two_p1_ge_three_R (S.p 1) h1ge3
          have hb' : 0 ≤ K2r p1 p2 + lamr (p1 + p2) * K3r p2 - (p1 + p2) * p2 := by
            have hp2e : p2 = 2 := by simp [p2, h2eq2]
            rw [hp2e]
            simpa [p1, p2] using hb
          linarith
      · have h2ge3 : 3 ≤ S.p 2 := by omega
        have hb := boundary_p2_ge_three_R (S.p 1) (S.p 2) hp1 h2ge3
        have hb' : 0 ≤ K2r p1 p2 + lamr (p1 + p2) * K3r p2 - (p1 + p2) * p2 := by
          simpa [p1, p2] using hb
        linarith
  exact hWint

/-! ## 8. High-`ρ` arithmetic assembly -/

set_option maxHeartbeats 800000 in
lemma high_rho_H_pos
    (p1 p2 a u r b2 b3 b4 ov3 o p4 m : ℚ)
    (hp1 : 2 ≤ p1) (hp2 : 1 ≤ p2)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hr : 0 ≤ r) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hb4 : 0 ≤ b4) (hov : 0 ≤ ov3) (hoo : 0 ≤ o) (hp4 : 0 ≤ p4)
    (hm : m = (p1 + p2) + (a + u) + r + (b2 + b3 + b4) + p4)
    (h74 : a + u + b2 ≤ (p1 + p2) * ((p1 + p2) - 1) / 2)
    (h75 : 3 * (r + b3 + ov3 + o) ≤ ((p1 + p2) + 1) * (a + u))
    (h76 : 4 * b4 ≤ p1 * (a + r)) :
    0 < m + 2 * directG p1 p2 0 a u r b2 b3 b4 := by
  set n : ℚ := p1 + p2
  set hv : ℚ := a + u
  set h3 : ℚ := r + b3 + ov3 + o
  set B : ℚ := b2 + b3 + b4
  set U : ℚ := n * (n - 1) / 2
  have hnpos : 0 < n := by simp [n]; linarith
  have h74' : hv + b2 ≤ U := by simpa [hv, U] using h74
  have h75' : 3 * h3 ≤ (n + 1) * hv := by simpa [h3, hv, n] using h75
  have h76' : 4 * b4 ≤ p1 * (a + r) := h76
  have hm' : m = n + hv + r + B + p4 := by simpa [n, hv, B] using hm
  have hH := H_expansion p1 p2 0 a u r b2 b3 b4 p4
  dsimp only at hH
  have hH' : m + 2 * directG p1 p2 0 a u r b2 b3 b4 =
      2 * Rq n + n - 2 * n * p2 + p4 + 2 * n * a + (2 * n - 7) * (hv + r) - 7 * B := by
    rw [hm']
    simpa [n, hv, B] using hH
  have hb2le : b2 ≤ U - hv := by linarith
  have hb3le : b3 ≤ (n + 1) / 3 * hv - r := by
    have hb3eq : b3 ≤ h3 - r := by simp [h3]; linarith
    have h3le : h3 ≤ (n + 1) / 3 * hv := by nlinarith [h75']
    linarith
  have hBle : B ≤ U + (n - 2) / 3 * hv - r + b4 := by
    simp [B]
    have hcomb : b2 + b3 ≤ U - hv + ((n + 1) / 3 * hv - r) := by linarith
    have hrew : U - hv + ((n + 1) / 3 * hv - r) + b4 =
        U + (n - 2) / 3 * hv - r + b4 := by ring
    linarith
  have hb4term : 0 ≤ 2 * n * (a + r) - 7 * b4 := by
    have hp1nonneg : 0 ≤ p1 := by linarith
    have hp2nonneg : 0 ≤ p2 := by linarith
    have har : 0 ≤ a + r := by linarith
    have hcoef : (0 : ℚ) ≤ (p1 + 8 * p2) / 4 := by positivity
    have hprod : 0 ≤ (p1 + 8 * p2) / 4 * (a + r) := mul_nonneg hcoef har
    have heq : 2 * n * (a + r) - 7 * b4 =
        (2 * n - 7 * p1 / 4) * (a + r) + (7 / 4) * (p1 * (a + r) - 4 * b4) := by ring
    have h2n : 2 * n - 7 * p1 / 4 = (p1 + 8 * p2) / 4 := by simp [n]; ring
    rw [heq, h2n]
    have := mul_le_mul_of_nonneg_left h76' (by norm_num : (0:ℚ) ≤ 7/4)
    nlinarith [hprod]
  have hB7 : -7 * B ≥ -7 * (U + (n - 2) / 3 * hv - r + b4) := by linarith [hBle]
  have hlin_eq : (2 * n * a + (2 * n - 7) * (hv + r) - 7 * B) -
      (2 * n * (a + r) - 7 * b4 + (-(n + 7) / 3) * hv - 7 * U) =
      7 * (U + (n - 2) / 3 * hv - r + b4 - B) := by ring
  have hlin : 2 * n * a + (2 * n - 7) * (hv + r) - 7 * B ≥
      2 * n * (a + r) - 7 * b4 + (-(n + 7) / 3) * hv - 7 * U := by
    have hnn : 0 ≤ 7 * (U + (n - 2) / 3 * hv - r + b4 - B) := by linarith [hBle]
    linarith [hlin_eq, hnn]
  have hhv_le : hv ≤ U := by linarith [h74', hb2]
  have hcoefnn : 0 ≤ (n + 7) / 3 := by positivity
  have hhstep : (-(n + 7) / 3) * hv ≥ (-(n + 7) / 3) * U := by
    have := mul_le_mul_of_nonneg_left hhv_le hcoefnn
    nlinarith
  have hHbound : m + 2 * directG p1 p2 0 a u r b2 b3 b4 ≥
      2 * Rq n + n - 2 * n * p2 - 7 * U - (n + 7) / 3 * U := by
    rw [hH']
    nlinarith [hlin, hb4term, hhstep, hp4]
  have hpoly : 2 * Rq n + n - 2 * n * p2 - 7 * U - (n + 7) / 3 * U =
      (n + 2) * (n + 1) * n / 6 - 2 * n * p2 := by
    unfold Rq C3 U
    field_simp
    ring
  have hn3 : (3 : ℚ) ≤ n := by simp [n]; linarith
  have hp2le : p2 ≤ n - 2 := by simp [n]; linarith
  have hpos := high_rho_profile_polynomial_pos n p2 hn3 hp2le
  rw [hpoly] at hHbound
  linarith

set_option maxHeartbeats 1000000 in
/-- Central case, high-`ρ` regime `m < 2ρ`: `W₀(S) + C(n,3) > 0`. -/
theorem central_high_rho_pos
    (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅)
    (hp1 : 2 ≤ S.p 1) (hp2 : 1 ≤ S.p 2)
    (h2rho : S.mult < 2 * S.rho)
    (M1 : CondensedMacaulay (fun r => (H1Card S S.Pleft r : ℝ)))
    (N1 : BinomialNormalForms (fun r => (H1Card S S.Pleft r : ℝ)))
    (M2 : CondensedMacaulay (fun r => (H1'Card S S.Pleft r : ℝ)))
    (N2 : BinomialNormalForms (fun r => (H1'Card S S.Pleft r : ℝ)))
    (M3 : CondensedMacaulay (fun r => (H2Card S S.Pleft r : ℝ)))
    (N3 : BinomialNormalForms (fun r => (H2Card S S.Pleft r : ℝ))) :
    0 < (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by
  classical
  have hbounds := central_hilbert_bounds S hq hP3 hp1 M1 N1 M2 N2 M3 N3
  rcases hbounds with ⟨h74n, h75n, h76n⟩
  have hncard := card_Pleft_eq_p_one_add_p_two hq hP3
  have hn1nat : 1 ≤ S.Pleft.card := by omega
  let p1 : ℚ := (S.p 1 : ℚ)
  let p2 : ℚ := (S.p 2 : ℚ)
  let a : ℚ := (aC S : ℚ)
  let u : ℚ := (uC S : ℚ)
  let r : ℚ := (rC S : ℚ)
  let b2 : ℚ := (b2C S : ℚ)
  let b3 : ℚ := (b3C S : ℚ)
  let b4 : ℚ := (b4C S : ℚ)
  let ov : ℚ := (ov3C S : ℚ)
  let o : ℚ := (oC S : ℚ)
  let p4 : ℚ := (S.p 4 : ℚ)
  have hnq : p1 + p2 = (S.Pleft.card : ℚ) := by
    simp [p1, p2]
    exact_mod_cast hncard.symm
  have h3eqQ : (vC S : ℚ) + (wC S : ℚ) = r + b3 + ov + o := by
    have := congrArg (fun n : ℕ => (n : ℚ)) (h3_eq_components S)
    push_cast at this
    simpa [r, b3, ov, o] using this
  have h74 : a + u + b2 ≤ (p1 + p2) * ((p1 + p2) - 1) / 2 := by
    have hq' : ((aC S + uC S + b2C S : ℕ) : ℚ) ≤
        ((Nat.choose S.Pleft.card 2 : ℕ) : ℚ) := by exact_mod_cast h74n
    push_cast at hq'
    rw [natCast_choose_two_Q S.Pleft.card hn1nat] at hq'
    rw [hnq]
    simpa [a, u, b2] using hq'
  have h75 : 3 * (r + b3 + ov + o) ≤ ((p1 + p2) + 1) * (a + u) := by
    have hq' : ((3 * (vC S + wC S) : ℕ) : ℚ) ≤
        (((S.Pleft.card + 1) * (aC S + uC S) : ℕ) : ℚ) := by exact_mod_cast h75n
    push_cast at hq'
    rw [← hnq] at hq'
    rw [h3eqQ] at hq'
    simpa [a, u] using hq'
  have h76 : 4 * b4 ≤ p1 * (a + r) := by
    have hq' : ((4 * b4C S : ℕ) : ℚ) ≤ ((S.p 1 * (aC S + rC S) : ℕ) : ℚ) := by
      exact_mod_cast h76n
    push_cast at hq'
    simpa [a, r, b4, p1] using hq'
  have hmQ : (S.mult : ℚ) = (p1 + p2) + (a + u) + r + (b2 + b3 + b4) + p4 := by
    have hm := mult_eq_central_apery_count S hq hP3
    have hmq : (S.mult : ℚ) = (S.Pleft.card : ℚ) + ((aC S : ℚ) + (uC S : ℚ)) +
        (rC S : ℚ) + ((b2C S : ℚ) + (b3C S : ℚ) + (b4C S : ℚ)) + (S.p 4 : ℚ) := by
      exact_mod_cast hm
    rw [← hnq] at hmq
    simpa [a, u, r, b2, b3, b4, p4] using hmq
  have hHpos := high_rho_H_pos p1 p2 a u r b2 b3 b4 ov o p4 (S.mult : ℚ)
    (by simpa [p1] using (by exact_mod_cast hp1 : (2 : ℚ) ≤ (S.p 1 : ℚ)))
    (by simpa [p2] using (by exact_mod_cast hp2 : (1 : ℚ) ≤ (S.p 2 : ℚ)))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by simpa [p1, p2, a, u, r, b2, b3, b4, p4] using hmQ)
    (by simpa [p1, p2, a, u, b2] using h74)
    (by simpa [p1, p2, r, b3, ov, o, a, u] using h75)
    (by simpa [p1, p2, a, r, b4] using h76)
  have hWid := Wslack_eq_rho_add_directG S hq hP3 hp1 hp2
  have hm2rho : (S.mult : ℚ) < 2 * (S.rho : ℚ) := by exact_mod_cast h2rho
  have h2W : (S.mult : ℚ) + 2 * directG p1 p2 0 a u r b2 b3 b4 <
      2 * ((S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ)) := by
    have hW' : (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) =
        (S.rho : ℚ) + directG p1 p2 0 a u r b2 b3 b4 := by
      simpa [p1, p2, a, u, r, b2, b3, b4] using hWid
    nlinarith [hW', hm2rho]
  linarith

set_option maxHeartbeats 1000000 in
/-- Central case of the all-profile `q = 4` bound (`p₁ ≥ 2`, `p₂ ≥ 1`,
`p₃ = 0`), conditional on the two condensed-Macaulay interfaces for the
three Hilbert sequences `H₁, H₁', H₂`. -/
theorem central_case_W0_bound
    (S : NS) (hq : S.q = 4) (hp3 : S.p 3 = 0)
    (hp1 : 2 ≤ S.p 1) (hp2 : 1 ≤ S.p 2)
    (M1 : CondensedMacaulay (fun r => (H1Card S S.Pleft r : ℝ)))
    (N1 : BinomialNormalForms (fun r => (H1Card S S.Pleft r : ℝ)))
    (M2 : CondensedMacaulay (fun r => (H1'Card S S.Pleft r : ℝ)))
    (N2 : BinomialNormalForms (fun r => (H1'Card S S.Pleft r : ℝ)))
    (M3 : CondensedMacaulay (fun r => (H2Card S S.Pleft r : ℝ)))
    (N3 : BinomialNormalForms (fun r => (H2Card S S.Pleft r : ℝ))) :
    (0 : ℤ) ≤ S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) := by
  have hP3 : S.Plevel 3 = ∅ := Plevel_three_empty_of_p_three_zero hp3
  by_cases h2rho : 2 * S.rho ≤ S.mult
  · have hlow := central_low_rho_nonneg S hq hP3 hp1 hp2 h2rho M1 N1 M2 N2 M3 N3
    have hconv : ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) =
        (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by push_cast; ring
    have hq' : (0 : ℚ) ≤ ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) := by
      rw [hconv]; exact hlow
    exact_mod_cast hq'
  · have hgt : S.mult < 2 * S.rho := by omega
    have hhigh := central_high_rho_pos S hq hP3 hp1 hp2 hgt M1 N1 M2 N2 M3 N3
    have hconv : ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) =
        (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by push_cast; ring
    have hq' : (0 : ℚ) ≤ ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) := by
      rw [hconv]; linarith
    exact_mod_cast hq'

/-- Equivalent literal `W₀ ≥ -C(n,3)` form of the central case. -/
theorem central_case_bound
    (S : NS) (hq : S.q = 4) (hp3 : S.p 3 = 0)
    (hp1 : 2 ≤ S.p 1) (hp2 : 1 ≤ S.p 2)
    (M1 : CondensedMacaulay (fun r => (H1Card S S.Pleft r : ℝ)))
    (N1 : BinomialNormalForms (fun r => (H1Card S S.Pleft r : ℝ)))
    (M2 : CondensedMacaulay (fun r => (H1'Card S S.Pleft r : ℝ)))
    (N2 : BinomialNormalForms (fun r => (H1'Card S S.Pleft r : ℝ)))
    (M3 : CondensedMacaulay (fun r => (H2Card S S.Pleft r : ℝ)))
    (N3 : BinomialNormalForms (fun r => (H2Card S S.Pleft r : ℝ))) :
    (S.Pleft.card : ℤ) * (S.L.card : ℤ) - 4 * (S.dq : ℤ) + (S.rho : ℤ) ≥
      -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) := by
  have h := central_case_W0_bound S hq hp3 hp1 hp2 M1 N1 M2 N2 M3 N3
  unfold NS.W0 at h
  rw [hq] at h
  norm_num at h
  linarith

#print axioms NumericalSemigroup.GeneralQ4Central.central_case_W0_bound
#print axioms NumericalSemigroup.GeneralQ4Central.central_case_bound
#print axioms NumericalSemigroup.GeneralQ4Central.low_rho_h3_bound
#print axioms NumericalSemigroup.GeneralQ4Central.central_hilbert_bounds
#print axioms NumericalSemigroup.GeneralQ4Central.H1Card_two_eq
#print axioms NumericalSemigroup.GeneralQ4Central.H1'Card_two_eq
#print axioms NumericalSemigroup.GeneralQ4Central.H2Card_two_eq

/-! ## 9. Unconditional low-degree bands for the central quotients -/

open HilbertBand ValueBand

/-- Enumeration of a finite set `A` by `Fin A.card`. -/
noncomputable def genSet (A : Finset ℕ) : Fin A.card → ℕ :=
  fun i => (A.equivFin.symm i).1

lemma genSet_mem (A : Finset ℕ) (i : Fin A.card) : genSet A i ∈ A :=
  (A.equivFin.symm i).2

lemma genSet_surj (A : Finset ℕ) {a : ℕ} (ha : a ∈ A) :
    ∃ i, genSet A i = a := by
  classical
  refine ⟨A.equivFin ⟨a, ha⟩, ?_⟩
  simp [genSet]

lemma genSet_ge_mult {S : NS} {A : Finset ℕ} (hAge : ∀ a ∈ A, S.mult ≤ a)
    (i : Fin A.card) : S.mult ≤ genSet A i :=
  hAge _ (genSet_mem A i)

lemma genSet_mem_S {S : NS} {A : Finset ℕ} (hA : ∀ a ∈ A, a ∈ S)
    (i : Fin A.card) : genSet A i ∈ S :=
  hA _ (genSet_mem A i)

lemma monValue_genSet_mem_sumExact (A : Finset ℕ) :
    ∀ {d : ℕ} (a : MonD A.card d),
      ValueBand.monValue (genSet A) a ∈ sumExact A d := by
  intro d
  induction d with
  | zero =>
      intro a
      have hsum : ∑ i, a.1 i = 0 := a.2
      have hall : ∀ i, a.1 i = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      have hval : ValueBand.monValue (genSet A) a = 0 := by
        simp [ValueBand.monValue, hall]
      rw [hval, mem_sumExact_zero]
  | succ d ih =>
      intro a
      have hsum : ∑ i, a.1 i = d + 1 := a.2
      have hpos : ∃ i, 0 < a.1 i := by
        by_contra h
        push_neg at h
        have hzero : ∀ i, a.1 i = 0 := fun i => Nat.le_zero.mp (h i)
        have : (∑ i, a.1 i) = 0 := by simp [hzero]
        omega
      rcases hpos with ⟨i, hi⟩
      let b : MonD A.card d :=
        ⟨LocalLYM.decAt a.1 i, by
          have h := LocalLYM.deg_decAt (a := a.1) (i := i) hi
          have ha := a.2
          unfold LocalLYM.deg at ha h ⊢
          omega⟩
      have ha_eq : a = addUnit i b := by
        apply MonD.ext
        funext j
        by_cases hji : j = i
        · subst hji
          simp [b, addUnit, LocalLYM.decAt, Function.update]
          omega
        · simp [b, addUnit, LocalLYM.decAt, Function.update, hji]
      rw [ha_eq, monValue_addUnit]
      exact sumExact_add_mem (ih b) (mem_sumExact_one.mpr (genSet_mem A i))

lemma exists_monValue_genSet_of_mem_sumExact (A : Finset ℕ) :
    ∀ {d ν : ℕ}, ν ∈ sumExact A d →
      ∃ a : MonD A.card d, ValueBand.monValue (genSet A) a = ν := by
  intro d
  induction d with
  | zero =>
      intro ν hν
      rw [mem_sumExact_zero] at hν
      subst hν
      refine ⟨⟨fun _ => 0, by simp [LocalLYM.deg]⟩, ?_⟩
      simp [ValueBand.monValue]
  | succ d ih =>
      intro ν hν
      rw [mem_sumExact_succ] at hν
      rcases hν with ⟨x, hx, a, ha, rfl⟩
      obtain ⟨b, hb⟩ := ih hx
      obtain ⟨i, hi⟩ := genSet_surj A ha
      refine ⟨addUnit i b, ?_⟩
      rw [monValue_addUnit, hb, hi]

lemma apery_of_add_genSet {S : NS} {A : Finset ℕ}
    (hA : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a)
    {ν : ℕ} (hνS : ν ∈ S) (i : Fin A.card)
    (hAp : S.IsApery (ν + genSet A i)) : S.IsApery ν := by
  refine ⟨hνS, ?_⟩
  by_cases hlt : ν < S.mult
  · exact Or.inl hlt
  · right
    intro hsub
    rcases hAp.2 with hlt' | hnot
    · have := genSet_ge_mult hAge i
      omega
    · apply hnot
      have hmem : (ν - S.mult) + genSet A i ∈ S :=
        S.add_mem hsub (genSet_mem_S hA i)
      have heq : ν + genSet A i - S.mult = (ν - S.mult) + genSet A i := by omega
      rwa [heq]

lemma apery_of_add_mem {S : NS} {A : Finset ℕ}
    (hA : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a)
    {ν a : ℕ} (hνS : ν ∈ S) (ha : a ∈ A)
    (hAp : S.IsApery (ν + a)) : S.IsApery ν := by
  refine ⟨hνS, ?_⟩
  by_cases hlt : ν < S.mult
  · exact Or.inl hlt
  · right
    intro hsub
    rcases hAp.2 with hlt' | hnot
    · have := hAge a ha
      omega
    · apply hnot
      have hmem : (ν - S.mult) + a ∈ S := S.add_mem hsub (hA a ha)
      have heq : ν + a - S.mult = (ν - S.mult) + a := by omega
      rwa [heq]

/-- Good values for `H₁` (the `J_Ap` quotient over `A = Pleft`). -/
noncomputable def goodH1 (S : NS) (d : ℕ) : Finset ℕ :=
  ordinarySurvivors S S.Pleft d

/-- Good values for `H₁'` (further killing degree-two high multiples). -/
noncomputable def goodH1' (S : NS) (d : ℕ) : Finset ℕ := by
  classical
  exact (ordinarySurvivors S S.Pleft d).filter (fun ν => ¬ highTwoMultiple S S.Pleft d ν)

/-- Good values for `H₂` (the cumulative quotient over `A = Pleft`). -/
noncomputable def goodH2 (S : NS) (d : ℕ) : Finset ℕ :=
  cumSurvivors S S.Pleft d

lemma goodH1_card (S : NS) (d : ℕ) : (goodH1 S d).card = H1Card S S.Pleft d := rfl
lemma goodH1'_card (S : NS) (d : ℕ) : (goodH1' S d).card = H1'Card S S.Pleft d := by
  classical
  rfl
lemma goodH2_card (S : NS) (d : ℕ) : (goodH2 S d).card = H2Card S S.Pleft d := rfl

lemma sumExact_erase_subset (S : NS) (d : ℕ) :
    sumExact (S.Pleft.erase S.mult) d ⊆ sumExact S.Pleft d := by
  intro x hx
  exact sumExact_mono_subset (Finset.erase_subset _ _) hx

/-! ### Band data for `H₁` and `H₁'` with generators `B = Pleft.erase m` -/

lemma goodH1_hsurj (S : NS) :
    ∀ d ν, ν ∈ goodH1 S d →
      ∃ a : MonD ((S.Pleft).erase S.mult).card d,
        ValueBand.monValue (genSet ((S.Pleft).erase S.mult)) a = ν := by
  intro d ν hν
  by_cases hd0 : d = 0
  · subst hd0
    simp only [goodH1, ordinarySurvivors_zero, Finset.mem_singleton] at hν
    subst hν
    refine ⟨⟨fun _ => 0, by simp [LocalLYM.deg]⟩, ?_⟩
    simp [ValueBand.monValue]
  · have hd : 1 ≤ d := by omega
    simp only [goodH1, ordinarySurvivors, Finset.mem_filter] at hν
    rcases hν with ⟨hx, hAp⟩
    have hxge : d * S.mult ≤ ν := sumExact_ge (Pleft_ge_mult S) hx
    have hmle : S.mult ≤ ν := by
      have : 1 * S.mult ≤ d * S.mult := Nat.mul_le_mul_right S.mult hd
      omega
    have hnot : ¬ (S.mult ≤ ν ∧ ν - S.mult ∈ S) := by
      rintro ⟨-, hsub⟩
      rcases hAp.2 with hlt | hnot
      · omega
      · exact hnot hsub
    have hxer : ν ∈ sumExact (S.Pleft.erase S.mult) d :=
      sumExact_erase_mult (Pleft_subset_S S) hx hnot
    exact exists_monValue_genSet_of_mem_sumExact _ hxer

lemma goodH1_hclosed (S : NS) :
    ∀ (d : ℕ) (a : MonD ((S.Pleft).erase S.mult).card d)
      (i : Fin ((S.Pleft).erase S.mult).card),
      ValueBand.monValue (genSet ((S.Pleft).erase S.mult)) a +
          genSet ((S.Pleft).erase S.mult) i ∈ goodH1 S (d + 1) →
        ValueBand.monValue (genSet ((S.Pleft).erase S.mult)) a ∈ goodH1 S d := by
  intro d a i h
  simp only [goodH1, ordinarySurvivors, Finset.mem_filter] at h ⊢
  rcases h with ⟨hxsum, hAp⟩
  let B := (S.Pleft).erase S.mult
  have hνB : ValueBand.monValue (genSet B) a ∈ sumExact B d :=
    monValue_genSet_mem_sumExact B a
  have hνA : ValueBand.monValue (genSet B) a ∈ sumExact S.Pleft d :=
    sumExact_erase_subset S d hνB
  refine ⟨hνA, ?_⟩
  have hνS : ValueBand.monValue (genSet B) a ∈ S :=
    sumExact_subset_of_subset (Pleft_subset_S S) hνA
  exact apery_of_add_mem (Pleft_subset_S S) (Pleft_ge_mult S) hνS
    (Finset.erase_subset _ _ (genSet_mem B i)) hAp

lemma goodH1'_hsurj (S : NS) :
    ∀ d ν, ν ∈ goodH1' S d →
      ∃ a : MonD ((S.Pleft).erase S.mult).card d,
        ValueBand.monValue (genSet ((S.Pleft).erase S.mult)) a = ν := by
  classical
  intro d ν hν
  rw [goodH1'] at hν
  exact goodH1_hsurj S d ν (Finset.mem_filter.mp hν).1

lemma goodH1'_hclosed (S : NS) :
    ∀ (d : ℕ) (a : MonD ((S.Pleft).erase S.mult).card d)
      (i : Fin ((S.Pleft).erase S.mult).card),
      ValueBand.monValue (genSet ((S.Pleft).erase S.mult)) a +
          genSet ((S.Pleft).erase S.mult) i ∈ goodH1' S (d + 1) →
        ValueBand.monValue (genSet ((S.Pleft).erase S.mult)) a ∈ goodH1' S d := by
  classical
  intro d a i h
  rw [goodH1'] at h ⊢
  rw [Finset.mem_filter] at h ⊢
  rcases h with ⟨hgood, hnotht⟩
  refine ⟨goodH1_hclosed S d a i hgood, ?_⟩
  let B := (S.Pleft).erase S.mult
  let ν := ValueBand.monValue (genSet B) a
  let x := genSet B i
  intro hht
  unfold highTwoMultiple at hht
  rcases hht with ⟨hd2, μ, hμ, hc, γ, hγ, hsum⟩
  apply hnotht
  unfold highTwoMultiple
  have hBsub : B ⊆ S.Pleft := Finset.erase_subset _ _
  have hx1 : x ∈ sumExact S.Pleft 1 := by
    rw [mem_sumExact_one]
    exact hBsub (genSet_mem B i)
  refine ⟨by omega, μ, hμ, hc, γ + x, ?_, ?_⟩
  · have heq : (d + 1) - 2 = (d - 2) + 1 := by omega
    rw [heq]
    exact sumExact_add_mem hγ hx1
  · dsimp only [B, ν, x] at hsum ⊢
    omega

/-! ### Band data for `H₂` with generators `X₁` -/

lemma sumExact_two_rep {A : Finset ℕ} {x : ℕ} (hx : x ∈ sumExact A 2) :
    ∃ a1 ∈ A, ∃ a2 ∈ A, a1 + a2 = x := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, mem_sumExact_succ] at hx
  rcases hx with ⟨y, hy, a2, ha2, rfl⟩
  rw [mem_sumExact_one] at hy
  exact ⟨y, hy, a2, ha2, rfl⟩

lemma sumExact_three_rep {A : Finset ℕ} {x : ℕ} (hx : x ∈ sumExact A 3) :
    ∃ a1 ∈ A, ∃ a2 ∈ A, ∃ a3 ∈ A, a1 + a2 + a3 = x := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, mem_sumExact_succ] at hx
  rcases hx with ⟨y, hy, a3, ha3, rfl⟩
  rcases sumExact_two_rep hy with ⟨a1, ha1, a2, ha2, rfl⟩
  exact ⟨a1, ha1, a2, ha2, a3, ha3, rfl⟩

lemma sumExact_four_rep {A : Finset ℕ} {x : ℕ} (hx : x ∈ sumExact A 4) :
    ∃ a1 ∈ A, ∃ a2 ∈ A, ∃ a3 ∈ A, ∃ a4 ∈ A, a1 + a2 + a3 + a4 = x := by
  rw [show (4 : ℕ) = 3 + 1 by norm_num, mem_sumExact_succ] at hx
  rcases hx with ⟨y, hy, a4, ha4, rfl⟩
  rcases sumExact_three_rep hy with ⟨a1, ha1, a2, ha2, a3, ha3, rfl⟩
  exact ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, rfl⟩

lemma cumSurvivors_two_subset_sumExact_X1 {S : NS} (hq : S.q = 4)
    (hP3 : S.Plevel 3 = ∅) :
    cumSurvivors S S.Pleft 2 ⊆ sumExact (S.Xlevel 1) 2 := by
  intro x hx
  rw [cumSurvivors_two_eq_Xlevel_two_inter hq hP3, Finset.mem_inter] at hx
  rcases hx with ⟨hxX2, hx2A⟩
  rcases sumExact_two_rep hx2A with ⟨a1, ha1, a2, ha2, hsum⟩
  have hup : x < 3 * S.mult - S.rho := by
    have := Xlevel_lt_upper hxX2
    simpa using this
  have hAp := Xlevel_isApery hxX2
  have hxge : 2 * S.mult ≤ x := by
    have h := sumExact_ge (Pleft_ge_mult S) hx2A
    simpa using h
  have hnotm : a1 ≠ S.mult ∧ a2 ≠ S.mult := by
    constructor
    · intro h; subst h
      have hxeq : x - S.mult = a2 := by omega
      have hmem : x - S.mult ∈ S := by
        rw [hxeq]; exact Pleft_subset_S S a2 ha2
      rcases hAp.2 with hlt | hnot
      · omega
      · exact hnot hmem
    · intro h; subst h
      have hxeq : x - S.mult = a1 := by omega
      have hmem : x - S.mult ∈ S := by
        rw [hxeq]; exact Pleft_subset_S S a1 ha1
      rcases hAp.2 with hlt | hnot
      · omega
      · exact hnot hmem
  have hAexpr : ∀ a ∈ S.Pleft, a = S.mult ∨ a ∈ S.Xlevel 1 ∨ a ∈ S.Plevel 2 := by
    intro a ha
    rw [Pleft_eq_Plevel_one_union_Plevel_two hq hP3] at ha
    rcases Finset.mem_union.mp ha with h1 | h2
    · rw [Plevel_one_eq_insert_mult_Xlevel_one S hq] at h1
      rcases Finset.mem_insert.mp h1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h2)
  have hP2le : ∀ a ∈ S.Plevel 2, 2 * S.mult - S.rho ≤ a := fun a ha => Plevel_two_ge ha
  have hnotP2 : a1 ∉ S.Plevel 2 ∧ a2 ∉ S.Plevel 2 := by
    constructor
    · intro h1
      have hge1 := hP2le a1 h1
      have hge2 := Pleft_ge_mult S a2 ha2
      omega
    · intro h2
      have hge2 := hP2le a2 h2
      have hge1 := Pleft_ge_mult S a1 ha1
      omega
  have ha1X : a1 ∈ S.Xlevel 1 := by
    rcases hAexpr a1 ha1 with h | h | h
    · exact absurd h hnotm.1
    · exact h
    · exact absurd h hnotP2.1
  have ha2X : a2 ∈ S.Xlevel 1 := by
    rcases hAexpr a2 ha2 with h | h | h
    · exact absurd h hnotm.2
    · exact h
    · exact absurd h hnotP2.2
  rw [show (2 : ℕ) = 1 + 1 by norm_num, mem_sumExact_succ]
  refine ⟨a1, ?_, a2, ha2X, ?_⟩
  · rw [mem_sumExact_one]; exact ha1X
  · omega

lemma cumSurvivors_three_subset_sumExact_X1 {S : NS} (hq : S.q = 4)
    (hP3 : S.Plevel 3 = ∅) :
    cumSurvivors S S.Pleft 3 ⊆ sumExact (S.Xlevel 1) 3 := by
  intro x hx
  rw [cumSurvivors_three_eq_Xlevel_three_sdiff hq hP3, Finset.mem_inter,
    Finset.mem_sdiff] at hx
  rcases hx with ⟨hxX3, hx3A, hxnot2A⟩
  rcases sumExact_three_rep hx3A with ⟨a1, ha1, a2, ha2, a3, ha3, hsum⟩
  have hup : x < 4 * S.mult - S.rho := by
    have := Xlevel_lt_upper hxX3
    simpa using this
  have hAp := Xlevel_isApery hxX3
  have hxge : 3 * S.mult ≤ x := by
    have h := sumExact_ge (Pleft_ge_mult S) hx3A
    simpa using h
  have hAexpr : ∀ a ∈ S.Pleft, a = S.mult ∨ a ∈ S.Xlevel 1 ∨ a ∈ S.Plevel 2 := by
    intro a ha
    rw [Pleft_eq_Plevel_one_union_Plevel_two hq hP3] at ha
    rcases Finset.mem_union.mp ha with h1 | h2
    · rw [Plevel_one_eq_insert_mult_Xlevel_one S hq] at h1
      rcases Finset.mem_insert.mp h1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h2)
  have hmemX1 : ∀ a ∈ S.Pleft, a ≠ S.mult → a ∉ S.Plevel 2 → a ∈ S.Xlevel 1 := by
    intro a ha hne hnp
    rcases hAexpr a ha with h | h | h
    · exact absurd h hne
    · exact h
    · exact absurd h hnp
  have hnotm : a1 ≠ S.mult ∧ a2 ≠ S.mult ∧ a3 ≠ S.mult := by
    constructor
    · intro h; subst h
      have hxeq : x - S.mult = a2 + a3 := by omega
      have hmem : x - S.mult ∈ S := by
        rw [hxeq]; exact S.add_mem (Pleft_subset_S S a2 ha2) (Pleft_subset_S S a3 ha3)
      rcases hAp.2 with hlt | hnot
      · omega
      · exact hnot hmem
    constructor
    · intro h; subst h
      have hxeq : x - S.mult = a1 + a3 := by omega
      have hmem : x - S.mult ∈ S := by
        rw [hxeq]; exact S.add_mem (Pleft_subset_S S a1 ha1) (Pleft_subset_S S a3 ha3)
      rcases hAp.2 with hlt | hnot
      · omega
      · exact hnot hmem
    · intro h; subst h
      have hxeq : x - S.mult = a1 + a2 := by omega
      have hmem : x - S.mult ∈ S := by
        rw [hxeq]; exact S.add_mem (Pleft_subset_S S a1 ha1) (Pleft_subset_S S a2 ha2)
      rcases hAp.2 with hlt | hnot
      · omega
      · exact hnot hmem
  have hnotP2 : a1 ∉ S.Plevel 2 ∧ a2 ∉ S.Plevel 2 ∧ a3 ∉ S.Plevel 2 := by
    constructor
    · intro h
      have hge := Plevel_two_ge h
      have h2 := Pleft_ge_mult S a2 ha2
      have h3 := Pleft_ge_mult S a3 ha3
      omega
    constructor
    · intro h
      have hge := Plevel_two_ge h
      have h1 := Pleft_ge_mult S a1 ha1
      have h3 := Pleft_ge_mult S a3 ha3
      omega
    · intro h
      have hge := Plevel_two_ge h
      have h1 := Pleft_ge_mult S a1 ha1
      have h2 := Pleft_ge_mult S a2 ha2
      omega
  have ha1X : a1 ∈ S.Xlevel 1 := hmemX1 a1 ha1 hnotm.1 hnotP2.1
  have ha2X : a2 ∈ S.Xlevel 1 := hmemX1 a2 ha2 hnotm.2.1 hnotP2.2.1
  have ha3X : a3 ∈ S.Xlevel 1 := hmemX1 a3 ha3 hnotm.2.2 hnotP2.2.2
  rw [show (3 : ℕ) = 2 + 1 by norm_num, mem_sumExact_succ]
  refine ⟨a1 + a2, ?_, a3, ha3X, hsum⟩
  rw [show (2 : ℕ) = 1 + 1 by norm_num, mem_sumExact_succ]
  exact ⟨a1, mem_sumExact_one.mpr ha1X, a2, ha2X, rfl⟩

lemma cumSurvivors_four_subset_sumExact_X1 {S : NS} (hq : S.q = 4)
    (hP3 : S.Plevel 3 = ∅) :
    cumSurvivors S S.Pleft 4 ⊆ sumExact (S.Xlevel 1) 4 := by
  intro x hx
  rw [cumSurvivors_four_eq_X4D_sdiff hq, Finset.mem_inter, Finset.mem_sdiff] at hx
  rcases hx with ⟨hxX4D, hx4A, hxnotLe3⟩
  rcases sumExact_four_rep hx4A with ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, hsum⟩
  have hxX4 := (mem_X4D).1 hxX4D
  have hAp := Xlevel_isApery hxX4.1
  have hxlt : x < 5 * S.mult - S.rho := apery_lt_five_mul_sub_rho hq hAp
  have hAexpr : ∀ a ∈ S.Pleft, a = S.mult ∨ a ∈ S.Xlevel 1 ∨ a ∈ S.Plevel 2 := by
    intro a ha
    rw [Pleft_eq_Plevel_one_union_Plevel_two hq hP3] at ha
    rcases Finset.mem_union.mp ha with h1 | h2
    · rw [Plevel_one_eq_insert_mult_Xlevel_one S hq] at h1
      rcases Finset.mem_insert.mp h1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h2)
  have hmemX1 : ∀ a ∈ S.Pleft, a ≠ S.mult → a ∉ S.Plevel 2 → a ∈ S.Xlevel 1 := by
    intro a ha hne hnp
    rcases hAexpr a ha with h | h | h
    · exact absurd h hne
    · exact h
    · exact absurd h hnp
  have hnotm : a1 ≠ S.mult ∧ a2 ≠ S.mult ∧ a3 ≠ S.mult ∧ a4 ≠ S.mult := by
    constructor
    · intro h; subst h
      have hxeq : x - S.mult = a2 + a3 + a4 := by omega
      have hmem : x - S.mult ∈ S := by
        rw [hxeq]
        exact S.add_mem (S.add_mem (Pleft_subset_S S a2 ha2) (Pleft_subset_S S a3 ha3))
          (Pleft_subset_S S a4 ha4)
      rcases hAp.2 with hlt | hnot
      · omega
      · exact hnot hmem
    constructor
    · intro h; subst h
      have hxeq : x - S.mult = a1 + a3 + a4 := by omega
      have hmem : x - S.mult ∈ S := by
        rw [hxeq]
        exact S.add_mem (S.add_mem (Pleft_subset_S S a1 ha1) (Pleft_subset_S S a3 ha3))
          (Pleft_subset_S S a4 ha4)
      rcases hAp.2 with hlt | hnot
      · omega
      · exact hnot hmem
    constructor
    · intro h; subst h
      have hxeq : x - S.mult = a1 + a2 + a4 := by omega
      have hmem : x - S.mult ∈ S := by
        rw [hxeq]
        exact S.add_mem (S.add_mem (Pleft_subset_S S a1 ha1) (Pleft_subset_S S a2 ha2))
          (Pleft_subset_S S a4 ha4)
      rcases hAp.2 with hlt | hnot
      · omega
      · exact hnot hmem
    · intro h; subst h
      have hxeq : x - S.mult = a1 + a2 + a3 := by omega
      have hmem : x - S.mult ∈ S := by
        rw [hxeq]
        exact S.add_mem (S.add_mem (Pleft_subset_S S a1 ha1) (Pleft_subset_S S a2 ha2))
          (Pleft_subset_S S a3 ha3)
      rcases hAp.2 with hlt | hnot
      · omega
      · exact hnot hmem
  have hnotP2 : a1 ∉ S.Plevel 2 ∧ a2 ∉ S.Plevel 2 ∧ a3 ∉ S.Plevel 2 ∧ a4 ∉ S.Plevel 2 := by
    constructor
    · intro h
      have hge := Plevel_two_ge h
      have h2 := Pleft_ge_mult S a2 ha2
      have h3 := Pleft_ge_mult S a3 ha3
      have h4 := Pleft_ge_mult S a4 ha4
      omega
    constructor
    · intro h
      have hge := Plevel_two_ge h
      have h1 := Pleft_ge_mult S a1 ha1
      have h3 := Pleft_ge_mult S a3 ha3
      have h4 := Pleft_ge_mult S a4 ha4
      omega
    constructor
    · intro h
      have hge := Plevel_two_ge h
      have h1 := Pleft_ge_mult S a1 ha1
      have h2 := Pleft_ge_mult S a2 ha2
      have h4 := Pleft_ge_mult S a4 ha4
      omega
    · intro h
      have hge := Plevel_two_ge h
      have h1 := Pleft_ge_mult S a1 ha1
      have h2 := Pleft_ge_mult S a2 ha2
      have h3 := Pleft_ge_mult S a3 ha3
      omega
  have ha1X : a1 ∈ S.Xlevel 1 := hmemX1 a1 ha1 hnotm.1 hnotP2.1
  have ha2X : a2 ∈ S.Xlevel 1 := hmemX1 a2 ha2 hnotm.2.1 hnotP2.2.1
  have ha3X : a3 ∈ S.Xlevel 1 := hmemX1 a3 ha3 hnotm.2.2.1 hnotP2.2.2.1
  have ha4X : a4 ∈ S.Xlevel 1 := hmemX1 a4 ha4 hnotm.2.2.2 hnotP2.2.2.2
  rw [show (4 : ℕ) = 3 + 1 by norm_num, mem_sumExact_succ]
  refine ⟨a1 + a2 + a3, ?_, a4, ha4X, hsum⟩
  rw [show (3 : ℕ) = 2 + 1 by norm_num, mem_sumExact_succ]
  refine ⟨a1 + a2, ?_, a3, ha3X, rfl⟩
  rw [show (2 : ℕ) = 1 + 1 by norm_num, mem_sumExact_succ]
  exact ⟨a1, mem_sumExact_one.mpr ha1X, a2, ha2X, rfl⟩

lemma cumSurvivors_subset_sumExact_X1 {S : NS} (hq : S.q = 4)
    (hP3 : S.Plevel 3 = ∅) :
    ∀ d, cumSurvivors S S.Pleft d ⊆ sumExact (S.Xlevel 1) d := by
  intro d
  match d with
  | 0 =>
      intro x hx
      rw [cumSurvivors_zero] at hx
      have hx0 : x = 0 := Finset.mem_singleton.mp hx
      subst hx0
      exact mem_sumExact_zero.mpr rfl
  | 1 =>
      intro x hx
      rw [cumSurvivors_one_eq_Xlevel_one_general hq hP3] at hx
      exact mem_sumExact_one.mpr hx
  | 2 =>
      intro x hx
      exact cumSurvivors_two_subset_sumExact_X1 hq hP3 hx
  | 3 =>
      intro x hx
      exact cumSurvivors_three_subset_sumExact_X1 hq hP3 hx
  | 4 =>
      intro x hx
      exact cumSurvivors_four_subset_sumExact_X1 hq hP3 hx
  | j + 5 =>
      intro x hx
      have hempty := cumSurvivors_ge_five_empty_general hq (Pleft_subset_S S)
        (Pleft_ge_mult S) (j := j + 5) (by omega)
      rw [hempty] at hx
      exact (Finset.notMem_empty x hx).elim

lemma goodH2_hsurj (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    ∀ d ν, ν ∈ goodH2 S d →
      ∃ a : MonD (S.Xlevel 1).card d,
        ValueBand.monValue (genSet (S.Xlevel 1)) a = ν := by
  intro d ν hν
  exact exists_monValue_genSet_of_mem_sumExact (S.Xlevel 1)
    (cumSurvivors_subset_sumExact_X1 hq hP3 d hν)

lemma goodH2_hclosed (S : NS) (hq : S.q = 4) :
    ∀ (d : ℕ) (a : MonD (S.Xlevel 1).card d) (i : Fin (S.Xlevel 1).card),
      ValueBand.monValue (genSet (S.Xlevel 1)) a +
          genSet (S.Xlevel 1) i ∈ goodH2 S (d + 1) →
        ValueBand.monValue (genSet (S.Xlevel 1)) a ∈ goodH2 S d := by
  classical
  intro d a i h
  rw [goodH2, mem_cumSurvivors] at h ⊢
  rcases h with ⟨hle, hnotbad⟩
  let X1 := S.Xlevel 1
  let ν := ValueBand.monValue (genSet X1) a
  let x := genSet X1 i
  have hxX1 : x ∈ S.Xlevel 1 := genSet_mem X1 i
  have hxP : x ∈ S.Pleft := Xlevel_one_subset_Pleft hq hxX1
  have hxS : x ∈ S := Pleft_subset_S S x hxP
  have hxge : S.mult ≤ x := Pleft_ge_mult S x hxP
  have hνX : ν ∈ sumExact X1 d := monValue_genSet_mem_sumExact X1 a
  have hνP : ν ∈ sumExact S.Pleft d :=
    sumExact_mono_subset (Xlevel_one_subset_Pleft hq) hνX
  have hνS : ν ∈ S := sumExact_subset_of_subset (Pleft_subset_S S) hνP
  refine ⟨sumExact_subset_sumLe hνP, ?_⟩
  intro hbad
  apply hnotbad
  rcases hbad with ⟨hd, hνLe⟩ | ⟨hm, hsub⟩ | ⟨hd, hνEx, hcut⟩
  · -- (a)
    left
    refine ⟨by omega, ?_⟩
    rw [mem_sumLe] at hνLe ⊢
    rcases hνLe with ⟨r, hr, hxr⟩
    refine ⟨r + 1, by omega, ?_⟩
    have hx1 : x ∈ sumExact S.Pleft 1 := mem_sumExact_one.mpr hxP
    have := sumExact_add_mem hxr hx1
    simpa [Nat.add_comm, ν, x] using this
  · -- (b)
    right; left
    refine ⟨by omega, ?_⟩
    have heq : ValueBand.monValue (genSet (S.Xlevel 1)) a + genSet (S.Xlevel 1) i - S.mult =
        (ValueBand.monValue (genSet (S.Xlevel 1)) a - S.mult) + genSet (S.Xlevel 1) i := by
      have hm' : S.mult ≤ ValueBand.monValue (genSet (S.Xlevel 1)) a := by simpa [X1, ν] using hm
      omega
    rw [heq]
    have hsub' : ValueBand.monValue (genSet (S.Xlevel 1)) a - S.mult ∈ S := by
      simpa [X1, ν] using hsub
    exact S.add_mem hsub' hxS
  · -- (c)
    right; right
    refine ⟨by omega, ?_, ?_⟩
    · have hx1 : x ∈ sumExact S.Pleft 1 := mem_sumExact_one.mpr hxP
      have := sumExact_add_mem hνEx hx1
      simpa [X1, ν, x, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
    · have hd' : 1 ≤ d := hd
      have hcalc : (d + 1) * S.mult + (S.mult - S.rho) =
          (d * S.mult + (S.mult - S.rho)) + S.mult := by ring
      have hcut' : d * S.mult + (S.mult - S.rho) ≤
          ValueBand.monValue (genSet X1) a := by simpa [ν] using hcut
      have hxge' : S.mult ≤ genSet X1 i := by simpa [x] using hxge
      have hsum'' : d * S.mult + (S.mult - S.rho) + S.mult ≤
          ValueBand.monValue (genSet X1) a + genSet X1 i := by omega
      have hsum' : S.mult + (d * S.mult + (S.mult - S.rho)) ≤
          genSet (S.Xlevel 1) i + ValueBand.monValue (genSet (S.Xlevel 1)) a := by
        simpa [X1, ν, x, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsum''
      have hcalc2 : (d + 1) * S.mult + (S.mult - S.rho) =
          S.mult + (d * S.mult + (S.mult - S.rho)) := by ring
      rw [hcalc2]
      simpa [Nat.add_comm] using hsum' 

/-! ### The three unconditional low-degree bands -/

lemma card_erase_mult_Pleft {S : NS} (hq : S.q = 4) :
    ((S.Pleft).erase S.mult).card + 1 = S.Pleft.card := by
  have hm := mult_mem_Pleft hq
  have hcard := Finset.card_erase_of_mem (s := S.Pleft) (a := S.mult) hm
  have hpos : 0 < S.Pleft.card := by
    have : S.Pleft.Nonempty := ⟨S.mult, hm⟩
    exact this.card_pos
  omega

lemma card_Xlevel_one_eq_p_one_sub_one (S : NS) (hq : S.q = 4) :
    (S.Xlevel 1).card = S.p 1 - 1 := by
  have h := card_Plevel_one S hq
  omega

theorem central_bands_unconditional (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅) :
    (2 * (aC S + uC S + b2C S) ≤ S.Pleft.card * (S.Pleft.card - 1)) ∧
    (3 * (vC S + wC S) ≤ (S.Pleft.card + 1) * (aC S + uC S)) ∧
    (3 * rC S ≤ (S.p 1 + 1) * aC S) ∧
    (4 * b4C S ≤ (S.p 1 + 2) * rC S) := by
  let B := (S.Pleft).erase S.mult
  have hBcard : B.card + 1 = S.Pleft.card := by
    simpa [B] using card_erase_mult_Pleft hq
  have hX1card := card_Xlevel_one_eq_p_one_sub_one S hq
  have hp1pos : 1 ≤ S.p 1 := by
    have := card_Plevel_one S hq
    omega
  have hn1 : 1 ≤ S.Pleft.card := by
    have := card_Pleft_eq_p_one_add_p_two hq hP3
    omega
  have hband1 := ValueBand.band_of_good_values (K := ℚ) (genSet B) (goodH1 S)
    (goodH1_hsurj S) (goodH1_hclosed S) (d := 2) (by norm_num)
  have hband2 := ValueBand.band_of_good_values (K := ℚ) (genSet B) (goodH1' S)
    (goodH1'_hsurj S) (goodH1'_hclosed S) (d := 3) (by norm_num)
  have hband3 := ValueBand.band_of_good_values (K := ℚ) (genSet (S.Xlevel 1))
    (goodH2 S) (goodH2_hsurj S hq hP3) (goodH2_hclosed S hq) (d := 3) (by norm_num)
  have hband4 := ValueBand.band_of_good_values (K := ℚ) (genSet (S.Xlevel 1))
    (goodH2 S) (goodH2_hsurj S hq hP3) (goodH2_hclosed S hq) (d := 4) (by norm_num)
  have hB1 : (goodH1 S 1).card = S.Pleft.card - 1 := by
    rw [goodH1_card]; exact H1Card_one_eq S hq hP3
  have hB2 : (goodH1 S 2).card = aC S + uC S + b2C S := by
    rw [goodH1_card]; exact H1Card_two_eq S hq
  have hB1' : (goodH1' S 1).card = S.Pleft.card - 1 := by
    rw [goodH1'_card]; exact H1'Card_one_eq S hq hP3
  have hB2' : (goodH1' S 2).card = aC S + uC S := by
    rw [goodH1'_card]; exact H1'Card_two_eq S hq
  have hB3' : (goodH1' S 3).card = vC S + wC S := by
    rw [goodH1'_card]; exact H1'Card_three_eq S hq
  have hC2 : (goodH2 S 2).card = aC S := by
    rw [goodH2_card]; exact H2Card_two_eq S hq hP3
  have hC3 : (goodH2 S 3).card = rC S := by
    rw [goodH2_card]; exact H2Card_three_eq S hq hP3
  have hC4 : (goodH2 S 4).card = b4C S := by
    rw [goodH2_card]; exact H2Card_four_eq S hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- d=2 for H1
    rw [hB2, hB1] at hband1
    have hBcard2 : B.card = S.Pleft.card - 1 := by omega
    rw [hBcard2] at hband1
    have hsub : S.Pleft.card - 1 + 2 - 1 = S.Pleft.card := by omega
    rw [hsub] at hband1
    simpa [Nat.mul_comm] using hband1
  · -- d=3 for H1'
    rw [hB3', hB2'] at hband2
    have hsub : B.card + 3 - 1 = S.Pleft.card + 1 := by omega
    rw [hsub] at hband2
    exact hband2
  · -- d=3 for H2
    rw [hC3, hC2] at hband3
    have hsub : (S.Xlevel 1).card + 3 - 1 = S.p 1 + 1 := by omega
    rw [hsub] at hband3
    exact hband3
  · -- d=4 for H2
    rw [hC4, hC3] at hband4
    have hsub : (S.Xlevel 1).card + 4 - 1 = S.p 1 + 2 := by omega
    rw [hsub] at hband4
    exact hband4

/-- The three Hilbert bounds (7.4)–(7.6), now unconditional on `q = 4` and
`p₃ = 0`. -/
theorem central_hilbert_bounds_unconditional (S : NS) (hq : S.q = 4)
    (hP3 : S.Plevel 3 = ∅) (hp1 : 2 ≤ S.p 1) :
    (aC S + uC S + b2C S ≤ Nat.choose S.Pleft.card 2) ∧
    (3 * (vC S + wC S) ≤ (S.Pleft.card + 1) * (aC S + uC S)) ∧
    (4 * b4C S ≤ S.p 1 * (aC S + rC S)) := by
  have hb := central_bands_unconditional S hq hP3
  rcases hb with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, h2, ?_⟩
  · have hn1 : 1 ≤ S.Pleft.card := by
      have := card_Pleft_eq_p_one_add_p_two hq hP3
      omega
    have hchoose : Nat.choose S.Pleft.card 2 =
        S.Pleft.card * (S.Pleft.card - 1) / 2 := Nat.choose_two_right _
    rw [hchoose, Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    simpa [Nat.mul_comm] using h1
  · exact Section5.four_mul_degree_four_le_of_bands
      (k := S.p 1) (a := aC S) (b := rC S) (c := b4C S) hp1 h3 h4

set_option maxHeartbeats 1000000 in
/-- Central case, low-`ρ` regime `2ρ ≤ m`: `W₀(S) + C(n,3) ≥ 0`. -/
theorem central_low_rho_nonneg_unconditional
    (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅)
    (hp1 : 2 ≤ S.p 1) (hp2 : 1 ≤ S.p 2)
    (h2rho : 2 * S.rho ≤ S.mult)
    :
    0 ≤ (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by
  classical
  have hbounds := central_hilbert_bounds_unconditional S hq hP3 hp1
  rcases hbounds with ⟨h74n, h75n, h76n⟩
  have hncard := card_Pleft_eq_p_one_add_p_two hq hP3
  have hn1nat : 1 ≤ S.Pleft.card := by omega
  let p1 : ℚ := (S.p 1 : ℚ)
  let p2 : ℚ := (S.p 2 : ℚ)
  let a : ℚ := (aC S : ℚ)
  let u : ℚ := (uC S : ℚ)
  let r : ℚ := (rC S : ℚ)
  let b2 : ℚ := (b2C S : ℚ)
  let b3 : ℚ := (b3C S : ℚ)
  let b4 : ℚ := (b4C S : ℚ)
  let ov : ℚ := (ov3C S : ℚ)
  let o : ℚ := (oC S : ℚ)
  let rho : ℚ := (S.rho : ℚ)
  have hnq : p1 + p2 = (S.Pleft.card : ℚ) := by
    simp [p1, p2]
    exact_mod_cast hncard.symm
  have h3eqQ : (vC S : ℚ) + (wC S : ℚ) = r + b3 + ov + o := by
    have := congrArg (fun n : ℕ => (n : ℚ)) (h3_eq_components S)
    push_cast at this
    simpa [r, b3, ov, o] using this
  have h74 : a + u + b2 ≤ (p1 + p2) * ((p1 + p2) - 1) / 2 := by
    have hq' : ((aC S + uC S + b2C S : ℕ) : ℚ) ≤
        ((Nat.choose S.Pleft.card 2 : ℕ) : ℚ) := by exact_mod_cast h74n
    push_cast at hq'
    rw [natCast_choose_two_Q S.Pleft.card hn1nat] at hq'
    rw [hnq]
    simpa [a, u, b2] using hq'
  have h75 : 3 * (r + b3 + ov + o) ≤ ((p1 + p2) + 1) * (a + u) := by
    have hq' : ((3 * (vC S + wC S) : ℕ) : ℚ) ≤
        (((S.Pleft.card + 1) * (aC S + uC S) : ℕ) : ℚ) := by exact_mod_cast h75n
    push_cast at hq'
    rw [← hnq] at hq'
    rw [h3eqQ] at hq'
    simpa [a, u] using hq'
  have h76 : 4 * b4 ≤ p1 * (a + r) := by
    have hq' : ((4 * b4C S : ℕ) : ℚ) ≤ ((S.p 1 * (aC S + rC S) : ℕ) : ℚ) := by
      exact_mod_cast h76n
    push_cast at hq'
    simpa [a, r, b4, p1] using hq'
  have hC : r + b3 + ov + o ≤ Mr (p1 + p2) -
      (K3r p2 + K2r p1 p2 - min rho (K2r p1 p2)) := by
    let Mnat := Nat.choose (S.Pleft.card + 1) 3
    let K3nat := Nat.choose (S.p 2 + 2) 3
    let K2nat := (S.p 1 - 1) * Nat.choose (S.p 2 + 1) 2
    have hZ := low_rho_h3_bound S hq hP3 h2rho
    have hZ' : ((vC S + wC S : ℕ) : ℤ) ≤
        (Mnat : ℤ) - ((K3nat : ℤ) + (K2nat : ℤ) -
          min (S.rho : ℤ) (K2nat : ℤ)) := by
      simpa [Mnat, K3nat, K2nat] using hZ
    have hZq0 : (((vC S + wC S : ℕ) : ℤ) : ℚ) ≤
        (((Mnat : ℤ) - ((K3nat : ℤ) + (K2nat : ℤ) -
          min (S.rho : ℤ) (K2nat : ℤ))) : ℚ) := by
      exact_mod_cast hZ'
    push_cast at hZq0
    have hM := Mnat_cast_Q S.Pleft.card hn1nat
    have hK3 := K3nat_cast_Q (S.p 2)
    have hK2 := K2nat_cast_Q (S.p 1) (S.p 2) hp1
    simp only [Mnat, K3nat, K2nat] at hZq0
    rw [hM, hK3, hK2] at hZq0
    rw [h3eqQ] at hZq0
    rw [← hnq] at hZq0
    simpa [p1, p2, rho, Mr, K3r, K2r, r, b3, ov, o] using hZq0
  have harith := low_rho_intermediate_arith p1 p2 a u r b2 b3 b4 ov o rho
    (by simpa [p1] using (by exact_mod_cast hp1 : (2 : ℚ) ≤ (S.p 1 : ℚ)))
    (by simpa [p2] using (by exact_mod_cast hp2 : (1 : ℚ) ≤ (S.p 2 : ℚ)))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by simpa [p1, p2, a, u, b2] using h74)
    (by simpa [p1, p2, r, b3, ov, o, a, u] using h75)
    (by simpa [p1, p2, a, r, b4] using h76)
    (by simpa [p1, p2, r, b3, ov, o, rho] using hC)
  have hWid := Wslack_eq_rho_add_directG S hq hP3 hp1 hp2
  have hWge : K2r p1 p2 + lamr (p1 + p2) * K3r p2 - (p1 + p2) * p2 ≤
      (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by
    have hρ : (S.rho : ℚ) = rho := rfl
    rw [hWid]
    rw [← hρ] at harith
    exact harith
  -- integrality bridge
  have hconv : ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) =
      (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by push_cast; ring
  have hWint : 0 ≤ (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by
    by_cases h2one : S.p 2 = 1
    · have hb := boundary_p2_one_R (S.p 1) hp1
      have hb' : -1 < K2r p1 p2 + lamr (p1 + p2) * K3r p2 - (p1 + p2) * p2 := by
        have : p2 = 1 := by simp [p2, h2one]
        rw [this]
        have hp1' : p1 + 1 = (S.p 1 : ℚ) + 1 := rfl
        simpa [p1, p2] using hb
      have hbound : -1 < (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by linarith
      by_contra hneg
      have hzneg : S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) < 0 := by
        by_contra hz
        have hz0 : 0 ≤ S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) := by omega
        have : (0 : ℚ) ≤ ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) := by
          exact_mod_cast hz0
        rw [hconv] at this
        linarith
      have hle : S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) ≤ -1 := by omega
      have hleq : ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) ≤ -1 := by
        exact_mod_cast hle
      rw [hconv] at hleq
      linarith
    · have h2ge : 2 ≤ S.p 2 := by omega
      by_cases h2eq2 : S.p 2 = 2
      · by_cases h1eq2 : S.p 1 = 2
        · have hb := boundary_p2_two_p1_two_R
          have hb' : 0 ≤ K2r p1 p2 + lamr (p1 + p2) * K3r p2 - (p1 + p2) * p2 := by
            have hp1e : p1 = 2 := by simp [p1, h1eq2]
            have hp2e : p2 = 2 := by simp [p2, h2eq2]
            rw [hp1e, hp2e]
            exact hb
          linarith
        · have h1ge3 : 3 ≤ S.p 1 := by omega
          have hb := boundary_p2_two_p1_ge_three_R (S.p 1) h1ge3
          have hb' : 0 ≤ K2r p1 p2 + lamr (p1 + p2) * K3r p2 - (p1 + p2) * p2 := by
            have hp2e : p2 = 2 := by simp [p2, h2eq2]
            rw [hp2e]
            simpa [p1, p2] using hb
          linarith
      · have h2ge3 : 3 ≤ S.p 2 := by omega
        have hb := boundary_p2_ge_three_R (S.p 1) (S.p 2) hp1 h2ge3
        have hb' : 0 ≤ K2r p1 p2 + lamr (p1 + p2) * K3r p2 - (p1 + p2) * p2 := by
          simpa [p1, p2] using hb
        linarith
  exact hWint

/-- Central case, high-`ρ` regime `m < 2ρ`: `W₀(S) + C(n,3) > 0`. -/
theorem central_high_rho_pos_unconditional
    (S : NS) (hq : S.q = 4) (hP3 : S.Plevel 3 = ∅)
    (hp1 : 2 ≤ S.p 1) (hp2 : 1 ≤ S.p 2)
    (h2rho : S.mult < 2 * S.rho)
    :
    0 < (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by
  classical
  have hbounds := central_hilbert_bounds_unconditional S hq hP3 hp1
  rcases hbounds with ⟨h74n, h75n, h76n⟩
  have hncard := card_Pleft_eq_p_one_add_p_two hq hP3
  have hn1nat : 1 ≤ S.Pleft.card := by omega
  let p1 : ℚ := (S.p 1 : ℚ)
  let p2 : ℚ := (S.p 2 : ℚ)
  let a : ℚ := (aC S : ℚ)
  let u : ℚ := (uC S : ℚ)
  let r : ℚ := (rC S : ℚ)
  let b2 : ℚ := (b2C S : ℚ)
  let b3 : ℚ := (b3C S : ℚ)
  let b4 : ℚ := (b4C S : ℚ)
  let ov : ℚ := (ov3C S : ℚ)
  let o : ℚ := (oC S : ℚ)
  let p4 : ℚ := (S.p 4 : ℚ)
  have hnq : p1 + p2 = (S.Pleft.card : ℚ) := by
    simp [p1, p2]
    exact_mod_cast hncard.symm
  have h3eqQ : (vC S : ℚ) + (wC S : ℚ) = r + b3 + ov + o := by
    have := congrArg (fun n : ℕ => (n : ℚ)) (h3_eq_components S)
    push_cast at this
    simpa [r, b3, ov, o] using this
  have h74 : a + u + b2 ≤ (p1 + p2) * ((p1 + p2) - 1) / 2 := by
    have hq' : ((aC S + uC S + b2C S : ℕ) : ℚ) ≤
        ((Nat.choose S.Pleft.card 2 : ℕ) : ℚ) := by exact_mod_cast h74n
    push_cast at hq'
    rw [natCast_choose_two_Q S.Pleft.card hn1nat] at hq'
    rw [hnq]
    simpa [a, u, b2] using hq'
  have h75 : 3 * (r + b3 + ov + o) ≤ ((p1 + p2) + 1) * (a + u) := by
    have hq' : ((3 * (vC S + wC S) : ℕ) : ℚ) ≤
        (((S.Pleft.card + 1) * (aC S + uC S) : ℕ) : ℚ) := by exact_mod_cast h75n
    push_cast at hq'
    rw [← hnq] at hq'
    rw [h3eqQ] at hq'
    simpa [a, u] using hq'
  have h76 : 4 * b4 ≤ p1 * (a + r) := by
    have hq' : ((4 * b4C S : ℕ) : ℚ) ≤ ((S.p 1 * (aC S + rC S) : ℕ) : ℚ) := by
      exact_mod_cast h76n
    push_cast at hq'
    simpa [a, r, b4, p1] using hq'
  have hmQ : (S.mult : ℚ) = (p1 + p2) + (a + u) + r + (b2 + b3 + b4) + p4 := by
    have hm := mult_eq_central_apery_count S hq hP3
    have hmq : (S.mult : ℚ) = (S.Pleft.card : ℚ) + ((aC S : ℚ) + (uC S : ℚ)) +
        (rC S : ℚ) + ((b2C S : ℚ) + (b3C S : ℚ) + (b4C S : ℚ)) + (S.p 4 : ℚ) := by
      exact_mod_cast hm
    rw [← hnq] at hmq
    simpa [a, u, r, b2, b3, b4, p4] using hmq
  have hHpos := high_rho_H_pos p1 p2 a u r b2 b3 b4 ov o p4 (S.mult : ℚ)
    (by simpa [p1] using (by exact_mod_cast hp1 : (2 : ℚ) ≤ (S.p 1 : ℚ)))
    (by simpa [p2] using (by exact_mod_cast hp2 : (1 : ℚ) ≤ (S.p 2 : ℚ)))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by simpa [p1, p2, a, u, r, b2, b3, b4, p4] using hmQ)
    (by simpa [p1, p2, a, u, b2] using h74)
    (by simpa [p1, p2, r, b3, ov, o, a, u] using h75)
    (by simpa [p1, p2, a, r, b4] using h76)
  have hWid := Wslack_eq_rho_add_directG S hq hP3 hp1 hp2
  have hm2rho : (S.mult : ℚ) < 2 * (S.rho : ℚ) := by exact_mod_cast h2rho
  have h2W : (S.mult : ℚ) + 2 * directG p1 p2 0 a u r b2 b3 b4 <
      2 * ((S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ)) := by
    have hW' : (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) =
        (S.rho : ℚ) + directG p1 p2 0 a u r b2 b3 b4 := by
      simpa [p1, p2, a, u, r, b2, b3, b4] using hWid
    nlinarith [hW', hm2rho]
  linarith


set_option maxHeartbeats 1000000 in
/-- **Central branch, unconditional**: for `q = 4`, `p₃ = 0`, `p₁ ≥ 2`,
`p₂ ≥ 1`, one has `W₀(S) + C(|Pleft|,3) ≥ 0`. -/
theorem central_case_W0_bound_unconditional
    (S : NS) (hq : S.q = 4) (hp3 : S.p 3 = 0)
    (hp1 : 2 ≤ S.p 1) (hp2 : 1 ≤ S.p 2) :
    (0 : ℤ) ≤ S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) := by
  have hP3 : S.Plevel 3 = ∅ := Plevel_three_empty_of_p_three_zero hp3
  by_cases h2rho : 2 * S.rho ≤ S.mult
  · have hlow := central_low_rho_nonneg_unconditional S hq hP3 hp1 hp2 h2rho
    have hconv : ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) =
        (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by push_cast; ring
    have hq' : (0 : ℚ) ≤ ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) := by
      rw [hconv]; exact hlow
    exact_mod_cast hq'
  · have hgt : S.mult < 2 * S.rho := by omega
    have hhigh := central_high_rho_pos_unconditional S hq hP3 hp1 hp2 hgt
    have hconv : ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) =
        (S.W0 : ℚ) + (Nat.choose S.Pleft.card 3 : ℚ) := by push_cast; ring
    have hq' : (0 : ℚ) ≤ ((S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) : ℤ) : ℚ) := by
      rw [hconv]; linarith
    exact_mod_cast hq'

/-- Literal `W₀ ≥ -C(n,3)` unconditional central branch. -/
theorem central_case_bound_unconditional
    (S : NS) (hq : S.q = 4) (hp3 : S.p 3 = 0)
    (hp1 : 2 ≤ S.p 1) (hp2 : 1 ≤ S.p 2) :
    (S.Pleft.card : ℤ) * (S.L.card : ℤ) - 4 * (S.dq : ℤ) + (S.rho : ℤ) ≥
      -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) := by
  have h := central_case_W0_bound_unconditional S hq hp3 hp1 hp2
  unfold NS.W0 at h
  rw [hq] at h
  norm_num at h
  linarith

#print axioms NumericalSemigroup.GeneralQ4Central.central_case_W0_bound_unconditional
#print axioms NumericalSemigroup.GeneralQ4Central.central_case_bound_unconditional
#print axioms NumericalSemigroup.GeneralQ4Central.central_bands_unconditional
#print axioms NumericalSemigroup.GeneralQ4Central.central_hilbert_bounds_unconditional
#print axioms NumericalSemigroup.GeneralQ4Central.central_low_rho_nonneg_unconditional
#print axioms NumericalSemigroup.GeneralQ4Central.central_high_rho_pos_unconditional

end GeneralQ4Central
end NumericalSemigroup
