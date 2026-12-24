import NumericalSemigroup.Depth5Assembly
import NumericalSemigroup.Depth5Phi

/-!
# Depth-five `p_4` elimination
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Depth5GeneralP1Ge2
open Section5

noncomputable section

variable {S : NS}

/-- The left generators of levels `1,2,3`. -/
noncomputable def A123 (S : NS) : Finset ℕ :=
  S.Plevel 1 ∪ S.Plevel 2 ∪ S.Plevel 3

lemma A123_subset_S : ∀ a ∈ A123 S, a ∈ S := by
  intro a ha
  simp only [A123, Finset.mem_union] at ha
  rcases ha with (ha | ha) | ha
  · exact ((S.mem_Plevel).1 ha).1
  · exact ((S.mem_Plevel).1 ha).1
  · exact ((S.mem_Plevel).1 ha).1

lemma A123_pos : ∀ a ∈ A123 S, 0 < a := by
  intro a ha
  simp only [A123, Finset.mem_union] at ha
  rcases ha with (ha | ha) | ha
  · exact ((S.mem_primitives).1 (((S.mem_Plevel).1 ha).2.2)).2.1
  · exact ((S.mem_primitives).1 (((S.mem_Plevel).1 ha).2.2)).2.1
  · exact ((S.mem_primitives).1 (((S.mem_Plevel).1 ha).2.2)).2.1

/-- Sums of lists of elements of `A123`, or integers at least the conductor. -/
def Uset (S : NS) : Set ℕ :=
  {n | S.conductor ≤ n ∨
    ∃ l : List ℕ, (∀ a ∈ l, a ∈ A123 S) ∧ l.sum = n}

lemma list_sum_mem_S {l : List ℕ} (hl : ∀ a ∈ l, a ∈ A123 S) : l.sum ∈ S := by
  induction l with
  | nil =>
      change (0 : ℕ) ∈ S.carrier
      exact S.zero_mem
  | cons a l ih =>
      have ha : a ∈ S := A123_subset_S a (hl a (by simp))
      have hl' : ∀ b ∈ l, b ∈ A123 S := fun b hb => hl b (by simp [hb])
      rw [List.sum_cons]
      exact S.add_mem ha (ih hl')

lemma Uset_subset_S {n : ℕ} (hn : n ∈ Uset S) : n ∈ S := by
  rcases hn with hc | ⟨l, hl, rfl⟩
  · exact S.mem_of_conductor_le hc
  · exact list_sum_mem_S hl

lemma Uset_zero : 0 ∈ Uset S := by
  right
  exact ⟨[], by simp, by simp⟩

lemma Uset_add {a b : ℕ} (ha : a ∈ Uset S) (hb : b ∈ Uset S) : a + b ∈ Uset S := by
  rcases ha with ha | ⟨l1, hl1, rfl⟩
  · left; omega
  · rcases hb with hb | ⟨l2, hl2, rfl⟩
    · left; omega
    · right
      refine ⟨l1 ++ l2, ?_, by simp⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hl1 x hx
      · exact hl2 x hx

lemma conductor_pos_of_q5 (hq : S.q = 5) : 0 < S.conductor := S.conductor_pos

lemma Uset_frob_not_mem_lt (hq : S.q = 5) : ¬ ((S.conductor - 1) ∈ Uset S) := by
  intro h
  have hcpos : 0 < S.conductor := S.conductor_pos
  have hlt : S.conductor - 1 < S.conductor := by omega
  have hS := Uset_subset_S h
  have heq : S.conductor - 1 = S.frob := by
    unfold NS.conductor; omega
  rw [heq] at hS
  exact S.frob_not_mem hS

/-- The semigroup obtained by deleting the level-4 primitives. -/
noncomputable def p4delete (S : NS) (hq : S.q = 5) : NS where
  carrier := Uset S
  zero_mem := Uset_zero
  add_mem := fun ha hb => Uset_add ha hb
  finite_compl := by
    have hsub : {n : ℕ | n ∉ Uset S} ⊆ Set.Iio S.conductor := by
      intro n hn
      simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hn ⊢
      by_contra hge
      exact hn (Or.inl (Nat.le_of_not_lt hge))
    exact (Set.finite_Iio S.conductor).subset hsub
  exists_gap := ⟨S.conductor - 1, Uset_frob_not_mem_lt (S := S) hq⟩

lemma p4delete_conductor (hq : S.q = 5) :
    (p4delete S hq).conductor = S.conductor := by
  have h1 : (p4delete S hq).frob < S.conductor := by
    by_contra hge
    have hmemU : (p4delete S hq).frob ∈ p4delete S hq := by
      change (p4delete S hq).frob ∈ Uset S
      exact Or.inl (Nat.le_of_not_lt hge)
    exact (p4delete S hq).frob_not_mem hmemU
  have h2 : S.conductor ≤ (p4delete S hq).conductor := by
    have hgap : S.frob ∉ p4delete S hq := by
      change S.frob ∉ Uset S
      have h := Uset_frob_not_mem_lt (S := S) hq
      simpa [NS.conductor] using h
    have hle := (p4delete S hq).le_frob hgap
    unfold NS.conductor
    omega
  unfold NS.conductor at h1 h2 ⊢
  omega

lemma p4delete_mult (hq : S.q = 5) :
    (p4delete S hq).mult = S.mult := by
  have hmU : S.mult ∈ p4delete S hq := by
    change S.mult ∈ Uset S
    right
    refine ⟨[S.mult], ?_, by simp⟩
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    simp only [A123, Finset.mem_union]
    exact Or.inl (Or.inl (mult_mem_Plevel_one (S := S)))
  have hmS : (p4delete S hq).mult ∈ S := Uset_subset_S (p4delete S hq).mult_mem
  have hmP : 0 < (p4delete S hq).mult := (p4delete S hq).mult_pos
  exact le_antisymm ((p4delete S hq).mult_le hmU S.mult_pos) (S.mult_le hmS hmP)

lemma p4delete_q (hq : S.q = 5) : (p4delete S hq).q = S.q := by
  unfold NS.q
  rw [p4delete_conductor hq, p4delete_mult hq]

lemma p4delete_rho (hq : S.q = 5) : (p4delete S hq).rho = S.rho := by
  unfold NS.rho
  rw [p4delete_q hq, p4delete_mult hq, p4delete_conductor hq]

lemma p4delete_inLevel (hq : S.q = 5) (j x : ℕ) :
    (p4delete S hq).inLevel j x ↔ S.inLevel j x := by
  unfold NS.inLevel
  rw [p4delete_mult hq, p4delete_rho hq]

lemma A123_lt_conductor (hq : S.q = 5) {x : ℕ} (hx : x ∈ A123 S) :
    x < S.conductor := by
  simp only [A123, Finset.mem_union] at hx
  rcases hx with (h | h) | h
  · exact Plevel_lt_conductor hq (by norm_num) (by norm_num) h
  · exact Plevel_lt_conductor hq (by norm_num) (by norm_num) h
  · exact Plevel_lt_conductor hq (by norm_num) (by norm_num) h

lemma list_sum_nonneg (l : List ℕ) (hl : ∀ z ∈ l, z ∈ A123 S) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
      have hb := A123_pos b (hl b (by simp))
      have hl' : ∀ z ∈ l, z ∈ A123 S := fun z hz => hl z (by simp [hz])
      rw [List.sum_cons]
      have := ih hl'
      omega

lemma list_sum_pos_cons (a : ℕ) (l : List ℕ) (hl : ∀ z ∈ a :: l, z ∈ A123 S) :
    0 < (a :: l).sum := by
  have ha := A123_pos a (hl a (by simp))
  have hrest : 0 ≤ l.sum :=
    list_sum_nonneg l (fun z hz => hl z (by simp [hz]))
  rw [List.sum_cons]
  omega

lemma p4delete_primitives_lt_conductor (hq : S.q = 5) {x : ℕ}
    (hxc : x < S.conductor) :
    x ∈ (p4delete S hq).primitives ↔ x ∈ A123 S := by
  constructor
  · intro hx
    rw [NS.mem_primitives] at hx
    have hxU : x ∈ Uset S := hx.1
    rcases hxU with hge | ⟨l, hl, hsum⟩
    · omega
    · cases l with
      | nil =>
          have hx0 : x = 0 := hsum.symm
          subst hx0
          exact absurd hx.2.1 (lt_irrefl 0)
      | cons a l' =>
          have hxeq : x = a + l'.sum := by
            rw [← hsum]; simp [List.sum_cons]
          cases l' with
          | nil =>
              have hxa : x = a := by simpa using hxeq
              rw [hxa]
              exact hl a (by simp)
          | cons b l'' =>
              have haU : a ∈ p4delete S hq := by
                change a ∈ Uset S
                right
                refine ⟨[a], ?_, rfl⟩
                intro y hy
                have hy' : y = a := by simpa using hy
                rw [hy']
                exact hl a (by simp)
              have hrestU : (b :: l'').sum ∈ p4delete S hq := by
                change (b :: l'').sum ∈ Uset S
                right; exact ⟨b :: l'', fun z hz => hl z (by simp [hz]), rfl⟩
              have hapos := A123_pos a (hl a (by simp))
              have hrestpos : 0 < (b :: l'').sum :=
                list_sum_pos_cons b l'' (fun z hz => hl z (by simp [hz]))
              have hdecomp : x = a + (b :: l'').sum := by simpa using hxeq
              exact absurd hdecomp (hx.2.2 a ((b :: l'').sum) haU hrestU hapos hrestpos)
  · intro hx
    rw [NS.mem_primitives]
    refine ⟨?_, A123_pos x hx, ?_⟩
    · change x ∈ Uset S
      right
      refine ⟨[x], ?_, by simp⟩
      intro z hz
      rcases List.mem_singleton.mp hz with rfl
      exact hx
    · intro y z hy hz hypos hzpos heq
      have hyS : y ∈ S := Uset_subset_S hy
      have hzS : z ∈ S := Uset_subset_S hz
      have hxS : x ∈ S := A123_subset_S x hx
      have hxprim : S.IsPrimitive x := by
        simp only [A123, Finset.mem_union] at hx
        rcases hx with (h | h) | h
        · exact (S.mem_primitives).1 (((S.mem_Plevel).1 h).2.2)
        · exact (S.mem_primitives).1 (((S.mem_Plevel).1 h).2.2)
        · exact (S.mem_primitives).1 (((S.mem_Plevel).1 h).2.2)
      exact hxprim.2.2 y z hyS hzS hypos hzpos heq

lemma p4delete_Pleft (hq : S.q = 5) :
    (p4delete S hq).Pleft = A123 S := by
  ext x
  rw [NS.mem_Pleft, p4delete_conductor hq]
  constructor
  · rintro ⟨hx, hxc⟩
    exact (p4delete_primitives_lt_conductor hq hxc).mp hx
  · intro hx
    exact ⟨(p4delete_primitives_lt_conductor hq (A123_lt_conductor hq hx)).mpr hx,
      A123_lt_conductor hq hx⟩

lemma Plevel_lt_conductor_self (hq : S.q = 5) {j x : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4)
    (hx : x ∈ S.Plevel j) : x < S.conductor :=
  Plevel_lt_conductor hq hj1 hj4 hx

lemma p4delete_Plevel_eq (hq : S.q = 5) {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    (p4delete S hq).Plevel j = S.Plevel j := by
  ext x
  rw [NS.mem_Plevel, NS.mem_Plevel]
  constructor
  · rintro ⟨hxU, hxlev, hxprim⟩
    have hxlevS : S.inLevel j x := (p4delete_inLevel hq j x).mp hxlev
    have hxS : x ∈ S := Uset_subset_S hxU
    have hxc : x < S.conductor := by
      have hup := hxlevS.2
      have hc := S.conductor_eq_q_mul_sub_rho
      rw [hc, hq]
      have hmul : (j + 1) * S.mult ≤ 5 * S.mult :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hx123 : x ∈ A123 S := (p4delete_primitives_lt_conductor hq hxc).mp hxprim
    have hxprimS : x ∈ S.primitives := by
      simp only [A123, Finset.mem_union] at hx123
      rcases hx123 with (h | h) | h
      · exact ((S.mem_Plevel).1 h).2.2
      · exact ((S.mem_Plevel).1 h).2.2
      · exact ((S.mem_Plevel).1 h).2.2
    refine ⟨hxS, hxlevS, hxprimS⟩
  · rintro ⟨hxS, hxlevS, hxprimS⟩
    have hxPmem : x ∈ S.Plevel j := (NS.mem_Plevel).2 ⟨hxS, hxlevS, hxprimS⟩
    have hxc : x < S.conductor := Plevel_lt_conductor_self hq hj1 (by omega) hxPmem
    have hx123 : x ∈ A123 S := by
      have hxP : x ∈ S.Plevel j := hxPmem
      simp only [A123, Finset.mem_union]
      have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj with rfl | rfl | rfl
      · exact Or.inl (Or.inl hxP)
      · exact Or.inl (Or.inr hxP)
      · exact Or.inr hxP
    have hxU : x ∈ p4delete S hq := by
      change x ∈ Uset S
      right
      refine ⟨[x], ?_, by simp⟩
      intro y hy
      have hy' : y = x := by simpa using hy
      rw [hy']
      exact hx123
    have hxprimU : x ∈ (p4delete S hq).primitives :=
      (p4delete_primitives_lt_conductor hq hxc).mpr hx123
    exact ⟨hxU, (p4delete_inLevel hq j x).mpr hxlevS, hxprimU⟩

lemma p4delete_Plevel_four (hq : S.q = 5) :
    (p4delete S hq).Plevel 4 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [NS.mem_Plevel] at hx
  have hxlevS : S.inLevel 4 x := (p4delete_inLevel hq 4 x).mp hx.2.1
  have hxc : x < S.conductor := by
    have hup := hxlevS.2
    have hc := S.conductor_eq_q_mul_sub_rho
    rw [hc, hq]
    have : (4 + 1) * S.mult = 5 * S.mult := by ring
    omega
  have hx123 := (p4delete_primitives_lt_conductor hq hxc).mp hx.2.2
  simp only [A123, Finset.mem_union] at hx123
  rcases hx123 with (h | h) | h
  · have := inLevel_unique ((S.mem_Plevel).1 h).2.1 hxlevS; norm_num at this
  · have := inLevel_unique ((S.mem_Plevel).1 h).2.1 hxlevS; norm_num at this
  · have := inLevel_unique ((S.mem_Plevel).1 h).2.1 hxlevS; norm_num at this

lemma A123_card (hq : S.q = 5) :
    (A123 S).card = S.p 1 + S.p 2 + S.p 3 := by
  classical
  have hd12 : Disjoint (S.Plevel 1) (S.Plevel 2) :=
    Finset.disjoint_left.mpr (fun x hx1 hx2 =>
      absurd (inLevel_unique ((S.mem_Plevel).1 hx1).2.1 ((S.mem_Plevel).1 hx2).2.1)
        (by norm_num))
  have hd123 : Disjoint (S.Plevel 1 ∪ S.Plevel 2) (S.Plevel 3) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_left.mpr (fun x hx1 hx3 =>
        absurd (inLevel_unique ((S.mem_Plevel).1 hx1).2.1 ((S.mem_Plevel).1 hx3).2.1)
          (by norm_num)),
      Finset.disjoint_left.mpr (fun x hx2 hx3 =>
        absurd (inLevel_unique ((S.mem_Plevel).1 hx2).2.1 ((S.mem_Plevel).1 hx3).2.1)
          (by norm_num))⟩
  unfold A123
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  unfold NS.p
  omega

lemma p4delete_Pleft_card (hq : S.q = 5) :
    (p4delete S hq).Pleft.card = S.p 1 + S.p 2 + S.p 3 := by
  rw [p4delete_Pleft hq, A123_card hq]

lemma Plevel4_lt_conductor (hq : S.q = 5) {x : ℕ} (hx : x ∈ S.Plevel 4) :
    x < S.conductor :=
  Plevel_lt_conductor_self hq (by norm_num) (by norm_num) hx

lemma Plevel4_ge (hq : S.q = 5) {x : ℕ} (hx : x ∈ S.Plevel 4) :
    4 * S.mult - S.rho ≤ x :=
  ((S.mem_Plevel).1 hx).2.1.1

/-- Every element of `S` below the conductor is either in the deleted semigroup
or is a level-4 primitive. -/
lemma S_cases_U_or_P4 (hq : S.q = 5) :
    ∀ x < S.conductor, x ∈ S → x ∈ p4delete S hq ∨ x ∈ S.Plevel 4 := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      intro hxc hxS
      by_cases hxU : x ∈ p4delete S hq
      · exact Or.inl hxU
      · right
        by_cases hxprim : x ∈ S.primitives
        · have hxP : x ∈ S.Pleft := (NS.mem_Pleft).2 ⟨hxprim, hxc⟩
          have hxP' := hxP
          rw [Pleft_eq_biUnion_Plevel hq] at hxP'
          rcases Finset.mem_biUnion.mp hxP' with ⟨j, hj, hxj⟩
          have hj' := Finset.mem_Icc.mp hj
          have hxpos : 0 < x := ((S.mem_primitives).1 hxprim).2.1
          have hj4 : j = 4 := by
            by_contra hne
            have hjle3 : j ≤ 3 := by omega
            have hx123 : x ∈ A123 S := by
              simp only [A123, Finset.mem_union]
              have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
              rcases hj123 with rfl | rfl | rfl
              · exact Or.inl (Or.inl hxj)
              · exact Or.inl (Or.inr hxj)
              · exact Or.inr hxj
            have hxU2 : x ∈ p4delete S hq := by
              change x ∈ Uset S
              right
              refine ⟨[x], ?_, by simp⟩
              intro y hy
              have hy' : y = x := by simpa using hy
              rw [hy']
              exact hx123
            exact hxU hxU2
          rw [hj4] at hxj
          exact hxj
        · have hxpos : 0 < x := by
            by_contra h0
            have hx0 : x = 0 := by omega
            subst hx0
            exact hxU (by change (0:ℕ) ∈ Uset S; exact Uset_zero)
          rw [NS.mem_primitives] at hxprim
          have hdec : ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
            by_contra hno
            apply hxprim
            refine ⟨hxS, hxpos, ?_⟩
            intro y z hy hz hypos hzpos heq
            exact hno ⟨y, z, hy, hz, hypos, hzpos, heq⟩
          rcases hdec with ⟨y, z, hyS, hzS, hypos, hzpos, rfl⟩
          have hyc : y < S.conductor := by omega
          have hzc : z < S.conductor := by omega
          have hyx : y < y + z := by omega
          have hzx : z < y + z := by omega
          have hcase_y := ih y hyx hyc hyS
          have hcase_z := ih z hzx hzc hzS
          have hzm : S.mult ≤ z := S.mult_le hzS hzpos
          have hym : S.mult ≤ y := S.mult_le hyS hypos
          have hc5 : S.conductor = 5 * S.mult - S.rho := by
            rw [S.conductor_eq_q_mul_sub_rho, hq]
          rcases hcase_y with hyU | hyP4
          · rcases hcase_z with hzU | hzP4
            · exact absurd (Uset_add hyU hzU) hxU
            · have hge := Plevel4_ge hq hzP4
              omega
          · have hge := Plevel4_ge hq hyP4
            omega

/-- `L(S)` is the disjoint union of `L(U)` and `P_4`. -/
lemma p4delete_L_union (hq : S.q = 5) :
    S.L = (p4delete S hq).L ∪ S.Plevel 4 := by
  ext x
  constructor
  · intro hx
    rw [NS.mem_L] at hx
    rcases hx with ⟨hxS, hxc⟩
    rcases S_cases_U_or_P4 hq x hxc hxS with hxU | hxP4
    · apply Finset.mem_union_left
      rw [NS.mem_L]
      exact ⟨hxU, by rw [p4delete_conductor hq]; exact hxc⟩
    · exact Finset.mem_union_right _ hxP4
  · intro hx
    rcases Finset.mem_union.mp hx with hxU | hxP4
    · rw [NS.mem_L] at hxU ⊢
      refine ⟨Uset_subset_S hxU.1, ?_⟩
      rw [← p4delete_conductor hq]
      exact hxU.2
    · rw [NS.mem_L]
      exact ⟨((S.mem_Plevel).1 hxP4).1, Plevel4_lt_conductor hq hxP4⟩

lemma p4delete_L_disjoint (hq : S.q = 5) :
    Disjoint (p4delete S hq).L (S.Plevel 4) := by
  rw [Finset.disjoint_left]
  intro x hxU hxP4
  rw [NS.mem_L] at hxU
  have hxS : x ∈ S := ((S.mem_Plevel).1 hxP4).1
  have hxprim : x ∈ S.primitives := ((S.mem_Plevel).1 hxP4).2.2
  have hxpos : 0 < x := ((S.mem_primitives).1 hxprim).2.1
  have hxc : x < S.conductor := by
    rw [← p4delete_conductor hq]
    exact hxU.2
  rcases hxU.1 with hge | ⟨l, hl, hsum⟩
  · omega
  · cases l with
    | nil =>
        have hx0 : x = 0 := hsum.symm
        omega
    | cons a l' =>
        have hxeq : x = a + l'.sum := by rw [← hsum]; simp [List.sum_cons]
        cases l' with
        | nil =>
            have hxa : x = a := by simpa using hxeq
            have ha123 : a ∈ A123 S := hl a (by simp)
            have hx123 : x ∈ A123 S := by rwa [hxa]
            simp only [A123, Finset.mem_union] at hx123
            rcases hx123 with (h | h) | h
            · have := inLevel_unique ((S.mem_Plevel).1 h).2.1 ((S.mem_Plevel).1 hxP4).2.1
              norm_num at this
            · have := inLevel_unique ((S.mem_Plevel).1 h).2.1 ((S.mem_Plevel).1 hxP4).2.1
              norm_num at this
            · have := inLevel_unique ((S.mem_Plevel).1 h).2.1 ((S.mem_Plevel).1 hxP4).2.1
              norm_num at this
        | cons b l'' =>
            have haU : a ∈ p4delete S hq := by
              change a ∈ Uset S
              right
              refine ⟨[a], ?_, rfl⟩
              intro y hy
              have hy' : y = a := by simpa using hy
              rw [hy']
              exact hl a (by simp)
            have hrestU : (b :: l'').sum ∈ p4delete S hq := by
              change (b :: l'').sum ∈ Uset S
              right; exact ⟨b :: l'', fun z hz => hl z (by simp [hz]), rfl⟩
            have hapos := A123_pos a (hl a (by simp))
            have hrestpos : 0 < (b :: l'').sum :=
              list_sum_pos_cons b l'' (fun z hz => hl z (by simp [hz]))
            have hdecomp : x = a + (b :: l'').sum := by simpa using hxeq
            rw [NS.mem_primitives] at hxprim
            exact hxprim.2.2 a ((b :: l'').sum) (Uset_subset_S haU) (Uset_subset_S hrestU)
              hapos hrestpos hdecomp

lemma p4delete_L_card (hq : S.q = 5) :
    S.L.card = (p4delete S hq).L.card + S.p 4 := by
  have h := p4delete_L_union hq
  have hd := p4delete_L_disjoint hq
  have hcard := congrArg Finset.card h
  rw [Finset.card_union_of_disjoint hd] at hcard
  unfold NS.p
  omega

lemma Dq_p4delete_subset (hq : S.q = 5) :
    (p4delete S hq).Dq ⊆ S.Dq := by
  intro x hx
  rw [NS.mem_Dq] at hx ⊢
  refine ⟨Uset_subset_S hx.1, ?_, ?_⟩
  · have hxlev : (p4delete S hq).inLevel (p4delete S hq).q x := hx.2.1
    rw [p4delete_q hq] at hxlev
    exact (p4delete_inLevel hq S.q x).mp hxlev
  · intro hxprimS
    apply hx.2.2
    rw [NS.mem_primitives] at hxprimS ⊢
    refine ⟨hx.1, hxprimS.2.1, ?_⟩
    intro y z hy hz hypos hzpos heq
    exact hxprimS.2.2 y z (Uset_subset_S hy) (Uset_subset_S hz) hypos hzpos heq

lemma dq_p4delete_le (hq : S.q = 5) :
    (p4delete S hq).dq ≤ S.dq := by
  unfold NS.dq
  exact Finset.card_le_card (Dq_p4delete_subset hq)

lemma Plevel_one_two_ge (hq : S.q = 5) {b : ℕ} (hb : b ∈ S.Plevel 1 ∪ S.Plevel 2) :
    S.mult ≤ b := by
  rcases Finset.mem_union.mp hb with h1 | h2
  · have hbpos := ((S.mem_primitives).1 (((S.mem_Plevel).1 h1).2.2)).2.1
    exact S.mult_le ((S.mem_Plevel).1 h1).1 hbpos
  · have hbpos := ((S.mem_primitives).1 (((S.mem_Plevel).1 h2).2.2)).2.1
    exact S.mult_le ((S.mem_Plevel).1 h2).1 hbpos

lemma Dq_diff_subset_image (hq : S.q = 5) :
    S.Dq \ (p4delete S hq).Dq ⊆
      ((S.Plevel 4 ×ˢ (S.Plevel 1 ∪ S.Plevel 2)).image (fun p => p.1 + p.2)) := by
  intro x hx
  rw [Finset.mem_sdiff] at hx
  rcases hx with ⟨hxDqS, hxnotU⟩
  rw [NS.mem_Dq] at hxDqS
  have hxS : x ∈ S := hxDqS.1
  have hxlev : S.inLevel S.q x := hxDqS.2.1
  have hxnotprim : x ∉ S.primitives := hxDqS.2.2
  have hxpos : 0 < x := by
    have hlow : S.conductor ≤ x := by
      rw [S.conductor_eq_q_mul_sub_rho]
      exact hxlev.1
    have hcpos := S.conductor_pos
    omega
  have hdec : ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
    by_contra hno
    rw [NS.mem_primitives] at hxnotprim
    apply hxnotprim
    refine ⟨hxS, hxpos, ?_⟩
    intro y z hy hz hypos hzpos heq
    exact hno ⟨y, z, hy, hz, hypos, hzpos, heq⟩
  rcases hdec with ⟨y, z, hyS, hzS, hypos, hzpos, hxeq⟩
  have hupper : x < S.conductor + S.mult := by
    have hup : x < (S.q + 1) * S.mult - S.rho := by
      unfold NS.inLevel at hxlev
      exact hxlev.2
    have hup' : x < (5 + 1) * S.mult - S.rho := by simpa [hq] using hup
    have hc := S.conductor_eq_q_mul_sub_rho
    rw [hc, hq]
    omega
  have hsome : y ∉ p4delete S hq ∨ z ∉ p4delete S hq := by
    by_contra h
    push Not at h
    have hxU : x ∈ p4delete S hq := by
      change x ∈ Uset S
      rw [hxeq]
      exact Uset_add h.1 h.2
    have hxlevU : (p4delete S hq).inLevel (p4delete S hq).q x := by
      rw [p4delete_q hq]
      exact (p4delete_inLevel hq S.q x).mpr hxlev
    have hxnotprimU : x ∉ (p4delete S hq).primitives := by
      rw [NS.mem_primitives]
      intro hprim
      exact hprim.2.2 y z h.1 h.2 hypos hzpos hxeq
    exact hxnotU ((NS.mem_Dq).2 ⟨hxU, hxlevU, hxnotprimU⟩)
  refine Finset.mem_image.mpr ?_
  rcases hsome with hyU | hzU
  · -- y not in U
    have hyc : y < S.conductor := by
      have hzm : S.mult ≤ z := S.mult_le hzS hzpos
      have hc := S.conductor_eq_q_mul_sub_rho
      rw [hc, hq] at hupper ⊢
      omega
    have hyP4 : y ∈ S.Plevel 4 := by
      rcases S_cases_U_or_P4 hq y hyc hyS with h | h
      · exact absurd h hyU
      · exact h
    have hz2m : z < 2 * S.mult := by
      have hyge := Plevel4_ge hq hyP4
      have hc := S.conductor_eq_q_mul_sub_rho
      rw [hc, hq] at hupper
      omega
    have hzprim : z ∈ S.primitives := by
      rw [NS.mem_primitives]
      refine ⟨hzS, hzpos, ?_⟩
      intro a b ha hb hapos hbpos heq
      have ham := S.mult_le ha hapos
      have hbm := S.mult_le hb hbpos
      omega
    have hzc : z < S.conductor := by
      have hc := S.conductor_eq_q_mul_sub_rho
      rw [hc, hq]
      have := S.rho_lt_mult
      omega
    have hzPleft : z ∈ S.Pleft := (NS.mem_Pleft).2 ⟨hzprim, hzc⟩
    have hzP12 : z ∈ S.Plevel 1 ∪ S.Plevel 2 := by
      have hzP' := hzPleft
      rw [Pleft_eq_biUnion_Plevel hq] at hzP'
      rcases Finset.mem_biUnion.mp hzP' with ⟨j, hj, hzj⟩
      have hj' := Finset.mem_Icc.mp hj
      have hj12 : j = 1 ∨ j = 2 := by
        by_contra hne
        have hjge3 : 3 ≤ j := by omega
        have hlev := ((S.mem_Plevel).1 hzj).2.1
        unfold NS.inLevel at hlev
        have hmul : 3 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right _ hjge3
        have := S.rho_lt_mult
        omega
      rcases hj12 with rfl | rfl
      · exact Finset.mem_union_left _ hzj
      · exact Finset.mem_union_right _ hzj
    refine ⟨(y, z), ?_, by simpa [hxeq] using hxeq.symm⟩
    exact Finset.mem_product.mpr ⟨hyP4, hzP12⟩
  · -- z not in U: symmetric
    have hyP12 : y ∈ S.Plevel 1 ∪ S.Plevel 2 := by
      have hzc : z < S.conductor := by
        have hym : S.mult ≤ y := S.mult_le hyS hypos
        have hc := S.conductor_eq_q_mul_sub_rho
        rw [hc, hq] at hupper ⊢
        omega
      have hzP4 : z ∈ S.Plevel 4 := by
        rcases S_cases_U_or_P4 hq z hzc hzS with h | h
        · exact absurd h hzU
        · exact h
      have hy2m : y < 2 * S.mult := by
        have hzge := Plevel4_ge hq hzP4
        have hc := S.conductor_eq_q_mul_sub_rho
        rw [hc, hq] at hupper
        omega
      have hyprim : y ∈ S.primitives := by
        rw [NS.mem_primitives]
        refine ⟨hyS, hypos, ?_⟩
        intro a b ha hb hapos hbpos heq
        have ham := S.mult_le ha hapos
        have hbm := S.mult_le hb hbpos
        omega
      have hyc : y < S.conductor := by
        have hc := S.conductor_eq_q_mul_sub_rho
        rw [hc, hq]
        have := S.rho_lt_mult
        omega
      have hyPleft : y ∈ S.Pleft := (NS.mem_Pleft).2 ⟨hyprim, hyc⟩
      have hyP' := hyPleft
      rw [Pleft_eq_biUnion_Plevel hq] at hyP'
      rcases Finset.mem_biUnion.mp hyP' with ⟨j, hj, hyj⟩
      have hj' := Finset.mem_Icc.mp hj
      have hj12 : j = 1 ∨ j = 2 := by
        by_contra hne
        have hjge3 : 3 ≤ j := by omega
        have hlev := ((S.mem_Plevel).1 hyj).2.1
        unfold NS.inLevel at hlev
        have hmul : 3 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right _ hjge3
        have := S.rho_lt_mult
        omega
      rcases hj12 with rfl | rfl
      · exact Finset.mem_union_left _ hyj
      · exact Finset.mem_union_right _ hyj
    -- now z is P4, y is P12
    have hzc : z < S.conductor := by
      have hym : S.mult ≤ y := S.mult_le hyS hypos
      have hc := S.conductor_eq_q_mul_sub_rho
      rw [hc, hq] at hupper ⊢
      omega
    have hzP4 : z ∈ S.Plevel 4 := by
      rcases S_cases_U_or_P4 hq z hzc hzS with h | h
      · exact absurd h hzU
      · exact h
    refine ⟨(z, y), ?_, by omega⟩
    exact Finset.mem_product.mpr ⟨hzP4, hyP12⟩

lemma dq_diff_le_p4_mul (hq : S.q = 5) :
    S.dq - (p4delete S hq).dq ≤ S.p 4 * (S.p 1 + S.p 2) := by
  have hsub := Dq_p4delete_subset (S := S) hq
  have hcard : S.dq - (p4delete S hq).dq = (S.Dq \ (p4delete S hq).Dq).card := by
    unfold NS.dq
    rw [Finset.card_sdiff_of_subset hsub]
  rw [hcard]
  have hsubimg := Dq_diff_subset_image (S := S) hq
  have h1 : (S.Dq \ (p4delete S hq).Dq).card ≤
      ((S.Plevel 4 ×ˢ (S.Plevel 1 ∪ S.Plevel 2)).image (fun p => p.1 + p.2)).card :=
    Finset.card_le_card hsubimg
  have h2 : ((S.Plevel 4 ×ˢ (S.Plevel 1 ∪ S.Plevel 2)).image (fun p => p.1 + p.2)).card ≤
      (S.Plevel 4 ×ˢ (S.Plevel 1 ∪ S.Plevel 2)).card := Finset.card_image_le
  rw [Finset.card_product] at h2
  have hd12 : Disjoint (S.Plevel 1) (S.Plevel 2) :=
    Finset.disjoint_left.mpr (fun x hx1 hx2 =>
      absurd (inLevel_unique ((S.mem_Plevel).1 hx1).2.1 ((S.mem_Plevel).1 hx2).2.1)
        (by norm_num))
  have hcard12 : (S.Plevel 1 ∪ S.Plevel 2).card = S.p 1 + S.p 2 := by
    rw [Finset.card_union_of_disjoint hd12]; rfl
  rw [hcard12] at h2
  exact le_trans h1 h2

/-- The chain `a, a+m, …, a+(4-j)m` for `a ∈ P_j`. -/
noncomputable def chain (S : NS) (j : ℕ) : Finset ℕ :=
  ((S.Plevel j) ×ˢ (Finset.range (5 - j))).image
    (fun p : ℕ × ℕ => p.1 + p.2 * S.mult)

lemma Plevel_pos_of_card (hq : S.q = 5) {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    {a : ℕ} (ha : a ∈ S.Plevel j) : 0 < a :=
  ((S.mem_primitives).1 (((S.mem_Plevel).1 ha).2.2)).2.1

lemma Plevel_mem_S (hq : S.q = 5) {j : ℕ} {a : ℕ} (ha : a ∈ S.Plevel j) : a ∈ S :=
  ((S.mem_Plevel).1 ha).1

lemma mul_mult_mem_S (S : NS) (d : ℕ) : d * S.mult ∈ S := by
  induction d with
  | zero =>
      rw [zero_mul]
      exact S.zero_mem
  | succ d ih =>
      rw [Nat.succ_mul]
      exact S.add_mem ih S.mult_mem

lemma chain_primitive_step (hq : S.q = 5) {j2 : ℕ} {a1 a2 d : ℕ}
    (ha2 : a2 ∈ S.Plevel j2) (ha1S : a1 ∈ S) (ha1pos : 0 < a1) (hdpos : 0 < d) :
    a2 ≠ a1 + d * S.mult := by
  intro heq
  have hprim : S.IsPrimitive a2 := ((S.mem_primitives).1 (((S.mem_Plevel).1 ha2).2.2))
  have hzS : d * S.mult ∈ S := mul_mult_mem_S S d
  have hzpos : 0 < d * S.mult := Nat.mul_pos hdpos S.mult_pos
  exact hprim.2.2 a1 (d * S.mult) ha1S hzS ha1pos hzpos heq

lemma chain_eq_imp (hq : S.q = 5) {j1 j2 a1 a2 t1 t2 : ℕ}
    (hj1 : 1 ≤ j1) (hj13 : j1 ≤ 3) (hj2 : 1 ≤ j2) (hj23 : j2 ≤ 3)
    (ha1 : a1 ∈ S.Plevel j1) (ha2 : a2 ∈ S.Plevel j2)
    (ht1 : t1 ∈ Finset.range (5 - j1)) (ht2 : t2 ∈ Finset.range (5 - j2))
    (heq : a1 + t1 * S.mult = a2 + t2 * S.mult) :
    a1 = a2 ∧ t1 = t2 ∧ j1 = j2 := by
  have haeq : a1 = a2 := by
    rcases lt_trichotomy a1 a2 with hlt | heq' | hgt
    · exfalso
      have ht12 : t2 < t1 := by
        by_contra hle
        have hle' : t1 ≤ t2 := by omega
        have hm := Nat.mul_le_mul_right S.mult hle'
        omega
      have hZ : (a1 : ℤ) + (t1 : ℤ) * S.mult = (a2 : ℤ) + (t2 : ℤ) * S.mult := by
        exact_mod_cast heq
      have hdcast : ((t1 - t2 : ℕ) : ℤ) = (t1 : ℤ) - (t2 : ℤ) := by
        rw [Nat.cast_sub (le_of_lt ht12)]
      have hdiff : (a2 : ℤ) = (a1 : ℤ) + ((t1 - t2 : ℕ) : ℤ) * S.mult := by
        rw [hdcast]; linarith
      have hnat : a2 = a1 + (t1 - t2) * S.mult := by exact_mod_cast hdiff
      exact chain_primitive_step hq ha2 (Plevel_mem_S hq ha1)
        (Plevel_pos_of_card hq hj1 hj13 ha1) (by omega) hnat
    · exact heq'
    · exfalso
      have ht12 : t1 < t2 := by
        by_contra hle
        have hle' : t2 ≤ t1 := by omega
        have hm := Nat.mul_le_mul_right S.mult hle'
        omega
      have hZ : (a1 : ℤ) + (t1 : ℤ) * S.mult = (a2 : ℤ) + (t2 : ℤ) * S.mult := by
        exact_mod_cast heq
      have hdcast : ((t2 - t1 : ℕ) : ℤ) = (t2 : ℤ) - (t1 : ℤ) := by
        rw [Nat.cast_sub (le_of_lt ht12)]
      have hdiff : (a1 : ℤ) = (a2 : ℤ) + ((t2 - t1 : ℕ) : ℤ) * S.mult := by
        rw [hdcast]; linarith
      have hnat : a1 = a2 + (t2 - t1) * S.mult := by exact_mod_cast hdiff
      exact chain_primitive_step hq ha1 (Plevel_mem_S hq ha2)
        (Plevel_pos_of_card hq hj2 hj23 ha2) (by omega) hnat
  have hteq : t1 = t2 := by
    subst haeq
    have hmul : t1 * S.mult = t2 * S.mult := Nat.add_left_cancel heq
    have hZ : (t1 : ℤ) * S.mult = (t2 : ℤ) * S.mult := by exact_mod_cast hmul
    have hm0 : (S.mult : ℤ) ≠ 0 := by
      exact_mod_cast S.mult_pos.ne'
    have := mul_right_cancel₀ hm0 hZ
    exact_mod_cast this
  have hjeq : j1 = j2 := by
    subst haeq
    exact inLevel_unique ((S.mem_Plevel).1 ha1).2.1 ((S.mem_Plevel).1 ha2).2.1
  exact ⟨haeq, hteq, hjeq⟩

lemma chain_card (hq : S.q = 5) {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    (chain S j).card = S.p j * (5 - j) := by
  unfold chain
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_range]
    rfl
  · intro p hp q hqmem heq
    rcases p with ⟨a1, t1⟩
    rcases q with ⟨a2, t2⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp hqmem
    rcases hp with ⟨ha1, ht1⟩
    rcases hqmem with ⟨ha2, ht2⟩
    have ht1' : t1 ∈ Finset.range (5 - j) := Finset.mem_range.mpr ht1
    have ht2' : t2 ∈ Finset.range (5 - j) := Finset.mem_range.mpr ht2
    have heq' : a1 + t1 * S.mult = a2 + t2 * S.mult := heq
    have hres := chain_eq_imp hq hj1 hj3 hj1 hj3 ha1 ha2 ht1' ht2' heq'
    exact Prod.ext hres.1 hres.2.1

lemma chain_subset_L (hq : S.q = 5) {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    chain S j ⊆ (p4delete S hq).L := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨⟨a, t⟩, hp, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range] at hp
  rcases hp with ⟨ha, ht⟩
  have haU : a ∈ p4delete S hq := by
    change a ∈ Uset S
    right
    refine ⟨[a], ?_, by simp⟩
    intro y hy
    have hy' : y = a := by simpa using hy
    rw [hy']
    simp only [A123, Finset.mem_union]
    have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl | rfl
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr ha)
    · exact Or.inr ha
  have hmU : S.mult ∈ p4delete S hq := by
    change S.mult ∈ Uset S
    right
    refine ⟨[S.mult], ?_, by simp⟩
    intro y hy
    have hy' : y = S.mult := by simpa using hy
    rw [hy']
    simp only [A123, Finset.mem_union]
    exact Or.inl (Or.inl (mult_mem_Plevel_one (S := S)))
  have hmulU : ∀ t : ℕ, t * S.mult ∈ p4delete S hq := by
    intro t
    induction t with
    | zero =>
        have h0 : (0 : ℕ) ∈ p4delete S hq := by
          change (0 : ℕ) ∈ Uset S
          exact Uset_zero
        simpa using h0
    | succ t ih =>
        rw [Nat.succ_mul, add_comm]
        exact Uset_add hmU ih
  have hxU : a + t * S.mult ∈ p4delete S hq := Uset_add haU (hmulU t)
  rw [NS.mem_L]
  refine ⟨hxU, ?_⟩
  rw [p4delete_conductor hq]
  have hlev := ((S.mem_Plevel).1 ha).2.1
  unfold NS.inLevel at hlev
  have htle : t ≤ 4 - j := by omega
  have hmul : t * S.mult ≤ (4 - j) * S.mult := Nat.mul_le_mul_right S.mult htle
  have hc := S.conductor_eq_q_mul_sub_rho
  rw [hc, hq]
  have ha1 : a + 1 ≤ (j + 1) * S.mult - S.rho := Nat.succ_le_of_lt hlev.2
  have hcalc : ((j + 1) * S.mult - S.rho) + (4 - j) * S.mult = 5 * S.mult - S.rho := by
    have hrm := S.rho_lt_mult
    have h1 : (j + 1) * S.mult + (4 - j) * S.mult = 5 * S.mult := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  have hadd := Nat.add_le_add ha1 hmul
  rw [hcalc] at hadd
  apply Nat.lt_of_succ_le
  calc a + t * S.mult + 1 = (a + 1) + t * S.mult := by omega
    _ ≤ 5 * S.mult - S.rho := hadd

lemma chain_pos (hq : S.q = 5) {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) {x : ℕ}
    (hx : x ∈ chain S j) : 0 < x := by
  rcases Finset.mem_image.mp hx with ⟨⟨a, t⟩, hp, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range] at hp
  have hapos := Plevel_pos_of_card hq hj1 hj3 hp.1
  have : 0 ≤ t * S.mult := Nat.zero_le _
  omega

lemma chain_disjoint (hq : S.q = 5) {j1 j2 : ℕ}
    (hj11 : 1 ≤ j1) (hj13 : j1 ≤ 3) (hj21 : 1 ≤ j2) (hj23 : j2 ≤ 3)
    (hne : j1 ≠ j2) : Disjoint (chain S j1) (chain S j2) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨⟨a1, t1⟩, hp1, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨⟨a2, t2⟩, hp2, heq2⟩
  simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
  have heq : a1 + t1 * S.mult = a2 + t2 * S.mult := by
    rw [← heq2]
  have ht1' : t1 ∈ Finset.range (5 - j1) := Finset.mem_range.mpr hp1.2
  have ht2' : t2 ∈ Finset.range (5 - j2) := Finset.mem_range.mpr hp2.2
  have hres := chain_eq_imp hq hj11 hj13 hj21 hj23 hp1.1 hp2.1 ht1' ht2' heq
  exact hne hres.2.2

lemma L_U_card_ge (hq : S.q = 5) :
    1 + 4 * S.p 1 + 3 * S.p 2 + 2 * S.p 3 ≤ (p4delete S hq).L.card := by
  classical
  let C := insert 0 (chain S 1 ∪ chain S 2 ∪ chain S 3)
  have hd12 : Disjoint (chain S 1) (chain S 2) :=
    chain_disjoint hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd123 : Disjoint (chain S 1 ∪ chain S 2) (chain S 3) := by
    rw [Finset.disjoint_union_left]
    exact ⟨chain_disjoint hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num),
      chain_disjoint hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)⟩
  have h0not : (0 : ℕ) ∉ chain S 1 ∪ chain S 2 ∪ chain S 3 := by
    intro h
    rcases Finset.mem_union.mp h with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have := chain_pos hq (by norm_num) (by norm_num) h1
        omega
      · have := chain_pos hq (by norm_num) (by norm_num) h2
        omega
    · have := chain_pos hq (by norm_num) (by norm_num) h3
      omega
  have hcardC : C.card = 1 + 4 * S.p 1 + 3 * S.p 2 + 2 * S.p 3 := by
    dsimp [C]
    rw [Finset.card_insert_of_notMem h0not, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12]
    rw [chain_card hq (by norm_num) (by norm_num),
      chain_card hq (by norm_num) (by norm_num),
      chain_card hq (by norm_num) (by norm_num)]
    unfold NS.p
    omega
  have hsub : C ⊆ (p4delete S hq).L := by
    intro x hx
    simp only [C, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | (h1 | h2) | h3
    · rw [NS.mem_L]
      refine ⟨by change (0:ℕ) ∈ Uset S; exact Uset_zero, ?_⟩
      rw [p4delete_conductor hq]
      exact S.conductor_pos
    · exact chain_subset_L hq (by norm_num) (by norm_num) h1
    · exact chain_subset_L hq (by norm_num) (by norm_num) h2
    · exact chain_subset_L hq (by norm_num) (by norm_num) h3
  rw [← hcardC]
  exact Finset.card_le_card hsub

lemma Pleft_card_eq_profile_all (hq : S.q = 5) :
    S.Pleft.card = S.p 1 + S.p 2 + S.p 3 + S.p 4 := by
  classical
  have hsum : (∑ j ∈ Finset.Icc 1 4, (S.Plevel j).card) =
      (S.Plevel 1).card + (S.Plevel 2).card + (S.Plevel 3).card +
        (S.Plevel 4).card := by
    norm_num [Finset.sum_Icc_succ_top]
  rw [Pleft_eq_biUnion_Plevel hq, Finset.card_biUnion]
  · rw [hsum]
    rfl
  · intro i hi j hj hij
    exact Finset.disjoint_left.mpr (fun x hxi hxj =>
      hij (inLevel_unique ((S.mem_Plevel).1 hxi).2.1 ((S.mem_Plevel).1 hxj).2.1))

/-- The exact deletion difference lower bound. -/
theorem W0_sub_W0_p4delete_ge (hq : S.q = 5) :
    (S.p 4 : ℤ) * (1 + (S.p 4 : ℤ) - (S.p 2 : ℤ) + 3 * (S.p 3 : ℤ)) ≤
      S.W0 - (p4delete S hq).W0 := by
  classical
  let U := p4delete S hq
  have hqU : U.q = 5 := by
    dsimp [U]; rw [p4delete_q hq]; exact hq
  have hL := p4delete_L_card (S := S) hq
  have hPleftU := p4delete_Pleft_card (S := S) hq
  have hPleftS := Pleft_card_eq_profile_all (S := S) hq
  have hρ := p4delete_rho (S := S) hq
  have hLU := L_U_card_ge (S := S) hq
  have hδ := dq_diff_le_p4_mul (S := S) hq
  have hδsub := dq_p4delete_le (S := S) hq
  have hW0S : S.W0 =
      (S.Pleft.card : ℤ) * (S.L.card : ℤ) - 5 * (S.dq : ℤ) + (S.rho : ℤ) := by
    unfold NS.W0
    rw [hq]
    ring
  have hW0U : U.W0 =
      (U.Pleft.card : ℤ) * (U.L.card : ℤ) - 5 * (U.dq : ℤ) + (U.rho : ℤ) := by
    unfold NS.W0
    rw [hqU]
    ring
  have hδZ : (S.dq : ℤ) - (U.dq : ℤ) = ((S.dq - U.dq : ℕ) : ℤ) := by
    rw [Nat.cast_sub hδsub]
  have hδleZ : ((S.dq - U.dq : ℕ) : ℤ) ≤
      ((S.p 4 * (S.p 1 + S.p 2) : ℕ) : ℤ) := by
    exact_mod_cast hδ
  have hLUZ : ((1 + 4 * S.p 1 + 3 * S.p 2 + 2 * S.p 3 : ℕ) : ℤ) ≤ (U.L.card : ℤ) := by
    exact_mod_cast hLU
  have hLZ : (S.L.card : ℤ) = (U.L.card : ℤ) + (S.p 4 : ℤ) := by
    rw [hL]; push_cast; ring
  have hPleftSZ : (S.Pleft.card : ℤ) =
      ((S.p 1 + S.p 2 + S.p 3 : ℕ) : ℤ) + (S.p 4 : ℤ) := by
    rw [hPleftS]; push_cast; ring
  have hPleftUZ : (U.Pleft.card : ℤ) = ((S.p 1 + S.p 2 + S.p 3 : ℕ) : ℤ) := by
    rw [hPleftU]
  have hρZ : (U.rho : ℤ) = (S.rho : ℤ) := by rw [hρ]
  have hident : S.W0 - U.W0 =
      (S.p 4 : ℤ) * (U.L.card : ℤ)
      + ((S.p 1 + S.p 2 + S.p 3 : ℕ) : ℤ) * (S.p 4 : ℤ)
      + (S.p 4 : ℤ) * (S.p 4 : ℤ)
      - 5 * ((S.dq : ℤ) - (U.dq : ℤ)) := by
    rw [hW0S, hW0U, hLZ, hPleftSZ, hPleftUZ, hρZ]
    ring
  rw [hident]
  have hs0 : (0 : ℤ) ≤ (S.p 4 : ℤ) := by positivity
  have hmulL : (S.p 4 : ℤ) * ((1 + 4 * S.p 1 + 3 * S.p 2 + 2 * S.p 3 : ℕ) : ℤ) ≤
      (S.p 4 : ℤ) * (U.L.card : ℤ) :=
    mul_le_mul_of_nonneg_left hLUZ hs0
  have hδleZ' : (S.dq : ℤ) - (U.dq : ℤ) ≤
      ((S.p 4 * (S.p 1 + S.p 2) : ℕ) : ℤ) := by
    rw [hδZ]; exact hδleZ
  have hδleZ'' : (S.dq : ℤ) - (U.dq : ℤ) ≤ (S.p 4 : ℤ) * ((S.p 1 : ℤ) + (S.p 2 : ℤ)) := by
    have hcast : ((S.p 4 * (S.p 1 + S.p 2) : ℕ) : ℤ) =
        (S.p 4 : ℤ) * ((S.p 1 : ℤ) + (S.p 2 : ℤ)) := by push_cast; ring
    linarith [hδleZ', hcast]
  nlinarith [hmulL, hδleZ'', hs0]

/-- **`p_4` elimination**: a `p_4 = 0` all-profile bound implies the general bound. -/
theorem depth5_general_NS (hq : S.q = 5) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) := by
  classical
  by_cases hp4 : S.p 4 = 0
  · exact depth5_p4zero_NS hq hp4
  · let U := p4delete S hq
    have hqU : U.q = 5 := by dsimp [U]; rw [p4delete_q hq]; exact hq
    have hUp4 : U.p 4 = 0 := by
      show (U.Plevel 4).card = 0
      rw [show U.Plevel 4 = ∅ from p4delete_Plevel_four (S := S) hq]
      simp
    have hU := depth5_p4zero_NS (S := U) hqU hUp4
    have hpos1 : 1 ≤ S.p 1 := by
      have := mult_mem_Plevel_one (S := S)
      exact Finset.card_pos.mpr ⟨S.mult, this⟩
    have hk1 : 1 ≤ S.p 1 + S.p 2 + S.p 3 := by omega
    have hp2le : S.p 2 ≤ S.p 1 + S.p 2 + S.p 3 - 1 := by omega
    have hΔ := W0_sub_W0_p4delete_ge (S := S) hq
    have htr := Depth5P4.corrected_transfer
      (k := S.p 1 + S.p 2 + S.p 3) (s := S.p 4) (p₂ := S.p 2) (p₃ := S.p 3)
      (Δ := S.W0 - U.W0) hk1 hp2le hΔ
    have hUk : U.Pleft.card = S.p 1 + S.p 2 + S.p 3 := p4delete_Pleft_card (S := S) hq
    have hSk : S.Pleft.card = (S.p 1 + S.p 2 + S.p 3) + S.p 4 := by
      rw [Pleft_card_eq_profile_all (S := S) hq]
    rw [hSk]
    have hU' : Depth5P4.phi (S.p 1 + S.p 2 + S.p 3) ≤ (U.W0 : ℚ) := by
      simpa [hUk] using hU
    have hΔQ : ((S.W0 - U.W0 : ℤ) : ℚ) = (S.W0 : ℚ) - (U.W0 : ℚ) := by
      push_cast; ring
    linarith [htr, hU', hΔQ]

/-- **All-profile depth-five bound on the axioms-first TauCeti base.** -/
theorem depth5_general_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : TauCetiPath.q S = 5) :
    Depth5P4.phi (TauCetiPath.nLeft S) ≤ (TauCetiPath.W0 S : ℚ) :=
  TauCetiTransport.depth5_general_tauCeti_of_NS
    (fun T hTq => depth5_general_NS (S := T) hTq) S hS hq

#print axioms W0_sub_W0_p4delete_ge
#print axioms depth5_general_NS
#print axioms depth5_general_tauCeti

end

end Depth5Gen
end NumericalSemigroup
