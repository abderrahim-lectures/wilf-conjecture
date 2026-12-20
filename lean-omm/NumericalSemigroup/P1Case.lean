import NumericalSemigroup.GeneralQ4
import NumericalSemigroup.MonomialQuotient
import NumericalSemigroup.NSBridge
import NumericalSemigroup.ValueBand

/-!
# The `p₁ = 1` branch of the all-profile depth-four theorem

This file formalizes Section 5 of `results/general-q4-complete.md` for a
depth-four numerical semigroup `S : NS` with `p₁ = 1`, i.e. profiles
`(1, p₂, p₃)`.  The structural set decompositions, the exact `α`-counts, the
identity `(eq:p1eq1)`, the elementary bounds `(5.1)`–`(5.6)`, and the two
subcases `w = 0` and `w > 0` are proved.  The single analytic input left as an
explicit hypothesis is the condensed-Macaulay/binomial-normal-form interface
for the actual monomial quotient Hilbert function `H1'Card S S.Pleft`.
-/

namespace NumericalSemigroup
namespace GeneralQ4P1

open Section5
open GeneralQ4
open scoped BigOperators

/-! ## 1. Basic level and Apéry facts at depth four -/

lemma mult_le_conductor (S : NS) : S.mult ≤ S.conductor := by
  by_cases hm1 : S.mult = 1
  · rw [hm1]
    exact S.conductor_pos
  · have hmpos := S.mult_pos
    have hnot : S.mult - 1 ∉ S := by
      intro hmem
      have hpos : 0 < S.mult - 1 := by omega
      have hle := S.mult_le hmem hpos
      omega
    have hle := S.le_frob hnot
    unfold NS.conductor
    omega

lemma mult_mem_Plevel_one (S : NS) : S.mult ∈ S.Plevel 1 := by
  rw [S.mem_Plevel]
  refine ⟨?_, ?_, ?_⟩
  · exact S.mult_mem
  · unfold NS.inLevel
    have h := S.rho_lt_mult
    omega
  · rw [S.mem_primitives]
    refine ⟨S.mult_mem, S.mult_pos, ?_⟩
    intro y z hy hz hyp hzp hEq
    have hyge := S.mult_le hy hyp
    have hzge := S.mult_le hz hzp
    omega

lemma Plevel_one_eq_singleton_mult (S : NS) (hp1 : S.p 1 = 1) :
    S.Plevel 1 = {S.mult} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by simpa [NS.p] using hp1)
  have hm : S.mult ∈ S.Plevel 1 := mult_mem_Plevel_one S
  rw [ha] at hm
  have hEq : S.mult = a := by simpa using hm
  rw [hEq]
  exact ha

noncomputable abbrev P2 (S : NS) : Finset ℕ := S.Plevel 2
noncomputable abbrev P3 (S : NS) : Finset ℕ := S.Plevel 3

lemma Plevel_mem_S {S : NS} {j x : ℕ} (hx : x ∈ S.Plevel j) : x ∈ S :=
  ((S.mem_Plevel).1 hx).1

lemma Plevel_mem_primitives {S : NS} {j x : ℕ} (hx : x ∈ S.Plevel j) :
    x ∈ S.primitives :=
  ((S.mem_Plevel).1 hx).2.2

lemma Plevel_isPrimitive {S : NS} {j x : ℕ} (hx : x ∈ S.Plevel j) :
    S.IsPrimitive x :=
  (S.mem_primitives).1 (Plevel_mem_primitives hx)

lemma Plevel_pos {S : NS} {j x : ℕ} (hx : x ∈ S.Plevel j) : 0 < x :=
  (Plevel_isPrimitive hx).2.1

lemma Plevel_ge_mult {S : NS} {j x : ℕ} (hx : x ∈ S.Plevel j) :
    S.mult ≤ x :=
  S.mult_le (Plevel_mem_S hx) (Plevel_pos hx)

lemma P2_mem_level {S : NS} {x : ℕ} (hx : x ∈ P2 S) :
    2 * S.mult - S.rho ≤ x ∧ x < 3 * S.mult - S.rho :=
  ((S.mem_Plevel).1 hx).2.1

lemma P3_mem_level {S : NS} {x : ℕ} (hx : x ∈ P3 S) :
    3 * S.mult - S.rho ≤ x ∧ x < 4 * S.mult - S.rho :=
  ((S.mem_Plevel).1 hx).2.1

lemma P2_ge {S : NS} {x : ℕ} (hx : x ∈ P2 S) : 2 * S.mult - S.rho ≤ x :=
  (P2_mem_level hx).1

lemma P3_ge {S : NS} {x : ℕ} (hx : x ∈ P3 S) : 3 * S.mult - S.rho ≤ x :=
  (P3_mem_level hx).1

lemma P2P3_ge {S : NS} {x : ℕ} (hx : x ∈ P2 S ∪ P3 S) :
    2 * S.mult - S.rho ≤ x := by
  rcases Finset.mem_union.mp hx with h | h
  · exact P2_ge h
  · have h3 := P3_ge h
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    omega

lemma P2P3_pos {S : NS} {x : ℕ} (hx : x ∈ P2 S ∪ P3 S) : 0 < x := by
  have hge := P2P3_ge hx
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  omega

lemma Plevel_isApery_two_three {S : NS} {j x : ℕ}
    (hj : j = 2 ∨ j = 3) (hx : x ∈ S.Plevel j) : S.IsApery x := by
  refine ⟨Plevel_mem_S hx, Or.inr ?_⟩
  intro hsub
  have hxint := ((S.mem_Plevel).1 hx).2.1
  have hprim := Plevel_isPrimitive hx
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hxgt : S.mult < x := by
    rcases hj with rfl | rfl <;> (unfold NS.inLevel at hxint; omega)
  have hxm_pos : 0 < x - S.mult := by omega
  exact hprim.2.2 S.mult (x - S.mult) S.mult_mem hsub hm hxm_pos (by omega)

lemma P2_isApery {S : NS} {x : ℕ} (hx : x ∈ P2 S) : S.IsApery x :=
  Plevel_isApery_two_three (by norm_num) hx

lemma P3_isApery {S : NS} {x : ℕ} (hx : x ∈ P3 S) : S.IsApery x :=
  Plevel_isApery_two_three (by norm_num) hx

lemma P2_ne_mult {S : NS} {x : ℕ} (hx : x ∈ P2 S) : x ≠ S.mult := by
  intro h
  have hle := P2_ge hx
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  omega

lemma P3_ne_mult {S : NS} {x : ℕ} (hx : x ∈ P3 S) : x ≠ S.mult := by
  intro h
  have hle := P3_ge hx
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  omega

/-- Every Apéry element lies in one of the levels `0, …, q`. -/
lemma exists_Xlevel_of_isApery (S : NS) {x : ℕ} (hx : S.IsApery x) :
    ∃ j ≤ S.q, x ∈ S.Xlevel j := by
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  have hlt := S.apery_lt_conductor_add_mult hx
  have hc := S.conductor_eq_q_mul_sub_rho
  let j := (x + S.rho) / S.mult
  have hdiv : j * S.mult + (x + S.rho) % S.mult = x + S.rho := by
    change ((x + S.rho) / S.mult) * S.mult + (x + S.rho) % S.mult = x + S.rho
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hrem : (x + S.rho) % S.mult < S.mult := Nat.mod_lt _ hm
  have hjmul : j * S.mult ≤ x + S.rho := by
    have := Nat.div_mul_le_self (x + S.rho) S.mult
    simpa [j, Nat.mul_comm] using this
  have hxlt : x + S.rho < (j + 1) * S.mult := by
    have hstep : (j + 1) * S.mult = j * S.mult + S.mult := by ring
    omega
  have hbase : j * S.mult - S.rho ≤ x := by omega
  have hupper : x < (j + 1) * S.mult - S.rho := by omega
  have hjle : j ≤ S.q := by
    by_contra hgt
    have hq1 : S.q + 1 ≤ j := by omega
    have hle : (S.q + 1) * S.mult ≤ j * S.mult :=
      Nat.mul_le_mul_right S.mult hq1
    have hc' : (S.q + 1) * S.mult - S.rho = S.conductor + S.mult := S.q_succ_mul_sub_rho
    omega
  refine ⟨j, hjle, ?_⟩
  rw [S.mem_Xlevel]
  refine ⟨(S.mem_apery).2 hx, ?_⟩
  unfold NS.inLevel
  exact ⟨hbase, hupper⟩

/-- Under `q = 4`, every Apéry element lies in `X_0, …, X_4`. -/
lemma exists_Xlevel_of_isApery_q4 {S : NS} (hq : S.q = 4) {x : ℕ}
    (hx : S.IsApery x) : ∃ j ≤ 4, x ∈ S.Xlevel j := by
  obtain ⟨j, hj, hjx⟩ := exists_Xlevel_of_isApery S hx
  exact ⟨j, by omega, hjx⟩

/-- The level-1 Apéry set is empty when `p₁ = 1`. -/
lemma Xlevel_one_eq_empty (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    S.Xlevel 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hxap := Xlevel_isApery hx
  have hxlev : S.inLevel 1 x := ((S.mem_Xlevel).1 hx).2
  have hxge : S.mult ≤ x := Xlevel_ge_mult (by norm_num) hx
  have hxne : x ≠ S.mult := by
    intro h
    subst h
    exact not_isApery_mult S hxap
  have hxpos : 0 < x := Xlevel_pos (by norm_num) hx
  by_cases hprim : S.IsPrimitive x
  · have hxP : x ∈ S.Plevel 1 := by
      rw [S.mem_Plevel]
      exact ⟨Xlevel_mem_S hx, hxlev, (S.mem_primitives).2 hprim⟩
    rw [Plevel_one_eq_singleton_mult S hp1] at hxP
    have : x = S.mult := by simpa using hxP
    exact hxne this
  · -- nonprimitive Apéry level-1 element would be a sum of two positives ≥ 2m,
    -- contradicting x < 2m - ρ
    have hdec : ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
      by_contra h
      apply hprim
      refine ⟨Xlevel_mem_S hx, hxpos, ?_⟩
      intro y z hy hz hyp hzp hxy
      exact h ⟨y, z, hy, hz, hyp, hzp, hxy⟩
    rcases hdec with ⟨y, z, hy, hz, hyp, hzp, hxy⟩
    have hyge := S.mult_le hy hyp
    have hzge := S.mult_le hz hzp
    have hupper : x < 2 * S.mult - S.rho := by simpa using hxlev.2
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    omega

/-- Under `p₁ = 1`, every primitive element below the conductor lies in levels
one, two, or three, and level one consists only of `m`. -/
lemma Pleft_eq_insert_union (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    S.Pleft = insert S.mult (P2 S ∪ P3 S) := by
  have hP1 := Plevel_one_eq_singleton_mult S hp1
  have hm1 : S.mult ∈ S.Plevel 1 := mult_mem_Plevel_one S
  ext x
  constructor
  · intro hx
    have hxP := (S.mem_Pleft).1 hx
    obtain ⟨hxprim, hxc⟩ := hxP
    by_cases hxm : x = S.mult
    · subst hxm
      exact Finset.mem_insert_self _ _
    · have hxS : x ∈ S := (S.mem_primitives).1 hxprim |>.1
      have hxpos : 0 < x := (S.mem_primitives).1 hxprim |>.2.1
      have hxge : S.mult ≤ x := S.mult_le hxS hxpos
      have hxAp : S.IsApery x := by
        refine ⟨hxS, Or.inr ?_⟩
        intro hsub
        have hxgt : S.mult < x := by
          have hle := hxge
          have := S.mult_pos
          omega
        exact (S.mem_primitives).1 hxprim |>.2.2 S.mult (x - S.mult)
          S.mult_mem hsub S.mult_pos (by omega) (by omega)
      obtain ⟨j, hj4, hxj⟩ := exists_Xlevel_of_isApery_q4 hq hxAp
      have hxlev : S.inLevel j x := ((S.mem_Xlevel).1 hxj).2
      have hc : S.conductor = 4 * S.mult - S.rho := by
        rw [S.conductor_eq_q_mul_sub_rho, hq]
      have hjne4 : j ≠ 4 := by
        intro hj
        subst hj
        unfold NS.inLevel at hxlev
        rw [hc] at hxc
        omega
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl
      · -- level 0 cannot contain the positive primitive x ≥ m
        unfold NS.inLevel at hxlev
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
      · have hxP1 : x ∈ S.Plevel 1 := by
          rw [S.mem_Plevel]
          exact ⟨hxS, hxlev, hxprim⟩
        rw [hP1] at hxP1
        exact absurd (by simpa using hxP1 : x = S.mult) hxm
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (by
            rw [S.mem_Plevel]
            exact ⟨hxS, hxlev, hxprim⟩))
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (by
            rw [S.mem_Plevel]
            exact ⟨hxS, hxlev, hxprim⟩))
  · intro hx
    rcases Finset.mem_insert.mp hx with hxm | hx23
    · subst hxm
      refine (S.mem_Pleft).2 ⟨?_, ?_⟩
      · rw [S.mem_primitives]
        exact (Plevel_isPrimitive hm1)
      · have hc : S.conductor = 4 * S.mult - S.rho := by
          rw [S.conductor_eq_q_mul_sub_rho, hq]
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
    · rcases Finset.mem_union.mp hx23 with hx2 | hx3
      · refine (S.mem_Pleft).2 ⟨Plevel_mem_primitives hx2, ?_⟩
        have hlev := P2_mem_level hx2
        have hc : S.conductor = 4 * S.mult - S.rho := by
          rw [S.conductor_eq_q_mul_sub_rho, hq]
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
      · refine (S.mem_Pleft).2 ⟨Plevel_mem_primitives hx3, ?_⟩
        have hlev := P3_mem_level hx3
        have hc : S.conductor = 4 * S.mult - S.rho := by
          rw [S.conductor_eq_q_mul_sub_rho, hq]
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega

lemma Pleft_card_eq (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    S.Pleft.card = 1 + S.p 2 + S.p 3 := by
  rw [Pleft_eq_insert_union S hq hp1]
  have hm_not : S.mult ∉ P2 S ∪ P3 S := by
    intro h
    rcases Finset.mem_union.mp h with h2 | h3
    · exact P2_ne_mult h2 rfl
    · exact P3_ne_mult h3 rfl
  have hdisj : Disjoint (P2 S) (P3 S) := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    have h2 := ((S.mem_Plevel).1 hx2).2.1
    have h3 := ((S.mem_Plevel).1 hx3).2.1
    have heq := inLevel_unique h2 h3
    omega
  rw [Finset.card_insert_of_notMem hm_not,
    Finset.card_union_of_disjoint hdisj]
  simp [P2, P3, NS.p]
  omega

/-! ## 2. The quantities of Section 5 and exact sumset membership -/

/-- `u = |X₃ ∩ 2P₂|` in the `p₁ = 1` case. -/
noncomputable def u1 (S : NS) : ℕ :=
  (S.Xlevel 3 ∩ sumExact (P2 S) 2).card

/-- `Y = X₄ ∩ D`. -/
noncomputable def Y (S : NS) : Finset ℕ := X4D S

/-- `w = |Y ∩ 3A|`, `A = P ∩ L`. -/
noncomputable def w1 (S : NS) : ℕ :=
  (Y S ∩ sumExact S.Pleft 3).card

/-- `b₂ = |Y ∩ 2A|`. -/
noncomputable def b2 (S : NS) : ℕ :=
  (Y S ∩ sumExact S.Pleft 2).card

/-- `o = |Y ∩ 2A ∩ 3A|`. -/
noncomputable def o1 (S : NS) : ℕ :=
  (Y S ∩ sumExact S.Pleft 2 ∩ sumExact S.Pleft 3).card

lemma Pleft_subset_S (S : NS) : ∀ a ∈ S.Pleft, a ∈ S := by
  intro a ha
  exact ((S.mem_primitives).1 ((S.mem_Pleft).1 ha).1).1

lemma Pleft_pos (S : NS) {a : ℕ} (ha : a ∈ S.Pleft) : 0 < a :=
  ((S.mem_primitives).1 ((S.mem_Pleft).1 ha).1).2.1

lemma Pleft_ge_mult (S : NS) {a : ℕ} (ha : a ∈ S.Pleft) : S.mult ≤ a :=
  S.mult_le (Pleft_subset_S S a ha) (Pleft_pos S ha)

lemma Pleft_isPrimitive (S : NS) {a : ℕ} (ha : a ∈ S.Pleft) : S.IsPrimitive a :=
  ((S.mem_primitives).1 ((S.mem_Pleft).1 ha).1)

lemma Pleft_lt_conductor (S : NS) {a : ℕ} (ha : a ∈ S.Pleft) : a < S.conductor :=
  ((S.mem_Pleft).1 ha).2

lemma Pleft_erase_mult_eq (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    S.Pleft.erase S.mult = P2 S ∪ P3 S := by
  rw [Pleft_eq_insert_union S hq hp1]
  have hm_not : S.mult ∉ P2 S ∪ P3 S := by
    intro h
    rcases Finset.mem_union.mp h with h2 | h3
    · exact P2_ne_mult h2 rfl
    · exact P3_ne_mult h3 rfl
  exact Finset.erase_insert hm_not

lemma mem_Pleft_cases (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) {x : ℕ}
    (hx : x ∈ S.Pleft) : x = S.mult ∨ x ∈ P2 S ∨ x ∈ P3 S := by
  rw [Pleft_eq_insert_union S hq hp1] at hx
  rcases Finset.mem_insert.mp hx with h | h
  · exact Or.inl h
  · rcases Finset.mem_union.mp h with h2 | h3
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

lemma mem_sumExact_two {A : Finset ℕ} {x : ℕ} :
    x ∈ sumExact A 2 ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = x := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, mem_sumExact_succ]
  constructor
  · rintro ⟨y, hy, a, ha, rfl⟩
    rw [mem_sumExact_one] at hy
    exact ⟨a, ha, y, hy, by omega⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, mem_sumExact_one.mpr hb, a, ha, by omega⟩

lemma mem_sumExact_three {A : Finset ℕ} {x : ℕ} :
    x ∈ sumExact A 3 ↔ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = x := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, mem_sumExact_succ]
  constructor
  · rintro ⟨y, hy, a, ha, rfl⟩
    rcases mem_sumExact_two.mp hy with ⟨b, hb, c, hc, rfl⟩
    exact ⟨b, hb, c, hc, a, ha, by omega⟩
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    refine ⟨a + b, mem_sumExact_two.mpr ⟨a, ha, b, hb, rfl⟩, c, hc, ?_⟩
    omega

lemma mem_sumExact_four {A : Finset ℕ} {x : ℕ} :
    x ∈ sumExact A 4 ↔
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a + b + c + d = x := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, mem_sumExact_succ]
  constructor
  · rintro ⟨y, hy, a, ha, rfl⟩
    rcases mem_sumExact_three.mp hy with ⟨b, hb, c, hc, d, hd, rfl⟩
    exact ⟨b, hb, c, hc, d, hd, a, ha, by omega⟩
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
    refine ⟨a + b + c, mem_sumExact_three.mpr ⟨a, ha, b, hb, c, hc, rfl⟩, d, hd, ?_⟩
    omega

lemma two_le_length_of_not_primitive {S : NS} {x : ℕ} {l : List ℕ}
    (hxpos : 0 < x) (hprim : ∀ p ∈ l, S.IsPrimitive p) (hsum : l.sum = x)
    (hnp : ¬ S.IsPrimitive x) : 2 ≤ l.length := by
  by_contra hlt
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
        have hpa : S.IsPrimitive a := hprim a (by simp)
        have hax : a = x := by simpa using hsum
        subst hax
        exact hnp hpa
    | cons b u => simp at hlen1

lemma list_sum_mem_S {S : NS} {l : List ℕ} (hl : ∀ a ∈ l, a ∈ S) :
    l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons a t ih =>
      have ha : a ∈ S := hl a (by simp)
      have ht : ∀ b ∈ t, b ∈ S := fun b hb => hl b (by simp [hb])
      have hmem : a + t.sum ∈ S := S.add_mem ha (ih ht)
      simpa [List.sum_cons] using hmem

/-! ## 3. Structural level equalities under `p₁ = 1` -/

lemma Xlevel_two_eq_P2 (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    S.Xlevel 2 = P2 S := by
  ext x
  constructor
  · intro hx
    have hxap := Xlevel_isApery hx
    have hxlev := ((S.mem_Xlevel).1 hx).2
    by_cases hprim : S.IsPrimitive x
    · rw [S.mem_Plevel]
      exact ⟨Xlevel_mem_S hx, hxlev, (S.mem_primitives).2 hprim⟩
    · exfalso
      have hxS := Xlevel_mem_S hx
      have hxpos : 0 < x := Xlevel_pos (by norm_num) hx
      have hxge : S.mult ≤ x := Xlevel_ge_mult (by norm_num) hx
      have hc : S.conductor = 4 * S.mult - S.rho := by
        rw [S.conductor_eq_q_mul_sub_rho, hq]
      have hxup : x < 3 * S.mult - S.rho := hxlev.2
      obtain ⟨l, hpriml, hsum⟩ := exists_list_primitives S hxS
      have hlen : 2 ≤ l.length :=
        two_le_length_of_not_primitive hxpos hpriml hsum hprim
      have hsummands : ∀ p ∈ l, p ∈ P2 S := by
        intro p hp
        have hpPrim := hpriml p hp
        have hpS : p ∈ S := hpPrim.1
        have hppos : 0 < p := hpPrim.2.1
        have hpge : S.mult ≤ p := S.mult_le hpS hppos
        have hrestS : (l.erase p).sum ∈ S := by
          apply list_sum_mem_S
          intro q hq'
          exact (hpriml q (List.mem_of_mem_erase hq')).1
        have hsum_eq := sum_eq_add_sum_erase l p hp
        have hple : p ≤ x := by rw [← hsum, hsum_eq]; omega
        have hpne : p ≠ S.mult := by
          intro hpm
          have hxsub : x - S.mult = (l.erase p).sum := by
            rw [← hsum, hsum_eq, hpm]
            omega
          rcases hxap.2 with hlt | hnot
          · omega
          · exact hnot (by rwa [hxsub])
        have hplt : p < S.conductor := by
          omega
        have hpPleft : p ∈ S.Pleft :=
          (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hpPrim, hplt⟩
        rcases mem_Pleft_cases S hq hp1 hpPleft with h | h | h
        · exact absurd h hpne
        · exact h
        · have h3 := P3_ge h
          omega
      have hmemExact : x ∈ sumExact (P2 S) l.length := by
        rw [← hsum]
        exact list_sum_mem_sumExact hsummands
      have hge := sumExact_ge (A := P2 S) (m := 2 * S.mult - S.rho)
        (fun a ha => P2_ge ha) hmemExact
      have hge2 : 2 * (2 * S.mult - S.rho) ≤ x := by
        have hmul := Nat.mul_le_mul_right (2 * S.mult - S.rho) hlen
        omega
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
  · intro hx
    have hxap := P2_isApery hx
    have hxlev := (P2_mem_level hx)
    rw [S.mem_Xlevel]
    refine ⟨(S.mem_apery).2 hxap, ?_⟩
    unfold NS.inLevel
    exact hxlev

lemma Xlevel_three_eq_P3_union (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    S.Xlevel 3 = P3 S ∪ (S.Xlevel 3 ∩ sumExact (P2 S) 2) := by
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  ext x
  constructor
  · intro hx
    have hxap := Xlevel_isApery hx
    have hxlev := ((S.mem_Xlevel).1 hx).2
    have hxup : x < 4 * S.mult - S.rho := hxlev.2
    by_cases hprim : S.IsPrimitive x
    · exact Finset.mem_union_left _ (by
        rw [S.mem_Plevel]
        exact ⟨Xlevel_mem_S hx, hxlev, (S.mem_primitives).2 hprim⟩)
    · refine Finset.mem_union_right _ ?_
      refine Finset.mem_inter.mpr ⟨hx, ?_⟩
      have hxS := Xlevel_mem_S hx
      have hxpos : 0 < x := Xlevel_pos (by norm_num) hx
      have hxge : S.mult ≤ x := Xlevel_ge_mult (by norm_num) hx
      obtain ⟨l, hpriml, hsum⟩ := exists_list_primitives S hxS
      have hlen : 2 ≤ l.length :=
        two_le_length_of_not_primitive hxpos hpriml hsum hprim
      have hsummandsP2 : ∀ p ∈ l, p ∈ P2 S := by
        intro p hp
        have hpPrim := hpriml p hp
        have hpS : p ∈ S := hpPrim.1
        have hppos : 0 < p := hpPrim.2.1
        have hrestS : (l.erase p).sum ∈ S := by
          apply list_sum_mem_S
          intro q hq'
          exact (hpriml q (List.mem_of_mem_erase hq')).1
        have hsum_eq := sum_eq_add_sum_erase l p hp
        have hple : p ≤ x := by rw [← hsum, hsum_eq]; omega
        have hpne : p ≠ S.mult := by
          intro hpm
          have hxsub : x - S.mult = (l.erase p).sum := by
            rw [← hsum, hsum_eq, hpm]
            omega
          rcases hxap.2 with hlt | hnot
          · omega
          · exact hnot (by rwa [hxsub])
        have hplt : p < S.conductor := by omega
        have hpPleft : p ∈ S.Pleft :=
          (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hpPrim, hplt⟩
        rcases mem_Pleft_cases S hq hp1 hpPleft with h | h | h
        · exact absurd h hpne
        · exact h
        · -- a `P₃` summand forces `x ≥ P₃ + P₂ > c > x`
          exfalso
          have hp3 := P3_ge h
          -- the remaining sum is a nonempty sum of elements of `S`
          have hrest_ge : S.mult ≤ (l.erase p).sum := by
            have hne : l.erase p ≠ [] := by
              intro hnil
              have hlen0 : (l.erase p).length = 0 := by simp [hnil]
              have := List.length_erase_add_one (l := l) (a := p) hp
              omega
            apply list_sum_ge_mult
            · intro q hq'
              exact (hpriml q (List.mem_of_mem_erase hq')).1
            · intro q hq'
              exact (hpriml q (List.mem_of_mem_erase hq')).2.1
            · exact hne
          -- in fact the rest is at least `2m - ρ`, because it has a primitive summand ≠ m
          -- (we only need `≥ m`, and `P₃ ≥ 3m - ρ`)
          have hxge2 : (3 * S.mult - S.rho) + S.mult ≤ x := by
            rw [← hsum, hsum_eq]
            exact Nat.add_le_add hp3 hrest_ge
          have hr := S.rho_lt_mult
          have hm := S.mult_pos
          omega
      -- all summands lie in `P₂`; count of summands is at most 2
      have hlen_le2 : l.length ≤ 2 := by
        by_contra hgt
        have hlen3 : 3 ≤ l.length := by omega
        have hmemExact : x ∈ sumExact (P2 S) l.length := by
          rw [← hsum]
          exact list_sum_mem_sumExact hsummandsP2
        have hge := sumExact_ge (A := P2 S) (m := 2 * S.mult - S.rho)
          (fun a ha => P2_ge ha) hmemExact
        have hge3 : 3 * (2 * S.mult - S.rho) ≤ x := by
          have hmul := Nat.mul_le_mul_right (2 * S.mult - S.rho) hlen3
          omega
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
      have hlen_eq2 : l.length = 2 := by omega
      have hmemExact : x ∈ sumExact (P2 S) 2 := by
        rw [← hsum, ← hlen_eq2]
        exact list_sum_mem_sumExact hsummandsP2
      exact hmemExact
  · intro hx
    rcases Finset.mem_union.mp hx with hx3 | hxint
    · have hxap := P3_isApery hx3
      have hxlev := P3_mem_level hx3
      rw [S.mem_Xlevel]
      refine ⟨(S.mem_apery).2 hxap, ?_⟩
      unfold NS.inLevel
      exact hxlev
    · exact (Finset.mem_inter.mp hxint).1

lemma P3_disjoint_X3_sumExact_P2_two (S : NS) :
    Disjoint (P3 S) (S.Xlevel 3 ∩ sumExact (P2 S) 2) := by
  rw [Finset.disjoint_left]
  intro x hx3 hxint
  have hxmem := (Finset.mem_inter.mp hxint).2
  have hprim := Plevel_isPrimitive hx3
  have hpos : ∀ a ∈ P2 S, 0 < a := fun a ha => Plevel_pos ha
  have hS : ∀ a ∈ P2 S, a ∈ S := fun a ha => Plevel_mem_S ha
  exact (sumExact_not_primitive hpos hS (by norm_num : 2 ≤ 2) hxmem) hprim

lemma alpha_three_eq_p3_add_u1 (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    S.alpha 3 = S.p 3 + u1 S := by
  have hq3 : S.alpha 3 = (S.Xlevel 3).card := by
    unfold NS.alpha
    rw [if_pos (by omega)]
  rw [hq3, Xlevel_three_eq_P3_union S hq hp1,
    Finset.card_union_of_disjoint (P3_disjoint_X3_sumExact_P2_two S)]
  simp [NS.p, P3, u1]

lemma alpha_two_eq_p2 (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    S.alpha 2 = S.p 2 := by
  have hq2 : S.alpha 2 = (S.Xlevel 2).card := by
    unfold NS.alpha
    rw [if_pos (by omega)]
  rw [hq2, Xlevel_two_eq_P2 S hq hp1]
  simp [NS.p, P2]

lemma alpha_one_eq_zero (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    S.alpha 1 = 0 := by
  have hq1 : S.alpha 1 = (S.Xlevel 1).card := by
    unfold NS.alpha
    rw [if_pos (by omega)]
  rw [hq1, Xlevel_one_eq_empty S hq hp1]
  simp

lemma Pleft_eq_union_three (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    S.Pleft = insert S.mult (P2 S ∪ P3 S) :=
  Pleft_eq_insert_union S hq hp1

lemma mem_Y_iff {S : NS} {x : ℕ} :
    x ∈ Y S ↔ x ∈ S.Xlevel 4 ∧ x ∉ S.primitives := by
  simpa [Y] using mem_X4D (S := S) (x := x)

lemma Y_isApery {S : NS} {x : ℕ} (hx : x ∈ Y S) : S.IsApery x :=
  Xlevel_isApery (mem_Y_iff.mp hx).1

lemma Y_lt_conductor_add_mult {S : NS} {x : ℕ} (hx : x ∈ Y S) :
    x < S.conductor + S.mult :=
  S.apery_lt_conductor_add_mult (Y_isApery hx)

lemma Y_ge_conductor_of_q4 {S : NS} (hq : S.q = 4) {x : ℕ} (hx : x ∈ Y S) :
    S.conductor ≤ x := by
  have hxlev := ((S.mem_Xlevel).1 (mem_Y_iff.mp hx).1).2
  have hxlow : 4 * S.mult - S.rho ≤ x := hxlev.1
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  omega

lemma erase_sum_ge_mult {S : NS} {l : List ℕ}
    (hprim : ∀ p ∈ l, S.IsPrimitive p) {p : ℕ} (hp : p ∈ l)
    (hlen : 2 ≤ l.length) : S.mult ≤ (l.erase p).sum := by
  have hne : l.erase p ≠ [] := by
    intro hnil
    have hlen0 : (l.erase p).length = 0 := by simp [hnil]
    have := List.length_erase_add_one (l := l) (a := p) hp
    omega
  apply list_sum_ge_mult
  · intro q hq
    exact (hprim q (List.mem_of_mem_erase hq)).1
  · intro q hq
    exact (hprim q (List.mem_of_mem_erase hq)).2.1
  · exact hne

lemma P2_subset_Pleft (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    ∀ x ∈ P2 S, x ∈ S.Pleft := by
  intro x hx
  rw [Pleft_eq_insert_union S hq hp1]
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)

lemma P3_subset_Pleft (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    ∀ x ∈ P3 S, x ∈ S.Pleft := by
  intro x hx
  rw [Pleft_eq_insert_union S hq hp1]
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)

lemma Y_eq_union_two_three (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    Y S = (Y S ∩ sumExact S.Pleft 2) ∪ (Y S ∩ sumExact S.Pleft 3) := by
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  ext x
  constructor
  · intro hxY
    have hxX4 := (mem_Y_iff.mp hxY).1
    have hxnp := (mem_Y_iff.mp hxY).2
    have hxAp := Y_isApery hxY
    have hxS := Xlevel_mem_S hxX4
    have hxpos : 0 < x := Xlevel_pos (by norm_num) hxX4
    have hxge : S.mult ≤ x := Xlevel_ge_mult (by norm_num) hxX4
    have hxltcm := Y_lt_conductor_add_mult hxY
    have hxlt : x < 5 * S.mult - S.rho := by
      have hqsucc := S.q_succ_mul_sub_rho
      rw [hq] at hqsucc
      omega
    have hxnp' : ¬ S.IsPrimitive x := fun h => hxnp ((S.mem_primitives).2 h)
    obtain ⟨l, hpriml, hsum⟩ := exists_list_primitives S hxS
    have hlen : 2 ≤ l.length :=
      two_le_length_of_not_primitive hxpos hpriml hsum hxnp'
    have hsummands23 : ∀ p ∈ l, p ∈ P2 S ∪ P3 S := by
      intro p hp
      have hpPrim := hpriml p hp
      have hpS : p ∈ S := hpPrim.1
      have hppos : 0 < p := hpPrim.2.1
      have hpge : S.mult ≤ p := S.mult_le hpS hppos
      have hrestS : (l.erase p).sum ∈ S := by
        apply list_sum_mem_S
        intro q hq'
        exact (hpriml q (List.mem_of_mem_erase hq')).1
      have hrest_ge : S.mult ≤ (l.erase p).sum :=
        erase_sum_ge_mult hpriml hp hlen
      have hsum_eq := sum_eq_add_sum_erase l p hp
      have hple : p ≤ x := by rw [← hsum, hsum_eq]; omega
      have hpne : p ≠ S.mult := by
        intro hpm
        have hxsub : x - S.mult = (l.erase p).sum := by
          rw [← hsum, hsum_eq, hpm]
          omega
        rcases hxAp.2 with hlt | hnot
        · omega
        · exact hnot (by rwa [hxsub])
      have hpltc : p < S.conductor := by
        by_contra hge
        have hpgec : S.conductor ≤ p := Nat.le_of_not_gt hge
        have : S.conductor + S.mult ≤ x := by
          rw [← hsum, hsum_eq]
          exact Nat.add_le_add hpgec hrest_ge
        omega
      have hpPleft : p ∈ S.Pleft :=
        (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hpPrim, hpltc⟩
      rcases mem_Pleft_cases S hq hp1 hpPleft with h | h2 | h3
      · exact absurd h hpne
      · exact Finset.mem_union_left _ h2
      · exact Finset.mem_union_right _ h3
    have hsummandsPleft : ∀ p ∈ l, p ∈ S.Pleft := by
      intro p hp
      rcases Finset.mem_union.mp (hsummands23 p hp) with h2 | h3
      · exact P2_subset_Pleft S hq hp1 p h2
      · exact P3_subset_Pleft S hq hp1 p h3
    have hmemPleft : x ∈ sumExact S.Pleft l.length := by
      rw [← hsum]
      exact list_sum_mem_sumExact hsummandsPleft
    have hmem23 : x ∈ sumExact (P2 S ∪ P3 S) l.length := by
      rw [← hsum]
      exact list_sum_mem_sumExact hsummands23
    -- bound the number of summands by four using the level-4 interval
    have hge : l.length * (2 * S.mult - S.rho) ≤ x :=
      sumExact_ge (A := P2 S ∪ P3 S) (m := 2 * S.mult - S.rho)
        (fun a ha => P2P3_ge ha) hmem23
    have hlen_le4 : l.length ≤ 4 := by
      by_contra hgt
      have hlen5 : 5 ≤ l.length := by omega
      have hmul := Nat.mul_le_mul_right (2 * S.mult - S.rho) hlen5
      have hρm := S.rho_lt_mult
      have hm := S.mult_pos
      omega
    have hlen_ne4 : l.length ≠ 4 := by
      intro h4
      have hge4 : 4 * (2 * S.mult - S.rho) ≤ x := by
        have := hge
        rw [h4] at this
        exact this
      have hρm := S.rho_lt_mult
      have hm := S.mult_pos
      omega
    have hlen_cases : l.length = 2 ∨ l.length = 3 := by omega
    rcases hlen_cases with h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxY, by
        rw [← hsum, ← h2]
        exact list_sum_mem_sumExact hsummandsPleft⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxY, by
        rw [← hsum, ← h3]
        exact list_sum_mem_sumExact hsummandsPleft⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_inter.mp h).1
    · exact (Finset.mem_inter.mp h).1

lemma card_Y_add_o1_eq_b2_add_w1 (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    (Y S).card + o1 S = b2 S + w1 S := by
  have hunion := Y_eq_union_two_three S hq hp1
  have hcard := Finset.card_union_add_card_inter
    (Y S ∩ sumExact S.Pleft 2) (Y S ∩ sumExact S.Pleft 3)
  have hinter : (Y S ∩ sumExact S.Pleft 2) ∩
      (Y S ∩ sumExact S.Pleft 3) = Y S ∩ sumExact S.Pleft 2 ∩
        sumExact S.Pleft 3 := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [hinter] at hcard
  rw [← hunion] at hcard
  simpa [o1, b2, w1] using hcard

lemma alpha_four_eq_b2_add_w1_sub_o1 (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    (S.alpha 4 : ℤ) = (b2 S : ℤ) + (w1 S : ℤ) - (o1 S : ℤ) := by
  have hX4D : S.alpha 4 = (Y S).card := by
    unfold NS.alpha NS.XqMinusP Y X4D
    rw [if_neg (by omega : ¬ (4 < S.q)), if_pos (by omega : (4 : ℕ) = S.q)]
    rw [hq]
  have hcard := card_Y_add_o1_eq_b2_add_w1 S hq hp1
  have hcardZ : ((Y S).card : ℤ) + (o1 S : ℤ) = (b2 S : ℤ) + (w1 S : ℤ) := by
    exact_mod_cast hcard
  rw [hX4D]
  omega

/-! ## 4. Empty intersections and exact sumset classifications -/

lemma Xlevel_three_inter_sumExact_Pleft_three_empty (S : NS) (hq : S.q = 4)
    (hp1 : S.p 1 = 1) :
    S.Xlevel 3 ∩ sumExact S.Pleft 3 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hx3, hxsum⟩
  have hxap := Xlevel_isApery hx3
  have hxge : S.mult ≤ x := Xlevel_ge_mult (by norm_num) hx3
  have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    rintro ⟨-, hsub⟩
    rcases hxap.2 with hlt | hnot
    · omega
    · exact hnot hsub
  have hmem := sumExact_erase_mult (Pleft_subset_S S) hxsum hnotap
  rw [Pleft_erase_mult_eq S hq hp1] at hmem
  have hge := sumExact_ge (A := P2 S ∪ P3 S)
    (m := 2 * S.mult - S.rho) (fun a ha => P2P3_ge ha) hmem
  have hup : x < 4 * S.mult - S.rho := ((S.mem_Xlevel).1 hx3).2.2
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  omega

lemma Y_inter_sumExact_Pleft_four_empty (S : NS) (hq : S.q = 4)
    (hp1 : S.p 1 = 1) :
    Y S ∩ sumExact S.Pleft 4 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hxY, hxsum⟩
  have hxap := Y_isApery hxY
  have hxge : S.mult ≤ x := le_trans (mult_le_conductor S) (Y_ge_conductor_of_q4 hq hxY)
  have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    rintro ⟨-, hsub⟩
    rcases hxap.2 with hlt | hnot
    · omega
    · exact hnot hsub
  have hmem := sumExact_erase_mult (Pleft_subset_S S) hxsum hnotap
  rw [Pleft_erase_mult_eq S hq hp1] at hmem
  have hge := sumExact_ge (A := P2 S ∪ P3 S)
    (m := 2 * S.mult - S.rho) (fun a ha => P2P3_ge ha) hmem
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hup := Y_lt_conductor_add_mult hxY
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  omega

lemma sumExact_two_P2P3_subset_P2_of_lt (S : NS) {x : ℕ}
    (hx : x ∈ sumExact (P2 S ∪ P3 S) 2) (hxlt : x < 4 * S.mult - S.rho) :
    x ∈ sumExact (P2 S) 2 := by
  rcases mem_sumExact_two.mp hx with ⟨a, ha, b, hb, rfl⟩
  have ha' : a ∈ P2 S := by
    rcases Finset.mem_union.mp ha with h2 | h3
    · exact h2
    · exfalso
      have hbge := P2P3_ge hb
      have h3 := P3_ge h3
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
  have hb' : b ∈ P2 S := by
    rcases Finset.mem_union.mp hb with h2 | h3
    · exact h2
    · exfalso
      have hage := P2P3_ge ha
      have h3 := P3_ge h3
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
  exact mem_sumExact_two.mpr ⟨a, ha', b, hb', rfl⟩

lemma sumExact_P2P3_three_subset_P2_of_lt (S : NS) {x : ℕ}
    (hx : x ∈ sumExact (P2 S ∪ P3 S) 3) (hxlt : x < 5 * S.mult - S.rho) :
    x ∈ sumExact (P2 S) 3 := by
  rcases mem_sumExact_three.mp hx with ⟨a, ha, b, hb, c, hc, rfl⟩
  have ha' : a ∈ P2 S := by
    rcases Finset.mem_union.mp ha with h2 | h3
    · exact h2
    · exfalso
      have hbge := P2P3_ge hb
      have hcge := P2P3_ge hc
      have h3 := P3_ge h3
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
  have hb' : b ∈ P2 S := by
    rcases Finset.mem_union.mp hb with h2 | h3
    · exact h2
    · exfalso
      have hage := P2P3_ge ha
      have hcge := P2P3_ge hc
      have h3 := P3_ge h3
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
  have hc' : c ∈ P2 S := by
    rcases Finset.mem_union.mp hc with h2 | h3
    · exact h2
    · exfalso
      have hage := P2P3_ge ha
      have hbge := P2P3_ge hb
      have h3 := P3_ge h3
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
  exact mem_sumExact_three.mpr ⟨a, ha', b, hb', c, hc', rfl⟩

lemma Xlevel_three_inter_sumExact_Pleft_two_eq (S : NS) (hq : S.q = 4)
    (hp1 : S.p 1 = 1) :
    S.Xlevel 3 ∩ sumExact S.Pleft 2 = S.Xlevel 3 ∩ sumExact (P2 S) 2 := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hx3, hxsum⟩
    have hxap := Xlevel_isApery hx3
    have hxge : S.mult ≤ x := Xlevel_ge_mult (by norm_num) hx3
    have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      rintro ⟨-, hsub⟩
      rcases hxap.2 with hlt | hnot
      · omega
      · exact hnot hsub
    have hmem := sumExact_erase_mult (Pleft_subset_S S) hxsum hnotap
    rw [Pleft_erase_mult_eq S hq hp1] at hmem
    have hup : x < 4 * S.mult - S.rho := ((S.mem_Xlevel).1 hx3).2.2
    exact Finset.mem_inter.mpr ⟨hx3, sumExact_two_P2P3_subset_P2_of_lt S hmem hup⟩
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hx3, hxsum⟩
    refine Finset.mem_inter.mpr ⟨hx3, ?_⟩
    exact sumExact_mono_subset (P2_subset_Pleft S hq hp1) hxsum

lemma Y_inter_sumExact_Pleft_three_subset_P2 (S : NS) (hq : S.q = 4)
    (hp1 : S.p 1 = 1) :
    Y S ∩ sumExact S.Pleft 3 ⊆ sumExact (P2 S) 3 := by
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hxY, hxsum⟩
  have hxap := Y_isApery hxY
  have hxge : S.mult ≤ x := le_trans (mult_le_conductor S) (Y_ge_conductor_of_q4 hq hxY)
  have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    rintro ⟨-, hsub⟩
    rcases hxap.2 with hlt | hnot
    · omega
    · exact hnot hsub
  have hmem := sumExact_erase_mult (Pleft_subset_S S) hxsum hnotap
  rw [Pleft_erase_mult_eq S hq hp1] at hmem
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hup := Y_lt_conductor_add_mult hxY
  have hxlt : x < 5 * S.mult - S.rho := by omega
  exact sumExact_P2P3_three_subset_P2_of_lt S hmem hxlt

/-! ## 5. The elementary bounds (5.1)–(5.4) -/

noncomputable def symAdd : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun a b => a + b, fun a b => Nat.add_comm a b⟩

lemma symAdd_mk (a b : ℕ) : symAdd (Sym2.mk a b) = a + b := by
  simp [symAdd, Sym2.lift_mk]

lemma sumExact_two_eq_image_sym2 (A : Finset ℕ) :
    sumExact A 2 = A.sym2.image symAdd := by
  ext x
  rw [mem_sumExact_two, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨Sym2.mk a b, ?_, ?_⟩
    · rw [Finset.mk_mem_sym2_iff]
      exact ⟨ha, hb⟩
    · exact symAdd_mk a b
  · rintro ⟨s, hs, rfl⟩
    induction s using Sym2.ind with
    | _ a b =>
        rw [Finset.mk_mem_sym2_iff] at hs
        exact ⟨a, hs.1, b, hs.2, (symAdd_mk a b).symm⟩

lemma card_sumExact_two_le_choose (A : Finset ℕ) :
    (sumExact A 2).card ≤ Nat.choose (A.card + 1) 2 := by
  rw [sumExact_two_eq_image_sym2]
  calc
    (A.sym2.image symAdd).card ≤ A.sym2.card := Finset.card_image_le
    _ = Nat.choose (A.card + 1) 2 := Finset.card_sym2 A

lemma u1_le_choose (S : NS) :
    u1 S ≤ Nat.choose (S.p 2 + 1) 2 := by
  have hsub : S.Xlevel 3 ∩ sumExact (P2 S) 2 ⊆ sumExact (P2 S) 2 :=
    Finset.inter_subset_right
  calc
    u1 S ≤ (sumExact (P2 S) 2).card := Finset.card_le_card hsub
    _ ≤ Nat.choose ((P2 S).card + 1) 2 := card_sumExact_two_le_choose _
    _ = Nat.choose (S.p 2 + 1) 2 := by simp [NS.p, P2]

lemma u1_le_rho (S : NS) (hq : S.q = 4) :
    u1 S ≤ S.rho := by
  change (S.Xlevel 3 ∩ sumExact (P2 S) 2).card ≤ S.rho
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hsub : S.Xlevel 3 ∩ sumExact (P2 S) 2 ⊆
      Finset.Ico (S.conductor - S.rho) S.conductor := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hx3, hxsum⟩
    rw [Finset.mem_Ico]
    constructor
    · have hge := sumExact_ge (A := P2 S) (m := 2 * S.mult - S.rho)
        (fun a ha => P2_ge ha) hxsum
      have heq : 2 * (2 * S.mult - S.rho) = S.conductor - S.rho := by omega
      omega
    · have hup : x < 4 * S.mult - S.rho := ((S.mem_Xlevel).1 hx3).2.2
      omega
  have hcard := Finset.card_le_card hsub
  have hIco : (Finset.Ico (S.conductor - S.rho) S.conductor).card = S.rho := by
    rw [Nat.card_Ico]
    have hle : S.rho ≤ S.conductor := by omega
    omega
  omega

lemma w1_le_two_rho_sub_mult (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    (hw : 0 < w1 S) : w1 S ≤ 2 * S.rho - S.mult := by
  change (Y S ∩ sumExact S.Pleft 3).card ≤ 2 * S.rho - S.mult
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hsub : Y S ∩ sumExact S.Pleft 3 ⊆
      Finset.Ico (6 * S.mult - 3 * S.rho) (5 * S.mult - S.rho) := by
    intro x hx
    have hxP2 := Y_inter_sumExact_Pleft_three_subset_P2 S hq hp1 hx
    have hxY := (Finset.mem_inter.mp hx).1
    rw [Finset.mem_Ico]
    constructor
    · have hge := sumExact_ge (A := P2 S) (m := 2 * S.mult - S.rho)
        (fun a ha => P2_ge ha) hxP2
      have heq : 3 * (2 * S.mult - S.rho) = 6 * S.mult - 3 * S.rho := by omega
      omega
    · have hup := Y_lt_conductor_add_mult hxY
      have hc : S.conductor = 4 * S.mult - S.rho := by
        rw [S.conductor_eq_q_mul_sub_rho, hq]
      have hcm : S.conductor + S.mult = 5 * S.mult - S.rho := by omega
      omega
  have hnonempty : (Y S ∩ sumExact S.Pleft 3).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [w1, h] at hw
  rcases hnonempty with ⟨x, hx⟩
  have hxIco := hsub hx
  rw [Finset.mem_Ico] at hxIco
  have hlt : 6 * S.mult - 3 * S.rho < 5 * S.mult - S.rho := by omega
  have hcard := Finset.card_le_card hsub
  have hIco : (Finset.Ico (6 * S.mult - 3 * S.rho) (5 * S.mult - S.rho)).card =
      2 * S.rho - S.mult := by
    rw [Nat.card_Ico]
    omega
  omega

noncomputable def P2P3sum (S : NS) : Finset ℕ :=
  ((P2 S).product (P3 S)).image (fun p : ℕ × ℕ => p.1 + p.2)

lemma card_P2P3sum_le (S : NS) :
    (P2P3sum S).card ≤ S.p 2 * S.p 3 := by
  calc
    (P2P3sum S).card ≤ ((P2 S).product (P3 S)).card := Finset.card_image_le
    _ = (P2 S).card * (P3 S).card := Finset.card_product _ _
    _ = S.p 2 * S.p 3 := by simp [NS.p, P2, P3]

lemma b2_le_choose_sub_u1_add (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    b2 S ≤ Nat.choose (S.p 2 + 1) 2 - u1 S + S.p 2 * S.p 3 := by
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hsub : Y S ∩ sumExact S.Pleft 2 ⊆
      (Y S ∩ sumExact (P2 S) 2) ∪ (Y S ∩ P2P3sum S) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxY, hxsum⟩
    have hxap := Y_isApery hxY
    have hxge : S.mult ≤ x := le_trans (mult_le_conductor S) (Y_ge_conductor_of_q4 hq hxY)
    have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      rintro ⟨-, hsub⟩
      rcases hxap.2 with hlt | hnot
      · omega
      · exact hnot hsub
    rcases mem_sumExact_two.mp hxsum with ⟨a, ha, b, hb, rfl⟩
    have hab_pleft : a ∈ S.Pleft ∧ b ∈ S.Pleft := ⟨ha, hb⟩
    have ham : a ≠ S.mult := by
      intro h
      subst h
      have hxsub : S.mult + b - S.mult = b := by omega
      apply hnotap
      refine ⟨by omega, ?_⟩
      rw [hxsub]
      exact Pleft_subset_S S b hb
    have hbm : b ≠ S.mult := by
      intro h
      subst h
      have hxsub : a + S.mult - S.mult = a := by omega
      apply hnotap
      refine ⟨by omega, ?_⟩
      rw [hxsub]
      exact Pleft_subset_S S a ha
    have ha23 : a ∈ P2 S ∨ a ∈ P3 S := by
      rcases mem_Pleft_cases S hq hp1 ha with h | h2 | h3
      · exact absurd h ham
      · exact Or.inl h2
      · exact Or.inr h3
    have hb23 : b ∈ P2 S ∨ b ∈ P3 S := by
      rcases mem_Pleft_cases S hq hp1 hb with h | h2 | h3
      · exact absurd h hbm
      · exact Or.inl h2
      · exact Or.inr h3
    rcases ha23 with ha2 | ha3 <;> rcases hb23 with hb2 | hb3
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨hxY, mem_sumExact_two.mpr ⟨a, ha2, b, hb2, rfl⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxY, ?_⟩)
      refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨ha2, hb3⟩
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxY, ?_⟩)
      refine Finset.mem_image.mpr ⟨(b, a), ?_, by omega⟩
      exact Finset.mem_product.mpr ⟨hb2, ha3⟩
    · exfalso
      have hage := P3_ge ha3
      have hbge := P3_ge hb3
      have hup := Y_lt_conductor_add_mult hxY
      have hc : S.conductor = 4 * S.mult - S.rho := by
        rw [S.conductor_eq_q_mul_sub_rho, hq]
      have hcm : S.conductor + S.mult = 5 * S.mult - S.rho := by omega
      omega
  have hcard_le := Finset.card_le_card hsub
  have hcard_union : ((Y S ∩ sumExact (P2 S) 2) ∪ (Y S ∩ P2P3sum S)).card ≤
      (Y S ∩ sumExact (P2 S) 2).card + (Y S ∩ P2P3sum S).card :=
    Finset.card_union_le _ _
  -- first piece: `|Y ∩ 2P₂| ≤ Q - u₁`
  have hpiece1 : (Y S ∩ sumExact (P2 S) 2).card ≤
      Nat.choose (S.p 2 + 1) 2 - u1 S := by
    let X := S.Xlevel 3 ∩ sumExact (P2 S) 2
    have hdisj : Disjoint (Y S ∩ sumExact (P2 S) 2) X := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hx4 : x ∈ S.Xlevel 4 := (mem_Y_iff.mp (Finset.mem_inter.mp hx1).1).1
      have hx3 : x ∈ S.Xlevel 3 := (Finset.mem_inter.mp hx2).1
      have hlev3 := ((S.mem_Xlevel).1 hx3).2
      have hlev4 := ((S.mem_Xlevel).1 hx4).2
      have := inLevel_unique hlev3 hlev4
      omega
    have hunion_card := Finset.card_union_of_disjoint hdisj
    have hsub22 : (Y S ∩ sumExact (P2 S) 2) ∪ X ⊆ sumExact (P2 S) 2 := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_inter.mp h).2
      · exact (Finset.mem_inter.mp h).2
    have hle := Finset.card_le_card hsub22
    have hQ := card_sumExact_two_le_choose (P2 S)
    have hXcard : X.card = u1 S := rfl
    have hQ' : (sumExact (P2 S) 2).card ≤ Nat.choose (S.p 2 + 1) 2 := by
      simpa [NS.p, P2] using hQ
    omega
  -- second piece: `|Y ∩ (P₂+P₃)| ≤ p₂ p₃`
  have hpiece2 : (Y S ∩ P2P3sum S).card ≤ S.p 2 * S.p 3 := by
    calc
      (Y S ∩ P2P3sum S).card ≤ (P2P3sum S).card :=
        Finset.card_le_card Finset.inter_subset_right
      _ ≤ S.p 2 * S.p 3 := card_P2P3sum_le S
  change (Y S ∩ sumExact S.Pleft 2).card ≤ _
  omega

/-! ## 6. Proposition 4.5 on the `NS` base and the Apéry cardinality bounds -/

lemma alpha_zero_NS (S : NS) : S.alpha 0 = 1 := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have hq : 1 ≤ TauCetiPath.q S.toAddSubmonoid := by
    rw [NS.q_toAddSubmonoid]
    exact S.q_pos
  have h := TauCetiPath.alpha_zero S.toAddSubmonoid hS hq
  rw [NS.alpha_toAddSubmonoid] at h
  exact h

lemma dq_eq_sum_alpha_q4 (S : NS) (hq : S.q = 4) :
    S.dq = 1 + S.alpha 1 + S.alpha 2 + S.alpha 3 + S.alpha 4 := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have hqT : 2 ≤ TauCetiPath.q S.toAddSubmonoid := by
    rw [NS.q_toAddSubmonoid, hq]
    norm_num
  have h := TauCetiPath.proposition_4_5_dq S.toAddSubmonoid hS hqT
  rw [TauCetiPath.dqT_eq_dq, NS.dq_toAddSubmonoid] at h
  rw [NS.q_toAddSubmonoid, hq] at h
  have hsum : (∑ i ∈ Finset.range (4 + 1), TauCetiPath.alpha S.toAddSubmonoid i)
      = ∑ i ∈ Finset.range (4 + 1), S.alpha i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact NS.alpha_toAddSubmonoid S i
  rw [hsum] at h
  rw [h]
  simp [Finset.sum_range_succ, alpha_zero_NS S, add_assoc, add_comm, add_left_comm]

lemma L_card_q4_general (S : NS) (hq : S.q = 4) :
    S.L.card = 4 + 3 * S.alpha 1 + 2 * S.alpha 2 + S.alpha 3 := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have hqT : 2 ≤ TauCetiPath.q S.toAddSubmonoid := by
    rw [NS.q_toAddSubmonoid, hq]
    norm_num
  have h := TauCetiPath.proposition_4_5_L_card S.toAddSubmonoid hS hqT
  rw [NS.L_toAddSubmonoid] at h
  rw [NS.q_toAddSubmonoid, hq] at h
  have hsum : (∑ i ∈ Finset.range 4,
      (4 - i) * TauCetiPath.alpha S.toAddSubmonoid i)
      = ∑ i ∈ Finset.range 4, (4 - i) * S.alpha i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [NS.alpha_toAddSubmonoid]
  rw [hsum] at h
  rw [h]
  simp [Finset.sum_range_succ, alpha_zero_NS S]

lemma alpha_four_eq_Y_card (S : NS) (hq : S.q = 4) :
    S.alpha 4 = (Y S).card := by
  unfold NS.alpha NS.XqMinusP Y X4D
  rw [if_neg (by omega : ¬ (4 < S.q)), if_pos (by omega : (4 : ℕ) = S.q)]
  rw [hq]

lemma apery_count_lower_int (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    (1 : ℤ) + (S.p 2 : ℤ) + (S.p 3 : ℤ) + (u1 S : ℤ) + (b2 S : ℤ) +
        (w1 S : ℤ) - (o1 S : ℤ) ≤ (S.mult : ℤ) := by
  have hpq := S.p_q_add_dq
  rw [hq] at hpq
  have hdq := dq_eq_sum_alpha_q4 S hq
  have ha1 := alpha_one_eq_zero S hq hp1
  have ha2 := alpha_two_eq_p2 S hq hp1
  have ha3 := alpha_three_eq_p3_add_u1 S hq hp1
  have ha4 := alpha_four_eq_Y_card S hq
  have hcard := card_Y_add_o1_eq_b2_add_w1 S hq hp1
  have hpqZ : (S.p 4 : ℤ) + (S.dq : ℤ) = (S.mult : ℤ) := by
    exact_mod_cast hpq
  have hdqZ : (S.dq : ℤ) = 1 + (S.alpha 1 : ℤ) + (S.alpha 2 : ℤ) +
      (S.alpha 3 : ℤ) + (S.alpha 4 : ℤ) := by
    exact_mod_cast hdq
  have ha1Z : (S.alpha 1 : ℤ) = 0 := by rw [ha1]; rfl
  have ha2Z : (S.alpha 2 : ℤ) = (S.p 2 : ℤ) := by rw [ha2]
  have ha3Z : (S.alpha 3 : ℤ) = (S.p 3 : ℤ) + (u1 S : ℤ) := by
    rw [ha3]; push_cast; ring
  have ha4Z : (S.alpha 4 : ℤ) = (Y S).card := by rw [ha4]
  have hcardZ : ((Y S).card : ℤ) + (o1 S : ℤ) = (b2 S : ℤ) + (w1 S : ℤ) := by
    exact_mod_cast hcard
  have hp4 : (0 : ℤ) ≤ (S.p 4 : ℤ) := by positivity
  rw [hdqZ, ha1Z, ha2Z, ha3Z, ha4Z] at hpqZ
  omega

lemma apery_count_lower_nat (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    1 + S.p 2 + S.p 3 + u1 S + b2 S + w1 S - o1 S ≤ S.mult := by
  have h := apery_count_lower_int S hq hp1
  have hle : o1 S ≤ b2 S + w1 S := by
    have hcard := card_Y_add_o1_eq_b2_add_w1 S hq hp1
    omega
  have hle' : o1 S ≤ 1 + S.p 2 + S.p 3 + u1 S + b2 S + w1 S := by omega
  have hcast : ((1 + S.p 2 + S.p 3 + u1 S + b2 S + w1 S - o1 S : ℕ) : ℤ) =
      (1 : ℤ) + (S.p 2 : ℤ) + (S.p 3 : ℤ) + (u1 S : ℤ) + (b2 S : ℤ) +
        (w1 S : ℤ) - (o1 S : ℤ) := by
    rw [Nat.cast_sub hle']
    push_cast
    ring
  rw [← hcast] at h
  exact_mod_cast h

lemma two_rho_ge_of_w_pos (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    (hw : 0 < w1 S) :
    (1 : ℤ) + (S.p 2 : ℤ) + (S.p 3 : ℤ) + (u1 S : ℤ) + (b2 S : ℤ) +
        (2 * w1 S : ℤ) - (o1 S : ℤ) ≤ 2 * (S.rho : ℤ) := by
  have hwle := w1_le_two_rho_sub_mult S hq hp1 hw
  have hwleZ : (w1 S : ℤ) + (S.mult : ℤ) ≤ 2 * (S.rho : ℤ) := by
    have h : (w1 S : ℤ) ≤ (2 * S.rho - S.mult : ℕ) := by exact_mod_cast hwle
    have hle : S.mult ≤ 2 * S.rho := by
      have := w1_le_two_rho_sub_mult S hq hp1 hw
      omega
    rw [Nat.cast_sub hle] at h
    push_cast at h
    omega
  have hap := apery_count_lower_int S hq hp1
  omega

/-- `R_n = 3n(n-1) + C(n,3)` over `ℤ`. -/
def Rint (n : ℕ) : ℤ := 3 * (n : ℤ) * ((n : ℤ) - 1) + (Nat.choose n 3 : ℤ)

/-- The exact identity `(eq:p1eq1)` of Section 5.1. -/
lemma W0_add_choose3_eq (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) =
      (S.rho : ℤ) + Rint S.Pleft.card +
        ((S.Pleft.card : ℤ) - 4) * (u1 S : ℤ) - 4 * (w1 S : ℤ) -
        (S.Pleft.card : ℤ) * (S.p 2 : ℤ) -
        2 * (S.Pleft.card : ℤ) * (S.p 3 : ℤ) -
        4 * (b2 S : ℤ) + 4 * (o1 S : ℤ) := by
  have hW0 : S.W0 = (S.Pleft.card : ℤ) * (S.L.card : ℤ) -
      4 * (S.dq : ℤ) + (S.rho : ℤ) := by
    unfold NS.W0
    rw [hq]
    ring
  have hL := L_card_q4_general S hq
  have hdq := dq_eq_sum_alpha_q4 S hq
  have ha1 := alpha_one_eq_zero S hq hp1
  have ha2 := alpha_two_eq_p2 S hq hp1
  have ha3 := alpha_three_eq_p3_add_u1 S hq hp1
  have ha4Z := alpha_four_eq_b2_add_w1_sub_o1 S hq hp1
  have hn := Pleft_card_eq S hq hp1
  have hnZ : (S.Pleft.card : ℤ) = 1 + (S.p 2 : ℤ) + (S.p 3 : ℤ) := by
    exact_mod_cast hn
  rw [hW0, hL, hdq, ha1, ha2, ha3]
  push_cast
  rw [ha4Z, hnZ]
  simp only [Rint]
  rw [hnZ]
  ring

lemma sixC3_eq_six_choose3 (n : ℕ) :
    GeneralQ4.sixC3 (n : ℤ) = 6 * (Nat.choose n 3 : ℤ) := by
  by_cases hn : n < 3
  · interval_cases n <;> simp [GeneralQ4.sixC3, Nat.choose]
  · push_neg at hn
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    have hdesc : Nat.descFactorial n 3 = n * (n - 1) * (n - 2) := by
      simp [Nat.descFactorial]
      ring
    rw [hdesc] at h
    norm_num at h
    have hZ : ((n * (n - 1) * (n - 2) : ℕ) : ℤ) = (6 * Nat.choose n 3 : ℤ) := by
      exact_mod_cast h
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_sub hn2] at hZ
    push_cast at hZ
    simpa [GeneralQ4.sixC3, mul_comm, mul_left_comm, mul_assoc] using hZ

lemma two_mul_choose_succ_two (a : ℕ) :
    2 * Nat.choose (a + 1) 2 = a * (a + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
      have h := Nat.choose_succ_succ (a + 1) 1
      have h' : Nat.choose (a + 2) 2 = (a + 1) + Nat.choose (a + 1) 2 := by
        simpa using h
      rw [show a + 1 + 1 = a + 2 by omega, h']
      nlinarith [ih]

lemma sixR_eq_six_Rint (n : ℕ) :
    GeneralQ4.sixR (n : ℤ) = 6 * Rint n := by
  simp only [GeneralQ4.sixR, Rint]
  rw [sixC3_eq_six_choose3]
  ring

lemma wzero_core_nonneg (a b : ℕ) :
    0 ≤ Rint (a + b + 1) -
        ((a + b + 1 : ℕ) : ℤ) * (a : ℤ) -
        2 * ((a + b + 1 : ℕ) : ℤ) * (b : ℤ) -
        4 * (Nat.choose (a + 1) 2 : ℤ) -
        4 * (a : ℤ) * (b : ℤ) := by
  let aZ : ℤ := (a : ℤ)
  let bZ : ℤ := (b : ℤ)
  let nZ : ℤ := ((a + b + 1 : ℕ) : ℤ)
  let QZ : ℤ := (Nat.choose (a + 1) 2 : ℤ)
  have hnZ : nZ = aZ + bZ + 1 := by
    simp [nZ, aZ, bZ]
  have hQZ : 2 * QZ = aZ * (aZ + 1) := by
    have := two_mul_choose_succ_two a
    have hcast : ((2 * Nat.choose (a + 1) 2 : ℕ) : ℤ) = ((a * (a + 1) : ℕ) : ℤ) := by
      exact_mod_cast this
    push_cast at hcast
    simpa [QZ, aZ] using hcast
  have hsixR : GeneralQ4.sixR nZ = 6 * Rint (a + b + 1) := by
    have h := sixR_eq_six_Rint (a + b + 1)
    simpa [nZ] using h
  have hwz := GeneralQ4.wzero_identity_cleared aZ bZ
  have hge := GeneralQ4.sixC3_ge_six_mul aZ bZ (by positivity) (by positivity)
  have hbb : 0 ≤ bZ * (bZ + 1) := by positivity
  have haZ : 0 ≤ aZ := by positivity
  have hbZ : 0 ≤ bZ := by positivity
  -- polynomial rewriting
  rw [hnZ] at hsixR
  -- derive the exact expression of six times the target
  have hE6 : 6 * (Rint (a + b + 1) - nZ * aZ - 2 * nZ * bZ - 4 * QZ - 4 * aZ * bZ)
      = GeneralQ4.sixC3 (aZ + bZ + 1) + 6 * bZ * (bZ + 1 - aZ) := by
    rw [hsixR] at hwz
    -- hwz : 6*Rint - 6*nZ*aZ - 12*nZ*bZ - 12*aZ*(aZ+1) - 24*aZ*bZ = ...
    -- use 2*QZ = aZ(aZ+1)
    nlinarith [hwz, hQZ]
  have hE6ge : 0 ≤ 6 * (Rint (a + b + 1) - nZ * aZ - 2 * nZ * bZ - 4 * QZ - 4 * aZ * bZ) := by
    rw [hE6]
    have hrewrite : GeneralQ4.sixC3 (aZ + bZ + 1) + 6 * bZ * (bZ + 1 - aZ) =
        (GeneralQ4.sixC3 (aZ + bZ + 1) - 6 * aZ * bZ) + 6 * bZ * (bZ + 1) := by
      ring
    rw [hrewrite]
    exact add_nonneg (by linarith [hge]) (by positivity)
  have hEq : Rint (a + b + 1) - nZ * aZ - 2 * nZ * bZ - 4 * QZ - 4 * aZ * bZ =
      Rint (a + b + 1) - ((a + b + 1 : ℕ) : ℤ) * (a : ℤ) -
        2 * ((a + b + 1 : ℕ) : ℤ) * (b : ℤ) -
        4 * (Nat.choose (a + 1) 2 : ℤ) -
        4 * (a : ℤ) * (b : ℤ) := by
    rfl
  rw [← hEq]
  nlinarith [hE6ge]

lemma o1_le_w1 (S : NS) : o1 S ≤ w1 S := by
  unfold o1 w1
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_inter] at hx ⊢
  exact ⟨hx.1.1, hx.2⟩

lemma W0_add_choose3_nonneg_of_w_zero (S : NS) (hq : S.q = 4)
    (hp1 : S.p 1 = 1) (hw : w1 S = 0) :
    0 ≤ S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) := by
  have hW := W0_add_choose3_eq S hq hp1
  have ho : o1 S = 0 := by
    have hle := o1_le_w1 S
    omega
  have hu := u1_le_choose S
  have hb2 := b2_le_choose_sub_u1_add S hq hp1
  have hn' : S.Pleft.card = S.p 2 + S.p 3 + 1 := by
    have := Pleft_card_eq S hq hp1
    omega
  have hb2Z : (b2 S : ℤ) ≤
      (Nat.choose (S.p 2 + 1) 2 : ℤ) - (u1 S : ℤ) +
        (S.p 2 : ℤ) * (S.p 3 : ℤ) := by
    have hcast : ((b2 S : ℕ) : ℤ) ≤
        ((Nat.choose (S.p 2 + 1) 2 - u1 S + S.p 2 * S.p 3 : ℕ) : ℤ) := by
      exact_mod_cast hb2
    rw [Nat.cast_add, Nat.cast_sub hu] at hcast
    push_cast at hcast
    exact hcast
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  have hu0 : (0 : ℤ) ≤ (u1 S : ℤ) := by positivity
  have hn0 : (0 : ℤ) ≤ (S.Pleft.card : ℤ) := by positivity
  have hnu : (0 : ℤ) ≤ (S.Pleft.card : ℤ) * (u1 S : ℤ) :=
    mul_nonneg hn0 hu0
  have hnZ : (S.Pleft.card : ℤ) = (S.p 2 : ℤ) + (S.p 3 : ℤ) + 1 := by
    rw [hn']
    push_cast
    ring
  have hnu' : (0 : ℤ) ≤ ((S.p 2 : ℤ) + (S.p 3 : ℤ) + 1) * (u1 S : ℤ) := by
    rw [← hnZ]
    exact hnu
  have hcast_sum : ((S.p 2 + S.p 3 + 1 : ℕ) : ℤ) =
      (S.p 2 : ℤ) + (S.p 3 : ℤ) + 1 := by push_cast; ring
  let E : ℤ := Rint (S.p 2 + S.p 3 + 1) -
      ((S.p 2 + S.p 3 + 1 : ℕ) : ℤ) * (S.p 2 : ℤ) -
      2 * ((S.p 2 + S.p 3 + 1 : ℕ) : ℤ) * (S.p 3 : ℤ) -
      4 * (Nat.choose (S.p 2 + 1) 2 : ℤ) -
      4 * (S.p 2 : ℤ) * (S.p 3 : ℤ)
  have hE : 0 ≤ E := wzero_core_nonneg (S.p 2) (S.p 3)
  have hlower : E ≤ S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) := by
    rw [hW, hn', hw, ho]
    push_cast
    simp only [E]
    nlinarith [hb2Z, hrho, hu0, hn0, hnu', hcast_sum]
  linarith

lemma p2_pos_of_w_pos (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    (hw : 0 < w1 S) : 1 ≤ S.p 2 := by
  have hnonempty : (Y S ∩ sumExact S.Pleft 3).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [w1, h] at hw
  rcases hnonempty with ⟨x, hx⟩
  have hxP2 := Y_inter_sumExact_Pleft_three_subset_P2 S hq hp1 hx
  rcases mem_sumExact_three.mp hxP2 with ⟨a, ha, b, hb, c, hc, -⟩
  have hcardpos : 0 < (P2 S).card := Finset.card_pos.mpr ⟨a, ha⟩
  simpa [NS.p, P2] using hcardpos

lemma W0_add_choose3_nonneg_of_w_pos (S : NS) (hq : S.q = 4)
    (hp1 : S.p 1 = 1) (hw : 0 < w1 S)
    (hmac : 3 * w1 S ≤ (S.Pleft.card + 1) * u1 S) :
    0 ≤ S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) := by
  let aZ : ℤ := (S.p 2 : ℤ)
  let bZ : ℤ := (S.p 3 : ℤ)
  let uZ : ℤ := (u1 S : ℤ)
  let wZ : ℤ := (w1 S : ℤ)
  let b2Z₀ : ℤ := (b2 S : ℤ)
  let oZ : ℤ := (o1 S : ℤ)
  let QZ : ℤ := (Nat.choose (S.p 2 + 1) 2 : ℤ)
  let nZ : ℤ := ((S.p 2 + S.p 3 + 1 : ℕ) : ℤ)
  have haPos : (1 : ℤ) ≤ aZ := by
    have := p2_pos_of_w_pos S hq hp1 hw
    change (1 : ℤ) ≤ (S.p 2 : ℤ)
    exact_mod_cast this
  have hbNZ : (0 : ℤ) ≤ bZ := by positivity
  have hu0 : (0 : ℤ) ≤ uZ := by positivity
  have hw0 : (0 : ℤ) ≤ wZ := by positivity
  have ho0 : (0 : ℤ) ≤ oZ := by positivity
  have hb20 : (0 : ℤ) ≤ b2Z₀ := by positivity
  have hQZ : 2 * QZ = aZ * (aZ + 1) := by
    have := two_mul_choose_succ_two (S.p 2)
    have hcast : ((2 * Nat.choose (S.p 2 + 1) 2 : ℕ) : ℤ) =
        ((S.p 2 * (S.p 2 + 1) : ℕ) : ℤ) := by
      exact_mod_cast this
    push_cast at hcast
    simpa [QZ, aZ] using hcast
  have hnZ : ((S.Pleft.card : ℕ) : ℤ) = nZ := by
    have hn' : S.Pleft.card = S.p 2 + S.p 3 + 1 := by
      have := Pleft_card_eq S hq hp1
      omega
    rw [hn']
  have hnZ' : nZ = aZ + bZ + 1 := by
    simp [nZ, aZ, bZ]
  have hmacZ : 3 * wZ ≤ (nZ + 1) * uZ := by
    have h : 3 * w1 S ≤ (S.Pleft.card + 1) * u1 S := hmac
    have hcast : ((3 * w1 S : ℕ) : ℤ) ≤ (((S.Pleft.card + 1) * u1 S : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at hcast
    have h1 : ((S.Pleft.card : ℤ) + 1) = nZ + 1 := by
      rw [← hnZ]
    rw [h1] at hcast
    simpa [wZ, uZ] using hcast
  have huB : uZ ≤ QZ := by
    have h := u1_le_choose S
    have hcast : ((u1 S : ℕ) : ℤ) ≤ ((Nat.choose (S.p 2 + 1) 2 : ℕ) : ℤ) := by
      exact_mod_cast h
    simpa [uZ, QZ] using hcast
  have hb2B : b2Z₀ ≤ QZ - uZ + aZ * bZ := by
    have h := b2_le_choose_sub_u1_add S hq hp1
    have hcast : ((b2 S : ℕ) : ℤ) ≤
        ((Nat.choose (S.p 2 + 1) 2 - u1 S + S.p 2 * S.p 3 : ℕ) : ℤ) := by
      exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_sub (u1_le_choose S)] at hcast
    push_cast at hcast
    simpa [b2Z₀, QZ, uZ, aZ, bZ] using hcast
  have h2rho := two_rho_ge_of_w_pos S hq hp1 hw
  have hW := W0_add_choose3_eq S hq hp1
  have hsixR : GeneralQ4.sixR (aZ + bZ + 1) =
      6 * Rint (S.p 2 + S.p 3 + 1) := by
    have h := sixR_eq_six_Rint (S.p 2 + S.p 3 + 1)
    have harg : ((S.p 2 + S.p 3 + 1 : ℕ) : ℤ) = aZ + bZ + 1 := by
      simp [aZ, bZ]
    rw [← harg]
    exact h
  have hpoly := GeneralQ4.K3Q_identity_cleared aZ bZ
  have hpolypos := GeneralQ4.K3Q_polynomial_pos aZ bZ haPos hbNZ
  -- normalize the identity for `W`
  have hW' : S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) =
      (S.rho : ℤ) + Rint (S.p 2 + S.p 3 + 1) +
        (nZ - 4) * uZ - 4 * wZ - nZ * aZ - 2 * nZ * bZ -
        4 * b2Z₀ + 4 * oZ := by
    have hn' : S.Pleft.card = S.p 2 + S.p 3 + 1 := by
      have := Pleft_card_eq S hq hp1
      omega
    have h := hW
    rw [hn'] at h ⊢
    push_cast at h ⊢
    simpa [nZ, aZ, bZ, uZ, wZ, b2Z₀, oZ] using h
  have htarget_pos : 0 < S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) := by
    -- the polynomial identity and positivity force strict positivity
    have hρ := two_rho_ge_of_w_pos S hq hp1 hw
    -- express in the local variables
    have hρ' : (1 : ℤ) + aZ + bZ + uZ + b2Z₀ + 2 * wZ - oZ ≤ 2 * (S.rho : ℤ) := by
      simpa [aZ, bZ, uZ, b2Z₀, wZ, oZ] using hρ
    nlinarith [hW', hρ', hb2B, hmacZ, huB, hQZ, hsixR, hpoly, hpolypos,
      haPos, hbNZ, hu0, hw0, ho0, hb20, hnZ']
  linarith

/-! ## 7. The actual monomial quotient for the `H₁'` sequence -/

/-- Bad monomials for the quotient `R_A / (J_Ap + (t^μ q² : μ ∈ 2A, μ ≥ c))`. -/
def p1Bad (S : NS) (A : Finset ℕ) (j ν : ℕ) : Prop :=
  apBad S j ν ∨ highTwoMultiple S A j ν

lemma highTwoMultiple_add {S : NS} {A : Finset ℕ} (hA : ∀ a ∈ A, a ∈ S)
    {p q : ℕ × ℕ} (hp : p.2 ∈ sumExact A p.1)
    (hq : q.2 ∈ sumExact A q.1) (hb : highTwoMultiple S A q.1 q.2) :
    highTwoMultiple S A (p + q).1 (p + q).2 := by
  rcases hb with ⟨hqdeg, μ, hμ, hμc, γ, hγ, hμγ⟩
  refine ⟨?_, μ, hμ, hμc, γ + p.2, ?_, ?_⟩
  · simp only [Prod.fst_add]
    omega
  · have hsum := sumExact_add_mem hγ hp
    have hdeg : (q.1 - 2) + p.1 = (p + q).1 - 2 := by
      simp only [Prod.fst_add]
      omega
    rwa [hdeg] at hsum
  · simp only [Prod.snd_add]
    omega

lemma p1Bad_add {S : NS} {A : Finset ℕ} (hA : ∀ a ∈ A, a ∈ S)
    {p q : ℕ × ℕ} (hp : p.2 ∈ sumExact A p.1)
    (hq : q.2 ∈ sumExact A q.1) (hb : p1Bad S A q.1 q.2) :
    p1Bad S A (p + q).1 (p + q).2 := by
  rcases hb with h | h
  · exact Or.inl (apBad_add hA hp hq h)
  · exact Or.inr (highTwoMultiple_add hA hp hq h)

lemma p1Bad_factor (S : NS) :
    ∀ {a b : exactSubmonoid S.Pleft},
      a + b ∈ exactGood S.Pleft (p1Bad S S.Pleft) →
        b ∈ exactGood S.Pleft (p1Bad S S.Pleft) :=
  exactGood_factor (fun {p q} hp hq hbad =>
    p1Bad_add (Pleft_subset_S S) hp hq hbad)

/-- The actual monomial quotient algebra for the `H₁'` sequence in the
`p₁ = 1` case. -/
noncomputable abbrev P1Quotient (K : Type*) [Field K] (S : NS) :=
  ExactMonomialQuotient K S.Pleft (p1Bad S S.Pleft)

/-- Canonical monomial basis of `P1Quotient`. -/
noncomputable def p1QuotientBasis (K : Type*) [Field K] (S : NS) :
    Module.Basis
      (Σ j : ℕ, {ν : ℕ // ν ∈ exactSurvivors S.Pleft (p1Bad S S.Pleft) j}) K
      (P1Quotient K S) :=
  exactQuotientBasis K S.Pleft (p1Bad S S.Pleft) (p1Bad_factor S)

noncomputable def p1Survivors (S : NS) (j : ℕ) : Finset ℕ := by
  classical
  exact (ordinarySurvivors S S.Pleft j).filter
    (fun ν => ¬ highTwoMultiple S S.Pleft j ν)

lemma exactSurvivors_p1Bad_eq (S : NS) (j : ℕ) :
    exactSurvivors S.Pleft (p1Bad S S.Pleft) j = p1Survivors S j := by
  classical
  ext ν
  simp only [mem_exactSurvivors, p1Survivors, ordinarySurvivors, Finset.mem_filter]
  constructor
  · rintro ⟨hsum, hnotbad⟩
    have hnotap : ¬ apBad S j ν := fun h => hnotbad (Or.inl h)
    have hνS : ν ∈ S := sumExact_subset_of_subset (Pleft_subset_S S) hsum
    have hIsAp : S.IsApery ν := by
      refine ⟨hνS, ?_⟩
      by_cases hlt : ν < S.mult
      · exact Or.inl hlt
      · exact Or.inr (fun hsub => hnotap ⟨Nat.le_of_not_gt hlt, hsub⟩)
    exact ⟨⟨hsum, hIsAp⟩, fun h => hnotbad (Or.inr h)⟩
  · rintro ⟨⟨hsum, hIsAp⟩, hnothi⟩
    refine ⟨hsum, ?_⟩
    rintro (hap | hhi)
    · rcases hIsAp.2 with hlt | hnot
      · exact absurd hap.1 (Nat.not_le_of_gt hlt)
      · exact hnot hap.2
    · exact hnothi hhi

lemma card_exactSurvivors_p1Bad (S : NS) (j : ℕ) :
    (exactSurvivors S.Pleft (p1Bad S S.Pleft) j).card = H1'Card S S.Pleft j := by
  rw [exactSurvivors_p1Bad_eq]
  rfl

lemma p1Quotient_generated_in_degree_one (K : Type*) [Field K] (S : NS) :
    Algebra.adjoin K (exactDegreeOneGenerators K S.Pleft (p1Bad S S.Pleft)) = ⊤ :=
  exactQuotient_generated_in_degree_one K S.Pleft (p1Bad S S.Pleft)

lemma P2_disjoint_P3 (S : NS) : Disjoint (P2 S) (P3 S) := by
  rw [Finset.disjoint_left]
  intro x hx2 hx3
  have h2 := ((S.mem_Plevel).1 hx2).2.1
  have h3 := ((S.mem_Plevel).1 hx3).2.1
  have heq := inLevel_unique h2 h3
  omega

lemma p1Survivors_one_eq (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    p1Survivors S 1 = P2 S ∪ P3 S := by
  classical
  ext x
  simp only [p1Survivors, ordinarySurvivors, mem_sumExact_one, Finset.mem_filter,
    Finset.mem_union]
  constructor
  · rintro ⟨⟨hxPleft, hxAp⟩, -⟩
    rcases mem_Pleft_cases S hq hp1 hxPleft with h | h2 | h3
    · subst h
      exact absurd hxAp (not_isApery_mult S)
    · exact Or.inl h2
    · exact Or.inr h3
  · intro hx
    rcases hx with hx2 | hx3
    · have hP := P2_subset_Pleft S hq hp1 x hx2
      have hA := P2_isApery hx2
      refine ⟨⟨hP, hA⟩, ?_⟩
      intro h2
      unfold highTwoMultiple at h2
      omega
    · have hP := P3_subset_Pleft S hq hp1 x hx3
      have hA := P3_isApery hx3
      refine ⟨⟨hP, hA⟩, ?_⟩
      intro h2
      unfold highTwoMultiple at h2
      omega

lemma H1'Card_one_eq (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    H1'Card S S.Pleft 1 = S.p 2 + S.p 3 := by
  rw [← card_exactSurvivors_p1Bad S 1, exactSurvivors_p1Bad_eq,
    p1Survivors_one_eq S hq hp1,
    Finset.card_union_of_disjoint (P2_disjoint_P3 S)]
  simp [NS.p, P2, P3]

lemma p1Survivors_two_eq (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    p1Survivors S 2 = S.Xlevel 3 ∩ sumExact (P2 S) 2 := by
  classical
  ext x
  simp only [p1Survivors, ordinarySurvivors, Finset.mem_filter,
    Finset.mem_inter]
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  constructor
  · rintro ⟨⟨hxsum, hxAp⟩, hnh⟩
    have hxS : x ∈ S := sumExact_subset_of_subset (Pleft_subset_S S) hxsum
    have hxge : S.mult ≤ x := by
      have hge := sumExact_ge (A := S.Pleft) (m := S.mult)
        (fun a ha => Pleft_ge_mult S ha) hxsum
      omega
    have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      rintro ⟨-, hsub⟩
      rcases hxAp.2 with hlt | hnot
      · omega
      · exact hnot hsub
    have hx23 := sumExact_erase_mult (Pleft_subset_S S) hxsum hnotap
    rw [Pleft_erase_mult_eq S hq hp1] at hx23
    have hxlt : x < 4 * S.mult - S.rho := by
      by_contra hge
      have hcx : S.conductor ≤ x := by omega
      exact hnh (by
        unfold highTwoMultiple
        refine ⟨by norm_num, x, hxsum, hcx, 0, mem_sumExact_zero.mpr rfl, ?_⟩
        omega)
    have hxP2 := sumExact_two_P2P3_subset_P2_of_lt S hx23 hxlt
    have hxlow : 3 * S.mult - S.rho ≤ x := by
      have hge := sumExact_ge (A := P2 S) (m := 2 * S.mult - S.rho)
        (fun a ha => P2_ge ha) hxP2
      omega
    have hxlev : S.inLevel 3 x := by
      unfold NS.inLevel
      exact ⟨hxlow, hxlt⟩
    have hxX3 : x ∈ S.Xlevel 3 := by
      rw [S.mem_Xlevel]
      exact ⟨(S.mem_apery).2 hxAp, hxlev⟩
    exact ⟨hxX3, hxP2⟩
  · rintro ⟨hxX3, hxP2⟩
    have hxAp := Xlevel_isApery hxX3
    have hxsum : x ∈ sumExact S.Pleft 2 :=
      sumExact_mono_subset (P2_subset_Pleft S hq hp1) hxP2
    refine ⟨⟨hxsum, hxAp⟩, ?_⟩
    intro hbad
    unfold highTwoMultiple at hbad
    rcases hbad with ⟨-, μ, hμ, hμc, γ, hγ, hμγ⟩
    have hγ0 : γ = 0 := mem_sumExact_zero.mp hγ
    have hμeq : μ = x := by omega
    have hup : x < 4 * S.mult - S.rho := ((S.mem_Xlevel).1 hxX3).2.2
    omega

lemma H1'Card_two_eq (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    H1'Card S S.Pleft 2 = u1 S := by
  rw [← card_exactSurvivors_p1Bad S 2, exactSurvivors_p1Bad_eq,
    p1Survivors_two_eq S hq hp1]
  rfl

lemma p1Survivors_three_eq (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    p1Survivors S 3 = Y S ∩ sumExact S.Pleft 3 := by
  classical
  ext x
  simp only [p1Survivors, ordinarySurvivors, Finset.mem_filter,
    Finset.mem_inter]
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  constructor
  · rintro ⟨⟨hxsum, hxAp⟩, hnh⟩
    have hxS : x ∈ S := sumExact_subset_of_subset (Pleft_subset_S S) hxsum
    have hxge : S.mult ≤ x := by
      have hge := sumExact_ge (A := S.Pleft) (m := S.mult)
        (fun a ha => Pleft_ge_mult S ha) hxsum
      omega
    have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      rintro ⟨-, hsub⟩
      rcases hxAp.2 with hlt | hnot
      · omega
      · exact hnot hsub
    have hx23 := sumExact_erase_mult (Pleft_subset_S S) hxsum hnotap
    rw [Pleft_erase_mult_eq S hq hp1] at hx23
    have hxge23 := sumExact_ge (A := P2 S ∪ P3 S) (m := 2 * S.mult - S.rho)
      (fun a ha => P2P3_ge ha) hx23
    have hxgec : S.conductor ≤ x := by
      have hcomp : 3 * (2 * S.mult - S.rho) = 6 * S.mult - 3 * S.rho := by omega
      omega
    have hxup := S.apery_lt_conductor_add_mult hxAp
    have hxlev : S.inLevel 4 x := by
      rw [← hq, S.inLevel_q_iff]
      exact ⟨hxgec, hxup⟩
    have hxX4 : x ∈ S.Xlevel 4 := by
      rw [S.mem_Xlevel]
      exact ⟨(S.mem_apery).2 hxAp, hxlev⟩
    have hxnp : x ∉ S.primitives := by
      intro hxP
      have hxPrim := (S.mem_primitives).1 hxP
      exact (sumExact_not_primitive
        (fun a ha => Pleft_pos S ha) (Pleft_subset_S S)
        (by norm_num : 2 ≤ 3) hxsum) hxPrim
    exact ⟨(mem_Y_iff).2 ⟨hxX4, hxnp⟩, hxsum⟩
  · rintro ⟨hxY, hxsum⟩
    have hxAp := Y_isApery hxY
    refine ⟨⟨hxsum, hxAp⟩, ?_⟩
    intro hbad
    unfold highTwoMultiple at hbad
    rcases hbad with ⟨-, μ, hμ, hμc, γ, hγ, hμγ⟩
    have hγ' : γ ∈ sumExact S.Pleft 1 := by simpa using hγ
    have hγmem : γ ∈ S.Pleft := mem_sumExact_one.mp hγ'
    have hγge := Pleft_ge_mult S hγmem
    have hup := Y_lt_conductor_add_mult hxY
    omega

lemma H1'Card_three_eq (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    H1'Card S S.Pleft 3 = w1 S := by
  rw [← card_exactSurvivors_p1Bad S 3, exactSurvivors_p1Bad_eq,
    p1Survivors_three_eq S hq hp1]
  rfl

lemma p1Survivors_four_eq_empty (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    p1Survivors S 4 = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  simp only [p1Survivors, ordinarySurvivors, Finset.mem_filter] at hx
  rcases hx with ⟨⟨hxsum, hxAp⟩, -⟩
  have hxge : S.mult ≤ x := by
    have hge := sumExact_ge (A := S.Pleft) (m := S.mult)
      (fun a ha => Pleft_ge_mult S ha) hxsum
    omega
  have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    rintro ⟨-, hsub⟩
    rcases hxAp.2 with hlt | hnot
    · omega
    · exact hnot hsub
  have hx23 := sumExact_erase_mult (Pleft_subset_S S) hxsum hnotap
  rw [Pleft_erase_mult_eq S hq hp1] at hx23
  have hge23 := sumExact_ge (A := P2 S ∪ P3 S) (m := 2 * S.mult - S.rho)
    (fun a ha => P2P3_ge ha) hx23
  have hup := apery_lt_five_mul_sub_rho hq hxAp
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hcomp : 4 * (2 * S.mult - S.rho) = 8 * S.mult - 4 * S.rho := by omega
  omega

lemma H1'Card_four_eq_zero (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    H1'Card S S.Pleft 4 = 0 := by
  rw [← card_exactSurvivors_p1Bad S 4, exactSurvivors_p1Bad_eq,
    p1Survivors_four_eq_empty S hq hp1]
  simp

lemma H1'Card_ge_five_eq_zero (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    {j : ℕ} (hj : 5 ≤ j) : H1'Card S S.Pleft j = 0 :=
  H1'Card_ge_five hq (fun a ha => Pleft_ge_mult S ha) hj

/-! ## 8. Condensed Macaulay consequence and the `p₁ = 1` theorem -/

lemma three_w_le_of_condensed (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    (M : GeneralQ4Infrastructure.CondensedMacaulay
      (fun r => (H1'Card S S.Pleft r : ℝ)))
    (N : GeneralQ4Infrastructure.BinomialNormalForms
      (fun r => (H1'Card S S.Pleft r : ℝ))) :
    3 * w1 S ≤ (S.Pleft.card + 1) * u1 S := by
  have hform1 := H1'Card_one_eq S hq hp1
  have hform2 := H1'Card_two_eq S hq hp1
  have hform3 := H1'Card_three_eq S hq hp1
  have hn : S.Pleft.card = 1 + S.p 2 + S.p 3 := Pleft_card_eq S hq hp1
  have hh1 : (((H1'Card S S.Pleft 1 : ℕ) : ℝ)) = (S.Pleft.card : ℝ) - 1 := by
    rw [hform1]
    have h : S.Pleft.card = (S.p 2 + S.p 3) + 1 := by omega
    rw [h]
    push_cast
    ring
  have hm := GeneralQ4Infrastructure.three_mul_le_shifted
    (fun r => H1'Card S S.Pleft r) S.Pleft.card M N hh1
  rwa [hform3, hform2] at hm

theorem p1_eq_one_branch (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    (M : GeneralQ4Infrastructure.CondensedMacaulay
      (fun r => (H1'Card S S.Pleft r : ℝ)))
    (N : GeneralQ4Infrastructure.BinomialNormalForms
      (fun r => (H1'Card S S.Pleft r : ℝ))) :
    S.W0 ≥ -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) := by
  by_cases hw : w1 S = 0
  · have h := W0_add_choose3_nonneg_of_w_zero S hq hp1 hw
    linarith
  · have hwpos : 0 < w1 S := Nat.pos_of_ne_zero hw
    have hmac := three_w_le_of_condensed S hq hp1 M N
    have h := W0_add_choose3_nonneg_of_w_pos S hq hp1 hwpos hmac
    linarith

theorem p1_eq_one_branch_add_choose3 (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    (M : GeneralQ4Infrastructure.CondensedMacaulay
      (fun r => (H1'Card S S.Pleft r : ℝ)))
    (N : GeneralQ4Infrastructure.BinomialNormalForms
      (fun r => (H1'Card S S.Pleft r : ℝ))) :
    0 ≤ S.W0 + (Nat.choose S.Pleft.card 3 : ℤ) := by
  have h := p1_eq_one_branch S hq hp1 M N
  linarith

/-- Explicit `H₁'` sequence `(1, n-1, u, w, 0, …)` of the `p₁ = 1` case. -/
def p1Hilbert (n u w : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => n - 1
  | 2 => u
  | 3 => w
  | _ => 0

lemma H1'Card_eq_p1Hilbert (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    H1'Card S S.Pleft = p1Hilbert S.Pleft.card (u1 S) (w1 S) := by
  funext j
  by_cases h0 : j = 0
  · subst j; simp [p1Hilbert]
  · by_cases h1 : j = 1
    · subst j
      rw [H1'Card_one_eq S hq hp1]
      have hn := Pleft_card_eq S hq hp1
      have hle : 1 ≤ S.Pleft.card := by omega
      simp [p1Hilbert, hle, hn]
      omega
    · by_cases h2 : j = 2
      · subst j; simp [p1Hilbert, H1'Card_two_eq S hq hp1]
      · by_cases h3 : j = 3
        · subst j; simp [p1Hilbert, H1'Card_three_eq S hq hp1]
        · by_cases h4 : j = 4
          · subst j; simp [p1Hilbert, H1'Card_four_eq_zero S hq hp1]
          · have hj5 : 5 ≤ j := by omega
            simp [p1Hilbert, H1'Card_ge_five_eq_zero S hq hp1 hj5]

theorem p1_eq_one_branch_explicit (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    (M : GeneralQ4Infrastructure.CondensedMacaulay
      (fun r => (p1Hilbert S.Pleft.card (u1 S) (w1 S) r : ℝ)))
    (N : GeneralQ4Infrastructure.BinomialNormalForms
      (fun r => (p1Hilbert S.Pleft.card (u1 S) (w1 S) r : ℝ))) :
    S.W0 ≥ -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) := by
  have hH := H1'Card_eq_p1Hilbert S hq hp1
  have M' : GeneralQ4Infrastructure.CondensedMacaulay
      (fun r => (H1'Card S S.Pleft r : ℝ)) := by
    have hfun : (fun r => (H1'Card S S.Pleft r : ℝ)) =
        (fun r => (p1Hilbert S.Pleft.card (u1 S) (w1 S) r : ℝ)) := by
      funext r
      rw [hH]
    rwa [hfun]
  have N' : GeneralQ4Infrastructure.BinomialNormalForms
      (fun r => (H1'Card S S.Pleft r : ℝ)) := by
    have hfun : (fun r => (H1'Card S S.Pleft r : ℝ)) =
        (fun r => (p1Hilbert S.Pleft.card (u1 S) (w1 S) r : ℝ)) := by
      funext r
      rw [hH]
    rwa [hfun]
  exact p1_eq_one_branch S hq hp1 M' N'

/-! ## 9. Transport to the TauCeti `AddSubmonoid ℕ` base -/

lemma p_profile_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (j : ℕ) :
    (TauCetiPath.toNS S hS hproper).p j = TauCetiPath.p S j := by
  unfold NS.p TauCetiPath.p
  have h := NS.Plevel_toAddSubmonoid (TauCetiPath.toNS S hS hproper) j
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  rw [← h]

theorem p1_eq_one_branch_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) (hq : TauCetiPath.q S = 4)
    (hp1 : TauCetiPath.p S 1 = 1)
    (M : GeneralQ4Infrastructure.CondensedMacaulay
      (fun r => (H1'Card (TauCetiPath.toNS S hS hproper)
        (TauCetiPath.toNS S hS hproper).Pleft r : ℝ)))
    (N : GeneralQ4Infrastructure.BinomialNormalForms
      (fun r => (H1'Card (TauCetiPath.toNS S hS hproper)
        (TauCetiPath.toNS S hS hproper).Pleft r : ℝ))) :
    TauCetiPath.W0 S ≥ -((Nat.choose (TauCetiPath.nLeft S) 3 : ℕ) : ℤ) := by
  let S' := TauCetiPath.toNS S hS hproper
  have hq' : S'.q = 4 := by
    rw [TauCetiPath.q_toNS]
    exact hq
  have hp1' : S'.p 1 = 1 := by
    rw [p_profile_toNS S hS hproper 1]
    exact hp1
  have h := p1_eq_one_branch S' hq' hp1' M N
  have hW : S'.W0 = TauCetiPath.W0 S := TauCetiPath.W0_toNS S hS hproper
  have hP : S'.Pleft = TauCetiPath.Pleft S := TauCetiPath.Pleft_toNS S hS hproper
  have hn : S'.Pleft.card = TauCetiPath.nLeft S := by
    unfold TauCetiPath.nLeft
    rw [hP]
  rw [hW, hn] at h
  exact h

#print axioms H1'Card_eq_p1Hilbert
#print axioms three_w_le_of_condensed
#print axioms p1_eq_one_branch
#print axioms p1_eq_one_branch_explicit
#print axioms p1_eq_one_branch_tauCeti
#print axioms p1Quotient_generated_in_degree_one
#print axioms card_exactSurvivors_p1Bad

/-- The `p₁ = 1` branch reduced to the single degree-three band inequality
`3 · |Y ∩ 3A| ≤ (|P ∩ L| + 1) · |X₃ ∩ 2P₂|`. -/
theorem p1_eq_one_branch_of_band (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    (hband : 3 * w1 S ≤ (S.Pleft.card + 1) * u1 S) :
    S.W0 ≥ -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) := by
  by_cases hw : w1 S = 0
  · have h := W0_add_choose3_nonneg_of_w_zero S hq hp1 hw
    linarith
  · have hwpos : 0 < w1 S := Nat.pos_of_ne_zero hw
    have h := W0_add_choose3_nonneg_of_w_pos S hq hp1 hwpos hband
    linarith

theorem p1_eq_one_branch_tauCeti_of_band (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤)
    (hq : TauCetiPath.q S = 4) (hp1 : TauCetiPath.p S 1 = 1)
    (hband : 3 * w1 (TauCetiPath.toNS S hS hproper) ≤
      ((TauCetiPath.toNS S hS hproper).Pleft.card + 1) *
        u1 (TauCetiPath.toNS S hS hproper)) :
    TauCetiPath.W0 S ≥ -((Nat.choose (TauCetiPath.nLeft S) 3 : ℕ) : ℤ) := by
  let S' := TauCetiPath.toNS S hS hproper
  have hq' : S'.q = 4 := by
    rw [TauCetiPath.q_toNS]
    exact hq
  have hp1' : S'.p 1 = 1 := by
    rw [p_profile_toNS S hS hproper 1]
    exact hp1
  have h := p1_eq_one_branch_of_band S' hq' hp1' hband
  have hW : S'.W0 = TauCetiPath.W0 S := TauCetiPath.W0_toNS S hS hproper
  have hP : S'.Pleft = TauCetiPath.Pleft S := TauCetiPath.Pleft_toNS S hS hproper
  have hn : S'.Pleft.card = TauCetiPath.nLeft S := by
    unfold TauCetiPath.nLeft
    rw [hP]
  rw [hW, hn] at h
  exact h

#print axioms p1_eq_one_branch_of_band
#print axioms p1_eq_one_branch_tauCeti_of_band

/-! ## 10. The degree-three band inequality from `ValueBand` -/

open NumericalSemigroup.HilbertBand NumericalSemigroup.ValueBand

noncomputable def Bset (S : NS) : Finset ℕ := P2 S ∪ P3 S

noncomputable def genB (S : NS) : Fin (Bset S).card → ℕ :=
  fun i => ((Bset S).equivFin.symm i).1

lemma genB_mem_B (S : NS) (i : Fin (Bset S).card) : genB S i ∈ Bset S :=
  ((Bset S).equivFin.symm i).2

lemma exists_genB_of_mem_B (S : NS) {b : ℕ} (hb : b ∈ Bset S) :
    ∃ i : Fin (Bset S).card, genB S i = b := by
  refine ⟨(Bset S).equivFin ⟨b, hb⟩, ?_⟩
  simp [genB]

lemma Bset_card (S : NS) : (Bset S).card = S.p 2 + S.p 3 := by
  unfold Bset
  rw [Finset.card_union_of_disjoint (P2_disjoint_P3 S)]
  simp [NS.p, P2, P3]

lemma genB_mem_Pleft (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    (i : Fin (Bset S).card) : genB S i ∈ S.Pleft := by
  have hb := genB_mem_B S i
  rcases Finset.mem_union.mp hb with h2 | h3
  · exact P2_subset_Pleft S hq hp1 _ h2
  · exact P3_subset_Pleft S hq hp1 _ h3

lemma genB_mem_S (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    (i : Fin (Bset S).card) : genB S i ∈ S :=
  Pleft_subset_S S _ (genB_mem_Pleft S hq hp1 i)

lemma genB_pos (S : NS) (i : Fin (Bset S).card) : 0 < genB S i :=
  P2P3_pos (genB_mem_B S i)

lemma monValue_genB_mem_sumExact_B (S : NS) :
    ∀ (d : ℕ) (a : MonD (Bset S).card d),
      monValue (genB S) a ∈ sumExact (Bset S) d := by
  intro d
  induction d with
  | zero =>
      intro a
      have ha0 : a.val = fun _ => 0 := by
        funext i
        by_contra hne
        have hpos : 0 < a.val i := Nat.pos_of_ne_zero hne
        have hdeg := a.2
        unfold LocalLYM.deg at hdeg
        have hle : a.val i ≤ ∑ j, a.val j :=
          Finset.single_le_sum (f := a.val) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hval : monValue (genB S) a = 0 := by
        simp [monValue, ha0]
      rw [hval]
      exact mem_sumExact_zero.mpr rfl
  | succ d ih =>
      intro a
      have hdeg : LocalLYM.deg a.val = d + 1 := a.2
      have hex : ∃ i : Fin (Bset S).card, 0 < a.val i := by
        by_contra h
        push_neg at h
        unfold LocalLYM.deg at hdeg
        have hsum0 : ∑ i : Fin (Bset S).card, a.val i = 0 :=
          Finset.sum_eq_zero (fun i _ => by have := h i; omega)
        omega
      rcases hex with ⟨i, hi⟩
      let a' : MonD (Bset S).card d :=
        ⟨LocalLYM.decAt a.val i, by
          unfold LocalLYM.deg at hdeg ⊢
          have := LocalLYM.deg_decAt (a := a.val) (i := i) hi
          unfold LocalLYM.deg at this
          omega⟩
      have hseq : a = addUnit i a' := by
        apply MonD.ext
        funext j
        by_cases hji : j = i
        · subst hji
          simp [a', addUnit_val, LocalLYM.decAt_self]
          omega
        · simp [a', addUnit_val, LocalLYM.decAt_of_ne a.val hji, Function.update_of_ne hji]
      have hadd : monValue (genB S) a = monValue (genB S) a' + genB S i := by
        rw [hseq, monValue_addUnit]
      rw [hadd]
      have hprev := ih a'
      have hgen : genB S i ∈ Bset S := genB_mem_B S i
      have hsum := sumExact_add_mem hprev (mem_sumExact_one.mpr hgen)
      simpa [Nat.add_comm] using hsum

lemma mem_p1Survivors_iff (S : NS) (d x : ℕ) :
    x ∈ p1Survivors S d ↔
      x ∈ sumExact S.Pleft d ∧ S.IsApery x ∧
        ¬ highTwoMultiple S S.Pleft d x := by
  classical
  simp only [p1Survivors, ordinarySurvivors, Finset.mem_filter]
  tauto

lemma p1Survivors_subset_sumExact_B (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    {d x : ℕ} (hx : x ∈ p1Survivors S d) : x ∈ sumExact (Bset S) d := by
  have hx' := (by
    simpa [mem_p1Survivors_iff] using hx :
      x ∈ sumExact S.Pleft d ∧ S.IsApery x ∧
        ¬ highTwoMultiple S S.Pleft d x)
  rcases hx' with ⟨hsum, hxAp, -⟩
  by_cases hd0 : d = 0
  · subst d
    have hx0 : x = 0 := mem_sumExact_zero.mp hsum
    rw [hx0]
    exact mem_sumExact_zero.mpr rfl
  · have hd1 : 1 ≤ d := by omega
    have hxge : S.mult ≤ x := by
      have hge := sumExact_ge (A := S.Pleft) (m := S.mult)
        (fun a ha => Pleft_ge_mult S ha) hsum
      have : S.mult ≤ d * S.mult := by
        have := Nat.mul_le_mul_right S.mult hd1
        simpa using this
      omega
    have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      rintro ⟨-, hsub⟩
      rcases hxAp.2 with hlt | hnot
      · omega
      · exact hnot hsub
    have herase := sumExact_erase_mult (Pleft_subset_S S) hsum hnotap
    rw [Pleft_erase_mult_eq S hq hp1] at herase
    exact herase

lemma exists_monD_of_mem_sumExact_B (S : NS) :
    ∀ (d : ℕ) {x : ℕ}, x ∈ sumExact (Bset S) d →
      ∃ a : MonD (Bset S).card d, monValue (genB S) a = x := by
  intro d
  induction d with
  | zero =>
      intro x hx
      have hx0 : x = 0 := mem_sumExact_zero.mp hx
      subst hx0
      let a0 : MonD (Bset S).card 0 :=
        ⟨fun _ => 0, by simp [LocalLYM.deg]⟩
      refine ⟨a0, ?_⟩
      simp [monValue, a0]
  | succ d ih =>
      intro x hx
      rw [mem_sumExact_succ] at hx
      rcases hx with ⟨y, hy, b, hb, rfl⟩
      rcases ih hy with ⟨a', ha'⟩
      rcases exists_genB_of_mem_B S hb with ⟨i, hi⟩
      refine ⟨addUnit i a', ?_⟩
      rw [monValue_addUnit, ha', hi]

lemma p1Survivors_factor_closed (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1)
    (d : ℕ) (a : MonD (Bset S).card d) (i : Fin (Bset S).card)
    (h : monValue (genB S) a + genB S i ∈ p1Survivors S (d + 1)) :
    monValue (genB S) a ∈ p1Survivors S d := by
  let x := monValue (genB S) a
  let g := genB S i
  have hxsumB : x ∈ sumExact (Bset S) d := monValue_genB_mem_sumExact_B S d a
  have hxsum : x ∈ sumExact S.Pleft d :=
    sumExact_mono_subset (fun z hz => by
      rcases Finset.mem_union.mp hz with h2 | h3
      · exact P2_subset_Pleft S hq hp1 z h2
      · exact P3_subset_Pleft S hq hp1 z h3) hxsumB
  have hgPleft : g ∈ S.Pleft := genB_mem_Pleft S hq hp1 i
  have hgS : g ∈ S := Pleft_subset_S S g hgPleft
  rcases (mem_p1Survivors_iff S (d + 1) (x + g)).mp h with ⟨hsum', hAp', hnh'⟩
  have hAp : S.IsApery x := by
    have hxS : x ∈ S := sumExact_subset_of_subset (Pleft_subset_S S) hxsum
    refine ⟨hxS, ?_⟩
    by_cases hlt : x < S.mult
    · exact Or.inl hlt
    · refine Or.inr ?_
      intro hsub
      rcases hAp'.2 with hlt' | hnot
      · have hg0 : 0 ≤ g := Nat.zero_le _
        omega
      · exact hnot (by
          have heq : x + g - S.mult = (x - S.mult) + g := by omega
          rw [heq]
          exact S.add_mem hsub hgS)
  have hnh : ¬ highTwoMultiple S S.Pleft d x := by
    intro hbad
    unfold highTwoMultiple at hbad
    rcases hbad with ⟨hd2, μ, hμ, hμc, γ, hγ, hμγ⟩
    apply hnh'
    unfold highTwoMultiple
    refine ⟨by omega, μ, hμ, hμc, γ + g, ?_, ?_⟩
    · have hsum := sumExact_add_mem hγ (mem_sumExact_one.mpr hgPleft)
      have hdeg : (d - 2) + 1 = (d + 1) - 2 := by omega
      rwa [hdeg] at hsum
    · omega
  exact (mem_p1Survivors_iff S d x).mpr ⟨hxsum, hAp, hnh⟩

lemma card_p1Survivors_two (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    (p1Survivors S 2).card = u1 S := by
  rw [← exactSurvivors_p1Bad_eq, card_exactSurvivors_p1Bad]
  exact H1'Card_two_eq S hq hp1

lemma card_p1Survivors_three (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    (p1Survivors S 3).card = w1 S := by
  rw [← exactSurvivors_p1Bad_eq, card_exactSurvivors_p1Bad]
  exact H1'Card_three_eq S hq hp1

theorem band_p1_eq_one (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    3 * w1 S ≤ (S.Pleft.card + 1) * u1 S := by
  have hband := ValueBand.band_of_good_values (K := ℚ) (genB S) (p1Survivors S)
    (fun d ν hν =>
      exists_monD_of_mem_sumExact_B S d (p1Survivors_subset_sumExact_B S hq hp1 hν))
    (fun d a i h => p1Survivors_factor_closed S hq hp1 d a i h)
    (by norm_num : 1 ≤ 3)
  -- `hband : 3 * |p1Survivors 3| ≤ (|Bset| + 3 - 1) * |p1Survivors 2|`
  rw [card_p1Survivors_three S hq hp1, card_p1Survivors_two S hq hp1,
    Bset_card S] at hband
  have hn := Pleft_card_eq S hq hp1
  have hcoef : S.p 2 + S.p 3 + 3 - 1 = S.Pleft.card + 1 := by omega
  rw [hcoef] at hband
  exact hband

theorem p1_eq_one_branch_unconditional (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    S.W0 ≥ -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) :=
  p1_eq_one_branch_of_band S hq hp1 (band_p1_eq_one S hq hp1)

theorem p1_eq_one_branch_tauCeti_unconditional (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hproper : S ≠ ⊤)
    (hq : TauCetiPath.q S = 4) (hp1 : TauCetiPath.p S 1 = 1) :
    TauCetiPath.W0 S ≥ -((Nat.choose (TauCetiPath.nLeft S) 3 : ℕ) : ℤ) :=
  p1_eq_one_branch_tauCeti_of_band S hS hproper hq hp1
    (band_p1_eq_one (TauCetiPath.toNS S hS hproper)
      (by rw [TauCetiPath.q_toNS]; exact hq)
      (by rw [p_profile_toNS S hS hproper 1]; exact hp1))

#print axioms band_p1_eq_one
#print axioms p1_eq_one_branch_unconditional
#print axioms p1_eq_one_branch_tauCeti_unconditional

/-- The `u` of this file agrees with the count `|X₃ ∩ 2Pleft|` used in
`GeneralQ4.uCount`/`GeneralProfileQuotients`. -/
lemma u1_eq_Xlevel_three_inter_Pleft_two (S : NS) (hq : S.q = 4) (hp1 : S.p 1 = 1) :
    u1 S = (S.Xlevel 3 ∩ sumExact S.Pleft 2).card := by
  rw [u1, ← Xlevel_three_inter_sumExact_Pleft_two_eq S hq hp1]

#print axioms u1_eq_Xlevel_three_inter_Pleft_two

/-- TauCeti version with properness discharged from `q = 4`. -/
theorem p1_eq_one_branch_tauCeti_unconditional' (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : TauCetiPath.q S = 4)
    (hp1 : TauCetiPath.p S 1 = 1) :
    TauCetiPath.W0 S ≥ -((Nat.choose (TauCetiPath.nLeft S) 3 : ℕ) : ℤ) :=
  p1_eq_one_branch_tauCeti_unconditional S hS
    (TauCetiPath.ne_top_of_two_le_q S (by rw [hq]; norm_num)) hq hp1

#print axioms p1_eq_one_branch_tauCeti_unconditional'

end GeneralQ4P1
end NumericalSemigroup
