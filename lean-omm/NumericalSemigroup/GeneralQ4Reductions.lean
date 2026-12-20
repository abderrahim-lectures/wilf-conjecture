import NumericalSemigroup.GeneralQ4
import NumericalSemigroup.Q4Bands
import NumericalSemigroup.ConcentratedAudit
import NumericalSemigroup.NSBridge

/-!
# Cutoff semigroups and the general-profile depth-four reductions

This file formalizes the cutoff semigroup constructions `T = <P₁> ∪ [c,∞)` and
`U = <P₁ ∪ P₂> ∪ [c,∞)` from Sections 4 and 6 of
`results/general-q4-complete.md`, together with the invariant comparisons
(same multiplicity, conductor, depth, `ρ`; left-primitive set, profile, and
the `|L|` and `d₄` comparisons).
-/

namespace NumericalSemigroup
namespace GeneralQ4Reductions

open Section5

/-- Carrier of the cutoff semigroup `⟨A⟩ ∪ [c,∞)`. -/
def cutoffCarrier (S : NS) (A : Finset ℕ) : Set ℕ :=
  {n | S.conductor ≤ n ∨ ∃ j : ℕ, n ∈ sumExact A j}

lemma mem_cutoffCarrier {S : NS} {A : Finset ℕ} {n : ℕ} :
    n ∈ cutoffCarrier S A ↔ S.conductor ≤ n ∨ ∃ j : ℕ, n ∈ sumExact A j := Iff.rfl

lemma cutoffCarrier_zero (S : NS) (A : Finset ℕ) :
    0 ∈ cutoffCarrier S A := by
  refine Or.inr ⟨0, ?_⟩
  exact mem_sumExact_zero.mpr rfl

lemma cutoffCarrier_add {S : NS} {A : Finset ℕ} {x y : ℕ}
    (hx : x ∈ cutoffCarrier S A) (hy : y ∈ cutoffCarrier S A) :
    x + y ∈ cutoffCarrier S A := by
  rcases hx with hx | ⟨i, hxi⟩
  · exact Or.inl (by omega)
  rcases hy with hy | ⟨j, hyj⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨i + j, sumExact_add_mem hxi hyj⟩

/-- A numerical semigroup has multiplicity at least two. -/
lemma mult_ge_two (S : NS) : 2 ≤ S.mult := by
  have hpos := S.mult_pos
  by_contra h
  have hm1 : S.mult = 1 := by omega
  have hall : ∀ n : ℕ, n ∈ S := by
    intro n
    have hmem := S.mul_mult_mem n
    simpa [hm1] using hmem
  rcases S.exists_gap with ⟨g, hg⟩
  exact hg (hall g)

/-- A numerical semigroup has conductor at least two. -/
lemma conductor_ge_two (S : NS) : 2 ≤ S.conductor := by
  by_contra h
  have hpos := S.conductor_pos
  have hc1 : S.conductor = 1 := by omega
  have hall : ∀ n : ℕ, n ∈ S := by
    intro n
    by_cases hn : n = 0
    · subst n; exact S.zero_mem
    · exact S.mem_of_conductor_le (by omega)
  rcases S.exists_gap with ⟨g, hg⟩
  exact hg (hall g)

/-- The cutoff semigroup `⟨A⟩ ∪ [c,∞)` attached to `S`, assuming `A ⊆ S` and
all elements of `A` are at least the multiplicity. -/
noncomputable def cutoffNS (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) : NS where
  carrier := cutoffCarrier S A
  zero_mem := cutoffCarrier_zero S A
  add_mem := @cutoffCarrier_add S A
  finite_compl := by
    classical
    refine Set.Finite.subset (Finset.finite_toSet (Finset.range S.conductor)) ?_
    intro n hn
    simp only [mem_cutoffCarrier, not_or, not_exists] at hn
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hgt
    exact hn.1 (Nat.le_of_not_gt hgt)
  exists_gap := by
    refine ⟨1, ?_⟩
    intro h1
    rcases h1 with hc | ⟨j, hj⟩
    · have := conductor_ge_two S
      omega
    · have hm := mult_ge_two S
      by_cases hj0 : j = 0
      · subst j
        have h10 : (1 : ℕ) = 0 := mem_sumExact_zero.mp hj
        omega
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        have hge : j * S.mult ≤ 1 := sumExact_ge hAge hj
        have : 2 ≤ j * S.mult := by
          calc 2 = 1 * 2 := by norm_num
            _ ≤ j * S.mult := Nat.mul_le_mul hj1 hm
        omega

lemma mem_cutoffNS (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) {n : ℕ} :
    n ∈ cutoffNS S A hA hAge ↔
      S.conductor ≤ n ∨ ∃ j : ℕ, n ∈ sumExact A j := Iff.rfl

lemma cutoffNS_subset (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) {n : ℕ}
    (hn : n ∈ cutoffNS S A hA hAge) : n ∈ S := by
  rcases hn with hc | ⟨j, hj⟩
  · exact S.mem_of_conductor_le hc
  · exact sumExact_subset_of_subset hA hj

/-- If `T` contains the full tail `[c,∞)` and omits `c-1`, its conductor is `c`. -/
lemma conductor_eq_of_tail {T : NS} {c : ℕ} (hc : 1 ≤ c)
    (htail : ∀ n : ℕ, c ≤ n → n ∈ T) (hgap : c - 1 ∉ T) :
    T.conductor = c := by
  apply le_antisymm
  · by_contra hle
    have hlt : c < T.conductor := Nat.lt_of_not_ge hle
    have hmem : T.conductor - 1 ∈ T := by
      by_contra hnot
      exact hnot (htail (T.conductor - 1) (by omega))
    have hfrob : T.conductor - 1 = T.frob := by
      unfold NS.conductor
      omega
    rw [hfrob] at hmem
    exact T.frob_not_mem hmem
  · have hle : c - 1 ≤ T.frob := T.le_frob hgap
    unfold NS.conductor
    omega

lemma cutoffNS_tail (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) :
    ∀ n : ℕ, S.conductor ≤ n → n ∈ cutoffNS S A hA hAge := by
  intro n hn
  exact Or.inl hn

lemma cutoffNS_conductor (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) :
    (cutoffNS S A hA hAge).conductor = S.conductor := by
  apply conductor_eq_of_tail (S.conductor_pos)
  · exact cutoffNS_tail S A hA hAge
  · intro hmem
    have hS := cutoffNS_subset S A hA hAge hmem
    have hf : S.conductor - 1 = S.frob := by
      unfold NS.conductor
      omega
    rw [hf] at hS
    exact S.frob_not_mem hS

/-- If `m ∈ A`, the cutoff semigroup has the same multiplicity. -/
lemma cutoffNS_mult (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) (hmA : S.mult ∈ A) :
    (cutoffNS S A hA hAge).mult = S.mult := by
  set T := cutoffNS S A hA hAge
  apply le_antisymm
  · have hmT : S.mult ∈ T := by
      refine Or.inr ⟨1, ?_⟩
      exact mem_sumExact_one.mpr hmA
    exact T.mult_le hmT S.mult_pos
  · have hTm : T.mult ∈ T := T.mult_mem
    have hSm : T.mult ∈ S := cutoffNS_subset S A hA hAge hTm
    exact S.mult_le hSm T.mult_pos

lemma cutoffNS_q (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) (hmA : S.mult ∈ A) :
    (cutoffNS S A hA hAge).q = S.q := by
  unfold NS.q
  rw [cutoffNS_conductor, cutoffNS_mult S A hA hAge hmA]

lemma cutoffNS_rho (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) (hmA : S.mult ∈ A) :
    (cutoffNS S A hA hAge).rho = S.rho := by
  unfold NS.rho
  rw [cutoffNS_conductor, cutoffNS_mult S A hA hAge hmA, cutoffNS_q S A hA hAge hmA]

/-! ## Left-primitive set and profile of a cutoff semigroup -/

/-- The minimal generator `m` is primitive. -/
lemma mult_isPrimitive (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hyge : S.mult ≤ y := S.mult_le hy hypos
  have hzge : S.mult ≤ z := S.mult_le hz hzpos
  omega


/-- Filter a finite set by membership in a level (classical decidability). -/
noncomputable def levelFilter (S : NS) (A : Finset ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact A.filter (fun x => S.inLevel j x)

@[simp] lemma mem_levelFilter {S : NS} {A : Finset ℕ} {j x : ℕ} :
    x ∈ levelFilter S A j ↔ x ∈ A ∧ S.inLevel j x := by
  classical
  unfold levelFilter
  simp

lemma mult_mem_Plevel_one (S : NS) (hq : 0 < S.q) : S.mult ∈ S.Plevel 1 := by
  rw [S.mem_Plevel]
  refine ⟨S.mult_mem, ?_, (S.mem_primitives).2 (mult_isPrimitive S)⟩
  unfold NS.inLevel
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  omega

/-- `P₁ = {m} ∪ X₁` for every numerical semigroup. -/
lemma Plevel_one_eq_insert_mult_Xlevel_one (S : NS) :
    S.Plevel 1 = insert S.mult (S.Xlevel 1) := by
  classical
  ext x
  rw [Finset.mem_insert, S.mem_Plevel]
  constructor
  · rintro ⟨hxS, hxlev, hxprimMem⟩
    have hxprim := (S.mem_primitives).1 hxprimMem
    by_cases hxm : x = S.mult
    · exact Or.inl hxm
    · right
      rw [S.mem_Xlevel]
      refine ⟨(S.mem_apery).2 ⟨hxS, ?_⟩, hxlev⟩
      have hxpos : 0 < x := hxprim.2.1
      have hxge : S.mult ≤ x := S.mult_le hxS hxpos
      by_cases hlt : x < S.mult
      · omega
      · right
        intro hsub
        have hsubpos : 0 < x - S.mult := by omega
        have hdecomp : x = S.mult + (x - S.mult) := (Nat.add_sub_cancel' hxge).symm
        exact hxprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hsubpos hdecomp
  · intro hx
    rcases hx with rfl | hxX
    · exact (S.mem_Plevel).1 (mult_mem_Plevel_one S S.q_pos)
    · have hxX' := (S.mem_Xlevel).1 hxX
      have hap := (S.mem_apery).1 hxX'.1
      have hxS : x ∈ S := hap.1
      have hxlev : S.inLevel 1 x := hxX'.2
      have hxpos : 0 < x := by
        by_contra hnot
        have hx0 : x = 0 := by omega
        subst hx0
        unfold NS.inLevel at hxlev
        have hr := S.rho_lt_mult
        omega
      have hxprim : S.IsPrimitive x := by
        refine ⟨hxS, hxpos, ?_⟩
        intro y z hy hz hypos hzpos heq
        have hyge := S.mult_le hy hypos
        have hzge := S.mult_le hz hzpos
        unfold NS.inLevel at hxlev
        omega
      exact ⟨hxS, hxlev, (S.mem_primitives).2 hxprim⟩

/-- If `A` is a set of primitives below `c`, the left-primitive set of the
cutoff semigroup is exactly `A`. -/
lemma cutoffNS_Pleft_eq (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a)
    (hAc : ∀ a ∈ A, a < S.conductor)
    (hAprim : ∀ a ∈ A, S.IsPrimitive a) :
    (cutoffNS S A hA hAge).Pleft = A := by
  classical
  set T := cutoffNS S A hA hAge
  ext x
  rw [T.mem_Pleft, T.mem_primitives]
  constructor
  · rintro ⟨hxprim, hxc⟩
    have hxT : x ∈ T := hxprim.1
    rcases hxT with hc | ⟨j, hj⟩
    · have hTc : T.conductor = S.conductor := cutoffNS_conductor S A hA hAge
      omega
    · by_cases hj0 : j = 0
      · rw [hj0] at hj
        have hx0 : x = 0 := mem_sumExact_zero.mp hj
        exact absurd (hx0 ▸ hxprim.2.1) (lt_irrefl 0)
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [mem_sumExact_succ] at hj
        rcases hj with ⟨y, hy, a, ha, hsum⟩
        by_cases hj'0 : j' = 0
        · rw [hj'0] at hy
          have hy0 : y = 0 := mem_sumExact_zero.mp hy
          have hxa : x = a := by omega
          exact hxa ▸ ha
        · have hj'1 : 1 ≤ j' := Nat.one_le_iff_ne_zero.mpr hj'0
          have hyge : j' * S.mult ≤ y := sumExact_ge hAge hy
          have hypos : 0 < y := by
            have hm := S.mult_pos
            have : 0 < j' * S.mult := Nat.mul_pos hj'1 hm
            omega
          have hapos : 0 < a := (hAprim a ha).2.1
          have hyT : y ∈ T := Or.inr ⟨j', hy⟩
          have haT : a ∈ T := Or.inr ⟨1, mem_sumExact_one.mpr ha⟩
          exact (hxprim.2.2 y a hyT haT hypos hapos hsum.symm).elim
  · rintro hxA
    have hxT : x ∈ T := by
      refine Or.inr ⟨1, ?_⟩
      exact mem_sumExact_one.mpr hxA
    refine ⟨?_, by simpa [T, cutoffNS_conductor] using hAc x hxA⟩
    refine ⟨hxT, ?_, ?_⟩
    · exact (hAprim x hxA).2.1
    · intro y z hy hz hypos hzpos heq
      exact (hAprim x hxA).2.2 y z
        (cutoffNS_subset S A hA hAge hy) (cutoffNS_subset S A hA hAge hz)
        hypos hzpos heq

/-- Level-`j` primitive elements of a cutoff semigroup are the elements of `A`
lying in level `j` (at depth four, `j ≤ 3`). -/
lemma cutoffNS_Plevel_eq (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) (hmA : S.mult ∈ A)
    (hPleft : (cutoffNS S A hA hAge).Pleft = A)
    (hq : S.q = 4) (j : ℕ) (hj : j ≤ 3) :
    (cutoffNS S A hA hAge).Plevel j = levelFilter S A j := by
  classical
  set T := cutoffNS S A hA hAge
  have hTm : T.mult = S.mult := cutoffNS_mult S A hA hAge hmA
  have hTr : T.rho = S.rho := cutoffNS_rho S A hA hAge hmA
  ext x
  rw [T.mem_Plevel, T.mem_primitives, mem_levelFilter]
  constructor
  · rintro ⟨hxS, hxlev, hxprim⟩
    have hxc : x < T.conductor := by
      have hup := hxlev.2
      have hc : T.conductor = S.conductor := cutoffNS_conductor S A hA hAge
      have hc4 : S.conductor = 4 * S.mult - S.rho := by
        rw [S.conductor_eq_q_mul_sub_rho, hq]
      have hjm : (j + 1) * S.mult ≤ 4 * S.mult :=
        Nat.mul_le_mul_right S.mult (by omega)
      have hsub : (j + 1) * S.mult - S.rho ≤ 4 * S.mult - S.rho :=
        Nat.sub_le_sub_right hjm S.rho
      rw [hTm, hTr] at hup
      omega
    have hxP : x ∈ T.Pleft := (T.mem_Pleft).2 ⟨(T.mem_primitives).2 hxprim, by simpa [cutoffNS_conductor] using hxc⟩
    rw [hPleft] at hxP
    refine ⟨hxP, ?_⟩
    unfold NS.inLevel at hxlev ⊢
    rwa [hTm, hTr] at hxlev
  · rintro ⟨hxA, hxlev⟩
    have hxP : x ∈ T.Pleft := by rw [hPleft]; exact hxA
    have hxprim : T.IsPrimitive x := (T.mem_primitives).1 ((T.mem_Pleft).1 hxP).1
    have hxT : x ∈ T := hxprim.1
    refine ⟨hxT, ?_, hxprim⟩
    unfold NS.inLevel at hxlev ⊢
    rwa [hTm, hTr]

lemma Plevel_disjoint_levels (S : NS) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (S.Plevel i) (S.Plevel j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hi := (S.mem_Plevel).1 hxi
  have hj := (S.mem_Plevel).1 hxj
  exact hij (inLevel_unique hi.2.1 hj.2.1)

/-- At depth four, `P ∩ L` is the disjoint union of the three level pieces. -/
lemma Pleft_eq_union_Plevel_123 (S : NS) (hq : S.q = 4) :
    S.Pleft = S.Plevel 1 ∪ S.Plevel 2 ∪ S.Plevel 3 := by
  classical
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Pleft).1 hx
    have hxprim := (S.mem_primitives).1 hx'.1
    have hxpos : 0 < x := hxprim.2.1
    have hxS : x ∈ S := hxprim.1
    have hxge : S.mult ≤ x := S.mult_le hxS hxpos
    have hxc : x < S.conductor := hx'.2
    have hc4 : S.conductor = 4 * S.mult - S.rho := by
      rw [S.conductor_eq_q_mul_sub_rho, hq]
    let j := (x + S.rho) / S.mult
    have hm := S.mult_pos
    have hr := S.rho_lt_mult
    have hdiv : j * S.mult + (x + S.rho) % S.mult = x + S.rho := by
      dsimp [j]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have hrem : (x + S.rho) % S.mult < S.mult := Nat.mod_lt _ hm
    have hjge : 1 ≤ j := by
      by_contra h
      have hj0 : j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h)
      rw [hj0] at hdiv
      simp only [Nat.zero_mul, Nat.zero_add] at hdiv
      omega
    have hjle : j ≤ 3 := by
      by_contra h
      have hj4 : 4 ≤ j := by omega
      have hle : 4 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj4
      have hle' : j * S.mult ≤ j * S.mult + (x + S.rho) % S.mult := Nat.le_add_right _ _
      omega
    have hlevel : S.inLevel j x := by
      unfold NS.inLevel
      have hstep : (j + 1) * S.mult = j * S.mult + S.mult := by ring
      constructor <;> omega
    have hxPj : x ∈ S.Plevel j := (S.mem_Plevel).2 ⟨hxS, hlevel, (S.mem_primitives).2 hxprim⟩
    have hjcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hjcases with h1 | h2 | h3
    · rw [h1] at hxPj
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hxPj)
    · rw [h2] at hxPj
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hxPj)
    · rw [h3] at hxPj
      exact Finset.mem_union_right _ hxPj
  · intro hx
    have hc4 : S.conductor = 4 * S.mult - S.rho := by
      rw [S.conductor_eq_q_mul_sub_rho, hq]
    have hP1 : ∀ h : x ∈ S.Plevel 1, x ∈ S.Pleft := by
      intro h
      have hh := (S.mem_Plevel).1 h
      have hlev := hh.2.1
      unfold NS.inLevel at hlev
      refine (S.mem_Pleft).2 ⟨hh.2.2, ?_⟩
      have hsub : 2 * S.mult - S.rho ≤ 4 * S.mult - S.rho :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult (by norm_num)) S.rho
      omega
    have hP2 : ∀ h : x ∈ S.Plevel 2, x ∈ S.Pleft := by
      intro h
      have hh := (S.mem_Plevel).1 h
      have hlev := hh.2.1
      unfold NS.inLevel at hlev
      refine (S.mem_Pleft).2 ⟨hh.2.2, ?_⟩
      have hsub : 3 * S.mult - S.rho ≤ 4 * S.mult - S.rho :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult (by norm_num)) S.rho
      omega
    have hP3 : ∀ h : x ∈ S.Plevel 3, x ∈ S.Pleft := by
      intro h
      have hh := (S.mem_Plevel).1 h
      have hlev := hh.2.1
      unfold NS.inLevel at hlev
      refine (S.mem_Pleft).2 ⟨hh.2.2, ?_⟩
      omega
    rcases Finset.mem_union.mp hx with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hP1 h1
      · exact hP2 h2
    · exact hP3 h3
end GeneralQ4Reductions
end NumericalSemigroup

namespace NumericalSemigroup
namespace GeneralQ4Reductions

open Section5

/-! ## Auxiliary facts about `Plevel` and sumsets -/

lemma Plevel_mem_S {S : NS} {j x : ℕ} (hx : x ∈ S.Plevel j) : x ∈ S :=
  ((S.mem_Plevel).1 hx).1

lemma Plevel_inLevel {S : NS} {j x : ℕ} (hx : x ∈ S.Plevel j) : S.inLevel j x :=
  ((S.mem_Plevel).1 hx).2.1

lemma Plevel_isPrimitive {S : NS} {j x : ℕ} (hx : x ∈ S.Plevel j) :
    S.IsPrimitive x :=
  (S.mem_primitives).1 ((S.mem_Plevel).1 hx).2.2

lemma Plevel_ge_mult {S : NS} {j x : ℕ} (hx : x ∈ S.Plevel j) :
    S.mult ≤ x := by
  have h := Plevel_isPrimitive hx
  exact S.mult_le h.1 h.2.1

lemma Plevel_lt_conductor {S : NS} (hq : S.q = 4) {j x : ℕ}
    (hj : j ≤ 3) (hx : x ∈ S.Plevel j) : x < S.conductor := by
  have hlev := Plevel_inLevel hx
  unfold NS.inLevel at hlev
  have hc4 : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hsub : (j + 1) * S.mult - S.rho ≤ 4 * S.mult - S.rho :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult (by omega)) S.rho
  omega

lemma Plevel_one_eq_insert_mult_Xlevel_one' (S : NS) :
    S.Plevel 1 = insert S.mult (S.Xlevel 1) :=
  Plevel_one_eq_insert_mult_Xlevel_one S

/-- The left-primitive set splits as `P₁ ∪ P₂ ∪ P₃` at depth four, with
pairwise disjoint pieces. -/
lemma Pleft_card_eq_sum_Plevel_123 (S : NS) (hq : S.q = 4) :
    S.Pleft.card = (S.Plevel 1).card + (S.Plevel 2).card + (S.Plevel 3).card := by
  classical
  have h12 : Disjoint (S.Plevel 1) (S.Plevel 2) :=
    Plevel_disjoint_levels S (by norm_num)
  have h13 : Disjoint (S.Plevel 1) (S.Plevel 3) :=
    Plevel_disjoint_levels S (by norm_num)
  have h23 : Disjoint (S.Plevel 2) (S.Plevel 3) :=
    Plevel_disjoint_levels S (by norm_num)
  rw [Pleft_eq_union_Plevel_123 S hq]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩)]
  rw [Finset.card_union_of_disjoint h12]

/-- Finset sumset `B + A`. -/
def sumset (B A : Finset ℕ) : Finset ℕ :=
  (B ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2)

lemma mem_sumset {B A : Finset ℕ} {x : ℕ} :
    x ∈ sumset B A ↔ ∃ b ∈ B, ∃ a ∈ A, b + a = x := by
  classical
  unfold sumset
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rw [Finset.mem_product] at hp
    exact ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩, rfl⟩

lemma card_sumset_le (B A : Finset ℕ) :
    (sumset B A).card ≤ B.card * A.card := by
  classical
  unfold sumset
  calc
    ((B ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2)).card
        ≤ (B ×ˢ A).card := Finset.card_image_le
    _ = B.card * A.card := Finset.card_product B A

/-! ## The left-part decomposition and `d₄` comparison -/

/-- Left-part decomposition for a cutoff semigroup: if `B = Pleft \ A` consists
of elements of level three (at least `3m - ρ`), then
`L(S) = L(T) ⊔ B`. -/
lemma cutoffNS_L_eq (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a)
    (hB_ge : ∀ b ∈ S.Pleft \ A, 3 * S.mult - S.rho ≤ b)
    (hq : S.q = 4) :
    let T := cutoffNS S A hA hAge
    S.L = T.L ∪ (S.Pleft \ A) ∧
      Disjoint T.L (S.Pleft \ A) := by
  classical
  intro T
  have hTc : T.conductor = S.conductor := cutoffNS_conductor S A hA hAge
  constructor
  · ext x
    constructor
    · intro hxL
      have hx' := (S.mem_L).1 hxL
      have hxS : x ∈ S := hx'.1
      have hxc : x < S.conductor := hx'.2
      by_cases hxT : x ∈ T
      · exact Finset.mem_union_left _ ((T.mem_L).2 ⟨hxT, by simpa [hTc] using hxc⟩)
      · apply Finset.mem_union_right
        have hx0 : x ≠ 0 := by
          intro h0
          apply hxT
          rw [h0]
          exact T.zero_mem
        have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
        obtain ⟨l, hprim, hsum⟩ := exists_list_primitives S hxS
        have hmemP : ∀ p ∈ l, p ∈ S.Pleft := by
          intro p hp
          have hpS : p ∈ S := (hprim p hp).1
          have hppos : 0 < p := (hprim p hp).2.1
          have hple : p ≤ x := by
            have hmem : p ≤ l.sum := List.le_sum_of_mem hp
            omega
          exact (S.mem_Pleft).2 ⟨(S.mem_primitives).2 (hprim p hp), by omega⟩
        by_cases hallA : ∀ p ∈ l, p ∈ A
        · exfalso
          apply hxT
          have hmem : l.sum ∈ sumExact A l.length :=
            list_sum_mem_sumExact (A := A) hallA
          exact Or.inr ⟨l.length, by simpa [hsum] using hmem⟩
        · simp only [not_forall, not_imp, not_not] at hallA
          obtain ⟨p, hp, hpA⟩ := hallA
          have hpB : p ∈ S.Pleft \ A := Finset.mem_sdiff.mpr ⟨hmemP p hp, hpA⟩
          have hBge : 3 * S.mult - S.rho ≤ p := hB_ge p hpB
          have hlen1 : l.length = 1 := by
            by_contra hne
            have hlen2 : 2 ≤ l.length := by
              have := List.length_pos_of_mem hp
              omega
            -- write `x` as `p + (rest)` where `rest` is positive
            have hrest : (l.erase p).sum + p = x := by
              have := sum_eq_add_sum_erase l p hp
              rw [← hsum]
              rw [this]
              ring
            have hrestpos : 0 < (l.erase p).sum := by
              have hne' : l.erase p ≠ [] := by
                apply List.ne_nil_of_length_pos
                have herase := length_erase_eq l p hp
                omega
              obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne'
              have hqpos : 0 < q := (hprim q (List.mem_of_mem_erase hq)).2.1
              have hle : q ≤ (l.erase p).sum := List.le_sum_of_mem hq
              omega
            have hxge : p + (l.erase p).sum ≥ (3 * S.mult - S.rho) + S.mult := by
              have hqmem : (l.erase p).sum ∈ S := by
                apply list_sum_mem_S
                intro q hq
                exact (hprim q (List.mem_of_mem_erase hq)).1
              have hqge : S.mult ≤ (l.erase p).sum := S.mult_le hqmem hrestpos
              omega
            have hc4 : S.conductor = 4 * S.mult - S.rho := by
              rw [S.conductor_eq_q_mul_sub_rho, hq]
            have hm := S.mult_pos
            have hr := S.rho_lt_mult
            omega
          have hxp : x = p := by
            rw [← hsum]
            cases l with
            | nil => simp at hp
            | cons a t =>
                cases t with
                | nil =>
                    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
                    have : a = p := by simpa [eq_comm] using hp
                    rw [this]
                | cons b t' => simp at hlen1
          rw [hxp]
          exact hpB
    · intro hx
      rcases Finset.mem_union.mp hx with hxT | hxB
      · have hxL := (T.mem_L).1 hxT
        exact (S.mem_L).2 ⟨cutoffNS_subset S A hA hAge hxL.1, by simpa [hTc] using hxL.2⟩
      · have hx' := Finset.mem_sdiff.mp hxB
        have hxP := (S.mem_Pleft).1 hx'.1
        exact (S.mem_L).2 ⟨(S.mem_primitives).1 hxP.1 |>.1, hxP.2⟩
  · rw [Finset.disjoint_left]
    intro x hxT hxB
    have hxT' := (T.mem_L).1 hxT
    have hxB' := Finset.mem_sdiff.mp hxB
    have hxprim := (S.mem_primitives).1 ((S.mem_Pleft).1 hxB'.1).1
    have hxTmem : x ∈ T := hxT'.1
    have hxc : x < S.conductor := ((S.mem_Pleft).1 hxB'.1).2
    have hxTmem' := hxTmem
    rcases hxTmem' with htail | ⟨j, hj⟩
    · have hTc := cutoffNS_conductor S A hA hAge
      omega
    · by_cases hj0 : j = 0
      · rw [hj0] at hj
        have hx0 : x = 0 := mem_sumExact_zero.mp hj
        rw [hx0] at hxprim
        exact absurd hxprim.2.1 (lt_irrefl 0)
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [mem_sumExact_succ] at hj
        rcases hj with ⟨y, hy, a, ha, hsum⟩
        by_cases hj'0 : j' = 0
        · rw [hj'0] at hy
          have hy0 : y = 0 := mem_sumExact_zero.mp hy
          have hxa : x = a := by omega
          exact hxB'.2 (hxa ▸ ha)
        · have hj'1 : 1 ≤ j' := Nat.one_le_iff_ne_zero.mpr hj'0
          have hyge : j' * S.mult ≤ y := sumExact_ge hAge hy
          have hypos : 0 < y := by
            have hm := S.mult_pos
            have : 0 < j' * S.mult := Nat.mul_pos hj'1 hm
            omega
          have hapos' : 0 < a := by
            have := hAge a ha
            have := S.mult_pos
            omega
          have hyT : y ∈ T := Or.inr ⟨j', hy⟩
          have haT : a ∈ T := Or.inr ⟨1, mem_sumExact_one.mpr ha⟩
          exact (hxprim.2.2 y a (cutoffNS_subset S A hA hAge hyT)
            (cutoffNS_subset S A hA hAge haT) hypos hapos' hsum.symm).elim

end GeneralQ4Reductions
end NumericalSemigroup

namespace NumericalSemigroup
namespace GeneralQ4Reductions

open Section5

/-- The last-level decomposable set of a cutoff semigroup is contained in that
of `S`. -/
lemma cutoffNS_Dq_subset (S : NS) (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ S)
    (hAge : ∀ a ∈ A, S.mult ≤ a) (hmA : S.mult ∈ A) (hq : S.q = 4) :
    (cutoffNS S A hA hAge).Dq ⊆ S.Dq := by
  classical
  set T := cutoffNS S A hA hAge
  have hTm : T.mult = S.mult := cutoffNS_mult S A hA hAge hmA
  have hTr : T.rho = S.rho := cutoffNS_rho S A hA hAge hmA
  have hTq : T.q = 4 := by rw [cutoffNS_q S A hA hAge hmA, hq]
  intro x hx
  rw [T.mem_Dq] at hx
  rcases hx with ⟨hxT, hxlev, hxnotprim⟩
  have hxS : x ∈ S := cutoffNS_subset S A hA hAge hxT
  have hxlevS : S.inLevel S.q x := by
    have hlev := hxlev
    unfold NS.inLevel at hlev ⊢
    rw [hTq, hTm, hTr] at hlev
    rw [hq]
    exact hlev
  have hxnotS : x ∉ S.primitives := by
    intro hxprimS
    apply hxnotprim
    rw [T.mem_primitives]
    have hxprim := (S.mem_primitives).1 hxprimS
    refine ⟨hxT, hxprim.2.1, ?_⟩
    intro y z hy hz hypos hzpos heq
    exact hxprim.2.2 y z
      (cutoffNS_subset S A hA hAge hy) (cutoffNS_subset S A hA hAge hz)
      hypos hzpos heq
  rw [S.mem_Dq]
  exact ⟨hxS, hxlevS, hxnotS⟩

/-- Every new decomposable element in the last level lies in `(Pleft \ A) + A`. -/
lemma cutoffNS_Dq_diff_subset_sumset (S : NS) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a)
    (hmA : S.mult ∈ A)
    (hA_Pleft : ∀ a ∈ A, a ∈ S.Pleft)
    (hB_ge : ∀ b ∈ S.Pleft \ A, 3 * S.mult - S.rho ≤ b)
    (hq : S.q = 4) :
    S.Dq \ (cutoffNS S A hA hAge).Dq ⊆ sumset (S.Pleft \ A) A := by
  classical
  set T := cutoffNS S A hA hAge
  have hTm : T.mult = S.mult := cutoffNS_mult S A hA hAge hmA
  have hTr : T.rho = S.rho := cutoffNS_rho S A hA hAge hmA
  have hTq : T.q = 4 := by rw [cutoffNS_q S A hA hAge hmA, hq]
  have hL := cutoffNS_L_eq S A hA hAge hB_ge hq
  intro x hx
  rw [Finset.mem_sdiff] at hx
  rcases hx with ⟨hxSdq, hxnotTdq⟩
  have hxSd := (S.mem_Dq).1 hxSdq
  rcases hxSd with ⟨hxS, hxlev, hxnotprimS⟩
  have hxpos : 0 < x := by
    have hlev := hxlev
    unfold NS.inLevel at hlev
    rw [hq] at hlev
    have hm := S.mult_pos
    have hr := S.rho_lt_mult
    omega
  have hxlt : x < S.conductor + S.mult := by
    have hup := hxlev.2
    rw [S.q_succ_mul_sub_rho] at hup
    exact hup
  have hc4 : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hnotprim : ¬ S.IsPrimitive x := by
    intro hp
    exact hxnotprimS ((S.mem_primitives).2 hp)
  have hdec : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
    by_contra h
    apply hnotprim
    refine ⟨hxS, hxpos, ?_⟩
    intro y z hy hz hypos hzpos heq
    exact h ⟨y, z, hy, hz, hypos, hzpos, heq⟩
  rcases hdec with ⟨y, z, hyS, hzS, hypos, hzpos, hxyz⟩
  have hyc : y < S.conductor := by
    by_contra h
    have hyge : S.conductor ≤ y := by omega
    have hzm : S.mult ≤ z := S.mult_le hzS hzpos
    omega
  have hzc : z < S.conductor := by
    by_contra h
    have hzge : S.conductor ≤ z := by omega
    have hym : S.mult ≤ y := S.mult_le hyS hypos
    omega
  have hyL : y ∈ S.L := (S.mem_L).2 ⟨hyS, hyc⟩
  have hzL : z ∈ S.L := (S.mem_L).2 ⟨hzS, hzc⟩
  -- helper: a positive `S`-element below `2m` is primitive
  have small_primitive : ∀ w : ℕ, w ∈ S → 0 < w → w < 2 * S.mult → S.IsPrimitive w := by
    intro w hw hwpos hwlt
    refine ⟨hw, hwpos, ?_⟩
    intro u v hu hv hupos hvpos heq
    have hum : S.mult ≤ u := S.mult_le hu hupos
    have hvm : S.mult ≤ v := S.mult_le hv hvpos
    omega
  -- helper: a primitive in `Pleft` below `2m` lies in `A`
  have mem_A_of_Pleft_lt_two_m : ∀ w : ℕ, w ∈ S.Pleft → w < 2 * S.mult → w ∈ A := by
    intro w hwP hwlt
    by_contra hwA
    have hwB : w ∈ S.Pleft \ A := Finset.mem_sdiff.mpr ⟨hwP, hwA⟩
    have hwge := hB_ge w hwB
    have hr := S.rho_lt_mult
    omega
  -- helper: `w ∈ L(S)` and `w ∉ T` implies `w ∈ Pleft \ A`
  have mem_B_of_notT : ∀ w : ℕ, w ∈ S.L → w ∉ T → w ∈ S.Pleft \ A := by
    intro w hwL hwnotT
    have hw := hwL
    rw [hL.1] at hw
    rcases Finset.mem_union.mp hw with hwTL | hwB
    · exfalso; exact hwnotT ((T.mem_L).1 hwTL).1
    · exact hwB
  by_cases hyT : y ∈ T
  · have hznotT : z ∉ T := by
      intro hzT
      apply hxnotTdq
      rw [T.mem_Dq]
      have hxT : x ∈ T := by
        have hsumT : y + z ∈ T := T.add_mem hyT hzT
        simpa [hxyz] using hsumT
      have hxlevT : T.inLevel T.q x := by
        unfold NS.inLevel at hxlev ⊢
        rw [hq] at hxlev
        rw [hTm, hTr, hTq]
        exact hxlev
      have hxnotprimT : x ∉ T.primitives := by
        intro hxp
        have hp := (T.mem_primitives).1 hxp
        exact hp.2.2 y z hyT hzT hypos hzpos hxyz
      exact ⟨hxT, hxlevT, hxnotprimT⟩
    have hzB : z ∈ S.Pleft \ A := mem_B_of_notT z hzL hznotT
    have hzge : 3 * S.mult - S.rho ≤ z := hB_ge z hzB
    have hylt2m : y < 2 * S.mult := by omega
    have hyprim : S.IsPrimitive y := small_primitive y hyS hypos hylt2m
    have hyPleft : y ∈ S.Pleft :=
      (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hyprim, hyc⟩
    have hyA : y ∈ A := mem_A_of_Pleft_lt_two_m y hyPleft hylt2m
    exact mem_sumset.mpr ⟨z, hzB, y, hyA, by omega⟩
  · have hyB : y ∈ S.Pleft \ A := mem_B_of_notT y hyL hyT
    have hyge : 3 * S.mult - S.rho ≤ y := hB_ge y hyB
    have hzlt2m : z < 2 * S.mult := by omega
    have hzprim : S.IsPrimitive z := small_primitive z hzS hzpos hzlt2m
    have hzPleft : z ∈ S.Pleft :=
      (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hzprim, hzc⟩
    have hzA : z ∈ A := mem_A_of_Pleft_lt_two_m z hzPleft hzlt2m
    exact mem_sumset.mpr ⟨y, hyB, z, hzA, hxyz.symm⟩

/-- `d₄` comparison: `d₄(S) ≤ d₄(T) + |Pleft \ A| |A|`. -/
lemma cutoffNS_dq_le (S : NS) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a ∈ S) (hAge : ∀ a ∈ A, S.mult ≤ a)
    (hmA : S.mult ∈ A)
    (hA_Pleft : ∀ a ∈ A, a ∈ S.Pleft)
    (hB_ge : ∀ b ∈ S.Pleft \ A, 3 * S.mult - S.rho ≤ b)
    (hq : S.q = 4) :
    S.dq ≤ (cutoffNS S A hA hAge).dq + (S.Pleft \ A).card * A.card := by
  classical
  set T := cutoffNS S A hA hAge
  have hsub : S.Dq ⊆ T.Dq ∪ sumset (S.Pleft \ A) A := by
    intro x hx
    by_cases hxT : x ∈ T.Dq
    · exact Finset.mem_union_left _ hxT
    · have hx' : x ∈ S.Dq \ T.Dq := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
      exact Finset.mem_union_right _ (cutoffNS_Dq_diff_subset_sumset S A hA hAge hmA hA_Pleft hB_ge hq hx')
  have hcard := Finset.card_le_card hsub
  have hunion := Finset.card_union_le T.Dq (sumset (S.Pleft \ A) A)
  have hsum := card_sumset_le (S.Pleft \ A) A
  change S.Dq.card ≤ T.Dq.card + (S.Pleft \ A).card * A.card
  omega

end GeneralQ4Reductions
end NumericalSemigroup

namespace NumericalSemigroup
namespace GeneralQ4Reductions

open Section5

/-! ## Left-part cardinality formulas at depth four -/

lemma alpha_zero_ns (S : NS) (hq : 1 ≤ S.q) : S.alpha 0 = 1 := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have h := TauCetiPath.alpha_zero S.toAddSubmonoid hS (by rwa [NS.q_toAddSubmonoid])
  rwa [NS.alpha_toAddSubmonoid] at h

lemma alpha_one_eq_Xlevel_one_card (S : NS) (hq : S.q = 4) :
    S.alpha 1 = (S.Xlevel 1).card := by
  unfold NS.alpha
  rw [if_pos (by omega)]

lemma alpha_three_eq_Xlevel_three_card (S : NS) (hq : S.q = 4) :
    S.alpha 3 = (S.Xlevel 3).card := by
  unfold NS.alpha
  rw [if_pos (by omega)]

lemma L_card_eq_q4 (S : NS) (hq : S.q = 4) :
    S.L.card = 4 * S.alpha 0 + 3 * S.alpha 1 + 2 * S.alpha 2 + S.alpha 3 := by
  have hS := S.isNumericalSemigroup_toAddSubmonoid
  have h := TauCetiPath.proposition_4_5_L_card S.toAddSubmonoid hS
    (by rw [NS.q_toAddSubmonoid, hq]; norm_num)
  rw [NS.L_toAddSubmonoid, NS.q_toAddSubmonoid, hq] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, NS.alpha_toAddSubmonoid,
    Nat.reduceSub, Nat.mul_zero, Nat.zero_add, Nat.reduceAdd] at h
  norm_num at h
  linear_combination h

lemma L_card_eq_four_add_three_alpha (S : NS) (hq : S.q = 4) :
    S.L.card = 4 + 3 * S.alpha 1 + 2 * S.alpha 2 + S.alpha 3 := by
  have h := L_card_eq_q4 S hq
  have h0 := alpha_zero_ns S (by omega)
  rw [h, h0]

lemma L_card_ge_q4 (S : NS) (hq : S.q = 4) :
    4 + 3 * S.alpha 1 + 2 * S.alpha 2 + S.alpha 3 ≤ S.L.card := by
  rw [L_card_eq_four_add_three_alpha S hq]

lemma mult_not_mem_Xlevel_one (S : NS) : S.mult ∉ S.Xlevel 1 := by
  intro h
  have h' := (S.mem_Xlevel).1 h
  have hap := (S.mem_apery).1 h'.1
  rcases hap.2 with hlt | hnot
  · exact (lt_irrefl _) hlt
  · exact hnot (by
      have h0 : S.mult - S.mult = 0 := Nat.sub_self _
      rw [h0]
      exact S.zero_mem)

lemma Plevel_one_card_eq_Xlevel_one_add_one (S : NS) :
    (S.Plevel 1).card = (S.Xlevel 1).card + 1 := by
  rw [Plevel_one_eq_insert_mult_Xlevel_one S,
    Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]

lemma Plevel_subset_Xlevel_of_two_le (S : NS) {j : ℕ} (hj : 2 ≤ j) :
    S.Plevel j ⊆ S.Xlevel j := by
  intro x hx
  have hp := Plevel_isPrimitive hx
  have hlev := Plevel_inLevel hx
  have hxS := Plevel_mem_S hx
  have hxge : S.mult ≤ x := S.mult_le hp.1 hp.2.1
  have hxnem : x ≠ S.mult := by
    intro heq
    subst heq
    have hmlev := Plevel_inLevel (mult_mem_Plevel_one S S.q_pos)
    have := inLevel_unique hlev hmlev
    omega
  have hxgt : S.mult < x := lt_of_le_of_ne hxge (Ne.symm hxnem)
  rw [S.mem_Xlevel]
  refine ⟨(S.mem_apery).2 ⟨hxS, ?_⟩, hlev⟩
  right
  intro hsub
  have hsubpos : 0 < x - S.mult := by omega
  have hdecomp : x = S.mult + (x - S.mult) := (Nat.add_sub_cancel' hxge).symm
  exact hp.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hsubpos hdecomp

lemma Pleft_card_ge_q4 (S : NS) (hq : S.q = 4) :
    1 + 3 * (S.Plevel 1).card + 2 * (S.Plevel 2).card + (S.Plevel 3).card ≤ S.L.card := by
  have hL := L_card_ge_q4 S hq
  have h1 : S.alpha 1 = (S.Plevel 1).card - 1 := by
    rw [alpha_one_eq_Xlevel_one_card S hq]
    have := Plevel_one_card_eq_Xlevel_one_add_one S
    omega
  have hp12 : (S.Plevel 1).card = (S.Xlevel 1).card + 1 :=
    Plevel_one_card_eq_Xlevel_one_add_one S
  have h2 : (S.Plevel 2).card ≤ S.alpha 2 := by
    rw [alpha_two_eq_Xlevel_two hq]
    exact Finset.card_le_card (Plevel_subset_Xlevel_of_two_le S (by norm_num))
  have h3 : (S.Plevel 3).card ≤ S.alpha 3 := by
    rw [alpha_three_eq_Xlevel_three_card S hq]
    exact Finset.card_le_card (Plevel_subset_Xlevel_of_two_le S (by norm_num))
  have hp1pos : 1 ≤ (S.Plevel 1).card :=
    Finset.card_pos.mpr ⟨S.mult, mult_mem_Plevel_one S S.q_pos⟩
  omega

end GeneralQ4Reductions
end NumericalSemigroup

namespace NumericalSemigroup
namespace GeneralQ4Reductions

open Section5

/-! ## The two concrete cutoff semigroups `T` and `U` -/

/-- `T = ⟨P₁⟩ ∪ [c,∞)`, the Section 4 cutoff semigroup. -/
noncomputable def cutoffT (S : NS) : NS :=
  cutoffNS S (S.Plevel 1)
    (fun a ha => Plevel_mem_S ha)
    (fun a ha => Plevel_ge_mult ha)

/-- `U = ⟨P₁ ∪ P₂⟩ ∪ [c,∞)`, the Section 6 cutoff semigroup. -/
noncomputable def cutoffU (S : NS) : NS :=
  cutoffNS S (S.Plevel 1 ∪ S.Plevel 2)
    (by
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · exact Plevel_mem_S h
      · exact Plevel_mem_S h)
    (by
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · exact Plevel_ge_mult h
      · exact Plevel_ge_mult h)

lemma cutoffT_conductor (S : NS) : (cutoffT S).conductor = S.conductor :=
  cutoffNS_conductor S (S.Plevel 1) _ _

lemma cutoffU_conductor (S : NS) : (cutoffU S).conductor = S.conductor :=
  cutoffNS_conductor S (S.Plevel 1 ∪ S.Plevel 2) _ _

lemma mult_mem_Plevel_one_union (S : NS) :
    S.mult ∈ S.Plevel 1 ∪ S.Plevel 2 :=
  Finset.mem_union_left _ (mult_mem_Plevel_one S S.q_pos)

lemma cutoffT_mult (S : NS) : (cutoffT S).mult = S.mult :=
  cutoffNS_mult S (S.Plevel 1) _ _ (mult_mem_Plevel_one S S.q_pos)

lemma cutoffU_mult (S : NS) : (cutoffU S).mult = S.mult :=
  cutoffNS_mult S (S.Plevel 1 ∪ S.Plevel 2) _ _ (mult_mem_Plevel_one_union S)

lemma cutoffT_q (S : NS) (hq : S.q = 4) : (cutoffT S).q = 4 := by
  unfold cutoffT
  rw [cutoffNS_q S (S.Plevel 1) _ _ (mult_mem_Plevel_one S S.q_pos)]
  exact hq

lemma cutoffU_q (S : NS) (hq : S.q = 4) : (cutoffU S).q = 4 := by
  unfold cutoffU
  rw [cutoffNS_q S (S.Plevel 1 ∪ S.Plevel 2) _ _ (mult_mem_Plevel_one_union S)]
  exact hq

lemma cutoffT_rho (S : NS) : (cutoffT S).rho = S.rho :=
  cutoffNS_rho S (S.Plevel 1) _ _ (mult_mem_Plevel_one S S.q_pos)

lemma cutoffU_rho (S : NS) : (cutoffU S).rho = S.rho :=
  cutoffNS_rho S (S.Plevel 1 ∪ S.Plevel 2) _ _ (mult_mem_Plevel_one_union S)

lemma cutoffT_Pleft (S : NS) (hq : S.q = 4) :
    (cutoffT S).Pleft = S.Plevel 1 :=
  cutoffNS_Pleft_eq S (S.Plevel 1) _ _
    (fun a ha => Plevel_lt_conductor hq (by norm_num) ha)
    (fun a ha => Plevel_isPrimitive ha)

lemma cutoffU_Pleft (S : NS) (hq : S.q = 4) :
    (cutoffU S).Pleft = S.Plevel 1 ∪ S.Plevel 2 :=
  cutoffNS_Pleft_eq S (S.Plevel 1 ∪ S.Plevel 2) _ _
    (by
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · exact Plevel_lt_conductor hq (by norm_num) h
      · exact Plevel_lt_conductor hq (by norm_num) h)
    (by
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · exact Plevel_isPrimitive h
      · exact Plevel_isPrimitive h)

lemma levelFilter_Plevel_one (S : NS) :
    levelFilter S (S.Plevel 1) 1 = S.Plevel 1 := by
  ext x
  rw [mem_levelFilter]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, Plevel_inLevel h⟩

lemma levelFilter_Plevel_one_two (S : NS) :
    levelFilter S (S.Plevel 1) 2 = ∅ := by
  ext x
  rw [mem_levelFilter]
  constructor
  · rintro ⟨hx1, hx2⟩
    have := inLevel_unique (Plevel_inLevel hx1) hx2
    omega
  · intro h
    exact (Finset.notMem_empty x h).elim

lemma levelFilter_Plevel_one_three (S : NS) :
    levelFilter S (S.Plevel 1) 3 = ∅ := by
  ext x
  rw [mem_levelFilter]
  constructor
  · rintro ⟨hx1, hx3⟩
    have := inLevel_unique (Plevel_inLevel hx1) hx3
    omega
  · intro h
    exact (Finset.notMem_empty x h).elim

lemma levelFilter_Plevel_union_one (S : NS) :
    levelFilter S (S.Plevel 1 ∪ S.Plevel 2) 1 = S.Plevel 1 := by
  ext x
  rw [mem_levelFilter, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hx1⟩
    · exact h
    · have := inLevel_unique (Plevel_inLevel h) hx1
      omega
  · intro hx1
    exact ⟨Or.inl hx1, Plevel_inLevel hx1⟩

lemma levelFilter_Plevel_union_two (S : NS) :
    levelFilter S (S.Plevel 1 ∪ S.Plevel 2) 2 = S.Plevel 2 := by
  ext x
  rw [mem_levelFilter, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hx2⟩
    · have := inLevel_unique (Plevel_inLevel h) hx2
      omega
    · exact h
  · intro hx2
    exact ⟨Or.inr hx2, Plevel_inLevel hx2⟩

lemma levelFilter_Plevel_union_three (S : NS) :
    levelFilter S (S.Plevel 1 ∪ S.Plevel 2) 3 = ∅ := by
  ext x
  rw [mem_levelFilter]
  constructor
  · rintro ⟨h12, hx3⟩
    rcases Finset.mem_union.mp h12 with h | h
    · have := inLevel_unique (Plevel_inLevel h) hx3; omega
    · have := inLevel_unique (Plevel_inLevel h) hx3; omega
  · intro h
    exact (Finset.notMem_empty x h).elim

lemma cutoffT_Plevel_one (S : NS) (hq : S.q = 4) :
    (cutoffT S).Plevel 1 = S.Plevel 1 := by
  unfold cutoffT
  rw [cutoffNS_Plevel_eq S (S.Plevel 1) _ _ (mult_mem_Plevel_one S S.q_pos)
    (cutoffT_Pleft S hq) hq 1 (by norm_num), levelFilter_Plevel_one]

lemma cutoffT_Plevel_two (S : NS) (hq : S.q = 4) :
    (cutoffT S).Plevel 2 = ∅ := by
  unfold cutoffT
  rw [cutoffNS_Plevel_eq S (S.Plevel 1) _ _ (mult_mem_Plevel_one S S.q_pos)
    (cutoffT_Pleft S hq) hq 2 (by norm_num), levelFilter_Plevel_one_two]

lemma cutoffT_Plevel_three (S : NS) (hq : S.q = 4) :
    (cutoffT S).Plevel 3 = ∅ := by
  unfold cutoffT
  rw [cutoffNS_Plevel_eq S (S.Plevel 1) _ _ (mult_mem_Plevel_one S S.q_pos)
    (cutoffT_Pleft S hq) hq 3 (by norm_num), levelFilter_Plevel_one_three]

lemma cutoffU_Plevel_one (S : NS) (hq : S.q = 4) :
    (cutoffU S).Plevel 1 = S.Plevel 1 := by
  unfold cutoffU
  rw [cutoffNS_Plevel_eq S (S.Plevel 1 ∪ S.Plevel 2) _ _
    (mult_mem_Plevel_one_union S) (cutoffU_Pleft S hq) hq 1 (by norm_num),
    levelFilter_Plevel_union_one]

lemma cutoffU_Plevel_two (S : NS) (hq : S.q = 4) :
    (cutoffU S).Plevel 2 = S.Plevel 2 := by
  unfold cutoffU
  rw [cutoffNS_Plevel_eq S (S.Plevel 1 ∪ S.Plevel 2) _ _
    (mult_mem_Plevel_one_union S) (cutoffU_Pleft S hq) hq 2 (by norm_num),
    levelFilter_Plevel_union_two]

lemma cutoffU_Plevel_three (S : NS) (hq : S.q = 4) :
    (cutoffU S).Plevel 3 = ∅ := by
  unfold cutoffU
  rw [cutoffNS_Plevel_eq S (S.Plevel 1 ∪ S.Plevel 2) _ _
    (mult_mem_Plevel_one_union S) (cutoffU_Pleft S hq) hq 3 (by norm_num),
    levelFilter_Plevel_union_three]

/-- `T` has concentrated profile `(p₁,0,0)`. -/
lemma cutoffT_concentrated (S : NS) (hq : S.q = 4) :
    (cutoffT S).Pleft = firstLevelPrims (cutoffT S) := by
  classical
  set T := cutoffT S
  have hTm : T.mult = S.mult := cutoffT_mult S
  have hTr : T.rho = S.rho := cutoffT_rho S
  have hP : T.Pleft = S.Plevel 1 := cutoffT_Pleft S hq
  have hX : T.Xlevel 1 = S.Xlevel 1 := by
    ext x
    constructor
    · intro hx
      have hx' := (T.mem_Xlevel).1 hx
      have hxap := (T.mem_apery).1 hx'.1
      have hxpos : 0 < x := by
        have hlev := hx'.2
        unfold NS.inLevel at hlev
        rw [hTm, hTr] at hlev
        by_contra hnot
        have hx0 : x = 0 := by omega
        rw [hx0] at hlev
        have hr := S.rho_lt_mult
        have hm := S.mult_pos
        omega
      have hxc : x < T.conductor := by
        have hup := hx'.2.2
        unfold NS.inLevel at hup
        rw [hTm, hTr] at hup
        have hc4 : S.conductor = 4 * S.mult - S.rho := by
          rw [S.conductor_eq_q_mul_sub_rho, hq]
        have hsub : 2 * S.mult - S.rho ≤ 4 * S.mult - S.rho :=
          Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult (by norm_num)) S.rho
        have hTc : T.conductor = S.conductor := cutoffT_conductor S
        rw [hTc]
        omega
      have hxprim : T.IsPrimitive x := by
        refine ⟨hxap.1, hxpos, ?_⟩
        intro y z hy hz hypos hzpos heq
        have hyge : T.mult ≤ y := T.mult_le hy hypos
        have hzge : T.mult ≤ z := T.mult_le hz hzpos
        have hup := hx'.2.2
        unfold NS.inLevel at hup
        rw [hTm] at hup
        have hm := S.mult_pos
        omega
      have hxP : x ∈ T.Pleft := (T.mem_Pleft).2 ⟨(T.mem_primitives).2 hxprim, hxc⟩
      rw [hP] at hxP
      have hxnem : x ≠ S.mult := by
        intro heq
        have hap : T.IsApery x := (T.mem_apery).1 hx'.1
        have hap2 := hap.2
        rw [hTm.trans heq.symm] at hap2
        rcases hap2 with hlt | hnot
        · exact (lt_irrefl _) hlt
        · exact hnot (by rw [Nat.sub_self]; exact T.zero_mem)
      rw [Plevel_one_eq_insert_mult_Xlevel_one S, Finset.mem_insert] at hxP
      rcases hxP with hxm | hxX1
      · exact absurd hxm hxnem
      · exact hxX1
    · intro hxX
      have hxX' := (S.mem_Xlevel).1 hxX
      have hxap := (S.mem_apery).1 hxX'.1
      have hlevS : S.inLevel 1 x := hxX'.2
      have hxP1 : x ∈ S.Plevel 1 := by
        rw [Plevel_one_eq_insert_mult_Xlevel_one S, Finset.mem_insert]
        exact Or.inr hxX
      have hxT : x ∈ T := by
        change x ∈ cutoffT S
        unfold cutoffT
        exact Or.inr ⟨1, mem_sumExact_one.mpr hxP1⟩
      have hap : T.IsApery x := by
        refine ⟨hxT, ?_⟩
        by_cases hlt : x < T.mult
        · exact Or.inl hlt
        · right
          intro hsubT
          have hsubT' : x - T.mult ∈ cutoffT S := hsubT
          have hsubS : x - T.mult ∈ S := cutoffNS_subset S (S.Plevel 1) _ _ hsubT'
          rw [hTm] at hsubS
          rcases hxap.2 with hlt' | hnot'
          · rw [hTm] at hlt
            exact hlt hlt'
          · exact hnot' hsubS
      rw [NS.mem_Xlevel]
      refine ⟨(T.mem_apery).2 hap, ?_⟩
      unfold NS.inLevel at hlevS ⊢
      rw [hTm, hTr]
      exact hlevS
  rw [hP]
  rw [firstLevelPrims, hX, hTm]
  exact Plevel_one_eq_insert_mult_Xlevel_one S

/-- `U` has profile `(p₁,p₂,0)`. -/
lemma cutoffU_Plevel_three_eq_empty (S : NS) (hq : S.q = 4) :
    (cutoffU S).Plevel 3 = ∅ := cutoffU_Plevel_three S hq

lemma cutoffT_Pleft_card (S : NS) (hq : S.q = 4) :
    (cutoffT S).Pleft.card = (S.Plevel 1).card := by
  rw [cutoffT_Pleft S hq]

lemma cutoffU_Pleft_card (S : NS) (hq : S.q = 4) :
    (cutoffU S).Pleft.card = (S.Plevel 1).card + (S.Plevel 2).card := by
  rw [cutoffU_Pleft S hq]
  rw [Finset.card_union_of_disjoint (Plevel_disjoint_levels S (by norm_num))]

end GeneralQ4Reductions
end NumericalSemigroup

namespace NumericalSemigroup
namespace GeneralQ4Reductions

open Section5
open GeneralQ4

/-! ## Binomial casts and the left-primitive differences -/

lemma six_mul_choose_three (n : ℕ) :
    6 * (n.choose 3 : ℤ) = sixC3 (n : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [ConcentratedAudit.cast_choose_three n]
  simp only [sixC3]
  push_cast
  ring

lemma Pleft_sdiff_P1_eq_P3 (S : NS) (hq : S.q = 4)
    (hp2 : S.Plevel 2 = ∅) :
    S.Pleft \ S.Plevel 1 = S.Plevel 3 := by
  classical
  ext x
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hxP, hxnot1⟩
    have hx := hxP
    rw [Pleft_eq_union_Plevel_123 S hq] at hx
    rcases Finset.mem_union.mp hx with hx12 | hx3
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · exact absurd hx1 hxnot1
      · rw [hp2] at hx2
        exact (Finset.notMem_empty x hx2).elim
    · exact hx3
  · intro hx3
    refine ⟨?_, ?_⟩
    · rw [Pleft_eq_union_Plevel_123 S hq]
      exact Finset.mem_union_right _ hx3
    · intro hx1
      have := Plevel_disjoint_levels S (show (1 : ℕ) ≠ 3 by omega)
      rw [Finset.disjoint_left] at this
      exact this hx1 hx3

lemma Pleft_sdiff_P12_eq_P3 (S : NS) (hq : S.q = 4) :
    S.Pleft \ (S.Plevel 1 ∪ S.Plevel 2) = S.Plevel 3 := by
  classical
  ext x
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hxP, hxnot12⟩
    have hx := hxP
    rw [Pleft_eq_union_Plevel_123 S hq] at hx
    rcases Finset.mem_union.mp hx with hx12 | hx3
    · exact absurd hx12 hxnot12
    · exact hx3
  · intro hx3
    refine ⟨?_, ?_⟩
    · rw [Pleft_eq_union_Plevel_123 S hq]
      exact Finset.mem_union_right _ hx3
    · intro hx12
      rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · have := Plevel_disjoint_levels S (show (1 : ℕ) ≠ 3 by omega)
        rw [Finset.disjoint_left] at this
        exact this hx1 hx3
      · have := Plevel_disjoint_levels S (show (2 : ℕ) ≠ 3 by omega)
        rw [Finset.disjoint_left] at this
        exact this hx2 hx3

lemma Pleft_sdiff_P1_ge_three (S : NS) (hq : S.q = 4)
    (hp2 : S.Plevel 2 = ∅) :
    ∀ b ∈ S.Pleft \ S.Plevel 1, 3 * S.mult - S.rho ≤ b := by
  intro b hb
  have hb' := hb
  rw [Pleft_sdiff_P1_eq_P3 S hq hp2] at hb'
  have hlev := Plevel_inLevel hb'
  unfold NS.inLevel at hlev
  omega

lemma Pleft_sdiff_P12_ge_three (S : NS) (hq : S.q = 4) :
    ∀ b ∈ S.Pleft \ (S.Plevel 1 ∪ S.Plevel 2), 3 * S.mult - S.rho ≤ b := by
  intro b hb
  have hb' := hb
  rw [Pleft_sdiff_P12_eq_P3 S hq] at hb'
  have hlev := Plevel_inLevel hb'
  unfold NS.inLevel at hlev
  omega

/-- `|L(T)| ≥ 1 + 3 |P₁|` for the concentrated cutoff semigroup `T`. -/
lemma cutoffT_L_card_ge (S : NS) (hq : S.q = 4) :
    1 + 3 * (S.Plevel 1).card ≤ (cutoffT S).L.card := by
  set T := cutoffT S
  have hTq : T.q = 4 := cutoffT_q S hq
  have hL := L_card_eq_four_add_three_alpha T hTq
  have ha1 : T.alpha 1 = (T.Xlevel 1).card := alpha_one_eq_Xlevel_one_card T hTq
  have hp1T : (T.Plevel 1).card = (T.Xlevel 1).card + 1 :=
    Plevel_one_card_eq_Xlevel_one_add_one T
  have hP1T : T.Plevel 1 = S.Plevel 1 := cutoffT_Plevel_one S hq
  have hp1pos : 1 ≤ (S.Plevel 1).card :=
    Finset.card_pos.mpr ⟨S.mult, mult_mem_Plevel_one S S.q_pos⟩
  have hk : (T.Xlevel 1).card + 1 = (S.Plevel 1).card := by
    rw [← hp1T, ← hP1T]
  omega

/-- Section 4 reduction: the `p₂ = 0` profiles reduce to the concentrated
case on `T = ⟨P₁⟩ ∪ [c,∞)`. -/
theorem p2zero_reduction (S : NS) (hq : S.q = 4)
    (hp2 : S.Plevel 2 = ∅)
    (hT : -(((S.Plevel 1).card.choose 3 : ℕ) : ℤ) ≤ (cutoffT S).W0) :
    -(((S.Pleft.card).choose 3 : ℕ) : ℤ) ≤ S.W0 := by
  classical
  set T := cutoffT S
  set k : ℕ := (S.Plevel 1).card
  set s : ℕ := (S.Plevel 3).card
  set B : Finset ℕ := S.Pleft \ S.Plevel 1
  have hB_eq : B = S.Plevel 3 := Pleft_sdiff_P1_eq_P3 S hq hp2
  have hBcard : B.card = s := by rw [hB_eq]
  have hB_ge : ∀ b ∈ B, 3 * S.mult - S.rho ≤ b :=
    Pleft_sdiff_P1_ge_three S hq hp2
  have hPcard : S.Pleft.card = k + s := by
    have h := Pleft_card_eq_sum_Plevel_123 S hq
    have hp2card : (S.Plevel 2).card = 0 := by rw [hp2]; simp
    dsimp [k, s]
    omega
  -- `T.Pleft = P₁`
  have hPleftT : T.Pleft = S.Plevel 1 := cutoffT_Pleft S hq
  have hPleftT_card : T.Pleft.card = k := by rw [hPleftT]
  -- left-part decomposition
  have hL := cutoffNS_L_eq S (S.Plevel 1) (fun a ha => Plevel_mem_S ha)
    (fun a ha => Plevel_ge_mult ha) hB_ge hq
  have hLmem : S.L = T.L ∪ B := by
    have h := hL.1
    simpa [T, cutoffT, B] using h
  have hLdisj : Disjoint T.L B := by
    have h := hL.2
    simpa [T, cutoffT, B] using h
  have hLcard : S.L.card = T.L.card + s := by
    rw [hLmem, Finset.card_union_of_disjoint hLdisj, hBcard]
  -- `d₄` comparison
  have hDq := cutoffNS_dq_le S (S.Plevel 1)
    (fun a ha => Plevel_mem_S ha) (fun a ha => Plevel_ge_mult ha)
    (mult_mem_Plevel_one S S.q_pos) (fun a ha => by
      rw [Pleft_eq_union_Plevel_123 S hq]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ ha))
    hB_ge hq
  have hDq' : S.dq ≤ T.dq + s * k := by
    have h := hDq
    have hBcard' : (S.Pleft \ S.Plevel 1).card = s := hBcard
    simpa [T, cutoffT, B, hBcard', k] using h
  -- `|L(T)| ≥ 1 + 3k`
  have hLT : 1 + 3 * k ≤ T.L.card := cutoffT_L_card_ge S hq
  -- W0 difference
  have hWdiff : (s : ℤ) * (1 + (s : ℤ)) ≤ S.W0 - T.W0 := by
    unfold NS.W0
    have hqT : T.q = 4 := cutoffT_q S hq
    have hrhoT : T.rho = S.rho := cutoffT_rho S
    rw [hqT, hrhoT, hPcard, hPleftT_card, hLcard]
    push_cast
    have hDqZ : (S.dq : ℤ) ≤ (T.dq : ℤ) + (s : ℤ) * (k : ℤ) := by
      exact_mod_cast hDq'
    have hLTZ : (1 : ℤ) + 3 * (k : ℤ) ≤ (T.L.card : ℤ) := by exact_mod_cast hLT
    have hprod : (s : ℤ) * (1 + 3 * (k : ℤ)) ≤ (s : ℤ) * (T.L.card : ℤ) :=
      mul_le_mul_of_nonneg_left hLTZ (by positivity)
    nlinarith [hprod, hDqZ]
  -- combine with the concentrated bound on `T`
  have hchoose_mono : (k.choose 3 : ℤ) ≤ ((k + s).choose 3 : ℤ) := by
    exact_mod_cast Nat.choose_le_choose 3 (Nat.le_add_right k s)
  have htarget : -(((k + s).choose 3 : ℕ) : ℤ) ≤ S.W0 := by
    push_cast
    have : (s : ℤ) * (1 + (s : ℤ)) ≥ 0 := by positivity
    nlinarith
  have hPcard' : S.Pleft.card = k + s := hPcard
  rwa [hPcard']

end GeneralQ4Reductions
end NumericalSemigroup

namespace NumericalSemigroup
namespace GeneralQ4Reductions

open Section5
open GeneralQ4

/-- Section 6 reduction: profiles with `p₁ ≥ 2`, `p₂ ≥ 1`, `p₃ > 0` reduce to
the central case `p₃ = 0` on `U = ⟨P₁ ∪ P₂⟩ ∪ [c,∞)`. -/
theorem p3_elimination_reduction (S : NS) (hq : S.q = 4)
    (hp1 : 2 ≤ (S.Plevel 1).card)
    (hp2pos : 1 ≤ (S.Plevel 2).card)
    (hp3pos : 1 ≤ (S.Plevel 3).card)
    (hU : -((((S.Plevel 1).card + (S.Plevel 2).card).choose 3 : ℕ) : ℤ) ≤
      (cutoffU S).W0) :
    -((S.Pleft.card.choose 3 : ℕ) : ℤ) ≤ S.W0 := by
  classical
  set T := cutoffU S
  set p1c : ℕ := (S.Plevel 1).card
  set p2c : ℕ := (S.Plevel 2).card
  set k : ℕ := p1c + p2c
  set s : ℕ := (S.Plevel 3).card
  set A : Finset ℕ := S.Plevel 1 ∪ S.Plevel 2
  set B : Finset ℕ := S.Pleft \ A
  have hA_sub : ∀ a ∈ A, a ∈ S := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact Plevel_mem_S h
    · exact Plevel_mem_S h
  have hA_ge : ∀ a ∈ A, S.mult ≤ a := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact Plevel_ge_mult h
    · exact Plevel_ge_mult h
  have hA_Pleft : ∀ a ∈ A, a ∈ S.Pleft := by
    intro a ha
    rw [Pleft_eq_union_Plevel_123 S hq]
    rcases Finset.mem_union.mp ha with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hmA : S.mult ∈ A := by
    simpa [A] using mult_mem_Plevel_one_union S
  have hB_eq : B = S.Plevel 3 := Pleft_sdiff_P12_eq_P3 S hq
  have hBcard : B.card = s := by rw [hB_eq]
  have hB_ge : ∀ b ∈ B, 3 * S.mult - S.rho ≤ b :=
    Pleft_sdiff_P12_ge_three S hq
  have hAcard : A.card = k := by
    dsimp [A, k, p1c, p2c]
    rw [Finset.card_union_of_disjoint
      (Plevel_disjoint_levels S (show (1 : ℕ) ≠ 2 by norm_num))]
  have hPcard : S.Pleft.card = k + s := by
    have h := Pleft_card_eq_sum_Plevel_123 S hq
    dsimp [k, p1c, p2c, s]
    omega
  have hPleftT : T.Pleft = A := by
    have h := cutoffU_Pleft S hq
    simpa [T, cutoffU, A] using h
  have hPleftT_card : T.Pleft.card = k := by
    rw [hPleftT, hAcard]
  -- left-part decomposition
  have hL := cutoffNS_L_eq S A hA_sub hA_ge hB_ge hq
  have hLmem : S.L = T.L ∪ B := by
    have h := hL.1
    simpa [T, cutoffU, A, B] using h
  have hLdisj : Disjoint T.L B := by
    have h := hL.2
    simpa [T, cutoffU, A, B] using h
  have hLcard : S.L.card = T.L.card + s := by
    rw [hLmem, Finset.card_union_of_disjoint hLdisj, hBcard]
  -- `d₄` comparison
  have hDq := cutoffNS_dq_le S A hA_sub hA_ge hmA hA_Pleft hB_ge hq
  have hDq' : S.dq ≤ T.dq + s * k := by
    have h := hDq
    simpa [T, cutoffU, B, hBcard, hAcard] using h
  -- lower bound on `|L(S)|`
  have hLS : 1 + 3 * p1c + 2 * p2c + s ≤ S.L.card := by
    have h := Pleft_card_ge_q4 S hq
    simpa [p1c, p2c, s] using h
  -- `W0(S) - W0(U)` lower bound
  have hWdiff : (s : ℤ) * ((1 : ℤ) + (s : ℤ) - (p2c : ℤ)) ≤ S.W0 - T.W0 := by
    unfold NS.W0
    have hTq : T.q = 4 := cutoffU_q S hq
    have hrhoT : T.rho = S.rho := cutoffU_rho S
    rw [hTq, hrhoT, hPcard, hPleftT_card, hLcard]
    push_cast
    have hDqZ : (S.dq : ℤ) ≤ (T.dq : ℤ) + (s : ℤ) * (k : ℤ) := by
      exact_mod_cast hDq'
    have hLSZ : 1 + 3 * (p1c : ℤ) + 2 * (p2c : ℤ) + (s : ℤ) ≤ (S.L.card : ℤ) := by
      exact_mod_cast hLS
    have hprod := mul_le_mul_of_nonneg_left hLSZ (by positivity : (0 : ℤ) ≤ (s : ℤ))
    have hkz : (k : ℤ) = (p1c : ℤ) + (p2c : ℤ) := by
      dsimp [k]
    nlinarith [hprod, hDqZ, hkz]
  -- polynomial inequality from Section 6
  have hk3 : 3 ≤ k := by dsimp [k, p1c, p2c]; omega
  have hp2le : p2c ≤ k - 2 := by dsimp [k]; omega
  have hk3Z : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk3
  have hp2leZ : (p2c : ℤ) ≤ (k : ℤ) - 2 := by
    have hk2 : 2 ≤ k := by omega
    have h : (p2c : ℤ) ≤ ((k - 2 : ℕ) : ℤ) := by exact_mod_cast hp2le
    rw [Nat.cast_sub hk2] at h
    push_cast at h
    exact h
  have hsZ1 : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hp3pos
  have hpoly := p3_elimination_polynomial (k : ℤ) (p2c : ℤ) (s : ℤ)
    hk3Z hp2leZ hsZ1
  have h1 := six_mul_choose_three (k + s)
  have h2 := six_mul_choose_three k
  rw [Nat.cast_add] at h1
  rw [← h1, ← h2] at hpoly
  have hnonneg : 0 ≤ ((k + s).choose 3 : ℤ) - (k.choose 3 : ℤ) +
      (s : ℤ) * (1 + (s : ℤ) - (p2c : ℤ)) := by
    have hsZ : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hp3pos
    have hprodpos : 0 < 6 * ((s : ℤ) * ((s : ℤ) + 1)) := by positivity
    nlinarith [hpoly, hprodpos]
  -- combine
  have hU' : -((k.choose 3 : ℕ) : ℤ) ≤ T.W0 := by
    simpa [T, k, p1c, p2c] using hU
  have hsum : 0 ≤ S.W0 + ((k + s).choose 3 : ℤ) := by
    nlinarith [hWdiff, hU', hnonneg]
  rw [hPcard]
  linarith

end GeneralQ4Reductions
end NumericalSemigroup

namespace NumericalSemigroup
namespace GeneralQ4Reductions

open Section5
open GeneralQ4

/-! ## Concentrated case: identity, small `k ≤ 3`, and all-`k` assembly -/

/-- The concentrated identity `eq:W0` on the project `NS` base (transported from
`ConcentratedIdentities.q4_W0_sub_rho`). -/
theorem concentrated_W0_sub_rho_NS (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.W0 - (S.rho : ℤ) =
      3 * (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) +
        (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ) -
        4 * (S.alpha 4 : ℤ) := by
  let T : AddSubmonoid ℕ := S.toAddSubmonoid
  have hS : T.IsNumericalSemigroup := S.isNumericalSemigroup_toAddSubmonoid
  have hqT : TauCetiPath.q T = 4 := by rw [NS.q_toAddSubmonoid, hq]
  have hconcT : TauCetiPath.IsConcentrated T := by
    unfold TauCetiPath.IsConcentrated
    rw [NS.Pleft_toAddSubmonoid, NS.mult_toAddSubmonoid, NS.Xlevel_toAddSubmonoid]
    exact hconc
  have h := TauCetiPath.q4_W0_sub_rho T hS hqT hconcT
  rw [NS.W0_toAddSubmonoid, NS.rho_toAddSubmonoid] at h
  have halpha : ∀ i, TauCetiPath.alpha T i = S.alpha i := fun i => NS.alpha_toAddSubmonoid S i
  have hn : TauCetiPath.nLeft T = S.Pleft.card := by
    unfold TauCetiPath.nLeft
    rw [NS.Pleft_toAddSubmonoid]
  simp only [halpha, hn] at h
  exact h

lemma cast_R_NS (k : ℕ) (hk : 1 ≤ k) :
    (Section5.R k : ℤ) = 3 * (k : ℤ) * ((k : ℤ) - 1) +
      ((k.choose 3 : ℕ) : ℤ) := by
  unfold Section5.R
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk]
  push_cast
  ring

lemma smallk_constraint_one (k t : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 3)
    (h : 2 * t ≤ k * (k - 1)) : t ≤ Nat.choose k 2 := by
  interval_cases k <;> norm_num [Nat.choose] at * <;> omega

lemma smallk_raise2_bound (k a b : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 3)
    (ha : a ≤ Nat.choose k 2) (h : 3 * b ≤ (k + 1) * a) :
    b ≤ raise2small a := by
  interval_cases k
  · simp at ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp [raise2small] at h ⊢
    omega
  · simp at ha
    interval_cases a <;> simp [raise2small] at h ⊢ <;> omega
  · simp at ha
    interval_cases a <;> simp [raise2small] at h ⊢ <;> omega

lemma smallk_raise3_bound (k a b z : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 3)
    (ha : a ≤ Nat.choose k 2) (hb : b ≤ raise2small a)
    (h : 4 * z ≤ (k + 2) * b) :
    z ≤ raise3small b := by
  interval_cases k
  · simp at ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp [raise2small] at hb
    have hb0 : b = 0 := by omega
    subst hb0
    simp [raise3small] at h ⊢
    omega
  · simp at ha
    interval_cases a
    · simp [raise2small] at hb
      have hb0 : b = 0 := by omega
      subst hb0
      simp [raise3small] at h ⊢
      omega
    · simp [raise2small] at hb
      have hb1 : b ≤ 1 := by omega
      interval_cases b <;> simp [raise3small] at h ⊢ <;> omega
  · simp at ha
    interval_cases a
    · simp [raise2small] at hb
      have hb0 : b = 0 := by omega
      subst hb0
      simp [raise3small] at h ⊢
      omega
    · simp [raise2small] at hb
      have hb1 : b ≤ 1 := by omega
      interval_cases b <;> simp [raise3small] at h ⊢ <;> omega
    · simp [raise2small] at hb
      have hb2 : b ≤ 2 := by omega
      interval_cases b <;> simp [raise3small] at h ⊢ <;> omega
    · simp [raise2small] at hb
      have hb4 : b ≤ 4 := by omega
      interval_cases b <;> simp [raise3small] at h ⊢ <;> omega

/-- Concentrated profiles with `1 ≤ k ≤ 3`. -/
theorem concentrated_small_k (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S)
    (hk1 : 1 ≤ S.Pleft.card) (hk3 : S.Pleft.card ≤ 3) :
    -(((S.Pleft.card).choose 3 : ℕ) : ℤ) ≤ S.W0 := by
  classical
  set k : ℕ := S.Pleft.card
  have hbands := Q4Bands.q4_bands S hq hconc
  rcases hbands with ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩
  have hb1' : 2 * (S.alpha 2 + u S) ≤ k * (k - 1) := by simpa [k] using hb1
  have hb2' : 3 * (v S + w S) ≤ (k + 1) * (S.alpha 2 + u S) := by simpa [k] using hb2
  have hb3' : 3 * v S ≤ (k + 1) * S.alpha 2 := by simpa [k] using hb3
  have hb4' : 4 * z S ≤ (k + 2) * v S := by simpa [k] using hb4
  have hac : S.alpha 2 + u S ≤ Nat.choose k 2 :=
    smallk_constraint_one k (S.alpha 2 + u S) hk1 hk3 hb1'
  have ha : S.alpha 2 ≤ Nat.choose k 2 := by omega
  have hb : v S ≤ raise2small (S.alpha 2) :=
    smallk_raise2_bound k (S.alpha 2) (v S) hk1 hk3 ha hb3'
  have hbd : v S + w S ≤ raise2small (S.alpha 2 + u S) :=
    smallk_raise2_bound k (S.alpha 2 + u S) (v S + w S) hk1 hk3 hac hb2'
  have he : z S ≤ raise3small (v S) :=
    smallk_raise3_bound k (S.alpha 2) (v S) (z S) hk1 hk3 ha hb hb4'
  have hbc := finitebc_k_le_three k (S.alpha 2) (v S) (u S) (w S) (z S)
    hk1 hk3 hac hb hbd he
  -- convert the `d + e`/`b + c` inequality to `α₄`, `α₃`
  have ha3le : S.alpha 3 ≤ v S + u S := by
    rw [alpha_three_eq hq hconc]
    have := ov3_le_u S
    omega
  have ha4le : S.alpha 4 ≤ w S + z S := by
    rw [alpha_four_eq hq hconc]
    have := ov4_le_w S
    omega
  have ha3Z : (S.alpha 3 : ℤ) ≤ (v S : ℤ) + (u S : ℤ) := by
    exact_mod_cast ha3le
  have ha4Z : (S.alpha 4 : ℤ) ≤ (w S : ℤ) + (z S : ℤ) := by
    exact_mod_cast ha4le
  have hbc' : 4 * ((w S : ℤ) + (z S : ℤ)) ≤
      (bigR k : ℤ) + (2 * (k : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((k : ℤ) - 4) * ((v S : ℤ) + (u S : ℤ)) := by
    have h := hbc
    push_cast at h
    exact h
  have hcoef : (k : ℤ) - 4 < 0 := by
    have : (k : ℤ) ≤ 3 := by exact_mod_cast hk3
    linarith
  have hstep : ((k : ℤ) - 4) * ((v S : ℤ) + (u S : ℤ)) ≤
      ((k : ℤ) - 4) * (S.alpha 3 : ℤ) :=
    mul_le_mul_of_nonpos_left ha3Z (le_of_lt hcoef)
  have hbigR : (bigR k : ℤ) = (Section5.R k : ℤ) := rfl
  have hRineq : 4 * (S.alpha 4 : ℤ) ≤ (Section5.R k : ℤ) +
      (2 * (k : ℤ) - 4) * (S.alpha 2 : ℤ) +
      ((k : ℤ) - 4) * (S.alpha 3 : ℤ) := by
    nlinarith [hbc', ha4Z, hstep, hbigR]
  -- conclude via the concentrated identity
  have hW := concentrated_W0_sub_rho_NS S hq hconc
  have hcastR := cast_R_NS k hk1
  have hkP : S.Pleft.card = k := rfl
  have hW' : S.W0 - (S.rho : ℤ) =
      3 * (k : ℤ) * ((k : ℤ) - 1) +
        (2 * (k : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((k : ℤ) - 4) * (S.alpha 3 : ℤ) -
        4 * (S.alpha 4 : ℤ) := by
    simpa [k] using hW
  have hchoose : ((k.choose 3 : ℕ) : ℤ) =
      (Section5.R k : ℤ) - 3 * (k : ℤ) * ((k : ℤ) - 1) := by
    rw [hcastR]; ring
  have hdiff : -((k.choose 3 : ℕ) : ℤ) ≤ S.W0 - (S.rho : ℤ) := by
    rw [hW', hchoose]
    linarith
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  have htarget : -((k.choose 3 : ℕ) : ℤ) ≤ S.W0 := by linarith
  simpa [k] using htarget

/-- Concentrated Theorem C for every `k ≥ 1` (all profiles with `p₂ = p₃ = 0`). -/
theorem concentrated_all_k (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    -(((S.Pleft.card).choose 3 : ℕ) : ℤ) ≤ S.W0 := by
  by_cases hk4 : 4 ≤ S.Pleft.card
  · have h := Q4Bands.theorem_C_W0_sub_rho_NSS S hq hconc hk4
    have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
    linarith
  · have hkpos : 1 ≤ S.Pleft.card := by
      have hP : S.Pleft = insert S.mult (S.Xlevel 1) := by
        rw [hconc, firstLevelPrims, ← Plevel_one_eq_insert_mult_Xlevel_one S]
      have hmem : S.mult ∈ insert S.mult (S.Xlevel 1) := by simp
      rw [hP]
      exact Finset.card_pos.mpr ⟨S.mult, hmem⟩
    have hk3 : S.Pleft.card ≤ 3 := by omega
    exact concentrated_small_k S hq hconc hkpos hk3

end GeneralQ4Reductions
end NumericalSemigroup

namespace NumericalSemigroup
namespace GeneralQ4Reductions

open Section5
open GeneralQ4

/-- Interface for the `p₁ = 1` branch (Section 5 of
`results/general-q4-complete.md`). -/
def P1Eq1Branch : Prop :=
  ∀ S : NS, S.q = 4 → (S.Plevel 1).card = 1 →
    -((S.Pleft.card.choose 3 : ℕ) : ℤ) ≤ S.W0

/-- Interface for the central `p₃ = 0` branch (Section 7 of
`results/general-q4-complete.md`). -/
def CentralBranch : Prop :=
  ∀ S : NS, S.q = 4 → 2 ≤ (S.Plevel 1).card → 1 ≤ (S.Plevel 2).card →
    S.Plevel 3 = ∅ →
    -((S.Pleft.card.choose 3 : ℕ) : ℤ) ≤ S.W0

/-- Assembly of the five-case proof of `results/general-q4-complete.md` on the
project `NS` base, conditional on the two remaining profile branches. -/
theorem generalQ4_of_branches (h1 : P1Eq1Branch) (hC : CentralBranch) :
    GeneralQ4.GeneralQ4Statement := by
  intro S hq
  by_cases hp2 : S.Plevel 2 = ∅
  · by_cases hp3 : S.Plevel 3 = ∅
    · -- concentrated profile
      have hPleft : S.Pleft = S.Plevel 1 := by
        have h := Pleft_eq_union_Plevel_123 S hq
        rw [h, hp2, hp3]
        simp
      have hconc : S.Pleft = firstLevelPrims S := by
        rw [hPleft, firstLevelPrims, ← Plevel_one_eq_insert_mult_Xlevel_one S]
      have h := concentrated_all_k S hq hconc
      simpa [NS.W0, hq] using h
    · -- `p₂ = 0`, `p₃ > 0`: cutoff `T`
      have hp3pos : 1 ≤ (S.Plevel 3).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hp3)
      have hT := concentrated_all_k (cutoffT S) (cutoffT_q S hq)
        (cutoffT_concentrated S hq)
      have hT' : -(((S.Plevel 1).card.choose 3 : ℕ) : ℤ) ≤ (cutoffT S).W0 := by
        have hPcard := cutoffT_Pleft_card S hq
        rwa [hPcard] at hT
      have h := p2zero_reduction S hq hp2 hT'
      simpa [NS.W0, hq] using h
  · have hp2pos : 1 ≤ (S.Plevel 2).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hp2)
    by_cases hp1 : (S.Plevel 1).card = 1
    · have h := h1 S hq hp1
      simpa [NS.W0, hq] using h
    · have hp1pos : 1 ≤ (S.Plevel 1).card :=
        Finset.card_pos.mpr ⟨S.mult, mult_mem_Plevel_one S S.q_pos⟩
      have hp1ge : 2 ≤ (S.Plevel 1).card := by omega
      by_cases hp3 : S.Plevel 3 = ∅
      · -- central case `p₃ = 0`
        have h := hC S hq hp1ge hp2pos hp3
        simpa [NS.W0, hq] using h
      · -- `p₃ > 0`: eliminate `P₃` via `U`
        have hp3pos : 1 ≤ (S.Plevel 3).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hp3)
        have hUq : (cutoffU S).q = 4 := cutoffU_q S hq
        have hU1 : (cutoffU S).Plevel 1 = S.Plevel 1 := cutoffU_Plevel_one S hq
        have hU2 : (cutoffU S).Plevel 2 = S.Plevel 2 := cutoffU_Plevel_two S hq
        have hU3 : (cutoffU S).Plevel 3 = ∅ := cutoffU_Plevel_three S hq
        have hp1U : 2 ≤ ((cutoffU S).Plevel 1).card := by rwa [hU1]
        have hp2U : 1 ≤ ((cutoffU S).Plevel 2).card := by rwa [hU2]
        have hCU := hC (cutoffU S) hUq hp1U hp2U hU3
        have hU : -((((S.Plevel 1).card + (S.Plevel 2).card).choose 3 : ℕ) : ℤ) ≤
            (cutoffU S).W0 := by
          have hPcardU : (cutoffU S).Pleft.card =
              (S.Plevel 1).card + (S.Plevel 2).card := cutoffU_Pleft_card S hq
          rwa [hPcardU] at hCU
        have h := p3_elimination_reduction S hq hp1ge hp2pos hp3pos hU
        simpa [NS.W0, hq] using h

end GeneralQ4Reductions
end NumericalSemigroup

namespace NumericalSemigroup
namespace GeneralQ4Reductions

open Section5

/-! ## TauCeti-base interface for the two remaining branches -/

/-- The `p₁ = 1` branch on the axioms-first `AddSubmonoid ℕ` / TauCeti base. -/
def P1Eq1BranchTauCeti : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → TauCetiPath.q S = 4 →
    (TauCetiPath.Plevel S 1).card = 1 →
    -(((TauCetiPath.Pleft S).card.choose 3 : ℕ) : ℤ) ≤ TauCetiPath.W0 S

/-- The central `p₃ = 0` branch on the axioms-first `AddSubmonoid ℕ` /
TauCeti base. -/
def CentralBranchTauCeti : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → TauCetiPath.q S = 4 →
    2 ≤ (TauCetiPath.Plevel S 1).card → 1 ≤ (TauCetiPath.Plevel S 2).card →
    TauCetiPath.Plevel S 3 = ∅ →
    -(((TauCetiPath.Pleft S).card.choose 3 : ℕ) : ℤ) ≤ TauCetiPath.W0 S

lemma P1Eq1Branch_of_tauCeti (h : P1Eq1BranchTauCeti) : P1Eq1Branch := by
  intro S hq hp1
  let S0 : AddSubmonoid ℕ := S.toAddSubmonoid
  have hS0 : S0.IsNumericalSemigroup := S.isNumericalSemigroup_toAddSubmonoid
  have hq0 : TauCetiPath.q S0 = 4 := by rw [NS.q_toAddSubmonoid]; exact hq
  have hp10 : (TauCetiPath.Plevel S0 1).card = 1 := by
    rw [NS.Plevel_toAddSubmonoid]; exact hp1
  have hres := h S0 hS0 hq0 hp10
  have hcard : (TauCetiPath.Pleft S0).card = S.Pleft.card := by
    rw [NS.Pleft_toAddSubmonoid]
  have hW : TauCetiPath.W0 S0 = S.W0 := NS.W0_toAddSubmonoid S
  rw [hcard, hW] at hres
  exact hres

lemma CentralBranch_of_tauCeti (h : CentralBranchTauCeti) : CentralBranch := by
  intro S hq hp1 hp2 hp3
  let S0 : AddSubmonoid ℕ := S.toAddSubmonoid
  have hS0 : S0.IsNumericalSemigroup := S.isNumericalSemigroup_toAddSubmonoid
  have hq0 : TauCetiPath.q S0 = 4 := by rw [NS.q_toAddSubmonoid]; exact hq
  have hp10 : 2 ≤ (TauCetiPath.Plevel S0 1).card := by
    rw [NS.Plevel_toAddSubmonoid]; exact hp1
  have hp20 : 1 ≤ (TauCetiPath.Plevel S0 2).card := by
    rw [NS.Plevel_toAddSubmonoid]; exact hp2
  have hp30 : TauCetiPath.Plevel S0 3 = ∅ := by
    rw [NS.Plevel_toAddSubmonoid]; exact hp3
  have hres := h S0 hS0 hq0 hp10 hp20 hp30
  have hcard : (TauCetiPath.Pleft S0).card = S.Pleft.card := by
    rw [NS.Pleft_toAddSubmonoid]
  have hW : TauCetiPath.W0 S0 = S.W0 := NS.W0_toAddSubmonoid S
  rw [hcard, hW] at hres
  exact hres

/-- TauCeti-base corollary of the five-case assembly, conditional on the
`p₁ = 1` and central `p₃ = 0` branches. -/
theorem generalQ4_of_branches_tauCeti
    (h1 : P1Eq1BranchTauCeti) (hC : CentralBranchTauCeti) :
    ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup → TauCetiPath.q S = 4 →
      -(((TauCetiPath.Pleft S).card.choose 3 : ℕ) : ℤ) ≤ TauCetiPath.W0 S := by
  have hNS := generalQ4_of_branches (P1Eq1Branch_of_tauCeti h1)
    (CentralBranch_of_tauCeti hC)
  intro S hS hq
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S (by omega)
  let S' := TauCetiPath.toNS S hS hproper
  have hq' : S'.q = 4 := by rw [TauCetiPath.q_toNS S hS hproper]; exact hq
  have hres := hNS S' hq'
  have hPleft : S'.Pleft.card = (TauCetiPath.Pleft S).card := by
    rw [TauCetiPath.Pleft_toNS S hS hproper]
  have hW : S'.W0 = TauCetiPath.W0 S := TauCetiPath.W0_toNS S hS hproper
  have hresW : -(((S'.Pleft.card).choose 3 : ℕ) : ℤ) ≤ S'.W0 := by
    unfold NS.W0
    rw [hq']
    exact hres
  rw [hPleft, hW] at hresW
  exact hresW

/-- Concentrated depth-four Theorem C on the TauCeti base for every
`k = |P ∩ L| ≥ 1` (all `k`, including `k ≤ 3`). -/
theorem concentrated_all_k_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : TauCetiPath.q S = 4)
    (hconc : TauCetiPath.IsConcentrated S) :
    -(((TauCetiPath.Pleft S).card.choose 3 : ℕ) : ℤ) ≤ TauCetiPath.W0 S := by
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S (by omega)
  let S' := TauCetiPath.toNS S hS hproper
  have hq' : S'.q = 4 := by rw [TauCetiPath.q_toNS S hS hproper]; exact hq
  have hconc' : S'.Pleft = firstLevelPrims S' :=
    TauCetiPath.concentrated_toNS S hS hproper hconc
  have h := concentrated_all_k S' hq' hconc'
  have hcard : S'.Pleft.card = (TauCetiPath.Pleft S).card := by
    rw [TauCetiPath.Pleft_toNS S hS hproper]
  have hW : S'.W0 = TauCetiPath.W0 S := TauCetiPath.W0_toNS S hS hproper
  rwa [hcard, hW] at h

end GeneralQ4Reductions
end NumericalSemigroup
