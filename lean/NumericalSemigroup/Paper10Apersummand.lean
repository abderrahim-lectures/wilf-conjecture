import NumericalSemigroup.Paper9Profiles

/-!
# Paper 10: the Apéry-summand lemma and a `Dset` level-pair interface

This candidate proves the multiset and finite-count forms of `lem:apersummand`.
It also gives the corrected depth-four level-pair inclusion directly in terms
of `Paper7.Dset` and `Paper9.sumset`.
-/

namespace NumericalSemigroup
namespace Paper10

/-- Auxiliary general form of `lem:apersummand`: a decomposable Apéry element
in level `j ≤ q` is a sum of between two and `j` elements of `{a,b}` whenever
the only left primitives are `{m,a,b}`. -/
theorem apersummand_multiset_aux {S : NS} {a b j x : ℕ}
    (hP : S.Pleft = {S.mult, a, b}) (hjq : j ≤ S.q)
    (hx : x ∈ S.Xlevel j) (hxD : x ∈ Paper7.Dset S) :
    ∃ m : Multiset ℕ, (∀ p ∈ m, p = a ∨ p = b) ∧
      2 ≤ m.card ∧ m.card ≤ j ∧ m.sum = x := by
  -- Paper 9 already removes the multiplicity and other possible summands.
  obtain ⟨m, hmP, hm2, hmsum⟩ :=
    Paper9.exists_left_primitive_multiset (Paper9.Xlevel_subset_apery hx) hxD
  -- The level window bounds the number of primitive summands by `j`.
  have hmj : m.card ≤ j :=
    (Paper9.window_multiset hjq hx hxD
      (fun p hp => (hmP p hp).1) hm2 hmsum).2.2
  refine ⟨m, ?_, hm2, hmj, hmsum⟩
  -- Every remaining summand is either `a` or `b`.
  intro p hp
  have hp' := hmP p hp
  have hpP := hp'.1
  rw [hP] at hpP
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpP
  rcases hpP with hpm | hpa | hpb
  · exact (hp'.2 hpm).elim
  · exact Or.inl hpa
  · exact Or.inr hpb

/-- **Lemma `lem:apersummand`**, multiset form.  For `j = 2,3,4` at depth
four, a decomposable `x ∈ X_j` has a decomposition into `r` elements of
`{a,b}`, with `2 ≤ r ≤ j`. -/
theorem lem_apersummand {S : NS} {a b j x : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b})
    (hj : j = 2 ∨ j = 3 ∨ j = 4)
    (hx : x ∈ S.Xlevel j) (hxD : x ∈ Paper7.Dset S) :
    ∃ m : Multiset ℕ, (∀ p ∈ m, p = a ∨ p = b) ∧
      2 ≤ m.card ∧ m.card ≤ j ∧ m.sum = x := by
  -- This is the general level-window form, specialized to depth four.
  exact apersummand_multiset_aux hP (by rcases hj with rfl | rfl | rfl <;> omega) hx hxD

/-- The finite set of sums of multisets of sizes `2,...,j` from `{a,b}`
whose sum lies in `I_j`; its cardinality is the paper's `c_j`. -/
noncomputable def summandCandidates (S : NS) (a b j : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.Icc 2 j).biUnion
    (fun r => Section5.sumExact {a, b} r)).filter (fun x => S.inLevel j x)

/-- The number of distinct candidate sums.  This is a sharpening of the
paper's multiset count `c_j`, since different multisets can have the same sum. -/
noncomputable def apersummandCount (S : NS) (a b j : ℕ) : ℕ :=
  (summandCandidates S a b j).card

/-- The finite set of unordered multisets of sizes `2,...,j` on `{a,b}`
whose sum lies in `I_j`.  The parameter `k` counts the copies of `a`, so
this is the paper's exact indexing of its candidate multisets. -/
noncomputable def summandMultisets (S : NS) (a b j : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact ((Finset.Icc 2 j).biUnion (fun r =>
    (Finset.range (r + 1)).image (fun k =>
      Multiset.replicate k a + Multiset.replicate (r - k) b))).filter
        (fun m => S.inLevel j m.sum)

/-- The paper's exact candidate-multiset count `c_j`. -/
noncomputable def apersummandMultisetCount (S : NS) (a b j : ℕ) : ℕ :=
  (summandMultisets S a b j).card

/-- The decomposable part of Apéry level `j`. -/
noncomputable def decomposableXlevel (S : NS) (j : ℕ) : Finset ℕ := by
  classical
  exact (S.Xlevel j).filter (fun x => x ∈ Paper7.Dset S)

/-- A multiset whose entries lie in `A` has its sum in the exact sumset of
cardinality `m.card`. -/
lemma multiset_sum_mem_sumExact {A : Finset ℕ} {m : Multiset ℕ}
    (hm : ∀ p ∈ m, p ∈ A) : m.sum ∈ Section5.sumExact A m.card := by
  -- Induct directly on the multiset.
  induction m using Multiset.induction_on with
  | empty =>
      simp [Section5.mem_sumExact_zero]
  | @cons a s ih =>
      rw [Multiset.sum_cons, Multiset.card_cons, Section5.mem_sumExact_succ]
      refine ⟨s.sum, ih (fun p hp => hm p (Multiset.mem_cons_of_mem hp)),
        a, hm a (Multiset.mem_cons_self a s), Nat.add_comm _ _⟩

/-- Every multiset drawn from two symbols is uniquely indexed by its number
of copies of the first symbol. -/
lemma multiset_eq_replicates_of_mem_pair {m : Multiset ℕ} {a b : ℕ}
    (hm : ∀ p ∈ m, p = a ∨ p = b) :
    m = Multiset.replicate (m.count a) a +
      Multiset.replicate (m.card - m.count a) b := by
  -- If the symbols coincide, the multiset is just a replicate of its card.
  classical
  by_cases hab : a = b
  · subst b
    have hca : m.count a = m.card := Multiset.count_eq_card.mpr (by
      intro x hx
      exact (hm x hx).elim (fun h => h.symm) (fun h => h.symm))
    rw [hca, Nat.sub_self, Multiset.replicate_zero, add_zero]
    exact Multiset.eq_replicate_of_mem (fun x hx => (hm x hx).elim id id)
  · -- Otherwise the two counts add to the cardinality.
    have hcount : m.count a + m.count b = m.card := by
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons p s ih =>
          have hp : p = a ∨ p = b := hm p (Multiset.mem_cons_self p s)
          have hs : ∀ y ∈ s, y = a ∨ y = b :=
            fun y hy => hm y (Multiset.mem_cons_of_mem hy)
          have hi := ih hs
          rcases hp with rfl | hpb
          · rw [Multiset.count_cons_self,
              Multiset.count_cons_of_ne (Ne.symm hab), Multiset.card_cons]
            omega
          · subst p
            rw [Multiset.count_cons_of_ne hab, Multiset.count_cons_self,
              Multiset.card_cons]
            omega
    -- Compare multiplicities at `a`, `b`, and every other value.
    ext p
    by_cases hpa : p = a
    · subst p
      simp [Multiset.count_replicate, Ne.symm hab]
    · by_cases hpb : p = b
      · subst p
        simp [Multiset.count_replicate, hab]
        omega
      · have hp0 : m.count p = 0 := Multiset.count_eq_zero.mpr (by
          intro hpm
          rcases hm p hpm with h | h
          · exact hpa h
          · exact hpb h)
        simp [Multiset.count_replicate, Ne.symm hpa, Ne.symm hpb, hp0]

/-- Membership in `summandCandidates` unpacks to a permitted sum length and
the level-interval condition. -/
lemma mem_summandCandidates {S : NS} {a b j x : ℕ} :
    x ∈ summandCandidates S a b j ↔
      (∃ r : ℕ, 2 ≤ r ∧ r ≤ j ∧ x ∈ Section5.sumExact {a, b} r) ∧
        S.inLevel j x := by
  -- Unfold the filtered union over `r ∈ [2,j]`.
  classical
  constructor
  · intro hx
    rw [summandCandidates, Finset.mem_filter] at hx
    rcases hx with ⟨hu, hlev⟩
    rw [Finset.mem_biUnion] at hu
    rcases hu with ⟨r, hr, hxr⟩
    rw [Finset.mem_Icc] at hr
    exact ⟨⟨r, hr.1, hr.2, hxr⟩, hlev⟩
  · rintro ⟨⟨r, hr2, hrj, hxr⟩, hlev⟩
    rw [summandCandidates, Finset.mem_filter]
    refine ⟨?_, hlev⟩
    rw [Finset.mem_biUnion]
    exact ⟨r, Finset.mem_Icc.mpr ⟨hr2, hrj⟩, hxr⟩

/-- The multiset decomposition places every decomposable Apéry element in
the finite candidate set. -/
lemma mem_summandCandidates_of_decomposable {S : NS} {a b j x : ℕ}
    (hP : S.Pleft = {S.mult, a, b}) (hjq : j ≤ S.q)
    (hx : x ∈ S.Xlevel j) (hxD : x ∈ Paper7.Dset S) :
    x ∈ summandCandidates S a b j := by
  -- Obtain the multiset supplied by `lem:apersummand`.
  obtain ⟨m, hm, hm2, hmj, hmsum⟩ := apersummand_multiset_aux hP hjq hx hxD
  apply mem_summandCandidates.mpr
  refine ⟨⟨m.card, hm2, hmj, ?_⟩, (S.mem_Xlevel.mp hx).2⟩
  -- Convert the two-symbol hypothesis to finset membership.
  have hmAB : ∀ p ∈ m, p ∈ ({a, b} : Finset ℕ) := by
    intro p hp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm p hp
  -- Identify the sum of the multiset with `x`.
  simpa [hmsum] using multiset_sum_mem_sumExact hmAB

/-- The multiset supplied by `lem:apersummand` is one of the finitely many
indexed candidate multisets. -/
lemma mem_summandMultisets_of_decomposable {S : NS} {a b j x : ℕ}
    (hP : S.Pleft = {S.mult, a, b}) (hjq : j ≤ S.q)
    (hx : x ∈ S.Xlevel j) (hxD : x ∈ Paper7.Dset S) :
    ∃ m ∈ summandMultisets S a b j, m.sum = x := by
  -- Obtain a decomposition and index it by `k = m.count a`.
  classical
  obtain ⟨m, hm, hm2, hmj, hmsum⟩ := apersummand_multiset_aux hP hjq hx hxD
  refine ⟨m, ?_, hmsum⟩
  rw [summandMultisets, Finset.mem_filter]
  refine ⟨?_, by simpa only [hmsum] using (S.mem_Xlevel.mp hx).2⟩
  rw [Finset.mem_biUnion]
  refine ⟨m.card, Finset.mem_Icc.mpr ⟨hm2, hmj⟩, ?_⟩
  rw [Finset.mem_image]
  have hk : m.count a < m.card + 1 :=
    Nat.lt_succ_of_le (Multiset.count_le_card a m)
  exact ⟨m.count a, Finset.mem_range.mpr hk,
    (multiset_eq_replicates_of_mem_pair hm).symm⟩

/-- The decomposable Apéry level has at most `c_j` elements. -/
theorem card_decomposableXlevel_le_apersummandCount {S : NS} {a b j : ℕ}
    (hP : S.Pleft = {S.mult, a, b}) (hjq : j ≤ S.q) :
    (decomposableXlevel S j).card ≤ apersummandCount S a b j := by
  -- Compare the two finite sets elementwise.
  classical
  apply Finset.card_le_card
  intro x hx
  rw [decomposableXlevel, Finset.mem_filter] at hx
  rcases hx with ⟨hxX, hxD⟩
  exact mem_summandCandidates_of_decomposable hP hjq hxX hxD

/-- The decomposable Apéry level has at most the paper's exact multiset
count `c_j` elements. -/
theorem card_decomposableXlevel_le_apersummandMultisetCount {S : NS} {a b j : ℕ}
    (hP : S.Pleft = {S.mult, a, b}) (hjq : j ≤ S.q) :
    (decomposableXlevel S j).card ≤ apersummandMultisetCount S a b j := by
  -- Summing is injective on the candidate multisets attached to elements of
  -- the decomposable level, since the sum is prescribed to be that element.
  classical
  apply Finset.card_le_card_of_surjOn (fun m : Multiset ℕ => m.sum)
  intro x hx
  change x ∈ (S.Xlevel j).filter (fun x => x ∈ Paper7.Dset S) at hx
  rw [Finset.mem_filter] at hx
  obtain ⟨m, hm, hmsum⟩ :=
    mem_summandMultisets_of_decomposable hP hjq hx.1 hx.2
  exact ⟨m, hm, hmsum⟩

/-- At depth four, the top decomposable Apéry level is exactly `XqMinusP`. -/
lemma decomposableXlevel_four_eq {S : NS} (hq : S.q = 4) :
    decomposableXlevel S 4 = S.XqMinusP := by
  -- Use Paper 7's characterization of `XqMinusP` by `X_q ∩ D`.
  classical
  ext x
  simp only [decomposableXlevel, Finset.mem_filter]
  rw [show (4 : ℕ) = S.q from hq.symm]
  exact Paper7.mem_XqMinusP_iff_Xlevel_inter_Dset.symm

/-- The `j = 4` counting conclusion of `lem:apersummand`: `α₄ ≤ c₄`. -/
theorem alpha_four_le_apersummandCount {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b}) :
    S.alpha 4 ≤ apersummandCount S a b 4 := by
  -- Rewrite `α₄` as the cardinality of the decomposable top level.
  have hα : S.alpha 4 = (decomposableXlevel S 4).card := by
    rw [decomposableXlevel_four_eq hq]
    simp [NS.alpha, hq]
  rw [hα]
  exact card_decomposableXlevel_le_apersummandCount hP (by omega)

/-- The exact multiset-count form of the `j = 4` conclusion: `α₄ ≤ c₄`. -/
theorem alpha_four_le_apersummandMultisetCount {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hP : S.Pleft = {S.mult, a, b}) :
    S.alpha 4 ≤ apersummandMultisetCount S a b 4 := by
  -- Rewrite `α₄` as the decomposable top-level cardinality.
  have hα : S.alpha 4 = (decomposableXlevel S 4).card := by
    rw [decomposableXlevel_four_eq hq]
    simp [NS.alpha, hq]
  rw [hα]
  exact card_decomposableXlevel_le_apersummandMultisetCount hP (by omega)

/-- If `p₃ = 0` at depth four, every element of `X₃` is decomposable. -/
lemma decomposableXlevel_three_eq_of_p3_zero {S : NS}
    (hq : S.q = 4) (hp3 : S.p 3 = 0) :
    decomposableXlevel S 3 = S.Xlevel 3 := by
  -- A primitive member of `X₃` would belong to `Plevel 3`, whose card is zero.
  classical
  ext x
  simp only [decomposableXlevel, Finset.mem_filter]
  constructor
  · exact fun h => h.1
  · intro hxX
    refine ⟨hxX, ?_⟩
    have hxS : x ∈ S := Paper9.Xlevel_subset_S hxX
    have hxpos : 0 < x := Paper9.Xlevel_pos_of_one_le (by norm_num : 1 ≤ 3) hxX
    apply (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).mpr
    intro hprim
    have hxP : x ∈ S.Plevel 3 := (S.mem_Plevel).mpr
      ⟨hxS, (S.mem_Xlevel.mp hxX).2, (S.mem_primitives).mpr hprim⟩
    have hempty : S.Plevel 3 = ∅ := Finset.card_eq_zero.mp hp3
    rw [hempty] at hxP
    simpa using hxP

/-- The `j = 3`, `p₃ = 0` counting conclusion of `lem:apersummand`:
`α₃ ≤ c₃`. -/
theorem alpha_three_le_apersummandCount_of_p3_zero {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hp3 : S.p 3 = 0) (hP : S.Pleft = {S.mult, a, b}) :
    S.alpha 3 ≤ apersummandCount S a b 3 := by
  -- Below the top level, `α₃` is the full cardinality of `X₃`.
  have hα : S.alpha 3 = (decomposableXlevel S 3).card := by
    rw [decomposableXlevel_three_eq_of_p3_zero hq hp3]
    simp [NS.alpha, hq]
  rw [hα]
  exact card_decomposableXlevel_le_apersummandCount hP (by omega)

/-- The exact multiset-count form of the `j = 3`, `p₃ = 0` conclusion:
`α₃ ≤ c₃`. -/
theorem alpha_three_le_apersummandMultisetCount_of_p3_zero {S : NS} {a b : ℕ}
    (hq : S.q = 4) (hp3 : S.p 3 = 0) (hP : S.Pleft = {S.mult, a, b}) :
    S.alpha 3 ≤ apersummandMultisetCount S a b 3 := by
  -- Below the top level, `α₃` is the full cardinality of `X₃`.
  have hα : S.alpha 3 = (decomposableXlevel S 3).card := by
    rw [decomposableXlevel_three_eq_of_p3_zero hq hp3]
    simp [NS.alpha, hq]
  rw [hα]
  exact card_decomposableXlevel_le_apersummandMultisetCount hP (by omega)

/-- The paper's literal `X₄ ∩ D ⊆ X₁ + X₁` assertion is impossible:
two first-level Apéry elements always sum strictly below the fourth level.
No concentration hypothesis is needed for this elementary obstruction. -/
theorem not_mem_sumset_one_one_of_mem_Xlevel_four {S : NS} {x : ℕ}
    (hx : x ∈ S.Xlevel 4) : x ∉ Paper9.sumset (S.Xlevel 1) (S.Xlevel 1) := by
  -- Unpack a hypothetical sum of two first-level elements.
  intro hsum
  rcases Paper9.mem_sumset.mp hsum with ⟨a, ha, b, hb, rfl⟩
  -- Each summand is `< 2m-ρ`, while their sum would be `≥ 4m-ρ`.
  have ha' := Section5.Xlevel_lt_upper ha
  have hb' := Section5.Xlevel_lt_upper hb
  have hlo := (S.mem_Xlevel.mp hx).2.1
  have hρ := S.rho_lt_mult
  omega

/-- Corrected `cor:levelpair` in `Dset`/`sumset` notation: if `X₂ = ∅`, then
`X₄ ∩ D ⊆ X₁ + X₃`.  The proof uses the Apéry-sum and carry lemmas directly;
the impossible `(1,1)` and `(3,3)` cases would require carries `2` and `-2`. -/
theorem cor_levelpair_Dset {S : NS} (hq : S.q = 4)
    (hX2 : S.Xlevel 2 = ∅) :
    decomposableXlevel S 4 ⊆
      Paper9.sumset (S.Xlevel 1) (S.Xlevel 3) := by
  -- Start with a decomposition into two nonzero Apéry summands.
  classical
  intro x hx
  rw [decomposableXlevel, Finset.mem_filter] at hx
  rcases hx with ⟨hxX, hxD⟩
  have hxA : x ∈ S.apery := (S.mem_Xlevel.mp hxX).1
  obtain ⟨a, b, haA, hbA, hapos, hbpos, hxab⟩ :=
    Paper9.lem_apersum_exists hxA hxD
  -- Give the two summands their unique Apéry levels.
  obtain ⟨i, hiq, hilev⟩ := Paper28Section2.exists_level_of_apery haA
  obtain ⟨j, hjq, hjlev⟩ := Paper28Section2.exists_level_of_apery hbA
  have haX : a ∈ S.Xlevel i := (S.mem_Xlevel).mpr ⟨haA, hilev⟩
  have hbX : b ∈ S.Xlevel j := (S.mem_Xlevel).mpr ⟨hbA, hjlev⟩
  -- Positivity makes both levels nonzero.
  have hi1 : 1 ≤ i := by
    have h := Paper9.levelOf_pos_of_pos haA hapos
    have heq : Paper28Section2.levelOf S a = i :=
      (Paper28Section2.inLevel_iff_levelOf S i a).mp hilev
    omega
  have hj1 : 1 ≤ j := by
    have h := Paper9.levelOf_pos_of_pos hbA hbpos
    have heq : Paper28Section2.levelOf S b = j :=
      (Paper28Section2.inLevel_iff_levelOf S j b).mp hjlev
    omega
  -- The summands are below the conductor, since `x < c+m` and the other
  -- summand has size at least `m`.
  have hxlt : x < S.conductor + S.mult :=
    Paper9.Xlevel_lt_conductor_add_mult (by omega : 4 ≤ S.q) hxX
  have ham : S.mult ≤ a := S.mult_le ((S.mem_apery.mp haA).1) hapos
  have hbm : S.mult ≤ b := S.mult_le ((S.mem_apery.mp hbA).1) hbpos
  have halt : a < S.conductor := by omega
  have hblt : b < S.conductor := by omega
  have hi4 : i < 4 := by
    have h := Paper9.levelOf_lt_q_of_apery_lt_conductor haA halt
    have heq : Paper28Section2.levelOf S a = i :=
      (Paper28Section2.inLevel_iff_levelOf S i a).mp hilev
    omega
  have hj4 : j < 4 := by
    have h := Paper9.levelOf_lt_q_of_apery_lt_conductor hbA hblt
    have heq : Paper28Section2.levelOf S b = j :=
      (Paper28Section2.inLevel_iff_levelOf S j b).mp hjlev
    omega
  -- The carry equation for the sum has target level four.
  have hcarry := Paper9.lem_carry S hi1 hj1 haX hbX
  have hxlevelOf : Paper28Section2.levelOf S x = 4 :=
    (Paper28Section2.inLevel_iff_levelOf S 4 x).mp (S.mem_Xlevel.mp hxX).2
  have hsum : (i : ℤ) + (j : ℤ) + Paper9.carry S i j a b = 4 := by
    rw [← hcarry.2.1, ← hxab, hxlevelOf]
    norm_num
  have hκ : Paper9.carry S i j a b = -1 ∨
      Paper9.carry S i j a b = 0 ∨ Paper9.carry S i j a b = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hcarry.1
  -- Empty level two excludes `i = 2` and `j = 2`.
  have hi_ne2 : i ≠ 2 := by
    intro hi2
    rw [hi2, hX2] at haX
    simpa using haX
  have hj_ne2 : j ≠ 2 := by
    intro hj2
    rw [hj2, hX2] at hbX
    simpa using hbX
  -- The remaining level possibilities and the carry bounds leave only
  -- `(i,j) = (1,3)` or `(3,1)`.
  have hij : (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
    have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp only [Nat.cast_one, Nat.cast_ofNat] at hsum <;>
      rcases hκ with hκ | hκ | hκ <;> omega
  -- Convert the two ordered possibilities to membership in `X₁ + X₃`.
  apply Paper9.mem_sumset.mpr
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨a, haX, b, hbX, hxab⟩
  · exact ⟨b, hbX, a, haX, by omega⟩


end Paper10
end NumericalSemigroup
