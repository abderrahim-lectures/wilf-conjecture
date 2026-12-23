import Mathlib

/-!
# Independent Lean 4 audit: sparse t = 36 core arithmetic and combinatorics

Member m3 (direction d4), swarm smxzjopzd.

All theorems here use standard Lean/Mathlib axioms only (checked in
`CheckT36.lean`; no native_decide).
-/

namespace T36Audit

/-- No strictly decreasing self-map on a nonempty finite type. -/
theorem no_strict_descent {α : Type*} [Fintype α] [Nonempty α]
    (W : α → ℤ) (f : α → α) (h : ∀ x, W (f x) < W x) : False := by
  classical
  obtain ⟨x, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset α) W
    (Finset.univ_nonempty)
  exact not_lt.mpr (hmin (f x) (Finset.mem_univ _)) (h x)

/-- On a 3-element set, a predicate whose members all admit a strict
descent predecessor in the set has cardinality at most 2. -/
theorem card_le_two_of_descent {α : Type*} [DecidableEq α]
    (C : Finset α) (hC : C.card = 3) (W : α → ℤ) (dec : α → Prop)
    [DecidablePred dec]
    (hdesc : ∀ r ∈ C, dec r → ∃ s ∈ C, W s < W r) :
    (C.filter dec).card ≤ 2 := by
  classical
  by_contra hle
  have hle' : 3 ≤ (C.filter dec).card := by omega
  have hcardle : (C.filter dec).card ≤ C.card := Finset.card_filter_le _ _
  have hcard : (C.filter dec).card = 3 := by omega
  have heq : C.filter dec = C := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    omega
  have hdecall : ∀ r ∈ C, dec r := by
    intro r hr
    have hr' : r ∈ C.filter dec := by rw [heq]; exact hr
    exact (Finset.mem_filter.mp hr').2
  have hne : C.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨r0, hr0, hmin⟩ := Finset.exists_min_image C W hne
  obtain ⟨s, hs, hlt⟩ := hdesc r0 hr0 (hdecall r0 hr0)
  exact not_lt.mpr (hmin s hs) hlt

/-- In the special 2-element coset `{u,v}` with positive weights, two
self-pair equalities `W u = 2 W v` and `W v = 2 W u` are incompatible. -/
theorem special_coset_not_both (Wu Wv : ℤ)
    (hWu : 0 < Wu)
    (h1 : Wu = 2 * Wv) (h2 : Wv = 2 * Wu) : False := by
  omega

/-- A fixed-point-free involution on a finite set has even cardinality. -/
theorem involution_card_even {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hmap : ∀ x ∈ s, f x ∈ s)
    (hinvol : ∀ x ∈ s, f (f x) = x)
    (hfix : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  classical
  let P : Finset α → Prop := fun t =>
    ∀ (g : α → α), (∀ x ∈ t, g x ∈ t) →
      (∀ x ∈ t, g (g x) = x) → (∀ x ∈ t, g x ≠ x) → Even t.card
  have main : ∀ t, P t := by
    intro t
    refine Finset.case_strong_induction_on t ?h0 ?h1
    · intro g _ _ _; simp
    · intro a s ha ih g hg_map hg_invol hg_fix
      have hfa_mem : g a ∈ insert a s := hg_map a (Finset.mem_insert_self a s)
      have hfa_ne : g a ≠ a := hg_fix a (Finset.mem_insert_self a s)
      have hfa_s : g a ∈ s := by
        rcases Finset.mem_insert.mp hfa_mem with h | h
        · exact absurd h hfa_ne
        · exact h
      let t0 := s.erase (g a)
      have ht0_sub : t0 ⊆ s := Finset.erase_subset _ _
      have hfa_not_t0 : g a ∉ t0 := by simp [t0]
      have hmap_t0 : ∀ x ∈ t0, g x ∈ t0 := by
        intro x hx
        have hx_s : x ∈ s := ht0_sub hx
        have hx_mem : x ∈ insert a s := Finset.mem_insert_of_mem hx_s
        have hx_ne_b : x ≠ g a := by
          intro h; rw [h] at hx; exact hfa_not_t0 hx
        have hx_ne_a : x ≠ a := fun h => ha (h ▸ hx_s)
        have hfx_mem : g x ∈ insert a s := hg_map x hx_mem
        have hfx_s : g x ∈ s := by
          rcases Finset.mem_insert.mp hfx_mem with h | h
          · exfalso
            have : g (g x) = g a := by rw [h]
            rw [hg_invol x hx_mem] at this
            exact hx_ne_b this
          · exact h
        have hfx_ne_b : g x ≠ g a := by
          intro h
          have : g (g x) = g (g a) := by rw [h]
          rw [hg_invol x hx_mem, hg_invol a (Finset.mem_insert_self a s)] at this
          exact hx_ne_a this
        exact Finset.mem_erase.mpr ⟨hfx_ne_b, hfx_s⟩
      have hinvol_t0 : ∀ x ∈ t0, g (g x) = x :=
        fun x hx => hg_invol x (Finset.mem_insert_of_mem (ht0_sub hx))
      have hfix_t0 : ∀ x ∈ t0, g x ≠ x :=
        fun x hx => hg_fix x (Finset.mem_insert_of_mem (ht0_sub hx))
      obtain ⟨k, hk⟩ := ih t0 ht0_sub g hmap_t0 hinvol_t0 hfix_t0
      have hs_card : s.card = t0.card + 1 := by
        have hc : t0.card = s.card - 1 := by
          simpa [t0] using Finset.card_erase_of_mem hfa_s
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨g a, hfa_s⟩
        omega
      have hins_card : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      refine ⟨k + 1, ?_⟩
      omega
  exact main s f hmap hinvol hfix

/-- No 3-element subset of `ZMod m` is closed under translation by a
nonzero element `u` of order 2. This is the arithmetic core of Lemma L3. -/
theorem no_three_set_closed_under_half (m : ℕ) [NeZero m] (u : ZMod m)
    (hu : 2 * u = 0) (hu0 : u ≠ 0) (s : Finset (ZMod m))
    (hcard : s.card = 3) (hmap : ∀ x ∈ s, x + u ∈ s) : False := by
  classical
  have hinvol : ∀ x ∈ s, (x + u) + u = x := by
    intro x _
    rw [add_assoc, ← two_mul, hu, add_zero]
  have hfix : ∀ x ∈ s, x + u ≠ x := by
    intro x _ h
    have h0 : x + u = x + 0 := by simpa using h
    exact hu0 (add_left_cancel h0)
  have he := involution_card_even s (fun x => x + u) hmap hinvol hfix
  rw [hcard] at he
  obtain ⟨k, hk⟩ := he
  omega

private theorem sum_one_two (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, (if i = 0 then (1 : ℕ) else 2) = 2 * n - 1 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction v with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ]
    have hterm : (if w + 1 = 0 then (1 : ℕ) else 2) = 2 := by simp
    have hprev := ih (by omega : 1 ≤ w.succ)
    rw [hprev, hterm]
    omega

private theorem sum_exc (u i0 : ℕ) (hi0 : 1 ≤ i0) (hi0u : i0 < u) :
    ∑ i ∈ Finset.range u,
      (if i = 0 then (1 : ℕ) else if i = i0 then 3 else 2) = 2 * u := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases h : i0 < u
    · have hih := ih h
      rw [Finset.sum_range_succ]
      have hterm : (if u = 0 then (1 : ℕ) else if u = i0 then 3 else 2) = 2 := by
        have hu0 : u ≠ 0 := by omega
        have hui : u ≠ i0 := by omega
        simp [hu0, hui]
      rw [hterm, hih]
      omega
    · have hi0eq : i0 = u := by omega
      subst i0
      have hu1 : 1 ≤ u := by omega
      rw [Finset.sum_range_succ]
      have hsum : ∑ i ∈ Finset.range u,
            (if i = 0 then (1 : ℕ) else if i = u then 3 else 2)
          = ∑ i ∈ Finset.range u, (if i = 0 then (1 : ℕ) else 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiu : i ≠ u := by have := Finset.mem_range.mp hi; omega
        simp [hiu]
      rw [hsum, sum_one_two u hu1]
      have hlast : (if u = 0 then (1 : ℕ) else if u = u then 3 else 2) = 3 := by
        have hu0 : u ≠ 0 := by omega
        simp [hu0]
      rw [hlast]
      omega

/-- Generalized coset counting: block 0 has at most `B` decidable members
(instead of 1), every other block is a 3-element coset with at most two
decidable members by strict descent. -/
theorem coset_count_le_gen
    {α : Type*} [Fintype α] [DecidableEq α]
    (dec : Finset α) (W : α → ℤ) (blk : α → ℕ) (u B : ℕ)
    (hrange : ∀ x : α, blk x < u)
    (hcard3 : ∀ i, 1 ≤ i → i < u →
      (Finset.univ.filter (fun x : α => blk x = i)).card = 3)
    (hdesc : ∀ i, 1 ≤ i → i < u → ∀ r, blk r = i → r ∈ dec →
       ∃ s, blk s = i ∧ W s < W r)
    (hspec : (Finset.univ.filter (fun x : α => blk x = 0 ∧ x ∈ dec)).card ≤ B)
    (hu : 1 ≤ u) :
    dec.card ≤ 2 * (u - 1) + B := by
  classical
  let fib : ℕ → Finset α := fun i => dec.filter (fun x => blk x = i)
  have hdisj : ∀ i ∈ Finset.range u, ∀ j ∈ Finset.range u, i ≠ j →
      Disjoint (fib i) (fib j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [fib, Finset.mem_filter] at hxi hxj
    exact hij (hxi.2.symm.trans hxj.2)
  have hunion : dec = (Finset.range u).biUnion fib := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, fib, Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨blk x, hrange x, hx, rfl⟩
    · rintro ⟨i, hi, hx, rfl⟩
      exact hx
  have hcard : dec.card = ∑ i ∈ Finset.range u, (fib i).card := by
    rw [hunion, Finset.card_biUnion hdisj]
  rw [hcard]
  have hfib3 : ∀ i ∈ Finset.range u, i ≠ 0 → (fib i).card ≤ 2 := by
    intro i hi hne
    have hi1 : 1 ≤ i := by
      have := Finset.mem_range.mp hi
      omega
    have hiu : i < u := Finset.mem_range.mp hi
    let C : Finset α := Finset.univ.filter (fun x : α => blk x = i)
    have hC : C.card = 3 := hcard3 i hi1 hiu
    have hdec : ∀ r ∈ C, r ∈ fib i → ∃ s ∈ C, W s < W r := by
      intro r hr hri
      simp only [C, fib, Finset.mem_filter, Finset.mem_univ, true_and] at hr hri
      obtain ⟨s, hsblk, hlt⟩ := hdesc i hi1 hiu r hr hri.1
      exact ⟨s, by simp [C, hsblk], hlt⟩
    have hfib_eq : (C.filter (fun r => r ∈ fib i)) = fib i := by
      ext r
      constructor
      · intro hr
        exact (Finset.mem_filter.mp hr).2
      · intro hr
        apply Finset.mem_filter.mpr
        refine ⟨?_, hr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    have := card_le_two_of_descent C hC W (fun r => r ∈ fib i) hdec
    rwa [hfib_eq] at this
  have hspec0 : (fib 0).card ≤ B := by
    have heq : fib 0 = Finset.univ.filter (fun x : α => blk x = 0 ∧ x ∈ dec) := by
      ext x; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxdec, hblk⟩; exact ⟨hblk, hxdec⟩
      · rintro ⟨hblk, hxdec⟩; exact ⟨hxdec, hblk⟩
    rw [heq]; exact hspec
  have hbound : ∑ i ∈ Finset.range u, (fib i).card ≤
      ∑ i ∈ Finset.range u, (if i = 0 then B else 2) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hi0 : i = 0
    · subst i; simp [hspec0]
    · simp [hi0]
      exact hfib3 i hi hi0
  have hsum : ∑ i ∈ Finset.range u, (if i = 0 then B else 2) = B + 2 * (u - 1) := by
    have h0mem : (0 : ℕ) ∈ Finset.range u := Finset.mem_range.mpr (by omega)
    have hB : ∑ i ∈ Finset.range u, (if i = 0 then B else 2)
        = B + ∑ _x ∈ (Finset.range u).erase 0, (2 : ℕ) := by
      rw [← Finset.add_sum_erase _ _ h0mem]
      have hcongr : (∑ x ∈ (Finset.range u).erase 0, (if x = 0 then B else 2))
          = ∑ _x ∈ (Finset.range u).erase 0, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        simp [hx0]
      simp [hcongr]
    rw [hB, Finset.sum_const, Finset.card_erase_of_mem h0mem, Finset.card_range]
    rw [smul_eq_mul]
    ring
  exact le_trans hbound (by rw [hsum]; exact le_of_eq (Nat.add_comm _ _))

/-- Coset counting corollary: `#dec ≤ 2u - 1` (the T35/T36 coset core). -/
theorem coset_count_le
    {α : Type*} [Fintype α] [DecidableEq α]
    (dec : Finset α) (W : α → ℤ) (blk : α → ℕ) (u : ℕ)
    (hrange : ∀ x : α, blk x < u)
    (hcard3 : ∀ i, 1 ≤ i → i < u →
      (Finset.univ.filter (fun x : α => blk x = i)).card = 3)
    (hdesc : ∀ i, 1 ≤ i → i < u → ∀ r, blk r = i → r ∈ dec →
       ∃ s, blk s = i ∧ W s < W r)
    (hspec : (Finset.univ.filter (fun x : α => blk x = 0 ∧ x ∈ dec)).card ≤ 1)
    (hu : 1 ≤ u) :
    dec.card ≤ 2 * u - 1 := by
  have h := coset_count_le_gen dec W blk u 1 hrange hcard3 hdesc hspec hu
  omega

/-- Coset counting corollary with special bound 2: `#dec ≤ 2u` (Lemma L1 case
`2w ∈ H ∪ {0}`). -/
theorem coset_count_le_2u
    {α : Type*} [Fintype α] [DecidableEq α]
    (dec : Finset α) (W : α → ℤ) (blk : α → ℕ) (u : ℕ)
    (hrange : ∀ x : α, blk x < u)
    (hcard3 : ∀ i, 1 ≤ i → i < u →
      (Finset.univ.filter (fun x : α => blk x = i)).card = 3)
    (hdesc : ∀ i, 1 ≤ i → i < u → ∀ r, blk r = i → r ∈ dec →
       ∃ s, blk s = i ∧ W s < W r)
    (hspec : (Finset.univ.filter (fun x : α => blk x = 0 ∧ x ∈ dec)).card ≤ 2)
    (hu : 1 ≤ u) :
    dec.card ≤ 2 * u := by
  have h := coset_count_le_gen dec W blk u 2 hrange hcard3 hdesc hspec hu
  omega

/-- Coset counting corollary with one exceptional 3-element coset allowed to
have three decidable members and special bound 1 (Lemma L1 case
`2w ∉ H ∪ {0}`): still `#dec ≤ 2u`. -/
theorem coset_count_le_exc
    {α : Type*} [Fintype α] [DecidableEq α]
    (dec : Finset α) (W : α → ℤ) (blk : α → ℕ) (u i0 : ℕ)
    (hrange : ∀ x : α, blk x < u)
    (hcard3 : ∀ i, 1 ≤ i → i < u →
      (Finset.univ.filter (fun x : α => blk x = i)).card = 3)
    (hdesc : ∀ i, 1 ≤ i → i < u → i ≠ i0 → ∀ r, blk r = i → r ∈ dec →
       ∃ s, blk s = i ∧ W s < W r)
    (hi0 : 1 ≤ i0) (hi0u : i0 < u)
    (hexc : (dec.filter (fun x : α => blk x = i0)).card ≤ 3)
    (hspec : (Finset.univ.filter (fun x : α => blk x = 0 ∧ x ∈ dec)).card ≤ 1) :
    dec.card ≤ 2 * u := by
  classical
  let fib : ℕ → Finset α := fun i => dec.filter (fun x => blk x = i)
  have hdisj : ∀ i ∈ Finset.range u, ∀ j ∈ Finset.range u, i ≠ j →
      Disjoint (fib i) (fib j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [fib, Finset.mem_filter] at hxi hxj
    exact hij (hxi.2.symm.trans hxj.2)
  have hunion : dec = (Finset.range u).biUnion fib := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, fib, Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨blk x, hrange x, hx, rfl⟩
    · rintro ⟨i, hi, hx, rfl⟩
      exact hx
  have hcard : dec.card = ∑ i ∈ Finset.range u, (fib i).card := by
    rw [hunion, Finset.card_biUnion hdisj]
  rw [hcard]
  have hfib3 : ∀ i ∈ Finset.range u, i ≠ 0 → i ≠ i0 → (fib i).card ≤ 2 := by
    intro i hi hne hi0ne
    have hi1 : 1 ≤ i := by
      have := Finset.mem_range.mp hi
      omega
    have hiu : i < u := Finset.mem_range.mp hi
    let C : Finset α := Finset.univ.filter (fun x : α => blk x = i)
    have hC : C.card = 3 := hcard3 i hi1 hiu
    have hdec : ∀ r ∈ C, r ∈ fib i → ∃ s ∈ C, W s < W r := by
      intro r hr hri
      simp only [C, fib, Finset.mem_filter, Finset.mem_univ, true_and] at hr hri
      obtain ⟨s, hsblk, hlt⟩ := hdesc i hi1 hiu hi0ne r hr hri.1
      exact ⟨s, by simp [C, hsblk], hlt⟩
    have hfib_eq : (C.filter (fun r => r ∈ fib i)) = fib i := by
      ext r
      constructor
      · intro hr
        exact (Finset.mem_filter.mp hr).2
      · intro hr
        apply Finset.mem_filter.mpr
        refine ⟨?_, hr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    have := card_le_two_of_descent C hC W (fun r => r ∈ fib i) hdec
    rwa [hfib_eq] at this
  have hspec0 : (fib 0).card ≤ 1 := by
    have heq : fib 0 = Finset.univ.filter (fun x : α => blk x = 0 ∧ x ∈ dec) := by
      ext x; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxdec, hblk⟩; exact ⟨hblk, hxdec⟩
      · rintro ⟨hblk, hxdec⟩; exact ⟨hxdec, hblk⟩
    rw [heq]; exact hspec
  have hfib_i0 : (fib i0).card ≤ 3 := hexc
  have hbound : ∑ i ∈ Finset.range u, (fib i).card ≤
      ∑ i ∈ Finset.range u,
        (if i = 0 then (1 : ℕ) else if i = i0 then 3 else 2) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hi0 : i = 0
    · subst i; simp [hspec0]
    · by_cases hii0 : i = i0
      · subst i; simp [hi0, hfib_i0]
      · simp [hi0, hii0]
        exact hfib3 i hi hi0 hii0
  exact le_trans hbound (by rw [sum_exc u i0 hi0 hi0u])

/-! ## Exact t = 36 constants and thresholds -/

/-- Exact t=36 tail constants `K(36) = floor(2(36+5)/5)+2 = 18`. -/
def K36 : ℕ := 18

/-- Exact t=36 uniform threshold `Q(36) = max(41, 4*36+2, 36+6*K36) = 146`. -/
def Q36 : ℕ := 146

theorem K36_eq : (2 * (36 + 5)) / 5 + 2 = K36 := by decide
theorem Q36_eq : max (max 41 (4 * 36 + 2)) (36 + 6 * K36) = Q36 := by decide
theorem Q36_eq_4t2 : 4 * 36 + 2 = Q36 := by decide
theorem Q36_tail_k2df : 36 + 6 * K36 = 144 := by decide
theorem Q36_gt_4t1 : 4 * 36 + 1 < Q36 := by decide
theorem Q36_gt_2t11 : 2 * 36 + 11 < Q36 := by decide
theorem Q36_gt_2t5 : 2 * 36 + 5 < Q36 := by decide
theorem Q36_ge_2t6 : 2 * 36 + 6 ≤ Q36 := by decide

theorem t36_uniform_tail_thresholds :
    4 * 36 + 1 < Q36 ∧ 2 * 36 + 5 < Q36 ∧ 2 * 36 + 11 < Q36 ∧
      36 + 6 * K36 ≤ Q36 := by decide

/-! ## Branch margin inequalities (t = 36) -/

/-- k=0: no decomposable target gives `W = m(2q+36) + rho > 0`. -/
theorem t36_k0_margin (m q rho : ℤ) (hm : 1 ≤ m) (hq : 41 ≤ q)
    (hrho : 0 ≤ rho) :
    0 < m * (2 * q + 36) + rho := by
  have hΔ : 0 ≤ 2 * q + 36 := by omega
  have hmul := mul_le_mul_of_nonneg_right hm hΔ
  nlinarith

/-- k=1 dominance holding: `2D ≤ m - 2` gives a strictly positive margin. -/
theorem t36_k1_dh_margin (m q rho D : ℤ) (hm : 1 ≤ m)
    (hD : 2 * D ≤ m - 2) (hq : 41 ≤ q) (hrho : 0 ≤ rho) :
    0 < m * (2 * q + 36) + rho - D * (q + (2 * q + 36)) := by
  have hpos : 0 ≤ q + (2 * q + 36) := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  have hmq : 0 ≤ (m - 1) * (q + 36) := by nlinarith
  nlinarith

/-- k=1 dominance failing: `D ≤ 10` gives `W ≥ 10q + 360 + rho > 0`. -/
theorem t36_k1_df_margin (m q rho D : ℤ) (hm : 20 ≤ m)
    (hD : D ≤ 10) (hq : 41 ≤ q) (hrho : 0 ≤ rho) :
    0 < m * (2 * q + 36) + rho - D * (q + (2 * q + 36)) := by
  have hpos : 0 ≤ q + (2 * q + 36) := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  have hΔ : 0 ≤ 2 * q + 36 := by omega
  have hmul2 := mul_le_mul_of_nonneg_right (show (20 : ℤ) ≤ m by omega) hΔ
  nlinarith

/-- k=2 dominance holding with `|T| ≤ 3`: `2D ≤ m + 6`, `m ≥ 20`
gives `W ≥ q + 252 + rho > 0`. -/
theorem t36_k2_dh_T3_margin (m q rho D : ℤ) (hm : 20 ≤ m)
    (hD : 2 * D ≤ m + 6) (hq : 41 ≤ q) (hrho : 0 ≤ rho) :
    0 < m * (2 * q + 36) + rho - D * (q + (2 * q + 36)) := by
  have hpos : 0 ≤ q + (2 * q + 36) := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  have hm20 : 0 ≤ (m - 20) * (q + 36) := by
    have hq36 : 0 ≤ q + 36 := by omega
    exact mul_nonneg (by omega) hq36
  nlinarith

/-- k=2 dominance failing with `P_any ≤ 13`: `D ≤ 13` gives
`W ≥ q + 252 + rho > 0`. -/
theorem t36_k2_df_A1ge_margin (m q rho D : ℤ) (hm : 20 ≤ m)
    (hD : D ≤ 13) (hq : 41 ≤ q) (hrho : 0 ≤ rho) :
    0 < m * (2 * q + 36) + rho - D * (q + (2 * q + 36)) := by
  have hpos : 0 ≤ q + (2 * q + 36) := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  have hΔ : 0 ≤ 2 * q + 36 := by omega
  have hmul2 := mul_le_mul_of_nonneg_right (show (20 : ℤ) ≤ m by omega) hΔ
  nlinarith

/-- k=4 dominance failing with `P_any ≤ 10`: same margin as `D ≤ 10`. -/
theorem t36_k4_df_margin (m q rho D : ℤ) (hm : 20 ≤ m)
    (hD : D ≤ 10) (hq : 41 ≤ q) (hrho : 0 ≤ rho) :
    0 < m * (2 * q + 36) + rho - D * (q + (2 * q + 36)) :=
  t36_k1_df_margin m q rho D hm hD hq hrho

/-- Uniform order-3 coset bound `D ≤ 2a - 1` at `m = 3a`:
`W ≥ 36a + 3q + 36 + rho > 0`. -/
theorem t36_cycle_margin (a q rho D : ℤ) (ha : 1 ≤ a)
    (hD : D ≤ 2 * a - 1) (hq : 41 ≤ q) (hrho : 0 ≤ rho) :
    0 < (3 * a) * (2 * q + 36) + rho - D * (q + (2 * q + 36)) := by
  have hpos : 0 ≤ q + (2 * q + 36) := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  nlinarith

/-- Lemma L1 arithmetic margin: `3D ≤ 2m` gives
`3W ≥ 36m + 3rho > 0`. -/
theorem t36_L1_margin (m q rho D : ℤ) (hm : 1 ≤ m) (hq : 41 ≤ q)
    (hD : 3 * D ≤ 2 * m) (hrho : 0 ≤ rho) :
    0 < m * (2 * q + 36) + rho - D * (3 * q + 36) := by
  have hpos : 0 ≤ 3 * q + 36 := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  nlinarith

/-- Lemma L2 arithmetic margin at `m = 20`: `D ≤ 14` and `q ≤ 107` give
`W ≥ -2q + 216 + rho > 0`. -/
theorem t36_L2_margin_m20 (q rho D : ℤ) (hq : 41 ≤ q) (hqmax : q ≤ 107)
    (hD : D ≤ 14) (hrho : 0 ≤ rho) :
    0 < 20 * (2 * q + 36) + rho - D * (3 * q + 36) := by
  have hpos : 0 ≤ 3 * q + 36 := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  nlinarith

/-- Lemma L2 arithmetic margin at `m = 22`: `D ≤ 15` and `q ≤ 145` give
`W ≥ 252 - q + rho > 0`. -/
theorem t36_L2_margin_m22 (q rho D : ℤ) (hq : 41 ≤ q) (hqmax : q ≤ 145)
    (hD : D ≤ 15) (hrho : 0 ≤ rho) :
    0 < 22 * (2 * q + 36) + rho - D * (3 * q + 36) := by
  have hpos : 0 ≤ 3 * q + 36 := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  nlinarith

/-- Lemma L2 arithmetic margin for even `m = 2a ≥ 24`: `D ≤ a + 4`,
`a ≥ 12`, `q ≥ 41` give `W = (a-12)(q+36) + 288 + rho > 0`. -/
theorem t36_L2_margin_high (a q rho D : ℤ) (ha : 12 ≤ a) (hq : 41 ≤ q)
    (hD : D ≤ a + 4) (hrho : 0 ≤ rho) :
    0 < (2 * a) * (2 * q + 36) + rho - D * (3 * q + 36) := by
  have hpos : 0 ≤ 3 * q + 36 := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  have hq36 : 0 ≤ q + 36 := by omega
  have hprod : 0 ≤ (a - 12) * (q + 36) := mul_nonneg (by omega) hq36
  nlinarith

/-- k=3 dominance holding with `T_rest = 0` (`D ≤ a + 2` at `m = 2a`,
`a ≥ 10`): `W = (a-6)(q+36) + 144 + rho > 0`. -/
theorem t36_k3_dh_T0_margin (a q rho D : ℤ) (ha : 10 ≤ a) (hq : 41 ≤ q)
    (hD : D ≤ a + 2) (hrho : 0 ≤ rho) :
    0 < (2 * a) * (2 * q + 36) + rho - D * (3 * q + 36) := by
  have hpos : 0 ≤ 3 * q + 36 := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  have hq36 : 0 ≤ q + 36 := by omega
  have hprod : 0 ≤ (a - 6) * (q + 36) := mul_nonneg (by omega) hq36
  nlinarith

/-- k=5 five-subset arithmetic: `D ≤ 14` at `m = 21` gives
`W ≥ 7t + rho = 252 + rho > 0`. -/
theorem t36_k5_margin (q rho : ℤ) (hrho : 0 ≤ rho) :
    0 < 21 * (2 * q + 36) + rho - 14 * (3 * q + 36) := by
  omega

/-! ## Branch range and threshold inequalities (t = 36) -/

/-- k=2 dominance holding: closure contradicts the self-pair bound. -/
theorem t36_k2_dh_closure_contradiction (q A1 A2 dv : ℤ)
    (hdom : 2 * A1 + 3 ≤ A2) (hdvdef : dv = q - A2)
    (hdv : q - 2 * A1 - 2 ≤ dv) : False := by
  omega

/-- k=2 dominance holding, `|T| ≥ 4`: closure failure forces `q ≤ 79`. -/
theorem t36_k2_dh_T4_bound (q A1 A2 R : ℤ)
    (hR : R = 36 + A1 + A2) (hdom : 2 * A1 + 3 ≤ A2)
    (hT : 4 * (A2 - 1) ≤ R)
    (hfail : q ≤ 36 + 3 * A2 - 2) : q ≤ 79 := by
  omega

/-- k=2 dominance holding closure-failure bound: `q ≤ 36 + 3 A2 - 2`. -/
theorem t36_k2_dh_fail_bound (q A1 A2 M R : ℤ) (hA1 : 1 ≤ A1)
    (hR : R = 36 + A1 + A2) (hM : M ≤ R)
    (hdom : 2 * A1 + 3 ≤ A2)
    (hfail : q - A1 - A2 - 1 ≤ M ∨ q - 2 * A1 - 1 ≤ M) :
    q ≤ 36 + 3 * A2 - 2 := by
  rcases hfail with h | h <;> omega

/-- k=2 dominance failing with `A1 ≤ 17`: at `q ≥ 144` both order-3
closure inequalities hold. -/
theorem t36_k2_df_closure_threshold (q A1 A2 : ℤ)
    (hA1 : A1 ≤ 17) (hA2 : A2 ≤ 2 * A1 + 2)
    (hq : 144 ≤ q) :
    36 + 2 * A1 + 2 * A2 + 1 < q ∧ 36 + 3 * A1 + A2 + 1 < q := by
  omega

/-- k=2 dominance failing with `A1 ≥ 18`: the source-pair bound arithmetic
gives `P_any ≤ 13`. -/
theorem t36_k2_df_Pany_bound (P A1 A2 R : ℤ)
    (hA1 : 18 ≤ A1) (hA2 : A2 ≤ 2 * A1 + 2) (hR : R = 36 + A1 + A2)
    (hP : P * (A1 - 1) ≤ 3 * (A1 - 1) + 2 * R) : P ≤ 13 := by
  have hden : 0 < A1 - 1 := by omega
  nlinarith

/-- k=3 dominance failing: if `P_any ≥ 14` then `R ≥ 3(A1-1)`, forcing
`q ≤ 83`. -/
theorem t36_k3_df_R_bound (q A1 A2 A3 R : ℤ)
    (hdomfail : A2 ≤ 2 * A1 + 2) (hA3 : 2 * A3 ≤ q + 1)
    (hR : R = -q + 36 + A1 + A2 + A3)
    (hRlow : 3 * (A1 - 1) ≤ R) : q ≤ 83 := by
  omega

/-- k=4 dominance failing: the scanned range `q ≤ 2t+5 = 77` (if
`A1 - 1 ≤ R` then `q ≤ 77`, otherwise `P_any ≤ 10`). -/
theorem t36_k4_df_scan_bound (q A1 A2 A3 A4 R : ℤ)
    (hA2 : 2 * A2 ≤ q + 1)
    (hA3 : 2 * A3 ≤ q + 1) (hA4 : 2 * A4 ≤ q + 1)
    (hR : R = -2 * q + 36 + A1 + A2 + A3 + A4)
    (hRlow : A1 - 1 ≤ R) : q ≤ 77 := by
  omega

/-- k=4 dominance holding: `R ≥ 0` forces `q ≤ 4t+1 = 145`. -/
theorem t36_k4_dh_bound (q A1 A2 A3 A4 : ℤ)
    (hdom : 2 * A1 + 3 ≤ A2) (hA2 : 2 * A2 ≤ q + 1)
    (hA3 : 2 * A3 ≤ q + 1) (hA4 : 2 * A4 ≤ q + 1)
    (hR : 0 ≤ -2 * q + 36 + A1 + A2 + A3 + A4) : q ≤ 145 := by
  omega

/-- k=5: `R ≥ 0` with five large deficits forces `q ≤ 2t+5 = 77`. -/
theorem t36_k5_bound (q A1 A2 A3 A4 A5 : ℤ)
    (hA1 : 2 * A1 ≤ q + 1) (hA2 : 2 * A2 ≤ q + 1)
    (hA3 : 2 * A3 ≤ q + 1) (hA4 : 2 * A4 ≤ q + 1)
    (hA5 : 2 * A5 ≤ q + 1)
    (hR : 0 ≤ -3 * q + 36 + A1 + A2 + A3 + A4 + A5) : q ≤ 77 := by
  omega

/-- k=3 dominance holding with `|T| ≥ 2` forces `q ≤ 4t+1 = 145`. -/
theorem t36_k3_dh_bound (q A1 A2 A3 R : ℤ)
    (hdom : 2 * A1 + 3 ≤ A2) (hA23 : A2 ≤ A3)
    (hA3 : 2 * A3 ≤ q + 1)
    (hR : R = -q + 36 + A1 + A2 + A3)
    (hT : A2 - 1 ≤ R) : q ≤ 145 := by
  omega

/-- k ≥ 6 is impossible at `q ≥ 41`, t = 36: `6(q-1) ≤ 2Δ` forces `q ≤ 39`. -/
theorem t36_k6_impossible (q : ℤ) (hd : 6 * (q - 1) ≤ 2 * (2 * q + 36)) :
    q ≤ 39 := by
  omega

/-- k=1 dominance-failing `D ≤ 7` from the explicit floor bound at `q ≥ Q36`. -/
theorem t36_k1_df_Dbound (q A : ℤ) (hq : 146 ≤ q)
    (hA' : A = (q - 3) / 4 + 1) :
    (q + 36 + A) / (A - 1) ≤ 6 := by
  have hpos : 0 < A - 1 := by
    have hq3 : 0 ≤ q - 3 := by omega
    have hd : 0 ≤ (q - 3) / 4 := Int.ediv_nonneg hq3 (by decide)
    omega
  have hrem : 0 ≤ (q - 3) % 4 ∧ (q - 3) % 4 < 4 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hdiv : q - 3 = 4 * ((q - 3) / 4) + (q - 3) % 4 := by
    rw [Int.mul_ediv_add_emod]
  have hlt : q + 36 + A < 7 * (A - 1) := by omega
  rw [Int.ediv_le_iff_le_mul hpos]
  omega

end T36Audit
