import Mathlib

/-!
# Independent Lean 4 audit: sparse t = 35 core arithmetic and combinatorics

Member m6 (direction d3), swarm smxz9scs6.

All theorems here use standard Lean/Mathlib axioms only (checked in
`CheckT35.lean`; no native_decide).
-/

namespace T35Audit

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

/-- Exact thresholds for the t=35 uniform tail. -/
def K35 : ℕ := 18
def Q35 : ℕ := 143

theorem K35_eq : (2 * (35 + 5)) / 5 + 2 = K35 := by decide
theorem Q35_eq : max (max 41 (4 * 35 + 2)) (35 + 6 * K35) = Q35 := by decide

/-- k=1 dominance holding: `2D ≤ m - 2` gives a strictly positive Wilf
margin (t = 35, Delta = 2q + 35). -/
theorem t35_k1_dh_margin (m q rho D : ℤ) (hm : 1 ≤ m)
    (hD : 2 * D ≤ m - 2) (hq : 41 ≤ q) (hrho : 0 ≤ rho) :
    0 < m * (2 * q + 35) + rho - D * (q + (2 * q + 35)) := by
  have hpos : 0 ≤ q + (2 * q + 35) := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  have hmq : 0 ≤ (m - 1) * (q + 35) := by nlinarith
  nlinarith

/-- k=1 dominance failing: `D ≤ 7` gives `W ≥ 19q + 455 + rho > 0`. -/
theorem t35_k1_df_margin (m q rho D : ℤ) (hm : 20 ≤ m)
    (hD : D ≤ 7) (hq : 41 ≤ q) (hrho : 0 ≤ rho) :
    0 < m * (2 * q + 35) + rho - D * (q + (2 * q + 35)) := by
  have hpos : 0 ≤ q + (2 * q + 35) := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  have hΔ : 0 ≤ 2 * q + 35 := by omega
  have hmul2 := mul_le_mul_of_nonneg_right (show (20 : ℤ) ≤ m by omega) hΔ
  nlinarith

/-- k=2 dominance holding with `|T| ≤ 3`: `2D ≤ m + 6` and `m ≥ 20`
give `W ≥ q + 245 + rho > 0`. -/
theorem t35_k2_dh_T3_margin (m q rho D : ℤ) (hm : 20 ≤ m)
    (hD : 2 * D ≤ m + 6) (hq : 41 ≤ q) (hrho : 0 ≤ rho) :
    0 < m * (2 * q + 35) + rho - D * (q + (2 * q + 35)) := by
  have hpos : 0 ≤ q + (2 * q + 35) := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  have hm20 : 0 ≤ (m - 20) * (q + 35) := by
    have hq35 : 0 ≤ q + 35 := by omega
    exact mul_nonneg (by omega) hq35
  nlinarith

/-- k=2 dominance failing with `P_any ≤ 13`: `D ≤ 13` gives `W ≥ q+245+rho > 0`. -/
theorem t35_k2_df_A1ge_margin (m q rho D : ℤ) (hm : 20 ≤ m)
    (hD : D ≤ 13) (hq : 41 ≤ q) (hrho : 0 ≤ rho) :
    0 < m * (2 * q + 35) + rho - D * (q + (2 * q + 35)) := by
  have hpos : 0 ≤ q + (2 * q + 35) := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  have hΔ : 0 ≤ 2 * q + 35 := by omega
  have hmul2 := mul_le_mul_of_nonneg_right (show (20 : ℤ) ≤ m by omega) hΔ
  nlinarith

/-- Covered by the uniform order-3 coset bound `D ≤ 2m/3 - 1` at `m = 3a`:
`W ≥ 35a + 3q + 35 + rho > 0`. -/
theorem t35_cycle_margin (a q rho D : ℤ) (ha : 1 ≤ a)
    (hD : D ≤ 2 * a - 1) (hq : 41 ≤ q) (hrho : 0 ≤ rho) :
    0 < (3 * a) * (2 * q + 35) + rho - D * (q + (2 * q + 35)) := by
  have hpos : 0 ≤ q + (2 * q + 35) := by omega
  have hmul := mul_le_mul_of_nonneg_right hD hpos
  nlinarith

/-- Self-pair contradiction under order-3 closure for k=2 dominance holding. -/
theorem t35_k2_dh_closure_contradiction (q A1 A2 dv : ℤ)
    (hdom : 2 * A1 + 3 ≤ A2) (hdvdef : dv = q - A2)
    (hdv : q - 2 * A1 - 2 ≤ dv) : False := by
  omega

/-- k=2 dominance holding, `|T| ≥ 4`: `R ≥ 4(A2-1)` and closure failure
force `A2 ≤ 15`, hence `q ≤ 78`. -/
theorem t35_k2_dh_T4_bound (q A1 A2 R : ℤ)
    (hR : R = 35 + A1 + A2) (hdom : 2 * A1 + 3 ≤ A2)
    (hT : 4 * (A2 - 1) ≤ R)
    (hfail : q ≤ 35 + 3 * A2 - 2) : q ≤ 78 := by
  omega

/-- k=2 dominance failing with `A1 < 18`: closure thresholds at `q ≥ 143`. -/
theorem t35_k2_df_closure_threshold (q A1 A2 : ℤ)
    (hA1 : A1 ≤ 17) (hA2 : A2 ≤ 2 * A1 + 2)
    (hq : 143 ≤ q) :
    35 + 2 * A1 + 2 * A2 + 1 < q ∧ 35 + 3 * A1 + A2 + 1 < q := by
  omega

/-- k=2 dominance failing with `A1 ≥ 18`: the source-pair bound arithmetic
gives `P_any ≤ 13`. -/
theorem t35_k2_df_Pany_bound (P A1 A2 R : ℤ)
    (hA1 : 18 ≤ A1) (hA2 : A2 ≤ 2 * A1 + 2) (hR : R = 35 + A1 + A2)
    (hP : P * (A1 - 1) ≤ 3 * (A1 - 1) + 2 * R) : P ≤ 13 := by
  have hden : 0 < A1 - 1 := by omega
  nlinarith

/-- k=3 dominance failing: if `P_any ≥ 14` then `R ≥ 3(A1-1)`. -/
theorem t35_k3_df_R_bound (q A1 A2 A3 R : ℤ)
    (hdomfail : A2 ≤ 2 * A1 + 2) (hA3 : 2 * A3 ≤ q + 1)
    (hR : R = -q + 35 + A1 + A2 + A3)
    (hRlow : 3 * (A1 - 1) ≤ R) : q ≤ 81 := by
  omega

/-- k=4 dominance holding: `R ≥ 0` forces `q ≤ 141`. -/
theorem t35_k4_dh_bound (q A1 A2 A3 A4 : ℤ)
    (hdom : 2 * A1 + 3 ≤ A2) (hA2 : 2 * A2 ≤ q + 1)
    (hA3 : 2 * A3 ≤ q + 1) (hA4 : 2 * A4 ≤ q + 1)
    (hR : 0 ≤ -2 * q + 35 + A1 + A2 + A3 + A4) : q ≤ 141 := by
  omega

/-- k=5: `R ≥ 0` with five large deficits forces `q ≤ 75`. -/
theorem t35_k5_bound (q A1 A2 A3 A4 A5 : ℤ)
    (hA1 : 2 * A1 ≤ q + 1) (hA2 : 2 * A2 ≤ q + 1)
    (hA3 : 2 * A3 ≤ q + 1) (hA4 : 2 * A4 ≤ q + 1)
    (hA5 : 2 * A5 ≤ q + 1)
    (hR : 0 ≤ -3 * q + 35 + A1 + A2 + A3 + A4 + A5) : q ≤ 75 := by
  omega

/-- k=3 dominance holding with `|T| ≥ 2` forces `q ≤ 141`. -/
theorem t35_k3_dh_bound (q A1 A2 A3 R : ℤ)
    (hdom : 2 * A1 + 3 ≤ A2) (hA23 : A2 ≤ A3)
    (hA3 : 2 * A3 ≤ q + 1)
    (hR : R = -q + 35 + A1 + A2 + A3)
    (hT : A2 - 1 ≤ R) : q ≤ 141 := by
  omega

/-- k=2 dominance holding closure-failure bound: `q ≤ 35 + 3 A2 - 2`. -/
theorem t35_k2_dh_fail_bound (q A1 A2 M R : ℤ)
    (hA1 : 1 ≤ A1) (hR : R = 35 + A1 + A2) (hM : M ≤ R)
    (hdom : 2 * A1 + 3 ≤ A2)
    (hfail : q - A1 - A2 - 1 ≤ M ∨ q - 2 * A1 - 1 ≤ M) :
    q ≤ 35 + 3 * A2 - 2 := by
  rcases hfail with h | h <;> omega

/-- k ≥ 6 is impossible at q ≥ 143, t = 35: `2 Delta ≥ 6(q-1)` conflicts. -/
theorem t35_k6_impossible (q : ℤ) (hd : 6 * (q - 1) ≤ 2 * (2 * q + 35)) :
    q ≤ 38 := by
  omega

/-- k=1 dominance-failing `D ≤ 7` from the explicit floor bound. -/
theorem t35_k1_df_Dbound (q A : ℤ) (hq : 143 ≤ q)
    (hA' : A = (q - 3) / 4 + 1) :
    (q + 35 + A) / (A - 1) ≤ 6 := by
  have hpos : 0 < A - 1 := by
    have hq3 : 0 ≤ q - 3 := by omega
    have hd : 0 ≤ (q - 3) / 4 := Int.ediv_nonneg hq3 (by decide)
    omega
  have hrem : 0 ≤ (q - 3) % 4 ∧ (q - 3) % 4 < 4 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hdiv : q - 3 = 4 * ((q - 3) / 4) + (q - 3) % 4 := by
    rw [Int.mul_ediv_add_emod]
  have hlt : q + 35 + A < 7 * (A - 1) := by omega
  rw [Int.ediv_le_iff_le_mul hpos]
  omega

private theorem sum_if_zero_eq (n : ℕ) (hn : 1 ≤ n) :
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

/-- Counting corollary for a finite set partitioned by a block map into
`u-1` blocks of size 3 (each with at most 2 decidable members by strict
descent) plus a block 0 containing at most 1 decidable member:
`#dec ≤ 2u - 1`. -/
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
  have hspec0 : (fib 0).card ≤ 1 := by
    have heq : fib 0 = Finset.univ.filter (fun x : α => blk x = 0 ∧ x ∈ dec) := by
      ext x; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxdec, hblk⟩; exact ⟨hblk, hxdec⟩
      · rintro ⟨hblk, hxdec⟩; exact ⟨hxdec, hblk⟩
    rw [heq]; exact hspec
  have hbound : ∑ i ∈ Finset.range u, (fib i).card ≤
      ∑ i ∈ Finset.range u, (if i = 0 then (1 : ℕ) else 2) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hi0 : i = 0
    · subst i; simp [hspec0]
    · simp [hi0]
      exact hfib3 i hi hi0
  have hsum : ∑ i ∈ Finset.range u, (if i = 0 then (1 : ℕ) else 2) = 2 * u - 1 :=
    sum_if_zero_eq u hu
  exact le_trans hbound (by rw [hsum])

end T35Audit
