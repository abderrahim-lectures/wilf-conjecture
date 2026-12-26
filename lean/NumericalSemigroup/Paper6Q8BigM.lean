import NumericalSemigroup.Paper6Q8Reduction
import NumericalSemigroup.Paper6Q8Bridge

/-!
# Paper 6: support indicators and the multi-source capacity rows

This module completes the semantic reduction for Lemma `lem:q8lp`.  It defines
the `{0,1}` support indicators `zNat` for the exact-length strata, checks the
elementary big-M rows of `Paper6Q8.Q8Feasible`, and proves the big-M rows from
the multi-source sumset capacity Lemma `lem:ckpm`
(`NumericalSemigroup.Paper6Constraints.lem_ckpm`).  The final theorem
`q8SemanticReduction` assembles `Paper6Q8.Q8SemanticReduction`.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands

namespace Paper6Q8

noncomputable section

/-! ## Elementary binomial inequality for the big-M row -/

/-- Pascal step for `gB`: `B_{k+1} = B_k + C(n+k-2, k+1)` when `n ≥ 3`. -/
lemma gB_succ_eq (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    gB n (k + 1) = gB n k + Nat.choose (n + k - 2) (k + 1) := by
  unfold gB
  have hN : n + (k + 1) - 2 = (n + k - 2) + 1 := by omega
  rw [hN, Nat.choose_succ_succ']

/-- The raw differences in the Pascal recursion are monotone when the upper
index grows. -/
lemma gB_step_le (n : ℕ) (hn : 3 ≤ n) (r s : ℕ) :
    Nat.choose (n + s - 2) (s + 1) ≤
      Nat.choose (n + (r + s) - 2) (r + s + 1) := by
  have hsym : ∀ k : ℕ, Nat.choose (n + k - 2) (k + 1) =
      Nat.choose (n + k - 2) (n - 3) := by
    intro k
    have h1 : n - 3 ≤ n + k - 2 := by omega
    have h2 : n + k - 2 - (n - 3) = k + 1 := by omega
    have h := Nat.choose_symm h1
    rw [h2] at h
    exact h
  rw [hsym s, hsym (r + s)]
  apply Nat.choose_le_choose
  omega

/-- `B_r + B_s ≤ B_{r+s} + 1` for `r,s ≥ 1`. -/
lemma gB_add_le_succ (n : ℕ) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    gB n r + gB n s ≤ gB n (r + s) + 1 := by
  by_cases hn : 3 ≤ n
  · -- For `n ≥ 3` induct on `s`.
    have hind : ∀ s : ℕ, gB n r + gB n s ≤ gB n (r + s) + 1 := by
      intro s
      induction s with
      | zero => simp [gB]
      | succ s ih =>
        have hradd : r + (s + 1) = (r + s) + 1 := by omega
        rw [hradd, gB_succ_eq n hn s, gB_succ_eq n hn (r + s)]
        have hstep := gB_step_le n hn r s
        omega
    exact hind s
  · -- Small `n`: `n = 0`, `1`, or `2`.
    interval_cases n
    · have hz : ∀ k : ℕ, 1 ≤ k → gB 0 k = 0 := by
        intro k hk
        unfold gB
        rw [show (0 : ℕ) + k - 2 = k - 2 by omega, Nat.choose_eq_zero_of_lt]
        omega
      rw [hz r hr, hz s hs, hz (r + s) (by omega)]
      omega
    · have hz : ∀ k : ℕ, 1 ≤ k → gB 1 k = 0 := by
        intro k hk
        unfold gB
        rw [show (1 : ℕ) + k - 2 = k - 1 by omega, Nat.choose_eq_zero_of_lt]
        omega
      rw [hz r hr, hz s hs, hz (r + s) (by omega)]
      omega
    · have ho : ∀ k : ℕ, gB 2 k = 1 := by
        intro k
        unfold gB
        rw [show (2 : ℕ) + k - 2 = k by omega, Nat.choose_self]
      rw [ho r, ho s, ho (r + s)]

/-! ## Membership facts for `suppLevels` and `StrataSet` -/

lemma mem_suppLevels {p : Fin 6 → ℕ} {u : ℕ} :
    u ∈ suppLevels p ↔ 1 ≤ u ∧ u ≤ 6 ∧ 0 < primCount p u := by
  unfold suppLevels primCount
  by_cases h : 1 ≤ u ∧ u ≤ 6
  · simp [h, Finset.mem_filter, Finset.mem_Icc]
  · simp [h, Finset.mem_filter, Finset.mem_Icc]

lemma mem_StrataSet {p : Fin 6 → ℕ} {c : Cell} {a : ℕ × ℕ} :
    a ∈ StrataSet p c ↔
      (a.2 = 1 ∧ a.1 ∈ suppLevels p) ∨
      (2 ≤ a.2 ∧ a.2 ≤ 8 ∧ 2 ≤ a.1 ∧ a.1 ≤ 8 ∧ a.2 ≤ a.1 ∧
        stratumExists p c a.2 a.1) := by
  rcases a with ⟨u, r⟩
  unfold StrataSet
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc]
  constructor
  · intro h
    rcases h with h | h
    · rcases h with ⟨x, hx, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, hx⟩
    · rcases h with ⟨x, hx, hpair⟩
      rcases hx with ⟨hmemprod, hcle, hex⟩
      rcases hmemprod with ⟨⟨hx₁lo, hx₁hi⟩, ⟨hx₂lo, hx₂hi⟩⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨hx₂u, hx₁r⟩
      subst hx₂u
      subst hx₁r
      exact Or.inr ⟨hx₁lo, hx₁hi, hx₂lo, hx₂hi, hcle, hex⟩
  · rintro (⟨hr1, hu⟩ | ⟨hr2, hr8, hu2, hu8, hcle, hex⟩)
    · refine Or.inl ⟨u, hu, ?_⟩
      simp [hr1]
    · refine Or.inr ⟨(r, u), ?_, rfl⟩
      refine ⟨⟨⟨hr2, hr8⟩, ⟨hu2, hu8⟩⟩, ?_⟩
      exact ⟨hcle, hex⟩

/-- Every member of `StrataSet` has positive first coordinate. -/
lemma one_le_level_of_mem_StrataSet {p : Fin 6 → ℕ} {c : Cell} {a : ℕ × ℕ}
    (ha : a ∈ StrataSet p c) : 1 ≤ a.1 := by
  rcases (mem_StrataSet.mp ha) with ⟨_, hu⟩ | ⟨_, _, hu2, _, _, _⟩
  · exact (mem_suppLevels.mp hu).1
  · omega

/-- Every member of `StrataSet` has second coordinate `1` or at least `2`. -/
lemma one_le_len_of_mem_StrataSet {p : Fin 6 → ℕ} {c : Cell} {a : ℕ × ℕ}
    (ha : a ∈ StrataSet p c) : 1 ≤ a.2 := by
  rcases (mem_StrataSet.mp ha) with ⟨h1, _⟩ | ⟨h2, _, _, _, _, _⟩
  · omega
  · omega

/-! ## Bounds on counts -/

/-- The sum of `b_u` over all six levels is `n - 1`. -/
lemma sum_bCount {p : Fin 6 → ℕ} (hp1 : 1 ≤ p 0) :
    (∑ u : Fin 6, bCount p u) = profileSum p - 1 := by
  have h0 : bCount p (0 : Fin 6) = p 0 - 1 := by simp [bCount]
  have h1 : bCount p (1 : Fin 6) = p 1 := by simp [bCount]
  have h2 : bCount p (2 : Fin 6) = p 2 := by simp [bCount]
  have h3 : bCount p (3 : Fin 6) = p 3 := by simp [bCount]
  have h4 : bCount p (4 : Fin 6) = p 4 := by simp [bCount]
  have h5 : bCount p (5 : Fin 6) = p 5 := by simp [bCount]
  have hsum : profileSum p = p 0 + p 1 + p 2 + p 3 + p 4 + p 5 := by
    unfold profileSum
    rw [Fin.sum_univ_six]
  rw [hsum]
  rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
  omega

/-- A single `b_u` is at most the whole profile sum. -/
lemma bCount_le_profileSum {p : Fin 6 → ℕ} (hp1 : 1 ≤ p 0) (u : Fin 6) :
    bCount p u ≤ profileSum p := by
  have hle : bCount p u ≤ ∑ u' : Fin 6, bCount p u' :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ u)
  have hsum := sum_bCount hp1
  omega

/-- `primCount` is bounded by the big constant `Mbig`. -/
lemma primCount_le_Mbig (p : Fin 6 → ℕ) (u : ℕ) :
    primCount p u ≤ Mbig p := by
  unfold primCount
  by_cases h : 1 ≤ u ∧ u ≤ 6
  · rw [dif_pos h]
    have hle : bCount p ⟨u - 1, by omega⟩ ≤ ∑ u' : Fin 6, bCount p u' :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
    unfold Mbig
    omega
  · rw [dif_neg h]
    unfold Mbig
    omega

/-- For `2 ≤ r ≤ 8`, `B_r` is at most `Mbig`. -/
lemma choose_le_Mbig {p : Fin 6 → ℕ} {r : ℕ} (hr : r ∈ Finset.Icc 2 8) :
    Nat.choose (profileSum p + r - 2) r ≤ Mbig p := by
  unfold Mbig
  have hle : Nat.choose (profileSum p + r - 2) r ≤
      ∑ r' ∈ Finset.Icc 2 8, Nat.choose (profileSum p + r' - 2) r' :=
    Finset.single_le_sum (s := Finset.Icc 2 8)
      (f := fun k => Nat.choose (profileSum p + k - 2) k)
      (fun i _ => Nat.zero_le _) hr
  omega

/-- For a primitive stratum, `primCount ≤ B_1 = n - 1`. -/
lemma primCount_le_B1 {p : Fin 6 → ℕ} (hp1 : 1 ≤ p 0) {u : ℕ}
    (hu : u ∈ suppLevels p) :
    primCount p u ≤ Nat.choose (profileSum p + 1 - 2) 1 := by
  have hmem := mem_suppLevels.mp hu
  have hpc : primCount p u = bCount p ⟨u - 1, by omega⟩ := by
    unfold primCount
    exact dif_pos ⟨hmem.1, hmem.2.1⟩
  have hle : primCount p u ≤ ∑ u' : Fin 6, bCount p u' := by
    rw [hpc]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
  have hsum := sum_bCount hp1
  have hchoose : Nat.choose (profileSum p + 1 - 2) 1 = profileSum p - 1 := by
    have harg : profileSum p + 1 - 2 = profileSum p - 1 := by
      have := hmem.1
      -- `profileSum p ≥ p 1`? Not needed: profileSum ≥ 1 follows from `p 0 ≥ 1`.
      have hpos : 1 ≤ profileSum p := by
        unfold profileSum
        rw [Fin.sum_univ_six]
        omega
      omega
    rw [harg, Nat.choose_one_right]
  rw [hchoose]
  omega

/-! ## Stratum counts and capacities -/

/-- Every stratum of the profile-cell may be read via `gbeta`. -/
lemma stratumCount_xNat_eq_gbeta {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    {u r : ℕ} (ha : (u, r) ∈ StrataSet (pOf S) (ofQ8Cell cQ)) :
    stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r =
      Depth5Gen.gbeta S S.Pleft u r := by
  rcases (mem_StrataSet.mp ha) with ⟨hr1, hu⟩ | ⟨hr2, hr8, hu2, hu8, _, _⟩
  · change r = 1 at hr1
    rw [hr1]
    unfold stratumCount
    rw [if_pos rfl]
    exact primCount_eq_gbeta_one hq (mem_suppLevels.mp hu).1 (mem_suppLevels.mp hu).2.1
  · have hrne : r ≠ 1 := by omega
    unfold stratumCount
    rw [if_neg hrne]
    exact beta_eq_gbeta hq hp7 hcQ hcontQ hα (Finset.mem_Icc.mpr ⟨hr2, hr8⟩)
      (by unfold Q8LP.Jset; rw [Finset.mem_Icc]; exact ⟨hu2, hu8⟩)

/-- Every member of `StrataSet` with length `1` comes from `suppLevels`. -/
lemma mem_supp_of_mem_StrataSet_one {p : Fin 6 → ℕ} {c : Cell} {u : ℕ}
    (ha : (u, 1) ∈ StrataSet p c) : u ∈ suppLevels p := by
  rcases (mem_StrataSet.mp ha) with ⟨_, hu⟩ | ⟨h2, _, _, _, _, _⟩
  · exact hu
  · omega

/-- Primitive strata have `gbeta = primCount = b_u`. -/
lemma gbeta_one_pos_of_mem_supp {S : NS} (hq : S.q = 8) {u : ℕ}
    (hu : u ∈ suppLevels (pOf S)) :
    0 < Depth5Gen.gbeta S S.Pleft u 1 := by
  rw [← primCount_eq_gbeta_one hq (mem_suppLevels.mp hu).1 (mem_suppLevels.mp hu).2.1]
  exact (mem_suppLevels.mp hu).2.2

/-- A primitive stratum present in `suppLevels` is nonempty. -/
lemma nonempty_stratumA_one_of_mem_supp {S : NS} (hq : S.q = 8) {u : ℕ}
    (hu : u ∈ suppLevels (pOf S)) :
    (Paper6Constraints.stratumA S u 1).Nonempty := by
  apply Finset.card_pos.mp
  simpa [Paper6Constraints.stratumA, Depth5Gen.gbeta] using
    gbeta_one_pos_of_mem_supp hq hu

/-- The counts of any stratum are bounded by the binomial capacity `B_r`. -/
lemma stratumCount_xNat_le_B {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (hp1 : 1 ≤ pOf S 0)
    {u r : ℕ} (ha : (u, r) ∈ StrataSet (pOf S) (ofQ8Cell cQ)) :
    stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r ≤
      Nat.choose (profileSum (pOf S) + r - 2) r := by
  rw [stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα ha]
  rcases (mem_StrataSet.mp ha) with ⟨hr1, hu⟩ | ⟨hr2, hr8, hu2, hu8, _, _⟩
  · change r = 1 at hr1
    rw [hr1]
    rw [← primCount_eq_gbeta_one hq (mem_suppLevels.mp hu).1 (mem_suppLevels.mp hu).2.1]
    exact primCount_le_B1 hp1 hu
  · have hrI : r ∈ Finset.Icc 2 8 := Finset.mem_Icc.mpr ⟨hr2, hr8⟩
    have hdeg := xNat_rsum (S := S) hq hp7 hcQ hcontQ hα hrI
    have hmemJ : u ∈ Finset.range 9 := by
      rw [Finset.mem_range]
      omega
    have hsingle : beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r ≤
        ∑ j ∈ Finset.range 9, beta (pOf S) (ofQ8Cell cQ)
          (xNat S (pOf S) (ofQ8Cell cQ)) j r :=
      Finset.single_le_sum (f := fun j => beta (pOf S) (ofQ8Cell cQ)
          (xNat S (pOf S) (ofQ8Cell cQ)) j r) (fun _ _ => Nat.zero_le _) hmemJ
    have heq := beta_eq_gbeta (S := S) hq hp7 hcQ hcontQ hα (j := u) (r := r) hrI
      (by unfold Q8LP.Jset; rw [Finset.mem_Icc]; exact ⟨hu2, hu8⟩)
    rw [← heq]
    exact le_trans hsingle hdeg

/-- Every stratum count is bounded by the big-M constant. -/
lemma stratumCount_xNat_le_Mbig {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (hp1 : 1 ≤ pOf S 0)
    {u r : ℕ} (ha : (u, r) ∈ StrataSet (pOf S) (ofQ8Cell cQ)) :
    stratumCount (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r ≤
      Mbig (pOf S) := by
  have heq := stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα ha
  rcases (mem_StrataSet.mp ha) with ⟨hr1, hu⟩ | ⟨hr2, hr8, _, _, _, _⟩
  · change r = 1 at hr1
    rw [heq, hr1]
    rw [← primCount_eq_gbeta_one hq (mem_suppLevels.mp hu).1 (mem_suppLevels.mp hu).2.1]
    exact primCount_le_Mbig (pOf S) u
  · have hrI : r ∈ Finset.Icc 2 8 := Finset.mem_Icc.mpr ⟨hr2, hr8⟩
    exact le_trans (stratumCount_xNat_le_B hq hp7 hcQ hcontQ hα hp1 ha)
      (choose_le_Mbig hrI)

/-- A positive stratum count forces nonemptiness of `stratumA`. -/
lemma nonempty_stratumA_of_pos {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    {u r : ℕ} (ha : (u, r) ∈ StrataSet (pOf S) (ofQ8Cell cQ))
    (hpos : 0 < stratumCount (pOf S) (ofQ8Cell cQ)
      (xNat S (pOf S) (ofQ8Cell cQ)) u r) :
    (Paper6Constraints.stratumA S u r).Nonempty := by
  have heq := stratumCount_xNat_eq_gbeta hq hp7 hcQ hcontQ hα ha
  rw [heq] at hpos
  exact Finset.card_pos.mp hpos

/-- The binomial capacity `BandCount` in profile language. -/
lemma BandCount_eq_choose {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0) (t : ℕ) :
    Paper6Constraints.BandCount S t =
      Nat.choose (profileSum (pOf S) + t - 2) t := by
  unfold Paper6Constraints.BandCount GeneralProfileBands.gB
  rw [profileSum_pOf hq hp7]

/-- The lower sum of a stratum pair is bounded by the degree capacity. -/
lemma xNat_lower_le_B {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    {u v t : ℕ} (ht : t ∈ Finset.Icc 2 8) :
    (∑ l ∈ Finset.Icc t (min 8 (u + v - 2)),
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t) ≤
      Nat.choose (profileSum (pOf S) + t - 2) t := by
  have hdeg := xNat_rsum (S := S) hq hp7 hcQ hcontQ hα ht
  calc (∑ l ∈ Finset.Icc t (min 8 (u + v - 2)),
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t)
      ≤ ∑ l ∈ Finset.range 9,
          beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          rw [Finset.mem_Icc] at hl
          rw [Finset.mem_range]
          omega
        · intro _ _ _
          exact Nat.zero_le _
    _ ≤ Nat.choose (profileSum (pOf S) + t - 2) t := hdeg

/-- The lower sum is contained in the excluded-level sum of `lem:ckpm`. -/
lemma lower_le_outside {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    {u v t : ℕ} (ht2 : 2 ≤ t) (ht8 : t ≤ 8) :
    (∑ l ∈ Finset.Icc t (min 8 (u + v - 2)),
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t) ≤
      ∑ j ∈ Paper6Constraints.outsideLevels (u + v) 2 t S.q,
        Depth5Gen.gbeta S S.Pleft j t := by
  classical
  have hsub : Finset.Icc t (min 8 (u + v - 2)) ⊆
      Paper6Constraints.outsideLevels (u + v) 2 t S.q := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    unfold Paper6Constraints.outsideLevels
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hl.1, ?_⟩, Or.inl ?_⟩
    · have h2 := hl.2
      omega
    · have h2 := hl.2
      omega
  calc (∑ l ∈ Finset.Icc t (min 8 (u + v - 2)),
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) l t)
      ≤ ∑ j ∈ Paper6Constraints.outsideLevels (u + v) 2 t S.q,
          beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = ∑ j ∈ Paper6Constraints.outsideLevels (u + v) 2 t S.q,
          Depth5Gen.gbeta S S.Pleft j t := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjI : j ∈ Finset.Icc t 8 := by
          unfold Paper6Constraints.outsideLevels at hj
          have h := (Finset.mem_filter.mp hj).1
          rw [hq] at h
          exact h
        have hj2 : 2 ≤ j := by
          have := (Finset.mem_Icc.mp hjI).1
          omega
        have hj8 : j ≤ 8 := (Finset.mem_Icc.mp hjI).2
        exact beta_eq_gbeta (S := S) hq hp7 hcQ hcontQ hα
          (Finset.mem_Icc.mpr ⟨ht2, ht8⟩)
          (by unfold Q8LP.Jset; rw [Finset.mem_Icc]; exact ⟨hj2, hj8⟩)

/-- Two-source specialization of `lem:ckpm` at `k = 2`. -/
lemma ckpm_two {S : NS} (hq : S.q = 8) {u r v s : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ht8 : r + s ≤ 8)
    (hne_u : (Paper6Constraints.stratumA S u r).Nonempty)
    (hne_v : (Paper6Constraints.stratumA S v s).Nonempty) :
    (Paper6Constraints.stratumA S u r).card +
        (Paper6Constraints.stratumA S v s).card - 1 +
        (∑ j ∈ Paper6Constraints.outsideLevels (u + v) 2 (r + s) S.q,
          Depth5Gen.gbeta S S.Pleft j (r + s)) ≤
      Paper6Constraints.BandCount S (r + s) := by
  classical
  let uf : Fin 2 → ℕ := fun i => if i = 0 then u else v
  let rf : Fin 2 → ℕ := fun i => if i = 0 then r else s
  have hu' : ∀ i, 1 ≤ uf i := by
    intro i
    fin_cases i <;> simp [uf, hu, hv]
  have hr' : ∀ i, 1 ≤ rf i := by
    intro i
    fin_cases i <;> simp [rf, hr, hs]
  have hne' : ∀ i, (Paper6Constraints.stratumA S (uf i) (rf i)).Nonempty := by
    intro i
    fin_cases i
    · simpa [uf, rf] using hne_u
    · simpa [uf, rf] using hne_v
  have htq : (∑ i : Fin 2, rf i) ≤ S.q := by
    rw [Fin.sum_univ_two]
    simp [rf]
    omega
  have hck := (Paper6Constraints.lem_ckpm S (k := 2) (by norm_num) uf rf hu' hr' hne' htq).2
  have hU : (∑ i : Fin 2, uf i) = u + v := by
    rw [Fin.sum_univ_two]
    simp [uf]
  have hR : (∑ i : Fin 2, rf i) = r + s := by
    rw [Fin.sum_univ_two]
    simp [rf]
  rw [hU, hR, Fin.sum_univ_two] at hck
  simpa [uf, rf] using hck

end

end Paper6Q8
