import NumericalSemigroup.Paper9SparseBridge

/-!
# Paper 11, Section 6: extended sparse range

This module develops the occurrence-level pair count `Pt`, proves its
permutation invariance, and connects it with Paper 9 admissibility.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper11

open Paper9

/-- `Pt t lam` counts unordered pairs of part occurrences, including the
same-occurrence diagonal pairs, whose two parts have sum at least `t`. -/
def Pt (t : ℕ) (lam : List ℕ) : ℕ :=
  (pairOccurrences lam).countP (fun g => decide (t ≤ g.1 + g.2.1))

/-- The qualifying-pair predicate is symmetric in its two numerical parts. -/
lemma pt_swap_aux (t a b : ℕ) (l : List ℕ) :
    Pt t (a :: b :: l) = Pt t (b :: a :: l) := by
  simp only [Pt, pairOccurrences, List.countP_append, List.countP_cons,
    List.countP_map]
  by_cases hab : t ≤ a + b <;> by_cases haa : t ≤ a + a <;>
    by_cases hbb : t ≤ b + b <;> simp [hab, haa, hbb, Nat.add_comm] <;> omega

/-- `Pt` depends only on the occurrence multiset, not on list order. -/
theorem Pt_perm {t : ℕ} {lam mu : List ℕ} (h : lam.Perm mu) :
    Pt t lam = Pt t mu := by
  induction h with
  | nil => rfl
  | cons a h ih =>
      have hc := h.countP_eq (fun b => decide (t ≤ a + b))
      unfold Pt at ih ⊢
      simp only [pairOccurrences, List.countP_append, List.countP_cons,
        List.countP_map, Function.comp_def] at ih hc ⊢
      omega
  | swap a b l => exact (pt_swap_aux t a b l).symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Raising the threshold can only remove qualifying pairs. -/
lemma Pt_le_of_le_threshold {u t : ℕ} (h : u ≤ t) (lam : List ℕ) :
    Pt t lam ≤ Pt u lam := by
  unfold Pt
  apply List.countP_mono_left
  intro g hg htrue
  apply decide_eq_true
  exact h.trans (of_decide_eq_true htrue)

/-- Off-diagonal admissibility is symmetric in the two source occurrences. -/
lemma sparseAdmissible_swap_prop {q a b c : ℕ}
    (h : SparseAdmissible q a b c false) : SparseAdmissible q b a c false := by
  obtain ⟨da, db, dc, eps, heq, hda, hdb, hdc, himp0, himp1, hsame⟩ := h
  refine ⟨db, da, dc, eps, ?_, hdb, hda, hdc, ?_, ?_, ?_⟩
  · linarith
  · intro he hsum
    apply himp0 he
    omega
  · intro he hnot
    apply himp1 he
    intro hboth
    exact hnot ⟨hboth.2, hboth.1⟩
  · simp

/-- Admissible source-pair count with an independently fixed target list. -/
def AC (q : ℕ) (targets lam : List ℕ) : ℕ :=
  (pairOccurrences lam).countP (fun g =>
    targets.any (fun c => sparseAdmissible q g.1 g.2.1 c g.2.2))

/-- Swapping two adjacent source occurrences preserves `AC`. -/
lemma AC_swap_aux (q : ℕ) (targets : List ℕ) (a b : ℕ) (l : List ℕ) :
    AC q targets (a :: b :: l) = AC q targets (b :: a :: l) := by
  have hab : targets.any (fun c => sparseAdmissible q a b c false) =
      targets.any (fun c => sparseAdmissible q b a c false) := by
    apply List.any_congr_mem
    intro c hc
    apply Bool.eq_iff_iff.mpr
    constructor <;> intro hadm
    · exact (sparseAdmissible_eq_true_iff _ _ _ _ _).mpr
        (sparseAdmissible_swap_prop ((sparseAdmissible_eq_true_iff _ _ _ _ _).mp hadm))
    · exact (sparseAdmissible_eq_true_iff _ _ _ _ _).mpr
        (sparseAdmissible_swap_prop ((sparseAdmissible_eq_true_iff _ _ _ _ _).mp hadm))
  simp only [AC, pairOccurrences, List.countP_append, List.countP_cons,
    List.countP_map, Function.comp_def]
  rw [hab]
  omega

/-- `AC` is invariant under permutation of its source list. -/
theorem AC_perm_source {q : ℕ} {targets lam mu : List ℕ} (h : lam.Perm mu) :
    AC q targets lam = AC q targets mu := by
  induction h with
  | nil => rfl
  | cons a h ih =>
      have hc := h.countP_eq (fun b =>
        targets.any (fun c => sparseAdmissible q a b c false))
      unfold AC at ih ⊢
      simp only [pairOccurrences, List.countP_append, List.countP_cons,
        List.countP_map, Function.comp_def] at ih hc ⊢
      omega
  | swap a b l => exact (AC_swap_aux q targets a b l).symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `Ppos` is an occurrence-multiset invariant. -/
theorem Ppos_perm {q : ℕ} {lam mu : List ℕ} (h : lam.Perm mu) :
    Ppos q lam = Ppos q mu := by
  change AC q lam lam = AC q mu mu
  calc
    AC q lam lam = AC q lam mu := AC_perm_source (targets := lam) h
    _ = AC q mu mu := by
      unfold AC
      apply List.countP_congr
      intro g hg
      rw [h.any_eq]

/-- `Pany` is an occurrence-multiset invariant. -/
theorem Pany_perm {q : ℕ} {lam mu : List ℕ} (h : lam.Perm mu) :
    Pany q lam = Pany q mu := by
  change AC q (0 :: lam) lam = AC q (0 :: mu) mu
  calc
    AC q (0 :: lam) lam = AC q (0 :: lam) mu := AC_perm_source (targets := 0 :: lam) h
    _ = AC q (0 :: mu) mu := by
      unfold AC
      apply List.countP_congr
      intro g hg
      rw [(h.cons 0).any_eq]

/-- Admissibility forces the two source deficits to have sum at least `q-1`.
This is the arithmetic comparison needed to bound `Pany` by `Pt (q-1)`. -/
lemma source_sum_ge_of_sparseAdmissible {q a b c : ℕ} {same : Bool}
    (h : SparseAdmissible q a b c same) : q - 1 ≤ a + b := by
  obtain ⟨da, db, dc, eps, heq, hda, hdb, hdc, himp0, himp1, hsame⟩ := h
  have hle : q ≤ a + b + 1 := by
    cases da <;> cases db <;> cases dc <;> cases eps <;>
      simp [bit] at * <;> omega
  omega

/-- Every any-admissible pair occurrence qualifies for `Pt (q-1)`. -/
theorem Pany_le_Pt (q : ℕ) (lam : List ℕ) :
    Pany q lam ≤ Pt (q - 1) lam := by
  unfold Pany Pt
  apply List.countP_mono_left
  intro g hg hany
  obtain ⟨c, hc, hadm⟩ := List.any_eq_true.mp hany
  apply decide_eq_true
  exact source_sum_ge_of_sparseAdmissible
    ((sparseAdmissible_eq_true_iff q g.1 g.2.1 c g.2.2).mp hadm)

/-- The semigroup's decomposable nonzero Apéry count is bounded by `Pt`. -/
theorem sparseDecomposableCard_le_Pt (S : NS) (hq : 2 ≤ S.q) :
    sparseDecomposableCard S ≤ Pt (S.q - 1) (semigroupDeficitPartition S) :=
  (sparseDecomposableCard_le_Pany S hq).trans
    (Pany_le_Pt S.q (semigroupDeficitPartition S))

/-- If no pair occurrence reaches the threshold, `Pt` vanishes. -/
lemma Pt_eq_zero_of_forall {t : ℕ} {lam : List ℕ}
    (h : ∀ g ∈ pairOccurrences lam, ¬ t ≤ g.1 + g.2.1) : Pt t lam = 0 := by
  unfold Pt
  apply List.countP_eq_zero.mpr
  intro g hg htrue
  exact h g hg (of_decide_eq_true htrue)

/-- Expanding `Pt` at a qualifying diagonal head gives one diagonal pair,
one mapped cross-pair count, and the recursive tail count. -/
lemma Pt_cons_of_diag {t a : ℕ} (haa : t ≤ a + a) (mu : List ℕ) :
    Pt t (a :: mu) =
      1 + mu.countP (fun x => decide (t ≤ a + x)) + Pt t mu := by
  simp [Pt, pairOccurrences, List.countP_map, Function.comp_def, haa,
    Nat.add_assoc]
  omega

/-- In a decreasing list with `2*a < t`, no pair reaches `t`. -/
lemma Pt_eq_zero_of_two_mul_head_lt {t a : ℕ} {mu : List ℕ}
    (hsort : (a :: mu).Pairwise (· ≥ ·)) (ha : 2 * a < t) :
    Pt t (a :: mu) = 0 := by
  apply Pt_eq_zero_of_forall
  intro g hg hqual
  obtain ⟨hg1, hg2⟩ := labels_mem_of_mem_pairOccurrences hg
  have hhead : ∀ x ∈ a :: mu, x ≤ a := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact (List.pairwise_cons.mp hsort).1 x hx
  have h1 := hhead g.1 hg1
  have h2 := hhead g.2.1 hg2
  omega

/-- The qualifying values counted with multiplicity `u` have weighted sum at
most the sum of the original list. -/
lemma countP_mul_le_sum (u : ℕ) : ∀ mu : List ℕ,
    mu.countP (fun x => decide (u ≤ x)) * u ≤ mu.sum
  | [] => by simp
  | x :: mu => by
      have ih := countP_mul_le_sum u mu
      by_cases hx : u ≤ x
      · simp [hx, Nat.add_mul]
        omega
      · simp [hx]
        omega

/-- The cross-count vanishes when no tail value reaches the head threshold. -/
lemma cross_countP_eq_zero {t a : ℕ} {mu : List ℕ}
    (h : ∀ x ∈ mu, ¬ t ≤ a + x) :
    mu.countP (fun x => decide (t ≤ a + x)) = 0 := by
  apply List.countP_eq_zero.mpr
  intro x hx htrue
  exact h x hx (of_decide_eq_true htrue)

/-- If the second part is also large, exactly the three pairs made from the
first two occurrences qualify. -/
lemma Pt_eq_three_of_two_large {t s a b : ℕ} {nu : List ℕ}
    (h2s : 2 * s < t)
    (hsort : (a :: b :: nu).Pairwise (· ≥ ·))
    (hsum : (a :: b :: nu).sum = t + s)
    (hbig : t ≤ 2 * b) : Pt t (a :: b :: nu) = 3 := by
  have hsort' := List.pairwise_cons.mp hsort
  have hba : b ≤ a := hsort'.1 b (by simp)
  have hsortTail : (b :: nu).Pairwise (· ≥ ·) := hsort'.2
  have hsum' : a + (b + nu.sum) = t + s := by simpa using hsum
  have haa : t ≤ a + a := by omega
  have hbb : t ≤ b + b := by omega
  have hab : t ≤ a + b := by omega
  have hnuSum : nu.sum ≤ s := by omega
  have htail : Pt t nu = 0 := by
    apply Pt_eq_zero_of_forall
    intro g hg hqual
    obtain ⟨hg1, hg2⟩ := labels_mem_of_mem_pairOccurrences hg
    have h1 : g.1 ≤ nu.sum := List.le_sum_of_mem hg1
    have h2 : g.2.1 ≤ nu.sum := List.le_sum_of_mem hg2
    omega
  have hcrossA0 : ∀ x ∈ nu, ¬ t ≤ a + x := by
    intro x hx hqual
    have hxsum : x ≤ nu.sum := List.le_sum_of_mem hx
    omega
  have hcrossB0 : ∀ x ∈ nu, ¬ t ≤ b + x := by
    intro x hx hqual
    have hxsum : x ≤ nu.sum := List.le_sum_of_mem hx
    omega
  have hcrossA : (b :: nu).countP (fun x => decide (t ≤ a + x)) = 1 := by
    have hz := cross_countP_eq_zero (t := t) (a := a) hcrossA0
    simp [hab, hz]
  have hcrossB := cross_countP_eq_zero (t := t) (a := b) hcrossB0
  rw [Pt_cons_of_diag haa, Pt_cons_of_diag hbb, hcrossA, hcrossB, htail]

/-- Analysis of the case with one large head and all remaining parts small.
It contains both the universal bound and the high-`Pt` shape classification. -/
lemma partition_one_large {t s a b : ℕ} {nu : List ℕ}
    (hs18 : s < 18)
    (hsort : (a :: b :: nu).Pairwise (· ≥ ·))
    (hsum : (a :: b :: nu).sum = t + s)
    (hparts : ∀ x ∈ a :: b :: nu, 0 < x ∧ x ≤ t)
    (hb : 2 * b < t) (ha : t ≤ 2 * a) :
    Pt t (a :: b :: nu) ≤ s + 2 ∧
      (11 ≤ Pt t (a :: b :: nu) →
        (∃ mu, a :: b :: nu = (t - 1) :: mu ∧ mu.sum = s + 1 ∧
            10 ≤ mu.length ∧ Pt t (a :: b :: nu) = 1 + mu.length) ∨
        (∃ mu, a :: b :: nu = t :: mu ∧ mu.sum = s ∧
            10 ≤ mu.length ∧ Pt t (a :: b :: nu) = 1 + mu.length)) := by
  have hsort' := List.pairwise_cons.mp hsort
  have hsortTail : (b :: nu).Pairwise (· ≥ ·) := hsort'.2
  have hsum' : a + (b + nu.sum) = t + s := by simpa using hsum
  have haT : a ≤ t := (hparts a (by simp)).2
  have htail : Pt t (b :: nu) = 0 :=
    Pt_eq_zero_of_two_mul_head_lt hsortTail hb
  let u := t - a
  let mu := b :: nu
  let k := mu.countP (fun x => decide (u ≤ x))
  have hcross : mu.countP (fun x => decide (t ≤ a + x)) = k := by
    unfold k
    apply List.countP_congr
    intro x hx
    by_cases h1 : t ≤ a + x <;> by_cases h2 : u ≤ x <;>
      simp [h1, h2] <;> dsimp [u] at * <;> omega
  have hPt : Pt t (a :: mu) = 1 + k := by
    rw [Pt_cons_of_diag (by omega : t ≤ a + a), hcross, htail]
    omega
  have hmuSum : mu.sum = u + s := by
    dsimp [mu, u]
    omega
  have hk := countP_mul_le_sum u mu
  change k * u ≤ mu.sum at hk
  have hpos : ∀ x ∈ mu, 1 ≤ x := by
    intro x hx
    apply (hparts x _).1
    exact List.mem_cons_of_mem a (by simpa [mu] using hx)
  change Pt t (a :: mu) ≤ s + 2 ∧
    (11 ≤ Pt t (a :: mu) → _)
  by_cases hu0 : u = 0
  · have haEq : a = t := by dsimp [u] at hu0; omega
    have hklen : k = mu.length := by
      unfold k
      apply List.countP_eq_length.mpr
      intro x hx
      have := hpos x hx
      simp [hu0]
    have hlen : mu.length ≤ s := by
      have h := List.length_le_sum_of_one_le mu hpos
      omega
    constructor
    · omega
    · intro h11
      refine Or.inr ⟨mu, ?_, by omega, by omega, ?_⟩
      · dsimp [mu]
        rw [haEq]
      · change Pt t (a :: mu) = 1 + mu.length
        omega
  · have hu : 1 ≤ u := by omega
    by_cases hk0 : k = 0
    · constructor
      · omega
      · intro h11
        omega
    · have hkpos : 1 ≤ k := by omega
      have hid : (k - 1) * u + u = k * u := by
        calc
          (k - 1) * u + u = (k - 1) * u + 1 * u := by rw [Nat.one_mul]
          _ = ((k - 1) + 1) * u := by rw [Nat.add_mul]
          _ = k * u := by rw [Nat.sub_add_cancel hkpos]
      have hkbound : (k - 1) * u ≤ s := by
        rw [hmuSum] at hk
        omega
      have hfactor : k - 1 ≤ (k - 1) * u := by
        simpa using Nat.mul_le_mul_left (k - 1) hu
      constructor
      · omega
      · intro h11
        have hk10 : 10 ≤ k := by omega
        have h9 : 9 * u ≤ (k - 1) * u :=
          Nat.mul_le_mul_right u (by omega)
        have hu1 : u = 1 := by omega
        have haEq : a = t - 1 := by dsimp [u] at hu1; omega
        have hklen : k = mu.length := by
          unfold k
          apply List.countP_eq_length.mpr
          intro x hx
          have := hpos x hx
          simp [hu1]
          exact this
        left
        refine ⟨mu, ?_, by omega, by omega, ?_⟩
        · dsimp [mu]
          rw [haEq]
        · change Pt t (a :: mu) = 1 + mu.length
          omega

/-- A decreasing positive list whose sum is exactly `t` has at most three
qualifying pairs. -/
lemma Pt_le_three_of_sum_eq_sorted {t : ℕ} {lam : List ℕ}
    (hsort : lam.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ lam, 1 ≤ x)
    (hsum : lam.sum = t) : Pt t lam ≤ 3 := by
  cases lam with
  | nil => simp [Pt, pairOccurrences]
  | cons a mu =>
      cases mu with
      | nil =>
          by_cases h : t ≤ a + a <;> simp [Pt, pairOccurrences, h]
      | cons b nu =>
          have hsum' : a + (b + nu.sum) = t := by simpa using hsum
          have hparts : ∀ x ∈ a :: b :: nu, 0 < x ∧ x ≤ t := by
            intro x hx
            have hxsum := List.le_sum_of_mem hx
            exact ⟨hpos x hx, by omega⟩
          by_cases hb : 2 * b < t
          · by_cases ha : 2 * a < t
            · have hzero := Pt_eq_zero_of_two_mul_head_lt hsort ha
              omega
            · have h := (partition_one_large (s := 0) (by omega) hsort
                  (by simpa using hsum) hparts hb (by omega)).1
              omega
          · have hthree := Pt_eq_three_of_two_large (s := 0) (by
                have ha := hpos a (by simp)
                omega) hsort (by simpa using hsum) (Nat.le_of_not_gt hb)
            omega

/-- If the total sum is at most `t`, then `Pt t lam ≤ 3`; list order is
irrelevant. -/
theorem Pt_le_three_of_sum_le {t : ℕ} {lam : List ℕ}
    (hpos : ∀ x ∈ lam, 1 ≤ x) (hsum : lam.sum ≤ t) : Pt t lam ≤ 3 := by
  let sigma := lam.mergeSort (fun x y => decide (x ≥ y))
  have hperm : sigma.Perm lam := List.mergeSort_perm lam _
  have hsort : sigma.Pairwise (· ≥ ·) := by
    simpa [sigma] using List.pairwise_mergeSort' (fun x y : ℕ => x ≥ y) lam
  have hposSigma : ∀ x ∈ sigma, 1 ≤ x := by
    intro x hx
    exact hpos x (hperm.mem_iff.mp hx)
  have hst : sigma.sum ≤ t := by rw [hperm.sum_eq]; exact hsum
  calc
    Pt t lam = Pt t sigma := (Pt_perm hperm).symm
    _ ≤ Pt sigma.sum sigma := Pt_le_of_le_threshold hst sigma
    _ ≤ 3 := Pt_le_three_of_sum_eq_sorted hsort hposSigma rfl

/-- General partition analysis in the sharp range `2*s < t`, with `s < 18`
for the high-pair shape classification. -/
theorem lem_partition_of_two_mul_lt {t s : ℕ} {lam : List ℕ}
    (hs1 : 1 ≤ s) (h2s : 2 * s < t) (hs18 : s < 18)
    (hsort : lam.Pairwise (· ≥ ·))
    (hsum : lam.sum = t + s)
    (hparts : ∀ x ∈ lam, 0 < x ∧ x ≤ t) :
    Pt t lam ≤ s + 2 ∧
      (11 ≤ Pt t lam →
        (∃ mu, lam = (t - 1) :: mu ∧ mu.sum = s + 1 ∧
            10 ≤ mu.length ∧ Pt t lam = 1 + mu.length) ∨
        (∃ mu, lam = t :: mu ∧ mu.sum = s ∧
            10 ≤ mu.length ∧ Pt t lam = 1 + mu.length)) := by
  cases lam with
  | nil =>
      simp at hsum
      omega
  | cons a tail =>
      cases tail with
      | nil =>
          have hPt : Pt t [a] ≤ 1 := by
            by_cases h : t ≤ a + a <;> simp [Pt, pairOccurrences, h]
          constructor
          · omega
          · intro h11
            omega
      | cons b nu =>
          by_cases hb : 2 * b < t
          · by_cases ha : 2 * a < t
            · have hzero := Pt_eq_zero_of_two_mul_head_lt hsort ha
              constructor
              · omega
              · intro h11
                omega
            · exact partition_one_large hs18 hsort hsum hparts hb (by omega)
          · have hthree := Pt_eq_three_of_two_large h2s hsort hsum (by omega)
            constructor
            · omega
            · intro h11
              omega

/-- **Paper 11 `lem:partition`.** This is the paper's exact parameter
range, as a corollary of the slightly more general `2*s < t` formulation. -/
theorem lem_partition {t s : ℕ} {lam : List ℕ}
    (ht : 25 ≤ t) (hs1 : 1 ≤ s) (hs : s ≤ 12)
    (hsort : lam.Pairwise (· ≥ ·))
    (hsum : lam.sum = t + s)
    (hparts : ∀ x ∈ lam, 0 < x ∧ x ≤ t) :
    Pt t lam ≤ s + 2 ∧
      (11 ≤ Pt t lam →
        (∃ mu, lam = (t - 1) :: mu ∧ mu.sum = s + 1 ∧
            10 ≤ mu.length ∧ Pt t lam = 1 + mu.length) ∨
        (∃ mu, lam = t :: mu ∧ mu.sum = s ∧
            10 ≤ mu.length ∧ Pt t lam = 1 + mu.length)) :=
  lem_partition_of_two_mul_lt hs1 (by omega) (by omega) hsort hsum hparts

/-- The bound in `lem:partition` does not depend on the input order. -/
theorem Pt_le_add_two_of_partition {t s : ℕ} {lam : List ℕ}
    (ht : 25 ≤ t) (hs1 : 1 ≤ s) (hs : s ≤ 12)
    (hsum : lam.sum = t + s) (hparts : ∀ x ∈ lam, 0 < x ∧ x ≤ t) :
    Pt t lam ≤ s + 2 := by
  let sigma := lam.mergeSort (fun x y => decide (x ≥ y))
  have hperm : sigma.Perm lam := List.mergeSort_perm lam _
  have hsort : sigma.Pairwise (· ≥ ·) := by
    simpa [sigma] using List.pairwise_mergeSort' (fun x y : ℕ => x ≥ y) lam
  have hsumSigma : sigma.sum = t + s := by rw [hperm.sum_eq]; exact hsum
  have hpartsSigma : ∀ x ∈ sigma, 0 < x ∧ x ≤ t := by
    intro x hx
    exact hparts x (hperm.mem_iff.mp hx)
  have h := (lem_partition ht hs1 hs hsort hsumSigma hpartsSigma).1
  rw [Pt_perm hperm] at h
  exact h

/-- A pair of two parts at most four cannot be admissible for a target at
most four at depth `q ≥ 26`. -/
lemma not_sparseAdmissible_of_small {q a b c : ℕ} {same : Bool}
    (hq : 26 ≤ q) (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    ¬ SparseAdmissible q a b c same := by
  intro h
  obtain ⟨da, db, dc, eps, heq, _⟩ := h
  cases da <;> cases db <;> cases dc <;> cases eps <;>
    simp [bit] at heq <;> omega

/-- The diagonal pair of the large part is never admissible, whether the
proposed target is small/zero or is that same large value. -/
lemma not_large_self_sparseAdmissible {q L c : ℕ}
    (hq : 26 ≤ q) (hL : L = q - 1 ∨ L = q - 2) (hc : c ≤ 4 ∨ c = L) :
    ¬ SparseAdmissible q L L c true := by
  intro h
  obtain ⟨da, db, dc, eps, heq, hda, hdb, hdc, himp0, himp1, hsame⟩ := h
  rcases hL with rfl | rfl <;> rcases hc with hc | hc
  all_goals try subst c
  all_goals cases da <;> cases db <;> cases dc <;> cases eps <;>
    simp [bit] at * <;> omega

/-- A large-to-one cross-pair has no positive admissible target. -/
lemma not_large_one_sparseAdmissible {q L c : ℕ}
    (hq : 26 ≤ q) (hL : L = q - 1 ∨ L = q - 2)
    (hc : (1 ≤ c ∧ c ≤ 4) ∨ c = L) : ¬ SparseAdmissible q L 1 c false := by
  intro h
  obtain ⟨da, db, dc, eps, heq, hda, hdb, hdc, himp0, himp1, hsame⟩ := h
  rcases hL with rfl | rfl <;> rcases hc with hc | hc
  all_goals try subst c
  all_goals cases da <;> cases db <;> cases dc <;> cases eps <;>
    simp [bit] at * <;> omega

/-- For `L=q-1`, target zero admits exactly the needed cross-pairs with
small part one or two. -/
lemma admissible_qsub1_cross_zero {q x : ℕ} (hq : 26 ≤ q)
    (hx : x = 1 ∨ x = 2) : SparseAdmissible q (q - 1) x 0 false := by
  rcases hx with rfl | rfl
  · refine ⟨false, false, false, false, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [bit] <;> omega
  · refine ⟨false, false, false, true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [bit] <;> omega

/-- For `L=q-2`, target zero admits cross-pairs with small part at most three. -/
lemma admissible_qsub2_cross_zero {q x : ℕ} (hq : 26 ≤ q)
    (hx1 : 1 ≤ x) (hx : x ≤ 3) : SparseAdmissible q (q - 2) x 0 false := by
  interval_cases x
  · refine ⟨true, true, false, true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [bit] <;> omega
  · refine ⟨false, false, false, false, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [bit] <;> omega
  · refine ⟨false, false, false, true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [bit] <;> omega

/-- For `L=q-1`, target one positively admits small parts two and three. -/
lemma admissible_qsub1_cross_one {q x : ℕ} (hq : 26 ≤ q)
    (hx : x = 2 ∨ x = 3) : SparseAdmissible q (q - 1) x 1 false := by
  rcases hx with rfl | rfl
  · refine ⟨false, false, false, false, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [bit] <;> omega
  · refine ⟨false, false, false, true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [bit] <;> omega

/-- For `L=q-2`, target one positively admits every small part from two to four. -/
lemma admissible_qsub2_cross_one {q x : ℕ} (hq : 26 ≤ q)
    (hx2 : 2 ≤ x) (hx : x ≤ 4) : SparseAdmissible q (q - 2) x 1 false := by
  interval_cases x
  · refine ⟨true, true, false, true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [bit] <;> omega
  · refine ⟨false, false, false, false, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [bit] <;> omega
  · refine ⟨false, false, false, true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [bit] <;> omega

/-- Positive admissibility vanishes on a list whose parts and targets are at
most four. -/
lemma Ppos_eq_zero_of_small {q : ℕ} {mu : List ℕ}
    (hq : 26 ≤ q) (hsmall : ∀ x ∈ mu, x ≤ 4) : Ppos q mu = 0 := by
  unfold Ppos
  apply List.countP_eq_zero.mpr
  intro g hg hany
  obtain ⟨c, hc, hadm⟩ := List.any_eq_true.mp hany
  obtain ⟨hg1, hg2⟩ := labels_mem_of_mem_pairOccurrences hg
  exact not_sparseAdmissible_of_small hq (hsmall _ hg1) (hsmall _ hg2)
    (hsmall _ hc) ((sparseAdmissible_eq_true_iff _ _ _ _ _).mp hadm)

/-- Any-admissibility also vanishes on such a small-part list. -/
lemma Pany_eq_zero_of_small {q : ℕ} {mu : List ℕ}
    (hq : 26 ≤ q) (hsmall : ∀ x ∈ mu, x ≤ 4) : Pany q mu = 0 := by
  unfold Pany
  apply List.countP_eq_zero.mpr
  intro g hg hany
  obtain ⟨c, hc, hadm⟩ := List.any_eq_true.mp hany
  obtain ⟨hg1, hg2⟩ := labels_mem_of_mem_pairOccurrences hg
  have hc4 : c ≤ 4 := by
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · exact hsmall _ hc
  exact not_sparseAdmissible_of_small hq (hsmall _ hg1) (hsmall _ hg2) hc4
    ((sparseAdmissible_eq_true_iff _ _ _ _ _).mp hadm)

/-- A positive part plus the remaining occurrence count is bounded by the
list sum. -/
lemma part_add_length_pred_le_sum {mu : List ℕ} {x : ℕ}
    (hx : x ∈ mu) (hpos : ∀ y ∈ mu, 1 ≤ y) :
    x + (mu.length - 1) ≤ mu.sum := by
  have hsum := List.sum_erase hx
  have hlen := List.length_erase_add_one hx
  have hposErase : ∀ y ∈ mu.erase x, 1 ≤ y := by
    intro y hy
    exact hpos y (List.mem_of_mem_erase hy)
  have hweighted := List.length_le_sum_of_one_le (mu.erase x) hposErase
  omega

/-- Two small source parts cannot use the large head as their target either. -/
lemma not_sparseAdmissible_of_small_large_target {q L a b c : ℕ} {same : Bool}
    (hq : 26 ≤ q) (hL : L = q - 1 ∨ L = q - 2)
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4 ∨ c = L) :
    ¬ SparseAdmissible q a b c same := by
  intro h
  obtain ⟨da, db, dc, eps, heq, _⟩ := h
  rcases hL with rfl | rfl <;> rcases hc with hc | hc
  all_goals try subst c
  all_goals cases da <;> cases db <;> cases dc <;> cases eps <;>
    simp [bit] at heq <;> omega

/-- Cons-expansion of `Ppos`, retaining every full target-list predicate. -/
lemma Ppos_cons_expand (q L : ℕ) (mu : List ℕ) :
    Ppos q (L :: mu) =
      (if (L :: mu).any (fun c => sparseAdmissible q L L c true) = true then 1 else 0) +
      mu.countP (fun x => (L :: mu).any (fun c => sparseAdmissible q L x c false)) +
      (pairOccurrences mu).countP (fun g =>
        (L :: mu).any (fun c => sparseAdmissible q g.1 g.2.1 c g.2.2)) := by
  simp only [Ppos, pairOccurrences, List.countP_append, List.countP_cons,
    List.countP_map, Function.comp_def]
  by_cases h : (L :: mu).any (fun c => sparseAdmissible q L L c true) = true <;>
    simp [h] <;> omega

/-- Cons-expansion of `Pany`, including zero in every tail target list. -/
lemma Pany_cons_expand (q L : ℕ) (mu : List ℕ) :
    Pany q (L :: mu) =
      (if (0 :: L :: mu).any (fun c => sparseAdmissible q L L c true) = true then 1 else 0) +
      mu.countP (fun x => (0 :: L :: mu).any (fun c => sparseAdmissible q L x c false)) +
      (pairOccurrences mu).countP (fun g =>
        (0 :: L :: mu).any (fun c => sparseAdmissible q g.1 g.2.1 c g.2.2)) := by
  simp only [Pany, pairOccurrences, List.countP_append, List.countP_cons,
    List.countP_map, Function.comp_def]
  by_cases h : (0 :: L :: mu).any (fun c => sparseAdmissible q L L c true) = true <;>
    simp [h] <;> omega

/-- **Paper 11 `lem:shapes`, corrected to a per-shape estimate.** The two
pair-count formulas are exactly those in the paper.  The final margin identity
uses the `h ≤ m-2` restriction from the definition of `B3`; the paper's literal
assertion about the global maximum `B3(q,q+C,m)` is not implied by one shape. -/
theorem lem_shapes {q s u : ℕ} {mu : List ℕ}
    (hq : 26 ≤ q) (hs9 : 9 ≤ s) (hs12 : s ≤ 12) (hu : u ≤ 1)
    (hsum : mu.sum = s + u) (hlen : 10 ≤ mu.length)
    (hpos : ∀ x ∈ mu, 1 ≤ x) :
    Ppos q ((q - 1 - u) :: mu) = mu.countP (fun x => decide (2 ≤ x)) ∧
    Pany q ((q - 1 - u) :: mu) = mu.length ∧
    (∀ m, ((q - 1 - u) :: mu).length ≤ m - 2 →
      min (Pany q ((q - 1 - u) :: mu))
        (Ppos q ((q - 1 - u) :: mu) +
          (m - 1 - ((q - 1 - u) :: mu).length)) =
      min (mu.length)
        (mu.countP (fun x => decide (2 ≤ x)) + m - mu.length - 2)) := by
  have huCases : u = 0 ∨ u = 1 := by omega
  have hsum13 : mu.sum ≤ 13 := by omega
  have hsmall : ∀ x ∈ mu, x ≤ 4 := by
    intro x hx
    have hpart := part_add_length_pred_le_sum hx hpos
    omega
  have hsmall3 : u = 0 → ∀ x ∈ mu, x ≤ 3 := by
    intro hu0 x hx
    have hpart := part_add_length_pred_le_sum hx hpos
    omega
  have hone : 1 ∈ mu := by
    by_contra hnot
    have htwo : ∀ x ∈ mu, 2 ≤ x := by
      intro x hx
      have hx1 := hpos x hx
      have hxne : x ≠ 1 := by
        intro heq
        apply hnot
        simpa [heq] using hx
      omega
    have hweighted := List.length_nsmul_le_sum mu 2 htwo
    have hweighted' : 2 * mu.length ≤ mu.sum := by
      simpa [nsmul_eq_mul, Nat.mul_comm] using hweighted
    omega
  let L := q - 1 - u
  have hL : L = q - 1 ∨ L = q - 2 := by
    dsimp [L]
    omega
  have hselfPos : (L :: mu).any (fun c => sparseAdmissible q L L c true) = false := by
    apply List.any_eq_false.mpr
    intro c hc hadm
    have hc' : c ≤ 4 ∨ c = L := by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inr rfl
      · exact Or.inl (hsmall c hc)
    exact not_large_self_sparseAdmissible hq hL hc'
      ((sparseAdmissible_eq_true_iff _ _ _ _ _).mp hadm)
  have hselfAny : (0 :: L :: mu).any (fun c => sparseAdmissible q L L c true) = false := by
    apply List.any_eq_false.mpr
    intro c hc hadm
    have hc' : c ≤ 4 ∨ c = L := by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl (by omega)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inr rfl
        · exact Or.inl (hsmall c hc)
    exact not_large_self_sparseAdmissible hq hL hc'
      ((sparseAdmissible_eq_true_iff _ _ _ _ _).mp hadm)
  have hcrossPos : ∀ x ∈ mu,
      ((L :: mu).any (fun c => sparseAdmissible q L x c false) = true ↔ 2 ≤ x) := by
    intro x hx
    constructor
    · intro hany
      by_contra hx2
      have hx1 : x = 1 := by have := hpos x hx; omega
      subst x
      obtain ⟨c, hc, hadm⟩ := List.any_eq_true.mp hany
      have hc' : (1 ≤ c ∧ c ≤ 4) ∨ c = L := by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inr rfl
        · exact Or.inl ⟨hpos c hc, hsmall c hc⟩
      exact not_large_one_sparseAdmissible hq hL hc'
        ((sparseAdmissible_eq_true_iff _ _ _ _ _).mp hadm)
    · intro hx2
      apply List.any_eq_true.mpr
      refine ⟨1, List.mem_cons_of_mem L hone, ?_⟩
      apply (sparseAdmissible_eq_true_iff _ _ _ _ _).mpr
      rcases huCases with hu0 | hu1
      · have hx3 := hsmall3 hu0 x hx
        have hx23 : x = 2 ∨ x = 3 := by omega
        simpa [L, hu0] using admissible_qsub1_cross_one hq hx23
      · simpa [L, hu1, Nat.sub_sub] using admissible_qsub2_cross_one hq hx2 (hsmall x hx)
  have hcrossAny : ∀ x ∈ mu,
      (0 :: L :: mu).any (fun c => sparseAdmissible q L x c false) = true := by
    intro x hx
    apply List.any_eq_true.mpr
    rcases huCases with hu0 | hu1
    · by_cases hx2 : x ≤ 2
      · refine ⟨0, by simp, ?_⟩
        apply (sparseAdmissible_eq_true_iff _ _ _ _ _).mpr
        have hx12 : x = 1 ∨ x = 2 := by have := hpos x hx; omega
        simpa [L, hu0] using admissible_qsub1_cross_zero hq hx12
      · refine ⟨1, by simp [hone], ?_⟩
        apply (sparseAdmissible_eq_true_iff _ _ _ _ _).mpr
        have hx3 := hsmall3 hu0 x hx
        have hx23 : x = 2 ∨ x = 3 := by omega
        simpa [L, hu0] using admissible_qsub1_cross_one hq hx23
    · by_cases hx3 : x ≤ 3
      · refine ⟨0, by simp, ?_⟩
        apply (sparseAdmissible_eq_true_iff _ _ _ _ _).mpr
        have hx1 := hpos x hx
        simpa [L, hu1, Nat.sub_sub] using admissible_qsub2_cross_zero hq hx1 hx3
      · refine ⟨1, by simp [hone], ?_⟩
        apply (sparseAdmissible_eq_true_iff _ _ _ _ _).mpr
        have hx4 := hsmall x hx
        have hx2 : 2 ≤ x := by omega
        simpa [L, hu1, Nat.sub_sub] using admissible_qsub2_cross_one hq hx2 hx4
  have hPpos : Ppos q (L :: mu) = mu.countP (fun x => decide (2 ≤ x)) := by
    have hzero : (pairOccurrences mu).countP (fun g =>
        (L :: mu).any (fun c => sparseAdmissible q g.1 g.2.1 c g.2.2)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro g hg hany
      obtain ⟨c, hc, hadm⟩ := List.any_eq_true.mp hany
      obtain ⟨hg1, hg2⟩ := labels_mem_of_mem_pairOccurrences hg
      have hc' : c ≤ 4 ∨ c = L := by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inr rfl
        · exact Or.inl (hsmall c hc)
      exact not_sparseAdmissible_of_small_large_target hq hL
        (hsmall _ hg1) (hsmall _ hg2) hc'
        ((sparseAdmissible_eq_true_iff _ _ _ _ _).mp hadm)
    have hcons : Ppos q (L :: mu) =
        mu.countP (fun x => (L :: mu).any (fun c => sparseAdmissible q L x c false)) := by
      rw [Ppos_cons_expand, hselfPos, hzero]
      simp only [Bool.false_eq_true, if_false, Nat.zero_add, Nat.add_zero]
    rw [hcons]
    apply List.countP_congr
    intro x hx
    simpa using hcrossPos x hx
  have hPany : Pany q (L :: mu) = mu.length := by
    have hzero : (pairOccurrences mu).countP (fun g =>
        (0 :: L :: mu).any (fun c => sparseAdmissible q g.1 g.2.1 c g.2.2)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro g hg hany
      obtain ⟨c, hc, hadm⟩ := List.any_eq_true.mp hany
      obtain ⟨hg1, hg2⟩ := labels_mem_of_mem_pairOccurrences hg
      have hc' : c ≤ 4 ∨ c = L := by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inl (by omega)
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact Or.inr rfl
          · exact Or.inl (hsmall c hc)
      exact not_sparseAdmissible_of_small_large_target hq hL
        (hsmall _ hg1) (hsmall _ hg2) hc'
        ((sparseAdmissible_eq_true_iff _ _ _ _ _).mp hadm)
    have hcons : Pany q (L :: mu) =
        mu.countP (fun x => (0 :: L :: mu).any (fun c => sparseAdmissible q L x c false)) := by
      rw [Pany_cons_expand, hselfAny, hzero]
      simp only [Bool.false_eq_true, if_false, Nat.zero_add, Nat.add_zero]
    rw [hcons]
    apply List.countP_eq_length.mpr
    exact hcrossAny
  change Ppos q (L :: mu) = _ ∧ Pany q (L :: mu) = _ ∧ (∀ m, (L :: mu).length ≤ m - 2 → _)
  refine ⟨hPpos, hPany, ?_⟩
  intro m hm
  rw [hPpos, hPany]
  have hr : mu.countP (fun x => decide (2 ≤ x)) ≤ mu.length := List.countP_le_length
  simp only [List.length_cons] at hm ⊢
  have harith : mu.countP (fun x => decide (2 ≤ x)) + (m - 1 - (mu.length + 1)) =
      mu.countP (fun x => decide (2 ≤ x)) + m - mu.length - 2 := by
    omega
  rw [harith]

/-- The list-level data of a putative sparse counterexample.  All quantifiers
in the finite certificates below range over this arithmetic predicate, never
over numerical semigroups. -/
def Sparse2ListObstruction (q Delta m : ℕ) (lam : List ℕ) (D : ℕ) : Prop :=
  20 ≤ m ∧ 14 ≤ D ∧ IsDeficitPartition q Delta lam ∧ lam.length ≤ m - 2 ∧
  D ≤ Pt (q - 1) lam ∧
  D ≤ min (Pany q lam) (Ppos q lam + (m - 1 - lam.length)) ∧
  m * Delta < D * (q + Delta)

/-- The 19 endpoint shapes at `s=13`, represented by `u=0,1` and a small list
of sum `13+u` with at least ten positive parts. -/
def IsSparse2EndpointShape (q : ℕ) (lam : List ℕ) : Prop :=
  ∃ u mu, u ≤ 1 ∧ lam = (q - 1 - u) :: mu ∧ mu.sum = 13 + u ∧
    10 ≤ mu.length ∧ ∀ x ∈ mu, 1 ≤ x

/-- Explicit finite arithmetic input for `thm:sparse2`.  The first conjunct
covers the boundary partitions at depths 12, 26 and 27.  The second covers the
19 decreasing endpoint shapes uniformly for all `q ≥ 28` and `m ≥ 20`. -/
def Sparse2FiniteCheck : Prop :=
  (∀ q m lam D, (q = 12 ∨ q = 26 ∨ q = 27) →
    Sparse2ListObstruction q (q + 12) m lam D → False) ∧
  (∀ q m lam D, 28 ≤ q → lam.Pairwise (· ≥ ·) →
    IsSparse2EndpointShape q lam →
    Sparse2ListObstruction q (q + 12) m lam D → False)

/-- Eliahou and `m ≥ 20` force at least fourteen decomposable nonzero Apéry
residues in a counterexample. -/
lemma fourteen_le_sparseDecomposableCard (hE : Paper31.RecEliahou)
    (S : NS) (hW : S.W < 0) (hm : 20 ≤ S.mult) :
    14 ≤ sparseDecomposableCard S := by
  have he := hE.three_mul_lt hW
  have hmD := mult_eq_embeddingDim_add_sparseDecomposableCard S
  omega

/-- The strict Wilf margin in natural-number form. -/
lemma sparse_margin_of_W_neg (S : NS) (hW : S.W < 0) :
    S.mult * sparseDelta S < sparseDecomposableCard S * (S.q + sparseDelta S) := by
  have hformula := W_eq_sparse_deficit S
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  have hZ : (S.mult : ℤ) * (sparseDelta S : ℤ) <
      (sparseDecomposableCard S : ℤ) * ((S.q : ℤ) + (sparseDelta S : ℤ)) := by
    rw [hformula] at hW
    linarith
  exact_mod_cast hZ

/-- Every counterexample supplies exactly the arithmetic obstruction used by
the finite sparse certificates. -/
theorem sparse2ListObstruction_of_counterexample (hE : Paper31.RecEliahou)
    (S : NS) (hW : S.W < 0) (hq : 2 ≤ S.q) (hm : 20 ≤ S.mult) :
    Sparse2ListObstruction S.q (sparseDelta S) S.mult
      (semigroupDeficitPartition S) (sparseDecomposableCard S) := by
  refine ⟨hm, fourteen_le_sparseDecomposableCard hE S hW hm,
    semigroupDeficitPartition_isDeficitPartition S hq,
    semigroupDeficitPartition_length_le S,
    sparseDecomposableCard_le_Pt S hq, lem_B3_semigroup S hq,
    sparse_margin_of_W_neg S hW⟩

/-- Deficit partitions are invariant under list permutation. -/
lemma isDeficitPartition_perm {q Delta : ℕ} {lam sigma : List ℕ}
    (h : sigma.Perm lam) (hp : IsDeficitPartition q Delta lam) :
    IsDeficitPartition q Delta sigma := by
  refine ⟨?_, ?_⟩
  · rw [h.sum_eq]
    exact hp.1
  · intro a ha
    exact hp.2 a (h.mem_iff.mp ha)

/-- The whole arithmetic obstruction transports to any ordering of the same
partition. -/
lemma Sparse2ListObstruction_perm {q Delta m D : ℕ} {lam sigma : List ℕ}
    (h : sigma.Perm lam) (ho : Sparse2ListObstruction q Delta m lam D) :
    Sparse2ListObstruction q Delta m sigma D := by
  obtain ⟨hm, hD, hp, hlen, hPt, hB, hmargin⟩ := ho
  refine ⟨hm, hD, isDeficitPartition_perm h hp, ?_, ?_, ?_, hmargin⟩
  · rw [h.length_eq]
    exact hlen
  · rw [Pt_perm h]
    exact hPt
  · rw [Pany_perm h, Ppos_perm h, h.length_eq]
    exact hB

/-- The large-depth part of `thm:sparse2`, after the inherited Paper 9 range. -/
theorem thm_sparse2_large (hcert : Sparse2FiniteCheck)
    (hK : Paper31.RecKliem) (hE : Paper31.RecEliahou)
    (S : NS) (hW : S.W < 0) (hq : 26 ≤ S.q)
    (hL : S.L.card ≤ 2 * S.q + 12) : False := by
  have hm : 20 ≤ S.mult := hK.mult_ge_twenty hW
  have hObs := sparse2ListObstruction_of_counterexample hE S hW (by omega) hm
  have hObsKeep := hObs
  obtain ⟨hm', hD, hp, hlen, hPt, hB, hmargin⟩ := hObs
  have hLD : S.L.card = S.q + sparseDelta S := by
    unfold sparseDelta
    have := q_le_L_card S
    omega
  have hDeltaLe : sparseDelta S ≤ S.q + 12 := by omega
  let sigma := (semigroupDeficitPartition S).mergeSort (fun x y => decide (x ≥ y))
  have hperm : sigma.Perm (semigroupDeficitPartition S) := List.mergeSort_perm _ _
  have hsort : sigma.Pairwise (· ≥ ·) := by
    simpa [sigma] using List.pairwise_mergeSort'
      (fun x y : ℕ => x ≥ y) (semigroupDeficitPartition S)
  have hObsSigma := Sparse2ListObstruction_perm hperm hObsKeep
  have hObsSigmaKeep := hObsSigma
  obtain ⟨hmS, hDS, hpS, hlenS, hPtS, hBS, hmarginS⟩ := hObsSigma
  have hsumS : sigma.sum = sparseDelta S := hpS.1
  have hposS : ∀ x ∈ sigma, 1 ≤ x := by
    intro x hx
    exact (hpS.2 x hx).1
  by_cases hsmall : sparseDelta S ≤ S.q - 1
  · have hthree : Pt (S.q - 1) sigma ≤ 3 := by
      apply Pt_le_three_of_sum_le hposS
      rw [hsumS]
      exact hsmall
    omega
  · let s := sparseDelta S - (S.q - 1)
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    have hs13 : s ≤ 13 := by dsimp [s]; omega
    have hsum : sigma.sum = (S.q - 1) + s := by
      rw [hsumS]
      dsimp [s]
      omega
    by_cases hsEndpoint : s = 13
    · have hDeltaEq : sparseDelta S = S.q + 12 := by
        dsimp [s] at hsEndpoint
        omega
      by_cases hqFinite : S.q = 26 ∨ S.q = 27
      · have hObsDelta : Sparse2ListObstruction S.q (S.q + 12) S.mult
            (semigroupDeficitPartition S) (sparseDecomposableCard S) := by
          rw [← hDeltaEq]
          exact hObsKeep
        exact hcert.1 S.q S.mult (semigroupDeficitPartition S)
          (sparseDecomposableCard S) (Or.inr hqFinite) hObsDelta
      · have hq28 : 28 ≤ S.q := by omega
        have hclass := lem_partition_of_two_mul_lt hs1 (by omega) (by omega)
          hsort hsum hpS.2
        have hPtLarge : 11 ≤ Pt (S.q - 1) sigma := by omega
        have hObsSigmaDelta : Sparse2ListObstruction S.q (S.q + 12) S.mult sigma
            (sparseDecomposableCard S) := by
          rw [← hDeltaEq]
          exact hObsSigmaKeep
        rcases hclass.2 hPtLarge with hleft | hright
        · obtain ⟨mu, heq, hmuSum, hmuLen, hPtEq⟩ := hleft
          have hmuPos : ∀ x ∈ mu, 1 ≤ x := by
            intro x hx
            apply hposS x
            rw [heq]
            exact List.mem_cons_of_mem _ hx
          apply hcert.2 S.q S.mult sigma (sparseDecomposableCard S) hq28 hsort
            ?_ hObsSigmaDelta
          refine ⟨1, mu, by omega, ?_, by omega, hmuLen, hmuPos⟩
          simpa using heq
        · obtain ⟨mu, heq, hmuSum, hmuLen, hPtEq⟩ := hright
          have hmuPos : ∀ x ∈ mu, 1 ≤ x := by
            intro x hx
            apply hposS x
            rw [heq]
            exact List.mem_cons_of_mem _ hx
          apply hcert.2 S.q S.mult sigma (sparseDecomposableCard S) hq28 hsort
            ?_ hObsSigmaDelta
          refine ⟨0, mu, by omega, ?_, by omega, hmuLen, hmuPos⟩
          simpa using heq
    · have hs12 : s ≤ 12 := by omega
      have hclass := lem_partition_of_two_mul_lt hs1 (by omega) (by omega)
        hsort hsum hpS.2
      have hPtLarge : 11 ≤ Pt (S.q - 1) sigma := by omega
      have hsEq : s = 12 := by
        have hupper := hclass.1
        omega
      subst s
      rcases hclass.2 hPtLarge with hleft | hright
      · obtain ⟨mu, heq, hmuSum, hmuLen, hPtEq⟩ := hleft
        have hmuPos : ∀ x ∈ mu, 1 ≤ x := by
          intro x hx
          apply hposS x
          rw [heq]
          exact List.mem_cons_of_mem _ hx
        have hshape := lem_shapes (q := S.q) (s := 12) (u := 1) (mu := mu)
          hq (by omega) (by omega) (by omega) (by omega) hmuLen hmuPos
        have hBS' := hBS
        rw [heq, hshape.2.1] at hBS'
        have hDlen : sparseDecomposableCard S ≤ mu.length := (le_min_iff.mp hBS').1
        have hlenSum := List.length_le_sum_of_one_le mu hmuPos
        omega
      · obtain ⟨mu, heq, hmuSum, hmuLen, hPtEq⟩ := hright
        have hmuPos : ∀ x ∈ mu, 1 ≤ x := by
          intro x hx
          apply hposS x
          rw [heq]
          exact List.mem_cons_of_mem _ hx
        have hshape := lem_shapes (q := S.q) (s := 12) (u := 0) (mu := mu)
          hq (by omega) (by omega) (by omega) (by omega) hmuLen hmuPos
        have hPany : Pany S.q ((S.q - 1) :: mu) = mu.length := by
          simpa using hshape.2.1
        have hBS' := hBS
        rw [heq, hPany] at hBS'
        have hDlen : sparseDecomposableCard S ≤ mu.length := (le_min_iff.mp hBS').1
        have hlenSum := List.length_le_sum_of_one_le mu hmuPos
        omega

/-- **Paper 11 `thm:sparse2`.** The statement is conditional only on the
explicit Paper 9 finite check, the new sparse finite arithmetic check, and the
recalled Kliem--Stump and Eliahou inputs. -/
theorem thm_sparse2 (hcert9 : Paper9.SparseFiniteCheck)
    (hcert : Sparse2FiniteCheck) (hK : Paper31.RecKliem)
    (hE : Paper31.RecEliahou) (S : NS) (hq : 12 ≤ S.q)
    (hL : S.L.card ≤ 2 * S.q + 12) : 0 ≤ S.W := by
  by_contra hnonneg
  have hW : S.W < 0 := lt_of_not_ge hnonneg
  by_cases hqOld : 13 ≤ S.q ∧ S.q ≤ 25
  · exact hnonneg (Paper9.thm_sparse hcert9 hK S (by omega) (by omega) (by omega))
  · by_cases hq12 : S.q = 12
    · by_cases hLold : S.L.card ≤ 3 * S.q - 1
      · exact hnonneg (Paper9.thm_sparse hcert9 hK S (by omega) (by omega) hLold)
      · have hm : 20 ≤ S.mult := hK.mult_ge_twenty hW
        have hObs := sparse2ListObstruction_of_counterexample hE S hW (by omega) hm
        have hLD : S.L.card = S.q + sparseDelta S := by
          unfold sparseDelta
          have := q_le_L_card S
          omega
        have hDeltaLe : sparseDelta S ≤ S.q + 12 := by omega
        have hDeltaEq : sparseDelta S = S.q + 12 := by omega
        have hObsDelta : Sparse2ListObstruction S.q (S.q + 12) S.mult
            (semigroupDeficitPartition S) (sparseDecomposableCard S) := by
          rw [← hDeltaEq]
          exact hObs
        exact hcert.1 S.q S.mult (semigroupDeficitPartition S)
          (sparseDecomposableCard S) (Or.inl hq12) hObsDelta
    · exact thm_sparse2_large hcert hK hE S hW (by omega) hL

/-- **Paper 11 `cor:sparse2consequence`.** A counterexample lies either at
depth at most eleven above the old sparse range, or at depth at least twelve
above the new sparse range. -/
theorem cor_sparse2consequence (hcert9 : Paper9.SparseFiniteCheck)
    (hcert : Sparse2FiniteCheck) (hK : Paper31.RecKliem)
    (hE : Paper31.RecEliahou) (h3 : Paper7.RecQ3W0Nonneg)
    (S : NS) (hW : S.W < 0) :
    (S.q ≤ 11 ∧ 3 * S.q ≤ S.L.card) ∨
      (12 ≤ S.q ∧ 2 * S.q + 13 ≤ S.L.card) := by
  have hq4 : 4 ≤ S.q := Paper7.depth_ge_four_of_W_neg h3 S hW
  by_cases hq : 12 ≤ S.q
  · right
    refine ⟨hq, ?_⟩
    by_contra hnot
    have hnonneg := thm_sparse2 hcert9 hcert hK hE S hq (by omega)
    omega
  · left
    refine ⟨by omega, ?_⟩
    by_contra hnot
    have hnonneg := Paper9.thm_sparse hcert9 hK S (by omega) (by omega) (by omega)
    omega

end Paper11
end NumericalSemigroup
