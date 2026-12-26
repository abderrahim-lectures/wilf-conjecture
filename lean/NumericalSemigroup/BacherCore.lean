import Mathlib

/-!
# Structural data for Bacher h-regular concentrated semigroups

This file develops the structural formula machinery for the two Bacher
counterexamples of Paper 6 (`ex:q1810`, `ex:q785`), without enumerating
sumsets.  The generators are of the form `Gamma = g + Delta` with
`Delta = {0, 1, B, ..., B^(r-2)}`, and sums of `k <= h` generators have a
unique base-`B` digit expansion and a level determined by `k`.
-/

open scoped BigOperators

namespace BacherOrdinaryFail

/-! ## Base-B digit uniqueness -/

/-- Sum of `c j * B^j` over `j : Fin m`. -/
def powSum (B m : ℕ) (c : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, c j * B ^ (j : ℕ)

/-- Coefficients below `B` are uniquely determined by their base-`B` value. -/
lemma powSum_injective (B : ℕ) (hB : 2 ≤ B) :
    ∀ (m : ℕ) (c d : Fin m → ℕ), (∀ j, c j < B) → (∀ j, d j < B) →
      powSum B m c = powSum B m d → c = d := by
  intro m
  induction m with
  | zero =>
      intro c d _ _ _
      funext j
      exact Fin.elim0 j
  | succ m ih =>
      intro c d hc hd h
      rw [powSum, powSum, Fin.sum_univ_succ, Fin.sum_univ_succ] at h
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
      -- h : c 0 + ∑ j, B * (c j.succ * B ^ (j : ℕ)) = ...
      have hsplit : c 0 + B * powSum B m (fun j => c j.succ) =
          d 0 + B * powSum B m (fun j => d j.succ) := by
        rw [powSum, powSum, Finset.mul_sum, Finset.mul_sum]
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
      have hc0 : c 0 < B := hc 0
      have hd0 : d 0 < B := hd 0
      -- take residues modulo B
      have hmod : c 0 % B = d 0 % B := by
        have h' := congrArg (· % B) hsplit
        have hL : (c 0 + B * powSum B m (fun j => c j.succ)) % B = c 0 % B := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
        have hR : (d 0 + B * powSum B m (fun j => d j.succ)) % B = d 0 % B := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
        rw [hL, hR] at h'
        exact h'
      have h0 : c 0 = d 0 := by
        rw [Nat.mod_eq_of_lt hc0, Nat.mod_eq_of_lt hd0] at hmod
        exact hmod
      have htail : powSum B m (fun j => c j.succ) = powSum B m (fun j => d j.succ) := by
        have h' : B * powSum B m (fun j => c j.succ) = B * powSum B m (fun j => d j.succ) := by
          omega
        exact Nat.mul_left_cancel (by omega : 0 < B) h'
      have hih := ih (fun j => c j.succ) (fun j => d j.succ)
        (fun j => hc j.succ) (fun j => hd j.succ) htail
      funext j
      refine Fin.cases ?_ ?_ j
      · simpa using h0
      · intro j'
        have := congrFun hih j'
        simpa [Fin.succ] using this

/-- `delta B r i` is the offset of generator `i`: `0` at index `0`, and
`B^(i-1)` for positive indices. -/
def delta (B r : ℕ) (i : Fin r) : ℕ :=
  if (i : ℕ) = 0 then 0 else B ^ ((i : ℕ) - 1)

/-- The generator with index `i`: `g + delta i`. -/
def genOf (g B r : ℕ) (i : Fin r) : ℕ := g + delta B r i

lemma delta_zero (B r : ℕ) (hr : 0 < r) : delta B r ⟨0, hr⟩ = 0 := by
  simp [delta]

lemma delta_pos {B r : ℕ} {i : Fin r} (hi : (i : ℕ) ≠ 0) :
    delta B r i = B ^ ((i : ℕ) - 1) := by
  simp [delta, hi]

lemma delta_succ (B r : ℕ) (j : Fin r) :
    delta B (r + 1) j.succ = B ^ (j : ℕ) := by
  have h : ((j.succ : Fin (r + 1)) : ℕ) ≠ 0 := Nat.succ_ne_zero _
  simp [delta, h]

/-- Weighted sum of a multiset of generators' offsets. -/
def symOffset (B r k : ℕ) (s : Sym (Fin r) k) : ℕ :=
  ∑ i : Fin r, Multiset.count i (s : Multiset (Fin r)) * delta B r i

/-- Value of a multiset of `k` generators `g + delta`. -/
def symVal (g B r k : ℕ) (s : Sym (Fin r) k) : ℕ :=
  g * k + symOffset B r k s

lemma sum_count_fin (r : ℕ) (s : Multiset (Fin r)) :
    (∑ i : Fin r, s.count i) = Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.card_cons, ← ih]
      -- sum over i of count i (a ::ₘ s)
      have h : ∀ i : Fin r, Multiset.count i (a ::ₘ s) =
          Multiset.count i s + if i = a then 1 else 0 := by
        intro i
        by_cases hia : i = a
        · subst hia; simp [Multiset.count_cons]
        · simp [Multiset.count_cons, hia]
      simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp

lemma symOffset_cons (B r g k : ℕ) (i : Fin r) (s : Sym (Fin r) k) :
    symOffset B r (k + 1) (Sym.cons i s) =
      delta B r i + symOffset B r k s := by
  unfold symOffset
  have hcount : ∀ j : Fin r,
      Multiset.count j ((Sym.cons i s : Sym (Fin r) (k + 1)) : Multiset (Fin r)) =
        Multiset.count j (s : Multiset (Fin r)) + if j = i then 1 else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [Sym.coe_cons, Multiset.count_cons]
    · simp [Sym.coe_cons, Multiset.count_cons, hji]
  simp_rw [hcount, add_mul, Finset.sum_add_distrib]
  have hite : (∑ j : Fin r, (if j = i then (1 : ℕ) else 0) * delta B r j) =
      delta B r i := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp
  rw [hite, add_comm]

lemma symVal_cons (g B r k : ℕ) (i : Fin r) (s : Sym (Fin r) k) :
    symVal g B r (k + 1) (Sym.cons i s) = genOf g B r i + symVal g B r k s := by
  have hoff := symOffset_cons (B := B) (r := r) (g := g) (k := k) i s
  unfold symVal genOf
  rw [hoff, Nat.mul_succ]
  omega

end BacherOrdinaryFail

namespace BacherOrdinaryFail

/-- Convert a weighted sum over `Fin (m+1)` (with `delta` weights) into a
base-`B` digit value over `Fin m`. -/
lemma offset_eq_powSum_succ (B m : ℕ) (c : Fin (m + 1) → ℕ) :
    (∑ i : Fin (m + 1), c i * delta B (m + 1) i) =
      powSum B m (fun j : Fin m => c j.succ) := by
  rw [powSum, Fin.sum_univ_succ]
  have h0 : delta B (m + 1) (0 : Fin (m + 1)) = 0 := by simp [delta]
  rw [h0, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [delta_succ]

/-- Injectivity of the offset map on multisets of fixed size `k`, provided
`k < B`. -/
lemma symOffset_injective (B m k : ℕ) (hB : 2 ≤ B) (hk : k < B) :
    Function.Injective (fun s : Sym (Fin (m + 1)) k => symOffset B (m + 1) k s) := by
  intro s s' h
  have hcounts : ∀ i : Fin (m + 1),
      Multiset.count i (s : Multiset (Fin (m + 1))) ≤ k := by
    intro i
    have hc := Multiset.count_le_card i (s : Multiset (Fin (m + 1)))
    have hcard : Multiset.card (s : Multiset (Fin (m + 1))) = k := s.2
    omega
  have hcounts' : ∀ i : Fin (m + 1),
      Multiset.count i (s' : Multiset (Fin (m + 1))) ≤ k := by
    intro i
    have hc := Multiset.count_le_card i (s' : Multiset (Fin (m + 1)))
    have hcard : Multiset.card (s' : Multiset (Fin (m + 1))) = k := s'.2
    omega
  have hsucc : (fun j : Fin m =>
      Multiset.count j.succ (s : Multiset (Fin (m + 1)))) =
      (fun j : Fin m =>
      Multiset.count j.succ (s' : Multiset (Fin (m + 1)))) := by
    apply powSum_injective B hB m
    · intro j
      have := hcounts j.succ
      omega
    · intro j
      have := hcounts' j.succ
      omega
    · have h1 := offset_eq_powSum_succ B m
        (fun i : Fin (m + 1) => Multiset.count i (s : Multiset (Fin (m + 1))))
      have h2 := offset_eq_powSum_succ B m
        (fun i : Fin (m + 1) => Multiset.count i (s' : Multiset (Fin (m + 1))))
      simp only [symOffset] at h
      rw [← h1, ← h2]
      exact h
  have hcardS : (∑ j : Fin (m + 1),
      Multiset.count j (s : Multiset (Fin (m + 1)))) = k := by
    rw [sum_count_fin]
    exact s.2
  have hcardS' : (∑ j : Fin (m + 1),
      Multiset.count j (s' : Multiset (Fin (m + 1)))) = k := by
    rw [sum_count_fin]
    exact s'.2
  have h0 : Multiset.count (0 : Fin (m + 1)) (s : Multiset (Fin (m + 1))) =
      Multiset.count (0 : Fin (m + 1)) (s' : Multiset (Fin (m + 1))) := by
    rw [Fin.sum_univ_succ] at hcardS hcardS'
    have hsum : (∑ j : Fin m,
        Multiset.count j.succ (s : Multiset (Fin (m + 1)))) =
        (∑ j : Fin m,
        Multiset.count j.succ (s' : Multiset (Fin (m + 1)))) := by
      simp_rw [congrFun hsucc]
    omega
  apply Sym.ext
  apply Multiset.ext.mpr
  intro a
  refine Fin.cases ?_ ?_ a
  · simpa using h0
  · intro j
    exact congrFun hsucc j

end BacherOrdinaryFail

namespace BacherOrdinaryFail

/-- The maximal offset `d = B^(r-2)` bounds all offsets `delta`. -/
lemma delta_le_d (B r d : ℕ) (hB : 0 < B) (hr : 2 ≤ r) (hd : d = B ^ (r - 2)) :
    ∀ i : Fin r, delta B r i ≤ d := by
  intro i
  by_cases hi : (i : ℕ) = 0
  · simp [delta, hi]
  · rw [delta_pos hi, hd]
    apply Nat.pow_le_pow_right hB
    have hilt := i.isLt
    omega

/-- Distinct indices have distinct offsets. -/
lemma delta_injective (B r : ℕ) (hB : 2 ≤ B) : Function.Injective (delta B r) := by
  intro i j h
  by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
  · apply Fin.ext; omega
  · exfalso
    have hd : delta B r i = 0 := by simp [delta, hi]
    have hd' : delta B r j = B ^ ((j : ℕ) - 1) := delta_pos hj
    have hpos : 0 < B ^ ((j : ℕ) - 1) := Nat.pow_pos (by omega)
    rw [hd, hd'] at h
    omega
  · exfalso
    have hd : delta B r j = 0 := by simp [delta, hj]
    have hd' : delta B r i = B ^ ((i : ℕ) - 1) := delta_pos hi
    have hpos : 0 < B ^ ((i : ℕ) - 1) := Nat.pow_pos (by omega)
    rw [hd, hd'] at h
    omega
  · rw [delta_pos hi, delta_pos hj] at h
    have hueq := Nat.pow_right_injective hB h
    apply Fin.ext
    omega

/-- Equal offsets of a multiset of size `k` have bounded value. -/
lemma symOffset_le (B r k d : ℕ) (hB : 0 < B) (hr : 2 ≤ r) (hd : d = B ^ (r - 2))
    (s : Sym (Fin r) k) :
    symOffset B r k s ≤ k * d := by
  unfold symOffset
  calc
    (∑ i : Fin r, Multiset.count i (s : Multiset (Fin r)) * delta B r i)
        ≤ ∑ i : Fin r, Multiset.count i (s : Multiset (Fin r)) * d := by
          apply Finset.sum_le_sum
          intro i _
          exact Nat.mul_le_mul_left _ (delta_le_d B r d hB hr hd i)
    _ = (∑ i : Fin r, Multiset.count i (s : Multiset (Fin r))) * d := by
          rw [Finset.sum_mul]
    _ = k * d := by rw [sum_count_fin]; have hcard : (s : Multiset (Fin r)).card = k := s.2; rw [hcard]

end BacherOrdinaryFail
