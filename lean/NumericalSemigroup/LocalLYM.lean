import Mathlib

/-!
# Local LYM inequality for monomials

For degree-`d` monomials in `s` variables, represented as exponent vectors
`a : Fin s → ℕ` with `∑ i, a i = d`, let `divShadow A` be the set of
degree-`(d-1)` monomials obtained by decreasing one positive coordinate by `1`.

We prove the local LYM inequality

  `d * |A| ≤ (s + d - 1) * |divShadow A|`

by an elementary weighted double count: each `a ∈ A` contributes its `a i` copies
of variable `i`, each copy producing the divisor `a - e_i`. For a fixed divisor
`b` of degree `d-1`, the total incoming weight over all `a` is
`∑ i, (b i + 1) = (d - 1) + s`.
-/

namespace NumericalSemigroup
namespace LocalLYM

open scoped BigOperators

/-- Sum of the coordinates of an exponent vector. -/
def deg {s : ℕ} (a : Fin s → ℕ) : ℕ := ∑ i, a i

/-- Decrease the `i`-th coordinate by one. -/
def decAt {s : ℕ} (a : Fin s → ℕ) (i : Fin s) : Fin s → ℕ :=
  Function.update a i (a i - 1)

@[simp] lemma decAt_self {s : ℕ} (a : Fin s → ℕ) (i : Fin s) :
    decAt a i i = a i - 1 := by
  simp [decAt]

lemma decAt_of_ne {s : ℕ} (a : Fin s → ℕ) {i j : Fin s} (hij : j ≠ i) :
    decAt a i j = a j := by
  simp [decAt, hij]

/-- The degree-`(d-1)` divisor shadow of a family of degree-`d` monomials. -/
noncomputable def divShadow {s : ℕ} (A : Finset (Fin s → ℕ)) : Finset (Fin s → ℕ) :=
  A.biUnion (fun a =>
    (Finset.univ.filter (fun i : Fin s => 0 < a i)).image (fun i => decAt a i))

lemma mem_divShadow {s : ℕ} {A : Finset (Fin s → ℕ)} {b : Fin s → ℕ} :
    b ∈ divShadow A ↔ ∃ a ∈ A, ∃ i : Fin s, 0 < a i ∧ b = decAt a i := by
  classical
  unfold divShadow
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, i, hi, rfl⟩
    exact ⟨a, ha, i, hi, rfl⟩
  · rintro ⟨a, ha, i, hi, rfl⟩
    exact ⟨a, ha, i, hi, rfl⟩

lemma deg_decAt {s : ℕ} {a : Fin s → ℕ} {i : Fin s} (hi : 0 < a i) :
    deg (decAt a i) + 1 = deg a := by
  classical
  have herase : ∑ j ∈ Finset.univ.erase i, decAt a i j =
      ∑ j ∈ Finset.univ.erase i, a j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact decAt_of_ne a (Finset.ne_of_mem_erase hj)
  have hsumDec : deg (decAt a i) =
      ∑ j ∈ Finset.univ.erase i, decAt a i j + decAt a i i := by
    unfold deg
    exact (Finset.sum_erase_add (s := Finset.univ) (f := decAt a i) (a := i)
      (Finset.mem_univ i)).symm
  have hsumA : deg a = ∑ j ∈ Finset.univ.erase i, a j + a i := by
    unfold deg
    exact (Finset.sum_erase_add (s := Finset.univ) (f := a) (a := i)
      (Finset.mem_univ i)).symm
  rw [hsumDec, herase, decAt_self, hsumA]
  omega

lemma eq_update_of_decAt_eq {s : ℕ} {a b : Fin s → ℕ} {i : Fin s}
    (hi : 0 < a i) (h : decAt a i = b) :
    a = Function.update b i (b i + 1) := by
  funext j
  by_cases hji : j = i
  · subst hji
    have hb := congrFun h j
    rw [decAt_self] at hb
    rw [Function.update_self]
    omega
  · have hb : a j = b j := by
      have := congrFun h j
      simpa [decAt, hji] using this
    rw [Function.update_of_ne hji]
    exact hb

/-- Local LYM inequality for the monomial divisor shadow. -/
theorem local_lym {s d : ℕ} (A : Finset (Fin s → ℕ))
    (hA : ∀ a ∈ A, deg a = d) :
    d * A.card ≤ (s + d - 1) * (divShadow A).card := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  -- the set of (a,i) with a ∈ A and a i > 0
  let P : Finset ((Fin s → ℕ) × Fin s) :=
    A.biUnion (fun a =>
      (Finset.univ.filter (fun i : Fin s => 0 < a i)).image (fun i => (a, i)))
  have hP_mem : ∀ {a : Fin s → ℕ} {i : Fin s},
      (a, i) ∈ P ↔ a ∈ A ∧ 0 < a i := by
    intro a i
    simp [P]
  let g : (Fin s → ℕ) × Fin s → (Fin s → ℕ) := fun p => decAt p.1 p.2
  let f : (Fin s → ℕ) × Fin s → ℕ := fun p => p.1 p.2
  -- Step 1: total weight is d * |A|
  have hsum1 : ∑ p ∈ P, f p = d * A.card := by
    have h1 : ∑ p ∈ P, f p = ∑ a ∈ A, ∑ i : Fin s, a i := by
      have hsplit : P = A.biUnion (fun a =>
          (Finset.univ.filter (fun i : Fin s => 0 < a i)).image (fun i => (a, i))) := rfl
      rw [hsplit]
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_image]
        · rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i hi
          by_cases hpos : 0 < a i
          · simp [f, hpos]
          · have hzero : a i = 0 := by omega
            simp [f, hpos, hzero]
        · intro i hi j hj hij
          exact congrArg Prod.snd hij
      · intro a ha a' ha' hne
        change Disjoint (Finset.image (fun i : Fin s => (a, i))
          (Finset.univ.filter (fun i : Fin s => 0 < a i)))
          (Finset.image (fun i : Fin s => (a', i))
          (Finset.univ.filter (fun i : Fin s => 0 < a' i)))
        rw [Finset.disjoint_left]
        intro p hp hp'
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
        rcases hp with ⟨i, hi, rfl⟩
        rcases hp' with ⟨j, hj, h⟩
        exact hne (congrArg Prod.fst h).symm
    rw [h1]
    calc
      ∑ a ∈ A, ∑ i : Fin s, a i = ∑ a ∈ A, d := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hA a ha
      _ = A.card * d := by simp [Finset.sum_const, Nat.mul_comm]
      _ = d * A.card := by rw [Nat.mul_comm]
  -- Step 2: fiberwise sum over divShadow A
  have hmaps : ∀ p ∈ P, g p ∈ divShadow A := by
    intro p hp
    rw [hP_mem] at hp
    exact (mem_divShadow).2 ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  have hfiber : ∑ p ∈ P, f p =
      ∑ b ∈ divShadow A, ∑ p ∈ P.filter (fun p => g p = b), f p := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps f).symm
  -- Step 3: each fiber sum is at most s + d - 1
  have hbound : ∀ b ∈ divShadow A,
      ∑ p ∈ P.filter (fun p => g p = b), f p ≤ s + d - 1 := by
    intro b hb
    obtain ⟨a0, ha0, i0, hi0, hb0⟩ := (mem_divShadow).1 hb
    have hdeg_b : deg b = d - 1 := by
      rw [hb0]
      have h := deg_decAt (a := a0) (i := i0) hi0
      have ha := hA a0 ha0
      omega
    let Fib : Finset ((Fin s → ℕ) × Fin s) := P.filter (fun p => g p = b)
    let proj : ((Fin s → ℕ) × Fin s) → Fin s := Prod.snd
    have hInj : Set.InjOn proj Fib := by
      intro p hp q hq hpq
      simp only [Fib, Finset.mem_coe, Finset.mem_filter] at hp hq
      rw [hP_mem] at hp hq
      have hp1 : p.1 = Function.update b p.2 (b p.2 + 1) :=
        eq_update_of_decAt_eq hp.1.2 hp.2
      have hq1 : q.1 = Function.update b q.2 (b q.2 + 1) :=
        eq_update_of_decAt_eq hq.1.2 hq.2
      have h2 : p.2 = q.2 := hpq
      cases p with
      | mk pa pi =>
        cases q with
        | mk qa qi =>
          simp only [proj, Prod.snd] at h2
          subst h2
          simp only [Prod.fst, Prod.snd] at hp1 hq1
          have hpa : pa = qa := hp1.trans hq1.symm
          subst hpa
          rfl
    have hweight : ∀ p ∈ Fib, f p = b p.2 + 1 := by
      intro p hp
      simp only [Fib, Finset.mem_filter] at hp
      rw [hP_mem] at hp
      have heq : p.1 = Function.update b p.2 (b p.2 + 1) :=
        eq_update_of_decAt_eq hp.1.2 hp.2
      simp only [f]
      rw [heq, Function.update_self]
    calc
      ∑ p ∈ Fib, f p = ∑ p ∈ Fib, (b p.2 + 1) := by
        apply Finset.sum_congr rfl; exact hweight
      _ = ∑ i ∈ Fib.image proj, (b i + 1) := by
        rw [Finset.sum_image]
        intro p hp q hq hpq
        exact hInj hp hq hpq
      _ ≤ ∑ i : Fin s, (b i + 1) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi; exact Finset.mem_univ i
        · intro i hi hnot; positivity
      _ = s + (d - 1) := by
        rw [Finset.sum_add_distrib]
        have hb1 : ∑ _i : Fin s, (1 : ℕ) = s := by simp
        rw [hb1]
        have hdegb : ∑ i : Fin s, b i = d - 1 := hdeg_b
        rw [hdegb]
        omega
      _ = s + d - 1 := by omega
  -- Step 4: combine
  calc
    d * A.card = ∑ p ∈ P, f p := hsum1.symm
    _ = ∑ b ∈ divShadow A, ∑ p ∈ P.filter (fun p => g p = b), f p := hfiber
    _ ≤ ∑ b ∈ divShadow A, (s + d - 1) := by
      apply Finset.sum_le_sum
      exact hbound
    _ = (s + d - 1) * (divShadow A).card := by
      simp [Finset.sum_const, Nat.mul_comm]

end LocalLYM
end NumericalSemigroup
