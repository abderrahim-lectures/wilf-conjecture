import NumericalSemigroup.MacaulayReal.ShadowBridge

/-!
# `kmShadow` and `macaulayRaise` are inverse in the appropriate sense

We prove `kmShadow (K+1) (macaulayRaise K n) = n`, hence
`kmShadow (K+1) m ≤ n ↔ m ≤ macaulayRaise K n`.
-/

namespace NumericalSemigroup.Macaulay

open Nat Finset

lemma sumC_cons_zero (K : ℕ) (g : Fin K → ℕ) :
    sumC (Fin.cons (α := fun _ => ℕ) 0 g) =
      ∑ i : Fin K, Nat.choose (g i) (i.1 + 2) := by
  classical
  unfold sumC
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero]
  rw [show Nat.choose 0 1 = 0 from rfl, zero_add]

/-- The `(K+1)`-binomial representation of `macaulayRaise K n` is obtained by
prepending `0` and increasing each entry of the `K`-representation by one. -/
lemma isBinomRep_macaulayRaise (K : ℕ) (hK : 1 ≤ K) (n : ℕ) :
    IsBinomRep (K + 1) (macaulayRaise K n)
      (Fin.cons (α := fun _ => ℕ) 0 (fun i : Fin K => binomRep K n i + 1)) := by
  classical
  constructor
  · apply strictMono_cons_of
    · intro i j hij
      have h := (isBinomRep_binomRep K hK n).1 hij
      show binomRep K n i + 1 < binomRep K n j + 1
      omega
    · intro j
      have hge := le_of_strictMono_fin (isBinomRep_binomRep K hK n).1 j
      show 0 < binomRep K n j + 1
      omega
  · change sumC (Fin.cons (α := fun _ => ℕ) 0 (fun i : Fin K => binomRep K n i + 1))
      = macaulayRaise K n
    rw [sumC_cons_zero]
    rw [macaulayRaise_eq_sum _ (isBinomRep_binomRep K hK n)]

/-- `kmShadow (K+1)` of the Macaulay raise equals the original integer. -/
theorem kmShadow_macaulayRaise (K : ℕ) (hK : 1 ≤ K) (n : ℕ) :
    kmShadow (K + 1) (macaulayRaise K n) = n := by
  classical
  have hrep := isBinomRep_macaulayRaise K hK n
  rw [kmShadow_eq_sum _ hrep]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero]
  have hz : shadowTerm 0 0 = 0 := by simp [shadowTerm]
  rw [hz, zero_add]
  have hterm : ∀ j : Fin K, shadowTerm (binomRep K n j + 1) (j.1 + 1) =
      Nat.choose (binomRep K n j) (j.1 + 1) := by
    intro j
    unfold shadowTerm
    rw [if_neg (by omega : binomRep K n j + 1 ≠ 0)]
    have hsub : binomRep K n j + 1 - 1 = binomRep K n j := by omega
    rw [hsub]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  exact (isBinomRep_binomRep K hK n).2

/-- The canonical representation of `macaulayRaise K n` starts with `0`. -/
lemma binomRep_macaulayRaise_zero (K : ℕ) (hK : 1 ≤ K) (n : ℕ) :
    binomRep (K + 1) (macaulayRaise K n) ⟨0, by omega⟩ = 0 := by
  classical
  have hrep := isBinomRep_macaulayRaise K hK n
  have heq : binomRep (K + 1) (macaulayRaise K n) =
      Fin.cons (α := fun _ => ℕ) 0 (fun i : Fin K => binomRep K n i + 1) :=
    ((eq_binomRep_iff (by omega) _).mpr hrep).symm
  rw [heq]
  simp

/-- `kmShadow (K+1) m ≤ n ↔ m ≤ macaulayRaise K n`. -/
theorem kmShadow_le_iff_le_macaulayRaise (K : ℕ) (hK : 1 ≤ K) (n m : ℕ) :
    kmShadow (K + 1) m ≤ n ↔ m ≤ macaulayRaise K n := by
  classical
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    set M := macaulayRaise K n with hM
    have hMz : binomRep (K + 1) M ⟨0, by omega⟩ = 0 := by
      rw [hM]; exact binomRep_macaulayRaise_zero K hK n
    have hsucc : kmShadow (K + 1) (M + 1) = kmShadow (K + 1) M + 1 := by
      rw [kmShadow_succ_eq (K + 1) (by omega) M]
      rw [hMz]
      simp
    have hbase : kmShadow (K + 1) M = n := by
      rw [hM]; exact kmShadow_macaulayRaise K hK n
    have hmono := kmShadow_mono (K + 1) (by omega) (show M + 1 ≤ m by omega)
    omega
  · intro h
    rw [← kmShadow_macaulayRaise K hK n]
    exact kmShadow_mono (K + 1) (by omega) h

end NumericalSemigroup.Macaulay
