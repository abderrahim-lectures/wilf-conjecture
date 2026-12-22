import Mathlib

/-!
# The unrestricted path inequality behind the concentrated `n = 2` case

Only increments at least one and the exact-sum level inequality are used.
The additional upper increment bound `ℓ(r+1) ≤ ℓr+2` is unnecessary.
-/

namespace N2PathTheorem

open scoped BigOperators
open Finset

lemma level_ge (ell : ℕ → ℕ) (K : ℕ) (h1 : ell 1 = 1)
    (hlo : ∀ r, 1 ≤ r → r < K → ell r + 1 ≤ ell (r + 1)) :
    ∀ r, 1 ≤ r → r ≤ K → r ≤ ell r := by
  intro r
  induction r with
  | zero => intros; omega
  | succ r ih =>
      intro hr hrK
      by_cases hr0 : r = 0
      · subst r
        simp [h1]
      · have hprev : r ≤ ell r := ih (by omega) (by omega)
        have hs := hlo r (by omega) (by omega)
        omega

lemma levels_eq_self_of_final (ell : ℕ → ℕ) (h1 : ell 1 = 1) :
    ∀ K : ℕ, (∀ r, 1 ≤ r → r < K → ell r + 1 ≤ ell (r + 1)) →
      ell K = K → ∀ r, 1 ≤ r → r ≤ K → ell r = r := by
  intro K
  induction K with
  | zero => intros; omega
  | succ K ih =>
      intro hlo hfinal r hr hrK
      by_cases hK0 : K = 0
      · subst K
        have hr1 : r = 1 := by omega
        subst r
        exact h1
      · have hlast := hlo K (by omega) (by omega)
        have hprevge : K ≤ ell K := by
          apply level_ge ell (K + 1) h1 hlo K (by omega) (by omega)
        have hprevle : ell K ≤ K := by
          have heq : K - 1 + 1 = K := by omega
          -- The last step and `ell (K+1) = K+1` leave no room for a jump.
          have : ell K + 1 ≤ K + 1 := by
            simpa [Nat.add_assoc] using hlast.trans_eq hfinal
          omega
        have hprev : ell K = K := le_antisymm hprevle hprevge
        by_cases hrlast : r = K + 1
        · subst r
          exact hfinal
        · apply ih (fun s hs hsK => hlo s hs (by omega)) hprev r hr
          omega

/-- Reflection of the interior interval `2,...,K-2`. -/
lemma sum_interior_reflect (f : ℕ → ℤ) (K : ℕ) (hK : 3 ≤ K) :
    (∑ r ∈ Ico 2 (K - 1), f (K - r)) = ∑ r ∈ Ico 2 (K - 1), f r := by
  have h := Finset.sum_Ico_reflect f 2 (m := K - 1) (n := K) (by omega)
  have hlo : K + 1 - (K - 1) = 2 := by omega
  have hhi : K + 1 - 2 = K - 1 := by omega
  rw [hlo, hhi] at h
  exact h

/-- Peel off the last two entries from the level sum. -/
lemma sum_decompose (f : ℕ → ℤ) (K : ℕ) (hK : 3 ≤ K) :
    (∑ r ∈ Ico 2 (K + 1), f r) =
      (∑ r ∈ Ico 2 (K - 1), f r) + f (K - 1) + f K := by
  calc
    (∑ r ∈ Ico 2 (K + 1), f r) =
        (∑ r ∈ Ico 2 (K - 1), f r) + ∑ r ∈ Ico (K - 1) (K + 1), f r :=
      (Finset.sum_Ico_consecutive f (by omega) (by omega)).symm
    _ = (∑ r ∈ Ico 2 (K - 1), f r) +
        ((∑ r ∈ Ico (K - 1) K, f r) + ∑ r ∈ Ico K (K + 1), f r) := by
      rw [Finset.sum_Ico_consecutive f (by omega : K - 1 ≤ K) (by omega : K ≤ K + 1)]
    _ = (∑ r ∈ Ico 2 (K - 1), f r) + f (K - 1) + f K := by
      have hlast : (∑ r ∈ Ico (K - 1) K, f r) = f (K - 1) := by
        rw [show K = (K - 1) + 1 by omega]
        simp
      rw [hlast]
      simp [add_assoc]

/-- Generic pairing estimate on the interior. -/
lemma twice_interior_le_of (ell : ℕ → ℕ) (K : ℕ) (hK : 3 ≤ K) (C : ℤ)
    (hpair : ∀ r ∈ Ico 2 (K - 1),
      (ell r : ℤ) + (ell (K - r) : ℤ) ≤ C) :
    2 * (∑ r ∈ Ico 2 (K - 1), (ell r : ℤ)) ≤ ((K : ℤ) - 3) * C := by
  have href : (∑ r ∈ Ico 2 (K - 1), (ell (K - r) : ℤ)) =
      ∑ r ∈ Ico 2 (K - 1), (ell r : ℤ) := by
    exact sum_interior_reflect (fun r => (ell r : ℤ)) K hK
  calc
    2 * (∑ r ∈ Ico 2 (K - 1), (ell r : ℤ)) =
        (∑ r ∈ Ico 2 (K - 1), (ell r : ℤ)) +
          ∑ r ∈ Ico 2 (K - 1), (ell (K - r) : ℤ) := by rw [href]; ring
    _ = ∑ r ∈ Ico 2 (K - 1), ((ell r : ℤ) + (ell (K - r) : ℤ)) := by
      rw [Finset.sum_add_distrib]
    _ ≤ ∑ _r ∈ Ico 2 (K - 1), C := Finset.sum_le_sum hpair
    _ = ((K : ℤ) - 3) * C := by
      have hc : (K - 1) - 2 = K - 3 := by omega
      simp [Nat.card_Ico, hc, Nat.cast_sub hK]

/-- The unrestricted arithmetic path theorem, with terminal index at least three. -/
theorem path_bound_of_three_le (ell : ℕ → ℕ) (q K : ℕ) (hq : 4 ≤ q)
    (hK : 3 ≤ K) (h1 : ell 1 = 1)
    (hlo : ∀ r, 1 ≤ r → r < K → ell r + 1 ≤ ell (r + 1))
    (hsuper : ∀ r s, 1 ≤ r → 1 ≤ s → r + s ≤ K →
      ell r + ell s ≤ ell (r + s) + 1)
    (hlastq : ell K ≤ q) :
    2 * (∑ r ∈ Ico 2 (K + 1), (ell r : ℤ)) ≤
      ((K : ℤ) + 2) * (q : ℤ) - 6 := by
  have hge : ∀ r, 1 ≤ r → r ≤ K → r ≤ ell r := level_ge ell K h1 hlo
  have hKq : K ≤ q := (hge K (by omega) le_rfl).trans hlastq
  have hlaststep : ell (K - 1) + 1 ≤ ell K := by
    have h := hlo (K - 1) (by omega) (by omega)
    have he : K - 1 + 1 = K := by omega
    rwa [he] at h
  by_cases hlarge : K + 1 ≤ ell K
  · have hpair : ∀ r ∈ Ico 2 (K - 1),
        (ell r : ℤ) + (ell (K - r) : ℤ) ≤ (ell K : ℤ) + 1 := by
      intro r hr
      have hr' := Finset.mem_Ico.mp hr
      have h := hsuper r (K - r) (by omega) (by omega) (by omega)
      have he : r + (K - r) = K := by omega
      rw [he] at h
      exact_mod_cast h
    have hp := twice_interior_le_of ell K hK ((ell K : ℤ) + 1) hpair
    rw [sum_decompose (fun r => (ell r : ℤ)) K hK]
    have hprod : 0 ≤ ((K : ℤ) + 2) * ((q : ℤ) - (ell K : ℤ)) := by
      apply mul_nonneg (by positivity)
      have hle : (ell K : ℤ) ≤ (q : ℤ) := by exact_mod_cast hlastq
      linarith
    have hlargeZ : (K : ℤ) + 1 ≤ (ell K : ℤ) := by exact_mod_cast hlarge
    have hlaststepZ : (ell (K - 1) : ℤ) + 1 ≤ (ell K : ℤ) := by
      exact_mod_cast hlaststep
    nlinarith
  · have hKe : ell K = K := le_antisymm (by omega) (hge K (by omega) le_rfl)
    have hself : ∀ r, 1 ≤ r → r ≤ K → ell r = r :=
      levels_eq_self_of_final ell h1 K hlo hKe
    have hpair : ∀ r ∈ Ico 2 (K - 1),
        (ell r : ℤ) + (ell (K - r) : ℤ) ≤ (ell K : ℤ) := by
      intro r hr
      have hr' := Finset.mem_Ico.mp hr
      rw [hself r (by omega) (by omega), hself (K - r) (by omega) (by omega), hKe]
      norm_cast
      omega
    have hp := twice_interior_le_of ell K hK (ell K : ℤ) hpair
    have hprev : ell (K - 1) = K - 1 := hself (K - 1) (by omega) (by omega)
    rw [sum_decompose (fun r => (ell r : ℤ)) K hK]
    have hKeZ : (ell K : ℤ) = (K : ℤ) := by exact_mod_cast hKe
    have hprevZ : (ell (K - 1) : ℤ) = (K : ℤ) - 1 := by
      rw [hprev, Nat.cast_sub (by omega : 1 ≤ K)]
      norm_num
    have hprod : 0 ≤ (K : ℤ) * ((q : ℤ) - (K : ℤ)) := by
      apply mul_nonneg (by positivity)
      have hle : (K : ℤ) ≤ (q : ℤ) := by exact_mod_cast hKq
      linarith
    have hqZ : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    rw [hKeZ, hprevZ] at *
    nlinarith

/-- Full path bound for every nonempty terminal index. -/
theorem path_bound (ell : ℕ → ℕ) (q K : ℕ) (hq : 4 ≤ q) (hK : 1 ≤ K)
    (h1 : ell 1 = 1)
    (hlo : ∀ r, 1 ≤ r → r < K → ell r + 1 ≤ ell (r + 1))
    (hsuper : ∀ r s, 1 ≤ r → 1 ≤ s → r + s ≤ K →
      ell r + ell s ≤ ell (r + s) + 1)
    (hlastq : ell K ≤ q) :
    2 * (∑ r ∈ Ico 2 (K + 1), (ell r : ℤ)) ≤
      ((K : ℤ) + 2) * (q : ℤ) - 6 := by
  by_cases hK3 : 3 ≤ K
  · exact path_bound_of_three_le ell q K hq hK3 h1 hlo hsuper hlastq
  · have hsmall : K = 1 ∨ K = 2 := by omega
    rcases hsmall with rfl | rfl
    · have hI : Ico 2 2 = (∅ : Finset ℕ) := by rfl
      rw [hI]
      simp only [sum_empty, mul_zero]
      have hqZ : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      norm_num at *
      nlinarith
    · have hI : Ico 2 3 = ({2} : Finset ℕ) := by decide
      rw [hI, sum_singleton]
      have hge2 : 2 ≤ ell 2 := level_ge ell 2 h1 hlo 2 (by omega) le_rfl
      have hge2Z : (2 : ℤ) ≤ (ell 2 : ℤ) := by exact_mod_cast hge2
      have hq2Z : (ell 2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hlastq
      have hqZ : (4 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      norm_num at *
      nlinarith

/-- The all-depth shifted-family target, written with natural binomials. -/
def phiGeneral (q n : ℕ) : ℤ :=
  -(n.choose 3 : ℤ) - ∑ r ∈ Ico 4 q, ((n + r - 2).choose r : ℤ)

lemma phiGeneral_n_two (q : ℕ) (hq : 4 ≤ q) : phiGeneral q 2 = 4 - (q : ℤ) := by
  unfold phiGeneral
  have hchoose : ∀ r : ℕ, (2 + r - 2).choose r = 1 := by
    intro r
    rw [show 2 + r - 2 = r by omega, Nat.choose_self]
  simp_rw [hchoose]
  have hc : (Ico 4 q).card = q - 4 := by simp
  norm_num [hc, Nat.cast_sub hq]

/-- Objective produced by the concentrated level-count identity at `n=2`. -/
def pathObjective (ell : ℕ → ℕ) (q K : ℕ) : ℤ :=
  2 * (q : ℤ) - 2 + ∑ r ∈ Ico 2 (K + 1), ((q : ℤ) - 2 * (ell r : ℤ))

lemma pathObjective_eq (ell : ℕ → ℕ) (q K : ℕ) (hK : 1 ≤ K) :
    pathObjective ell q K = ((K : ℤ) + 1) * (q : ℤ) - 2 -
      2 * ∑ r ∈ Ico 2 (K + 1), (ell r : ℤ) := by
  unfold pathObjective
  rw [show (∑ r ∈ Ico 2 (K + 1), ((q : ℤ) - 2 * (ell r : ℤ))) =
      (∑ _r ∈ Ico 2 (K + 1), (q : ℤ)) -
        2 * ∑ r ∈ Ico 2 (K + 1), (ell r : ℤ) by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]]
  have hc : (Ico 2 (K + 1)).card = K - 1 := by simp
  simp [hc, Nat.cast_sub hK]
  ring

/-- The concentrated `n=2` bound in the exact level-path model. -/
theorem concentrated_n_two_of_path (ell : ℕ → ℕ) (q K : ℕ)
    (hq : 4 ≤ q) (hK : 1 ≤ K) (h1 : ell 1 = 1)
    (hlo : ∀ r, 1 ≤ r → r < K → ell r + 1 ≤ ell (r + 1))
    (hsuper : ∀ r s, 1 ≤ r → 1 ≤ s → r + s ≤ K →
      ell r + ell s ≤ ell (r + s) + 1)
    (hlastq : ell K ≤ q) : phiGeneral q 2 ≤ pathObjective ell q K := by
  rw [phiGeneral_n_two q hq, pathObjective_eq ell q K hK]
  have h := path_bound ell q K hq hK h1 hlo hsuper hlastq
  nlinarith

#print axioms path_bound
#print axioms path_bound_of_three_le
#print axioms phiGeneral_n_two
#print axioms pathObjective_eq
#print axioms concentrated_n_two_of_path

end N2PathTheorem
