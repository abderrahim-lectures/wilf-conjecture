import NumericalSemigroup.Paper15Core
import NumericalSemigroup.ConcentratedAudit

/-!
# Paper 15, Section 11: formal signature families

The parameter `t` below is the paper's integer parameter.  The closed forms
are chosen over `ℕ`; the lemmas relating them to the paper's rational formulas
are proved over `ℚ`.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-! ## The depth-five family -/

def A5 (t : ℕ) : ℕ := 600 * t
def B5 (t : ℕ) : ℕ := 90000 * t ^ 2
def C5 (t : ℕ) : ℕ := 36000000 * t ^ 3
def D5 (t : ℕ) : ℕ := 2160000 * t ^ 3 * (2500 * t - 1)
def H5 (t : ℕ) : ℕ :=
  5400000000 * t ^ 4 + 33840000 * t ^ 3 + 90000 * t ^ 2 + 600 * t + 1
def L5 (t : ℕ) : ℕ :=
  5400000000 * t ^ 4 + 69840000 * t ^ 3 + 270000 * t ^ 2 + 2400 * t + 5
def E5 (t : ℕ) : ℕ :=
  648000000000 * t ^ 5 + 4600800000 * t ^ 4 + 12528000 * t ^ 3 +
    252000 * t ^ 2 + 480 * t

/-- The paper's `σ₅(t)`, with `p₁=A+1`, all other left `pᵢ=0`,
`p₅=0`, and `(α₁,…,α₅)=(A,B,C,D,E)`. -/
def sigma5 (t : ℕ) : Sig where
  q := 5
  a := fun i => if i = 1 then A5 t else if i = 2 then B5 t else
    if i = 3 then C5 t else if i = 4 then D5 t else 0
  p := fun _ => 0
  aq := E5 t
  pq := 0
  m := H5 t + E5 t
  e := A5 t + 1

lemma D5_cast (t : ℕ) (ht : 1 ≤ t) :
    (D5 t : ℤ) = 2160000 * (t : ℤ) ^ 3 * (2500 * (t : ℤ) - 1) := by
  unfold D5
  have h : 1 ≤ 2500 * t := by nlinarith
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h]
  push_cast
  norm_num

lemma H5_eq (t : ℕ) (ht : 1 ≤ t) :
    H5 t = 1 + A5 t + B5 t + C5 t + D5 t := by
  have hD := D5_cast t ht
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [hD]
  unfold H5 A5 B5 C5
  push_cast
  ring

lemma L5_eq (t : ℕ) (ht : 1 ≤ t) :
    L5 t = 5 + 4 * A5 t + 3 * B5 t + 2 * C5 t + D5 t := by
  have hD := D5_cast t ht
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [hD]
  unfold L5 A5 B5 C5
  push_cast
  ring

/-- The defining formula for `E` in Proposition `prop:formalq5`. -/
lemma E5_formula (t : ℕ) (ht : 1 ≤ t) :
    (E5 t : ℚ) =
      (((A5 t + 1 : ℕ) : ℚ) * (L5 t : ℚ) - 5 * (H5 t : ℚ)) / 5 +
        (A5 t : ℚ) ^ 4 / 240 := by
  have hH := congrArg (fun n : ℕ => (n : ℚ)) (H5_eq t ht)
  have hL := congrArg (fun n : ℕ => (n : ℚ)) (L5_eq t ht)
  have hD := D5_cast t ht
  have hDQ : (D5 t : ℚ) = 2160000 * (t : ℚ) ^ 3 * (2500 * (t : ℚ) - 1) := by
    exact_mod_cast hD
  push_cast at hH hL
  rw [hH, hL, hDQ]
  unfold E5 A5 B5 C5
  push_cast
  ring

lemma sigma5_n (t : ℕ) : (sigma5 t).n = A5 t + 1 := by
  norm_num [Sig.n, sigma5, Finset.sum_Icc_succ_top]

lemma sigma5_D0 (t : ℕ) : (sigma5 t).D0 = B5 t + C5 t + D5 t := by
  norm_num [Sig.D0, sigma5, Finset.sum_Icc_succ_top]

lemma sigma5_H (t : ℕ) (ht : 1 ≤ t) : (sigma5 t).H = H5 t := by
  rw [Sig.H, sigma5_n, sigma5_D0, H5_eq t ht]
  unfold A5
  omega

lemma sigma5_delta (t : ℕ) :
    (sigma5 t).delta = 3 * A5 t + 2 * B5 t + C5 t := by
  norm_num [Sig.delta, sigma5, Finset.sum_Icc_succ_top]

lemma sigma5_Lsum (t : ℕ) (ht : 1 ≤ t) : (sigma5 t).Lsum = L5 t := by
  rw [L5_eq t ht]
  norm_num [Sig.Lsum, sigma5, Finset.sum_Icc_succ_top]
  omega

lemma sigma5_pPredT (t : ℕ) : (sigma5 t).pPredT = E5 t := by
  simp [Sig.pPredT, sigma5]

lemma sigma5_nT (t : ℕ) : (sigma5 t).nT = A5 t + 1 := by
  rw [Sig.nT, sigma5_n]
  simp [sigma5]

/-- The formal Wilf number `W = W₀+p_q(|L|-q)`. -/
def Sig.W (s : Sig) (rho : ℕ) : ℤ :=
  s.W0 rho + (s.pq : ℤ) * ((s.Lsum : ℤ) - (s.q : ℤ))

/-- The formal truncation Wilf number `W(T)=W₀(T)+p_{q-1}(T)δ`. -/
def Sig.WT (s : Sig) (rho : ℕ) : ℤ :=
  s.W0T rho + (s.pPredT : ℤ) * (s.delta : ℤ)

lemma sigma5_W0 (t : ℕ) (ht : 1 ≤ t) :
    (sigma5 t).W0 0 = -2700000000 * (t : ℤ) ^ 4 := by
  have hD := D5_cast t ht
  rw [Sig.W0]
  simp only [Nat.cast_zero, zero_sub]
  rw [Sig.A0, Paper9.A0, sigma5_n, sigma5_D0, sigma5_delta]
  simp only [sigma5, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_mul,
    Nat.cast_ofNat]
  rw [hD]
  unfold A5 B5 C5 E5
  push_cast
  ring

lemma sigma5_W0_A (t : ℕ) (ht : 1 ≤ t) :
    ((sigma5 t).W0 0 : ℚ) = -((A5 t : ℚ) ^ 4) / 48 := by
  rw [sigma5_W0 t ht]
  unfold A5
  push_cast
  ring

lemma prop_formalq5W (t : ℕ) (ht : 1 ≤ t) :
    (sigma5 t).W0 0 = -2700000000 * (t : ℤ) ^ 4 ∧
    (sigma5 t).W 0 = -2700000000 * (t : ℤ) ^ 4 ∧
    (sigma5 t).W 0 < 0 := by
  have h0 := sigma5_W0 t ht
  have htZ : 0 < (t : ℤ) := by exact_mod_cast (show 0 < t by omega)
  have hpow : 0 < (t : ℤ) ^ 4 := by positivity
  refine ⟨h0, ?_, ?_⟩
  · rw [Sig.W, h0]
    simp [sigma5]
  · rw [Sig.W, h0]
    simp [sigma5]
    positivity


lemma sigma5_W0T (t : ℕ) (ht : 1 ≤ t) :
    (sigma5 t).W0T 0 =
      1800 * (t : ℤ) * (4800 * (t : ℤ) ^ 2 + 500 * (t : ℤ) + 1) := by
  have hD := D5_cast t ht
  rw [Sig.W0T, Sig.B, Sig.B0, Paper9.B0, sigma5_n, sigma5_D0, sigma5_delta,
    sigma5_pPredT]
  simp only [sigma5, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_mul,
    Nat.cast_ofNat, sub_zero, zero_mul]
  rw [hD]
  unfold A5 B5 C5 E5
  push_cast
  ring

lemma prop_formalq5T (t : ℕ) (ht : 1 ≤ t) :
    (sigma5 t).W0T 0 =
      1800 * (t : ℤ) * (4800 * (t : ℤ) ^ 2 + 500 * (t : ℤ) + 1) ∧
    0 < (sigma5 t).W0T 0 ∧ 0 < (sigma5 t).WT 0 := by
  have hT := sigma5_W0T t ht
  have htZ : 1 ≤ (t : ℤ) := by exact_mod_cast ht
  have hTpos : 0 < (sigma5 t).W0T 0 := by
    rw [hT]
    positivity
  refine ⟨hT, hTpos, ?_⟩
  rw [Sig.WT, hT, sigma5_pPredT, sigma5_delta]
  have hE : 0 < (E5 t : ℤ) := by
    unfold E5
    have ht0 : 0 < t := by omega
    push_cast
    positivity
  have hδ : 0 < ((3 * A5 t + 2 * B5 t + C5 t : ℕ) : ℤ) := by
    have hA : 0 < A5 t := by unfold A5; omega
    positivity
  push_cast
  positivity

/-! ## The depth-six family -/

def A6 (t : ℕ) : ℕ := 3600 * t
def B6 (t : ℕ) : ℕ := 3240000 * t ^ 2
def C6 (t : ℕ) : ℕ := 129600 * t ^ 2 * (60000 * t - 1)
def D6 (t : ℕ) : ℕ := 466560000 * t ^ 3 * (13500 * t - 1)
def F6 (t : ℕ) : ℕ := 1679616000000 * t ^ 4 * (2400 * t - 1)
def H6 (t : ℕ) : ℕ :=
  4031078400000000 * t ^ 5 + 4618944000000 * t ^ 4 + 7309440000 * t ^ 3 +
    3110400 * t ^ 2 + 3600 * t + 1
def L6 (t : ℕ) : ℕ :=
  4031078400000000 * t ^ 5 + 10917504000000 * t ^ 4 + 22394880000 * t ^ 3 +
    12571200 * t ^ 2 + 18000 * t + 6
def E6 (t : ℕ) : ℕ :=
  2418647040000000000 * t ^ 6 + 3191270400000000 * t ^ 5 +
    11337408000000 * t ^ 4 + 3965760000 * t ^ 3 + 9784800 * t ^ 2 + 3000 * t

/-- The paper's `σ₆(t)`. -/
def sigma6 (t : ℕ) : Sig where
  q := 6
  a := fun i => if i = 1 then A6 t else if i = 2 then B6 t else
    if i = 3 then C6 t else if i = 4 then D6 t else if i = 5 then F6 t else 0
  p := fun _ => 0
  aq := E6 t
  pq := 0
  m := H6 t + E6 t
  e := A6 t + 1

lemma C6_cast (t : ℕ) (ht : 1 ≤ t) :
    (C6 t : ℤ) = 129600 * (t : ℤ) ^ 2 * (60000 * (t : ℤ) - 1) := by
  unfold C6
  have h : 1 ≤ 60000 * t := by nlinarith
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h]
  push_cast
  norm_num

lemma D6_cast (t : ℕ) (ht : 1 ≤ t) :
    (D6 t : ℤ) = 466560000 * (t : ℤ) ^ 3 * (13500 * (t : ℤ) - 1) := by
  unfold D6
  have h : 1 ≤ 13500 * t := by nlinarith
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h]
  push_cast
  norm_num

lemma F6_cast (t : ℕ) (ht : 1 ≤ t) :
    (F6 t : ℤ) = 1679616000000 * (t : ℤ) ^ 4 * (2400 * (t : ℤ) - 1) := by
  unfold F6
  have h : 1 ≤ 2400 * t := by nlinarith
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h]
  push_cast
  norm_num

lemma H6_eq (t : ℕ) (ht : 1 ≤ t) :
    H6 t = 1 + A6 t + B6 t + C6 t + D6 t + F6 t := by
  have hC := C6_cast t ht
  have hD := D6_cast t ht
  have hF := F6_cast t ht
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [hC, hD, hF]
  unfold H6 A6 B6
  push_cast
  ring

lemma L6_eq (t : ℕ) (ht : 1 ≤ t) :
    L6 t = 6 + 5 * A6 t + 4 * B6 t + 3 * C6 t + 2 * D6 t + F6 t := by
  have hC := C6_cast t ht
  have hD := D6_cast t ht
  have hF := F6_cast t ht
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [hC, hD, hF]
  unfold L6 A6 B6
  push_cast
  ring

lemma E6_formula (t : ℕ) (ht : 1 ≤ t) :
    (E6 t : ℚ) =
      (((A6 t + 1 : ℕ) : ℚ) * (L6 t : ℚ) - 6 * (H6 t : ℚ)) / 6 +
        (A6 t : ℚ) ^ 4 / 240 := by
  have hH := congrArg (fun n : ℕ => (n : ℚ)) (H6_eq t ht)
  have hL := congrArg (fun n : ℕ => (n : ℚ)) (L6_eq t ht)
  have hC : (C6 t : ℚ) = 129600 * (t : ℚ) ^ 2 * (60000 * (t : ℚ) - 1) := by
    exact_mod_cast C6_cast t ht
  have hD : (D6 t : ℚ) = 466560000 * (t : ℚ) ^ 3 * (13500 * (t : ℚ) - 1) := by
    exact_mod_cast D6_cast t ht
  have hF : (F6 t : ℚ) = 1679616000000 * (t : ℚ) ^ 4 * (2400 * (t : ℚ) - 1) := by
    exact_mod_cast F6_cast t ht
  push_cast at hH hL
  rw [hH, hL, hC, hD, hF]
  unfold E6 A6 B6
  push_cast
  ring

lemma sigma6_n (t : ℕ) : (sigma6 t).n = A6 t + 1 := by
  norm_num [Sig.n, sigma6, Finset.sum_Icc_succ_top]

lemma sigma6_D0 (t : ℕ) : (sigma6 t).D0 = B6 t + C6 t + D6 t + F6 t := by
  norm_num [Sig.D0, sigma6, Finset.sum_Icc_succ_top]

lemma sigma6_H (t : ℕ) (ht : 1 ≤ t) : (sigma6 t).H = H6 t := by
  rw [Sig.H, sigma6_n, sigma6_D0, H6_eq t ht]
  unfold A6
  omega

lemma sigma6_delta (t : ℕ) :
    (sigma6 t).delta = 4 * A6 t + 3 * B6 t + 2 * C6 t + D6 t := by
  norm_num [Sig.delta, sigma6, Finset.sum_Icc_succ_top]

lemma sigma6_Lsum (t : ℕ) (ht : 1 ≤ t) : (sigma6 t).Lsum = L6 t := by
  rw [L6_eq t ht]
  norm_num [Sig.Lsum, sigma6, Finset.sum_Icc_succ_top]
  omega

lemma sigma6_pPredT (t : ℕ) : (sigma6 t).pPredT = E6 t := by
  simp [Sig.pPredT, sigma6]

lemma sigma6_nT (t : ℕ) : (sigma6 t).nT = A6 t + 1 := by
  rw [Sig.nT, sigma6_n]
  simp [sigma6]

lemma sigma6_W0 (t : ℕ) (ht : 1 ≤ t) :
    (sigma6 t).W0 0 = -4199040000000 * (t : ℤ) ^ 4 := by
  have hC := C6_cast t ht
  have hD := D6_cast t ht
  have hF := F6_cast t ht
  rw [Sig.W0]
  simp only [Nat.cast_zero, zero_sub]
  rw [Sig.A0, Paper9.A0, sigma6_n, sigma6_D0, sigma6_delta]
  simp only [sigma6, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  rw [hC, hD, hF]
  unfold A6 B6 E6
  push_cast
  ring

lemma prop_formalq6W (t : ℕ) (ht : 1 ≤ t) :
    (sigma6 t).W0 0 = -4199040000000 * (t : ℤ) ^ 4 ∧
    (sigma6 t).W 0 = -4199040000000 * (t : ℤ) ^ 4 ∧
    (sigma6 t).W 0 < 0 := by
  have h0 := sigma6_W0 t ht
  have htZ : 0 < (t : ℤ) := by exact_mod_cast (show 0 < t by omega)
  have hpow : 0 < (t : ℤ) ^ 4 := by positivity
  refine ⟨h0, ?_, ?_⟩
  · rw [Sig.W, h0]
    simp [sigma6]
  · rw [Sig.W, h0]
    simp [sigma6]
    positivity

lemma sigma6_W0T (t : ℕ) (ht : 1 ≤ t) :
    (sigma6 t).W0T 0 = 14400 * (t : ℤ) *
      (174960000000 * (t : ℤ) ^ 4 + 2604960000 * (t : ℤ) ^ 3 +
        874800 * (t : ℤ) ^ 2 + 3177 * (t : ℤ) + 1) := by
  have hC := C6_cast t ht
  have hD := D6_cast t ht
  have hF := F6_cast t ht
  rw [Sig.W0T, Sig.B, Sig.B0, Paper9.B0, sigma6_n, sigma6_D0, sigma6_delta,
    sigma6_pPredT]
  simp only [sigma6, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
    sub_zero, zero_mul]
  rw [hC, hD, hF]
  unfold A6 B6 E6
  push_cast
  ring

lemma prop_formalq6T (t : ℕ) (ht : 1 ≤ t) :
    0 < (sigma6 t).W0T 0 := by
  rw [sigma6_W0T t ht]
  have htZ : 1 ≤ (t : ℤ) := by exact_mod_cast ht
  positivity


/-! ## Basic formal-signature arithmetic and the verification interface -/

lemma sigma5_m_ge (t : ℕ) (ht : 1 ≤ t) : 20 ≤ (sigma5 t).m := by
  dsimp [sigma5, H5, E5]
  omega

lemma sigma5_embedding_bound (t : ℕ) (ht : 1 ≤ t) :
    3 * (sigma5 t).e < (sigma5 t).m := by
  dsimp [sigma5, H5, E5, A5]
  nlinarith [Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4), Nat.zero_le (t ^ 5),
    Nat.mul_le_mul_left 342000 (show 1 ≤ t ^ 2 by nlinarith)]

lemma sigma6_m_ge (t : ℕ) (ht : 1 ≤ t) : 20 ≤ (sigma6 t).m := by
  dsimp [sigma6, H6, E6]
  omega

lemma sigma6_embedding_bound (t : ℕ) (ht : 1 ≤ t) :
    3 * (sigma6 t).e < (sigma6 t).m := by
  dsimp [sigma6, H6, E6, A6]
  nlinarith [Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4), Nat.zero_le (t ^ 5),
    Nat.zero_le (t ^ 6), Nat.mul_le_mul_left 12895200 (show 1 ≤ t ^ 2 by nlinarith)]

/-- The exact integer length of an interval intersection in the sharpened
capacity for a level-one concentrated profile. -/
def concWindowCard (q m rho A j r : ℕ) : ℕ :=
  let lo : ℤ := max (((j : ℤ) - (r : ℤ)) * (m : ℤ) - (rho : ℤ)) (r : ℤ)
  let hi : ℤ := min ((((j : ℤ) + 1 - (r : ℤ)) * (m : ℤ) - (rho : ℤ)))
    ((r : ℤ) * ((m - 1 - rho : ℕ) : ℤ) + 1)
  (Finset.Ico lo hi).card

/-- Sharpened capacity of Proposition `prop:sharpcap`, specialized to a
profile whose only active primitive level is one.  Its type at length `r`
is the multiset of `r` ones, so `c₁=r`, `s=r`, and
`C(λ)=C(A+r-1,r)`. -/
def concSharpCap (q m rho A j : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 2 q, min (Nat.choose (A + r - 1) r)
    (concWindowCard q m rho A j r)

/-- The sharpened-capacity assertions for an abstract signature whose only
active primitive level is one. -/
def ConcSharpCapacityCheck (s : Sig) (rho : ℕ) : Prop :=
  (∀ j, 2 ≤ j → j ≤ s.q - 1 →
    s.a j - s.p j ≤ concSharpCap s.q s.m rho (s.a 1) j) ∧
  s.aq ≤ concSharpCap s.q s.m rho (s.a 1) s.q


end
end Paper15
end NumericalSemigroup
