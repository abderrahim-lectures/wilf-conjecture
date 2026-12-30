import Mathlib

namespace NumericalSemigroup.Paper18FamilyInjectivity

lemma quotient_ne_one (T R m x z : ℤ)
    (hT : 3 ≤ T) (hR : R = 6 * T + 3) (hm : m = 6 * T ^ 2 - 5 * T - 2)
    (hxlo : -T ≤ x) (hxhi : x ≤ T) (hzlo : -T ≤ z) (hzhi : z ≤ T)
    (heq : R * x - 2 * z = m) : False := by
  subst R
  subst m
  have hRpos : (0 : ℤ) < 6 * T + 3 := by nlinarith
  have hmpos : (0 : ℤ) < 6 * T ^ 2 - 5 * T - 2 := by nlinarith
  have hxpos : 0 < x := by
    by_contra hx
    have hxle : x ≤ 0 := by omega
    have hRx : (6 * T + 3) * x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hRpos) hxle
    nlinarith
  have hxge : 1 ≤ x := by omega
  have hxlt : x < T := by
    by_contra hx
    have hxT : T ≤ x := by omega
    have hmul := mul_le_mul_of_nonneg_left hxT (le_of_lt hRpos)
    nlinarith
  have hxleTm1 : x ≤ T - 1 := by omega
  have hmul2 := mul_le_mul_of_nonneg_left hxleTm1 (le_of_lt hRpos)
  have hzupper : 2 * z ≤ 2 * T - 1 := by
    nlinarith
  have hzle : z ≤ T - 1 := by omega
  by_cases hxsmall : x ≤ T - 2
  · have hmul3 := mul_le_mul_of_nonneg_left hxsmall (le_of_lt hRpos)
    nlinarith
  · have hxeq : x = T - 1 := by omega
    rw [hxeq] at heq
    ring_nf at heq
    omega

end NumericalSemigroup.Paper18FamilyInjectivity

namespace NumericalSemigroup.Paper18FamilyInjectivity

lemma family_injective_int (T R m y t b t' b' : ℤ)
    (hT : 3 ≤ T) (hR : R = 6 * T + 3) (hm : m = 6 * T ^ 2 - 5 * T - 2)
    (hy : y ≡ -R [ZMOD m])
    (ht0 : 0 ≤ t) (hb0 : 0 ≤ b) (hbt : b ≤ t) (htT : t ≤ T)
    (ht0' : 0 ≤ t') (hb0' : 0 ≤ b') (hbt' : b' ≤ t') (htT' : t' ≤ T)
    (hmod : t * y + 2 * b ≡ t' * y + 2 * b' [ZMOD m]) :
    t = t' ∧ b = b' := by
  let x := t - t'
  let z := b - b'
  have hxlo : -T ≤ x := by dsimp [x]; omega
  have hxhi : x ≤ T := by dsimp [x]; omega
  have hzlo : -T ≤ z := by dsimp [z]; omega
  have hzhi : z ≤ T := by dsimp [z]; omega
  have hsum := (Int.ModEq.mul_left t hy).add (Int.ModEq.refl (2 * b))
  have hsum' := (Int.ModEq.mul_left t' hy).add (Int.ModEq.refl (2 * b'))
  have hcong : t * (-R) + 2 * b ≡ t' * (-R) + 2 * b' [ZMOD m] :=
    (hsum.symm.trans hmod).trans hsum'
  rcases Int.ModEq.dvd hcong with ⟨l, hl⟩
  have hEq : R * x - 2 * z = m * l := by
    dsimp [x, z]
    linear_combination hl
  have hRpos : 0 < R := by rw [hR]; nlinarith
  have hmpos : 0 < m := by rw [hm]; nlinarith
  have habsx : |x| ≤ T := abs_le.mpr ⟨hxlo, hxhi⟩
  have habsz : |z| ≤ T := abs_le.mpr ⟨hzlo, hzhi⟩
  have hRx : |R * x| ≤ R * T := by
    simpa [abs_mul, abs_of_pos hRpos] using
      (mul_le_mul_of_nonneg_left habsx (le_of_lt hRpos))
  have h2z : |2 * z| ≤ 2 * T := by
    calc
      |2 * z| = 2 * |z| := by rw [abs_mul]; norm_num
      _ ≤ 2 * T := mul_le_mul_of_nonneg_left habsz (by norm_num)
  have hEle : |R * x - 2 * z| ≤ R * T + 2 * T :=
    (abs_sub _ _).trans (add_le_add hRx h2z)
  have hEbound : R * T + 2 * T < 2 * m := by
    rw [hR, hm]
    nlinarith
  have hElt : |R * x - 2 * z| < 2 * m := hEle.trans_lt hEbound
  have hbounds := abs_lt.mp hElt
  rw [hEq] at hbounds
  have hll : -2 < l := by
    by_contra hnot
    have hl' : l ≤ -2 := by omega
    have hmul := mul_le_mul_of_nonneg_left hl' (le_of_lt hmpos)
    nlinarith [hbounds.1]
  have hlu : l < 2 := by
    by_contra hnot
    have hl' : 2 ≤ l := by omega
    have hmul := mul_le_mul_of_nonneg_left hl' (le_of_lt hmpos)
    nlinarith [hbounds.2]
  have hlcases : l = -1 ∨ l = 0 ∨ l = 1 := by omega
  rcases hlcases with hlneg | hlzero | hlone
  · have heqneg : R * (-x) - 2 * (-z) = m := by
      have hE : R * x - 2 * z = -m := by rw [hEq, hlneg]; ring
      linear_combination -hE
    exact (quotient_ne_one T R m (-x) (-z) hT hR hm
      (by omega) (by omega) (by omega) (by omega) heqneg).elim
  · have hRxe : R * x = 2 * z := by
      have hzero : R * x - 2 * z = 0 := by rw [hEq, hlzero]; ring
      nlinarith
    have hx0 : x = 0 := by
      by_contra hx
      have hRT : 2 * T < R := by rw [hR]; nlinarith
      rcases lt_or_gt_of_ne hx with hxn | hxp
      · have hxle : x ≤ -1 := by omega
        have hmul := mul_le_mul_of_nonneg_left hxle (le_of_lt hRpos)
        nlinarith
      · have hxge : 1 ≤ x := by omega
        have hmul := mul_le_mul_of_nonneg_left hxge (le_of_lt hRpos)
        nlinarith
    have hz0 : z = 0 := by
      rw [hx0] at hRxe
      simp at hRxe
      omega
    constructor <;> dsimp [x, z] at * <;> omega
  · have heqone : R * x - 2 * z = m := by rw [hEq, hlone]; ring
    exact (quotient_ne_one T R m x z hT hR hm hxlo hxhi hzlo hzhi heqone).elim

end NumericalSemigroup.Paper18FamilyInjectivity

namespace NumericalSemigroup.Paper18FamilyInjectivity

/-- **Lemma `lem:familyinject`**, with the paper's natural-number parameters. -/
lemma family_injective_nat (T m ρ y t b t' b' : ℕ)
    (hT : 3 ≤ T) (hm : m = (T - 1) * (6 * T) + (T - 2))
    (hρ : ρ = 6 * T + 1) (hydef : y = m + (m - ρ) - 2)
    (ht : t ≤ T) (hb : b ≤ t) (ht' : t' ≤ T) (hb' : b' ≤ t')
    (hmod : t * y + 2 * b ≡ t' * y + 2 * b' [MOD m]) :
    t = t' ∧ b = b' := by
  have hmZ : (m : ℤ) = 6 * (T : ℤ) ^ 2 - 5 * (T : ℤ) - 2 := by
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ T),
      Nat.cast_sub (by omega : 2 ≤ T)]
    push_cast
    ring
  have hρZ : (ρ : ℤ) = 6 * (T : ℤ) + 1 := by
    rw [hρ]
    push_cast
    ring
  have hρmZ : (ρ : ℤ) ≤ (m : ℤ) := by
    rw [hρZ, hmZ]
    have hTZ : (3 : ℤ) ≤ (T : ℤ) := by exact_mod_cast hT
    nlinarith
  have hρm : ρ ≤ m := by exact_mod_cast hρmZ
  have hm2Z : (2 : ℤ) ≤ (m : ℤ) := by
    rw [hmZ]
    have hTZ : (3 : ℤ) ≤ (T : ℤ) := by exact_mod_cast hT
    nlinarith
  have hm2 : 2 ≤ m := by exact_mod_cast hm2Z
  have hsub2 : 2 ≤ m + (m - ρ) := by omega
  have hyZ : (y : ℤ) = 2 * (m : ℤ) - (6 * (T : ℤ) + 3) := by
    rw [hydef, Nat.cast_sub hsub2, Nat.cast_add, Nat.cast_sub hρm, hρZ]
    push_cast
    ring
  have hy : (y : ℤ) ≡ -(6 * (T : ℤ) + 3) [ZMOD (m : ℤ)] := by
    rw [hyZ]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-2, ?_⟩
    ring
  have hmodZ : ((t * y + 2 * b : ℕ) : ℤ) ≡
      ((t' * y + 2 * b' : ℕ) : ℤ) [ZMOD (m : ℤ)] := by
    exact_mod_cast hmod
  push_cast at hmodZ
  have hres := family_injective_int (T : ℤ) (6 * (T : ℤ) + 3) (m : ℤ) (y : ℤ)
    (t : ℤ) (b : ℤ) (t' : ℤ) (b' : ℤ) (by exact_mod_cast hT) rfl hmZ hy
    (by positivity) (by positivity) (by exact_mod_cast hb) (by exact_mod_cast ht)
    (by positivity) (by positivity) (by exact_mod_cast hb') (by exact_mod_cast ht')
    (by simpa using hmodZ)
  exact ⟨by exact_mod_cast hres.1, by exact_mod_cast hres.2⟩

end NumericalSemigroup.Paper18FamilyInjectivity

#print axioms NumericalSemigroup.Paper18FamilyInjectivity.quotient_ne_one
#print axioms NumericalSemigroup.Paper18FamilyInjectivity.family_injective_int
#print axioms NumericalSemigroup.Paper18FamilyInjectivity.family_injective_nat
