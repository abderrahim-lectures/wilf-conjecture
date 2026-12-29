import NumericalSemigroup.Paper16M2AperyMobius
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Hilbert and Möbius series of a numerical semigroup -/

namespace NumericalSemigroup.NS

open Finset IncidenceAlgebra
open scoped PowerSeries
attribute [local instance] Classical.propDecidable

/-- The Hilbert series with rational coefficients. -/
noncomputable def hilbertSeries (S : NS) : ℚ⟦X⟧ := by
  classical
  exact PowerSeries.mk fun n => if n ∈ S then 1 else 0

/-- The Apéry polynomial, regarded as a formal power series. -/
noncomputable def aperySeries (S : NS) : ℚ⟦X⟧ := by
  classical
  exact PowerSeries.mk fun n => if n ∈ S.apery then 1 else 0

/-- The semigroup Möbius series. -/
noncomputable def moebiusSeries (S : NS) : ℚ⟦X⟧ := by
  classical
  exact PowerSeries.mk fun n => (muS S n : ℚ)

@[simp] lemma coeff_hilbertSeries (S : NS) (n : ℕ) :
    PowerSeries.coeff n (hilbertSeries S) = if n ∈ S then 1 else 0 := by
  classical
  simp [hilbertSeries]

@[simp] lemma coeff_aperySeries (S : NS) (n : ℕ) :
    PowerSeries.coeff n (aperySeries S) = if n ∈ S.apery then 1 else 0 := by
  classical
  simp [aperySeries]

@[simp] lemma coeff_moebiusSeries (S : NS) (n : ℕ) :
    PowerSeries.coeff n (moebiusSeries S) = (muS S n : ℚ) := by
  classical
  simp [moebiusSeries]

@[simp] lemma constantCoeff_hilbertSeries (S : NS) :
    PowerSeries.constantCoeff (hilbertSeries S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hilbertSeries]
  simp
  exact S.zero_mem

@[simp] lemma constantCoeff_aperySeries (S : NS) :
    PowerSeries.constantCoeff (aperySeries S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_aperySeries]
  simp [(S.mem_apery).2 S.isApery_zero]

/-- The Apéry decomposition, in the coefficientwise form
`H_S(z) (1-z^m) = A_S(z)`. -/
theorem hilbertSeries_mul_one_sub_X_pow (S : NS) :
    hilbertSeries S * (1 - PowerSeries.X ^ S.mult) = aperySeries S := by
  classical
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  by_cases hnm : S.mult ≤ n
  · rw [if_pos hnm]
    have hforward : n - S.mult ∈ S → n ∈ S := by
      intro hsub
      change n ∈ S.carrier
      simpa only [Nat.sub_add_cancel hnm] using S.add_mem hsub S.mult_mem
    by_cases hn : n ∈ S
    · by_cases hsub : n - S.mult ∈ S
      · simp [S.mem_apery, IsApery, hn, hsub, hnm]
      · simp [S.mem_apery, IsApery, hn, hsub, hnm]
    · by_cases hsub : n - S.mult ∈ S
      · exact False.elim (hn (hforward hsub))
      · simp [S.mem_apery, IsApery, hn, hsub, hnm]
  · rw [if_neg hnm]
    have hnlt : n < S.mult := Nat.lt_of_not_ge hnm
    by_cases hn : n ∈ S <;>
      simp [S.mem_apery, IsApery, hn, hnm, hnlt]


/-- Möbius inversion for the semigroup order, expressed as a product of
formal power series. -/
theorem moebiusSeries_mul_hilbertSeries (S : NS) :
    moebiusSeries S * hilbertSeries S = 1 := by
  classical
  ext n
  rw [PowerSeries.coeff_mul]
  by_cases hn : n ∈ S
  swap
  · have hn0 : n ≠ 0 := by
      intro h
      subst n
      exact hn S.zero_mem
    rw [PowerSeries.coeff_one, if_neg hn0]
    apply sum_eq_zero
    intro p hp
    have hpSum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases ha : p.1 ∈ S
    · by_cases hb : p.2 ∈ S
      · have hmem : p.1 + p.2 ∈ S := S.add_mem ha hb
        rw [hpSum] at hmem
        exact False.elim (hn hmem)
      · rw [coeff_hilbertSeries, if_neg hb, mul_zero]
    · rw [coeff_moebiusSeries, muS_of_not_mem ha, Int.cast_zero, zero_mul]
  · let en : Elem S := ⟨n, hn⟩
    let diag : Elem S ↪ (ℕ × ℕ) :=
      ⟨fun z => (z.1, n - z.1), by
        intro a b hab
        apply Subtype.ext
        exact congrArg Prod.fst hab⟩
    have hdiagmem (z : Elem S) (hz : z ∈ Icc (0 : Elem S) en) :
        diag z ∈ Finset.HasAntidiagonal.antidiagonal n := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      have hzle : z.1 ≤ n := Elem.nat_le_of_le (mem_Icc.1 hz).2
      change z.1 + (n - z.1) = n
      omega
    have ht : (Icc (0 : Elem S) en).map diag ⊆
        Finset.HasAntidiagonal.antidiagonal n := by
      intro p hp
      rw [mem_map] at hp
      obtain ⟨z, hz, rfl⟩ := hp
      exact hdiagmem z hz
    have hsum :
        ∑ p ∈ (Icc (0 : Elem S) en).map diag,
            PowerSeries.coeff p.1 (moebiusSeries S) *
              PowerSeries.coeff p.2 (hilbertSeries S) =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            PowerSeries.coeff p.1 (moebiusSeries S) *
              PowerSeries.coeff p.2 (hilbertSeries S) := by
      apply sum_subset ht
      intro p hp hpt
      have hpSum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases ha : p.1 ∈ S
      · by_cases hb : p.2 ∈ S
        · exfalso
          apply hpt
          let z : Elem S := ⟨p.1, ha⟩
          have hz : z ∈ Icc (0 : Elem S) en := by
            rw [mem_Icc]
            exact ⟨sLe_zero ha, ⟨p.2, hb, hpSum⟩⟩
          rw [mem_map]
          refine ⟨z, hz, ?_⟩
          apply Prod.ext
          · rfl
          · change n - p.1 = p.2
            omega
        · rw [coeff_hilbertSeries, if_neg hb, mul_zero]
      · rw [coeff_moebiusSeries, muS_of_not_mem ha, Int.cast_zero, zero_mul]
    have hzero : (0 : Elem S) = en ↔ n = 0 := by
      constructor
      · intro h
        have hval := congrArg Subtype.val h
        exact hval.symm
      · intro h
        apply Subtype.ext
        exact h.symm
    have hrecZ := sum_Icc_mu_right (𝕜 := ℤ) (0 : Elem S) en
    simp only [hzero] at hrecZ
    have hrecQ : ∑ z ∈ Icc (0 : Elem S) en, (mu ℤ 0 z : ℚ) =
        if n = 0 then 1 else 0 := by
      exact_mod_cast hrecZ
    calc
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (moebiusSeries S) *
            PowerSeries.coeff p.2 (hilbertSeries S) =
          ∑ p ∈ (Icc (0 : Elem S) en).map diag,
            PowerSeries.coeff p.1 (moebiusSeries S) *
              PowerSeries.coeff p.2 (hilbertSeries S) := hsum.symm
      _ = ∑ z ∈ Icc (0 : Elem S) en, (mu ℤ 0 z : ℚ) := by
        rw [sum_map]
        apply sum_congr rfl
        intro z hz
        have hdiff : n - z.1 ∈ S := (sLe_iff.mp (mem_Icc.1 hz).2).2
        rw [coeff_moebiusSeries, coeff_hilbertSeries]
        change (muS S z.1 : ℚ) * (if n - z.1 ∈ S then 1 else 0) =
          (mu ℤ 0 z : ℚ)
        rw [muS_of_mem z.2, if_pos hdiff, mul_one]
        congr 2
      _ = if n = 0 then 1 else 0 := hrecQ
      _ = PowerSeries.coeff n 1 := by rw [PowerSeries.coeff_one]

/-- **Paper 16, Theorem `thm:hilbert`: reciprocal of the Hilbert series.** -/
theorem moebiusSeries_eq_inv_hilbertSeries (S : NS) :
    moebiusSeries S = (hilbertSeries S)⁻¹ :=
  (PowerSeries.eq_inv_iff_mul_eq_one
    (by simp : PowerSeries.constantCoeff (hilbertSeries S) ≠ 0)).2
      (moebiusSeries_mul_hilbertSeries S)

/-- **Paper 16, Theorem `thm:hilbert`: reciprocal of the Apéry polynomial.** -/
theorem moebiusSeries_eq_one_sub_X_pow_mul_inv_aperySeries (S : NS) :
    moebiusSeries S = (1 - PowerSeries.X ^ S.mult) * (aperySeries S)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq
    (by simp : PowerSeries.constantCoeff (aperySeries S) ≠ 0)).2
  calc
    moebiusSeries S * aperySeries S =
        moebiusSeries S * (hilbertSeries S * (1 - PowerSeries.X ^ S.mult)) := by
      rw [hilbertSeries_mul_one_sub_X_pow]
    _ = (moebiusSeries S * hilbertSeries S) * (1 - PowerSeries.X ^ S.mult) := by
      rw [mul_assoc]
    _ = 1 - PowerSeries.X ^ S.mult := by
      rw [moebiusSeries_mul_hilbertSeries, one_mul]

end NumericalSemigroup.NS
