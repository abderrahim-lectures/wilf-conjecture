import NumericalSemigroup.Paper16Bridge
import NumericalSemigroup.Paper16M5Moments
import NumericalSemigroup.Paper16M5Gaps
import NumericalSemigroup.Paper16M5MomentExpansion
import NumericalSemigroup.Paper16M5Counterexamples
import Mathlib.RingTheory.PowerSeries.WellKnown

open scoped BigOperators PowerSeries
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The gap polynomial `G_S(z) = ∑_{g gap} z^g`. -/
noncomputable def gapsSeries (S : NS) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n ∈ S.gapsFinset then 1 else 0

lemma coeff_gapsSeries (S : NS) (n : ℕ) :
    PowerSeries.coeff n (gapsSeries S) = if n ∈ S.gapsFinset then 1 else 0 := by
  simp [gapsSeries]

/-- The geometric series `1 + z + z^2 + ...`. -/
noncomputable def geomSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun _ => 1

lemma geomSeries_eq_mk : geomSeries = PowerSeries.mk (1 : ℕ → ℚ) := by
  unfold geomSeries; rfl

lemma geomSeries_mul_one_sub_X : geomSeries * (1 - PowerSeries.X) = 1 := by
  have h := PowerSeries.mk_one_mul_one_sub_eq_one ℚ
  change geomSeries * (1 - PowerSeries.X) = 1
  unfold geomSeries
  exact h

lemma HSeries_add_gapsSeries (S : NS) : HSeries S + gapsSeries S = geomSeries := by
  ext n
  simp only [map_add, HSeries, NS.hilbertSeries, coeff_gapsSeries, geomSeries, PowerSeries.coeff_mk]
  by_cases hn : n ∈ S
  · have hng : n ∉ S.gapsFinset := by simpa [S.mem_gapsFinset] using hn
    simp [hn, hng]
  · have hng : n ∈ S.gapsFinset := by simpa [S.mem_gapsFinset] using hn
    simp [hn, hng]

/-- **Paper 16, `thm:momentgen`, rational form before substitution**:
`M(z) = (1-z)/(1-(1-z)G(z))`. -/
theorem MSeries_eq_one_sub_div_gaps (S : NS) :
    MSeries S = (1 - PowerSeries.X) *
      (1 - (1 - PowerSeries.X) * gapsSeries S)⁻¹ := by
  let H := HSeries S
  let G := gapsSeries S
  have hHunit : PowerSeries.constantCoeff H ≠ 0 := by
    dsimp [H]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h0mem : (0 : ℕ) ∈ S := S.zero_mem
    simp [HSeries, NS.hilbertSeries, h0mem]
  have hMH : MSeries S * H = 1 := by
    rw [(thm_hilbert S).1]
    exact PowerSeries.inv_mul_cancel H hHunit
  have hHG : H + G = geomSeries := HSeries_add_gapsSeries S
  have hHx : H * (1 - PowerSeries.X) = 1 - (1 - PowerSeries.X) * G := by
    have hmul := congrArg (fun f : ℚ⟦X⟧ => f * (1 - PowerSeries.X)) hHG
    rw [add_mul] at hmul
    have hgeom' : geomSeries * (1 - PowerSeries.X) = 1 := geomSeries_mul_one_sub_X
    rw [hgeom'] at hmul
    calc H * (1 - PowerSeries.X)
        = (H * (1 - PowerSeries.X) + G * (1 - PowerSeries.X)) -
            G * (1 - PowerSeries.X) := by ring
      _ = 1 - G * (1 - PowerSeries.X) := by rw [hmul]
      _ = 1 - (1 - PowerSeries.X) * G := by ring
  let D : ℚ⟦X⟧ := 1 - (1 - PowerSeries.X) * G
  have hDunit : PowerSeries.constantCoeff D ≠ 0 := by
    dsimp [D, G, gapsSeries]
    have h0 : (0 : ℕ) ∉ S.gapsFinset := by
      intro h
      exact (S.mem_gapsFinset).mp h S.zero_mem
    simp [h0]
  have hDinv : MSeries S * D = 1 - PowerSeries.X := by
    calc MSeries S * D = MSeries S * (H * (1 - PowerSeries.X)) := by rw [hHx]
      _ = (MSeries S * H) * (1 - PowerSeries.X) := by ring
      _ = 1 - PowerSeries.X := by rw [hMH, one_mul]
  exact (PowerSeries.eq_mul_inv_iff_mul_eq (φ₁ := MSeries S)
    (φ₂ := 1 - PowerSeries.X) (φ₃ := D) hDunit).2 hDinv


/-! ## Binomial-moment series and the change of variable `z = 1 + t` -/

/-- Coefficient series of the binomial moments of a finite set, over `ℚ`. -/
noncomputable def binomSeriesQ (v : Finset ℕ) : ℚ⟦X⟧ :=
  PowerSeries.map (Int.castRingHom ℚ)
    (_root_.Paper16.Moments.coeffSeries (_root_.Paper16.Moments.binomialMoment v))

lemma binomSeriesQ_eq (v : Finset ℕ) :
    binomSeriesQ v = ∑ n ∈ v, (1 + PowerSeries.X : ℚ⟦X⟧) ^ n := by
  unfold binomSeriesQ
  rw [_root_.Paper16.Moments.coeffSeries_binomialMoment v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_pow, map_add, map_one, PowerSeries.map_X]

/-- The shifted gap series `G(1+t)`. -/
noncomputable def gapsShift (S : NS) : ℚ⟦X⟧ := binomSeriesQ S.gapsFinset

/-- The shifted Apéry series `A(1+t)`. -/
noncomputable def aperyShift (S : NS) : ℚ⟦X⟧ := binomSeriesQ S.apery

/-- The moments series `M(1+t)` attached to `S`. -/
noncomputable def momentShift (S : NS) : ℚ⟦X⟧ :=
  -(PowerSeries.X) * (1 + PowerSeries.X * gapsShift S)⁻¹

lemma gapsShift_eq (S : NS) :
    gapsShift S = ∑ n ∈ S.gapsFinset, (1 + PowerSeries.X : ℚ⟦X⟧) ^ n :=
  binomSeriesQ_eq S.gapsFinset

lemma aperyShift_eq (S : NS) :
    aperyShift S = ∑ n ∈ S.apery, (1 + PowerSeries.X : ℚ⟦X⟧) ^ n :=
  binomSeriesQ_eq S.apery

/-- The integer moments series, mapped to `ℚ`, is `M(1+t)`. -/
lemma momentSeriesMap_eq_momentShift (S : NS) :
    PowerSeries.map (Int.castRingHom ℚ)
        (_root_.Paper16.Moments.momentSeries S.gapMomentSequence) =
      momentShift S := by
  let c := S.gapMomentSequence
  let D_Z : ℤ⟦X⟧ :=
    _root_.Paper16.Moments.momentDenominator c
  let D_Q : ℚ⟦X⟧ := 1 + PowerSeries.X * gapsShift S
  have hDcoeff : PowerSeries.constantCoeff D_Z = 1 := by
    dsimp [D_Z]
    exact _root_.Paper16.Moments.constantCoeff_momentDenominator c
  have hmulZ : D_Z * PowerSeries.invOfUnit D_Z 1 = 1 := by
    dsimp [D_Z]
    exact PowerSeries.mul_invOfUnit _ _
      (_root_.Paper16.Moments.constantCoeff_momentDenominator c)
  have hmapD : PowerSeries.map (Int.castRingHom ℚ) D_Z = D_Q := by
    dsimp [D_Z, D_Q, _root_.Paper16.Moments.momentDenominator, c, gapsShift,
      binomSeriesQ, NS.gapMomentSequence]
    simp only [map_add, map_one, map_mul, PowerSeries.map_X]
  have hmulQ : D_Q * PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.invOfUnit D_Z 1) = 1 := by
    have := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hmulZ
    simpa [map_mul, hmapD] using this
  have hDunit : PowerSeries.constantCoeff D_Q ≠ 0 := by
    dsimp [D_Q]
    simp
  have hinv : PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.invOfUnit D_Z 1) = D_Q⁻¹ := by
    calc PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOfUnit D_Z 1)
        = D_Q⁻¹ * (D_Q * PowerSeries.map (Int.castRingHom ℚ)
            (PowerSeries.invOfUnit D_Z 1)) := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel D_Q hDunit, one_mul]
      _ = D_Q⁻¹ * 1 := by rw [hmulQ]
      _ = D_Q⁻¹ := mul_one _
  have hseries : PowerSeries.map (Int.castRingHom ℚ)
      (_root_.Paper16.Moments.momentSeries c) =
      -(PowerSeries.X) * D_Q⁻¹ := by
    dsimp [_root_.Paper16.Moments.momentSeries]
    simp only [map_mul, map_neg, PowerSeries.map_X]
    rw [hinv]
  dsimp [momentShift, D_Q] at hseries ⊢
  exact hseries

/-- **Coefficient form of `thm:momentgen`**: the coefficients of `M(1+t)` are
the integer Möbius moments `τ_k`. -/
lemma coeff_momentShift (S : NS) (k : ℕ) :
    PowerSeries.coeff k (momentShift S) =
      (_root_.Paper16.Moments.tau S.gapMomentSequence k : ℚ) := by
  rw [← momentSeriesMap_eq_momentShift S, PowerSeries.coeff_map]
  rfl

/-! ## Polynomial identity and the recurrence input -/

noncomputable def polyOf (A : Finset ℕ) : Polynomial ℚ :=
  ∑ n ∈ A, Polynomial.X ^ n

lemma polyOf_toPowerSeries (A : Finset ℕ) :
    ((polyOf A : Polynomial ℚ) : ℚ⟦X⟧) =
      PowerSeries.mk (fun n => if n ∈ A then (1 : ℚ) else 0) := by
  ext n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  unfold polyOf
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]

lemma polyOf_apery_coe (S : NS) :
    ((polyOf S.apery : Polynomial ℚ) : ℚ⟦X⟧) = ASeries S := by
  rw [polyOf_toPowerSeries]
  ext n
  simp [ASeries, NS.aperySeries, PowerSeries.coeff_mk]

lemma polyOf_gaps_coe (S : NS) :
    ((polyOf S.gapsFinset : Polynomial ℚ) : ℚ⟦X⟧) = gapsSeries S := by
  rw [polyOf_toPowerSeries]
  ext n
  simp [gapsSeries]

lemma polyOf_apery_identity (S : NS) :
    polyOf S.apery * (1 - Polynomial.X) +
        polyOf S.gapsFinset * (1 - Polynomial.X) * (1 - Polynomial.X ^ S.mult) =
      1 - Polynomial.X ^ S.mult := by
  apply Polynomial.coe_inj.1
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_pow, Polynomial.coe_X]
  rw [polyOf_apery_coe, polyOf_gaps_coe]
  have hA : ASeries S = HSeries S * (1 - PowerSeries.X ^ S.mult) :=
    (NS.hilbertSeries_mul_one_sub_X_pow S).symm
  have hG : gapsSeries S = gapsSeries S := rfl
  rw [hA]
  have hHG := HSeries_add_gapsSeries S
  have hgeom := geomSeries_mul_one_sub_X
  have hE : (HSeries S + gapsSeries S) * (1 - PowerSeries.X) *
      (1 - PowerSeries.X ^ S.mult) = 1 - PowerSeries.X ^ S.mult := by
    rw [hHG, hgeom, one_mul]
  -- rearrange
  calc
    HSeries S * (1 - PowerSeries.X ^ S.mult) * (1 - PowerSeries.X) +
        gapsSeries S * (1 - PowerSeries.X) * (1 - PowerSeries.X ^ S.mult)
        = (HSeries S + gapsSeries S) * (1 - PowerSeries.X) *
            (1 - PowerSeries.X ^ S.mult) := by ring
    _ = 1 - PowerSeries.X ^ S.mult := hE

lemma aeval_polyOf (A : Finset ℕ) :
    Polynomial.aeval (1 + PowerSeries.X : ℚ⟦X⟧) (polyOf A) = binomSeriesQ A := by
  rw [binomSeriesQ_eq]
  unfold polyOf
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp [Polynomial.aeval_X]

/-- Shifted polynomial identity at `z = 1 + t`. -/
lemma aperyShift_mul_momentShift (S : NS) :
    aperyShift S * momentShift S = 1 - (1 + PowerSeries.X : ℚ⟦X⟧) ^ S.mult := by
  have hp := polyOf_apery_identity S
  have hev := congrArg (Polynomial.aeval (1 + PowerSeries.X : ℚ⟦X⟧)) hp
  simp only [map_add, map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X,
    aeval_polyOf] at hev
  let A := aperyShift S
  let G := gapsShift S
  let u : ℚ⟦X⟧ := 1 - (1 + PowerSeries.X) ^ S.mult
  let D : ℚ⟦X⟧ := 1 + PowerSeries.X * G
  have hDunit : PowerSeries.constantCoeff D ≠ 0 := by
    dsimp [D]; simp
  have hAeq : A * (-PowerSeries.X) = D * u := by
    dsimp [A, G, D, u]
    -- hev : A * (1 - (1+X)) + G * (1-(1+X)) * u = u
    have h1 : (1 : ℚ⟦X⟧) - (1 + PowerSeries.X) = -PowerSeries.X := by ring
    have hev' : A * (-PowerSeries.X) + G * (-PowerSeries.X) * u = u := by
      rw [h1] at hev
      simpa [A, G, u, aperyShift, gapsShift] using hev
    calc A * (-PowerSeries.X)
        = (A * (-PowerSeries.X) + G * (-PowerSeries.X) * u) -
            G * (-PowerSeries.X) * u := by ring
      _ = u - G * (-PowerSeries.X) * u := by rw [hev']
      _ = (1 + PowerSeries.X * G) * u := by ring
  have hres : A * momentShift S = u := by
    dsimp [A, D, u] at hAeq ⊢
    rw [momentShift]
    calc aperyShift S * (-PowerSeries.X * (1 + PowerSeries.X * G)⁻¹)
        = (aperyShift S * (-PowerSeries.X)) * (1 + PowerSeries.X * G)⁻¹ := by ring
      _ = (D * u) * (1 + PowerSeries.X * G)⁻¹ := by
          rw [show aperyShift S * (-PowerSeries.X) = D * u from hAeq]
      _ = (D * D⁻¹) * u := by
          have hD : D = 1 + PowerSeries.X * G := rfl
          rw [← hD]
          ring
      _ = u := by rw [PowerSeries.mul_inv_cancel D hDunit, one_mul]
  simpa [A, u] using hres

/-- Integer form of the recurrence input `A(1+t) M(1+t) = 1-(1+t)^m`. -/
theorem moment_recurrence_input (S : NS) :
    _root_.Paper16.Moments.coeffSeries
        (_root_.Paper16.Moments.binomialMoment S.apery) *
      _root_.Paper16.Moments.momentSeries S.gapMomentSequence =
    1 - (1 + PowerSeries.X : ℤ⟦X⟧) ^ S.mult := by
  apply PowerSeries.map_injective (Int.castRingHom ℚ)
  · intro a b h
    exact Int.cast_injective h
  have hL : PowerSeries.map (Int.castRingHom ℚ)
      (_root_.Paper16.Moments.coeffSeries
          (_root_.Paper16.Moments.binomialMoment S.apery) *
        _root_.Paper16.Moments.momentSeries S.gapMomentSequence) =
      aperyShift S * momentShift S := by
    rw [map_mul, momentSeriesMap_eq_momentShift]
    unfold aperyShift binomSeriesQ
    rfl
  have hR : PowerSeries.map (Int.castRingHom ℚ)
      (1 - (1 + PowerSeries.X : ℤ⟦X⟧) ^ S.mult) =
      1 - (1 + PowerSeries.X : ℚ⟦X⟧) ^ S.mult := by
    simp
  rw [hL, hR]
  exact aperyShift_mul_momentShift S

/-- **Paper 16, `lem:momentrecur`**: recurrence of the moments from the
Apéry binomial moments. -/
theorem lem_momentrecur (S : NS) (k : ℕ) (hk : 1 ≤ k) :
    S.mult * _root_.Paper16.Moments.tau S.gapMomentSequence k +
        ∑ j ∈ Finset.Ico 1 k,
          _root_.Paper16.Moments.binomialMoment S.apery j *
            _root_.Paper16.Moments.tau S.gapMomentSequence (k - j) =
      -(S.mult.choose k : ℤ) := by
  apply _root_.Paper16.Moments.apery_moment_recurrence
    (c := S.gapMomentSequence)
    (s := _root_.Paper16.Moments.binomialMoment S.apery)
    (m := S.mult) (k := k)
  · exact moment_recurrence_input S
  · simp only [_root_.Paper16.Moments.binomialMoment_zero]
    exact_mod_cast S.apery_card
  · exact hk

/-- **Paper 16, `thm:momentlow`**: the first five moments in terms of the
binomial moments `C_j` and the genus. -/
theorem thm_momentlow (S : NS) :
    let c := S.gapMomentSequence
    let C : ℕ → ℤ := fun j => _root_.Paper16.Moments.binomialMoment S.gapsFinset j
    let g : ℤ := S.genus
    _root_.Paper16.Moments.tau c 1 = -1 ∧
    _root_.Paper16.Moments.tau c 2 = g ∧
    _root_.Paper16.Moments.tau c 3 = C 1 - g ^ 2 ∧
    _root_.Paper16.Moments.tau c 4 = C 2 - 2 * g * C 1 + g ^ 3 ∧
    _root_.Paper16.Moments.tau c 5 =
      C 3 - 2 * g * C 2 - (C 1) ^ 2 + 3 * g ^ 2 * C 1 - g ^ 4 := by
  dsimp only
  have hC0 : S.gapMomentSequence 0 = (S.genus : ℤ) := by
    simp [NS.gapMomentSequence, _root_.Paper16.Moments.binomialMoment_zero, NS.genus]
  have hCj : ∀ j, S.gapMomentSequence j =
      _root_.Paper16.Moments.binomialMoment S.gapsFinset j := fun _ => rfl
  refine ⟨_root_.Paper16.Moments.tau_one _,
    ?_, ?_, ?_, ?_⟩
  · rw [_root_.Paper16.Moments.tau_two, hC0]
  · rw [_root_.Paper16.Moments.tau_three, hC0]; rfl
  · rw [_root_.Paper16.Moments.tau_four, hC0]; rfl
  · rw [_root_.Paper16.Moments.tau_five, hC0]; rfl

/-- **Paper 16, `lem:momentseries`**, in finite composition form. -/
theorem lem_momentseries (S : NS) {k : ℕ} (hk : 2 ≤ k) :
    _root_.Paper16.Moments.tau S.gapMomentSequence k =
      ∑ c ∈ Finset.Ico 1 k,
        (-1 : ℤ) ^ (c + 1) *
          _root_.Paper16.Moments.compositionWeight S.gapMomentSequence c (k - 1) :=
  _root_.Paper16.Moments.tau_eq_composition_sum S.gapMomentSequence hk

/-- **Paper 16, `thm:momentgen`**: the rational identity for the Möbius series
and the coefficient identification of the shifted series. -/
theorem thm_momentgen (S : NS) :
    MSeries S = (1 - PowerSeries.X) *
        (1 - (1 - PowerSeries.X) * gapsSeries S)⁻¹ ∧
    momentShift S = -(PowerSeries.X) * (1 + PowerSeries.X * gapsShift S)⁻¹ ∧
    (∀ k, PowerSeries.coeff k (momentShift S) =
      (_root_.Paper16.Moments.tau S.gapMomentSequence k : ℚ)) ∧
    (∀ k : ℕ, ∃ z : ℤ,
      PowerSeries.coeff k (momentShift S) = (z : ℚ)) := by
  refine ⟨MSeries_eq_one_sub_div_gaps S, rfl, coeff_momentShift S, ?_⟩
  intro k
  exact ⟨_root_.Paper16.Moments.tau S.gapMomentSequence k, coeff_momentShift S k⟩

end

end Paper16
end NumericalSemigroup
