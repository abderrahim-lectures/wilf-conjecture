import Mathlib
import NumericalSemigroup.Basic
import NumericalSemigroup.Paper16Core

open scoped BigOperators PowerSeries LaurentSeries
open scoped PowerSeries.WithPiTopology

namespace NumericalSemigroup
namespace Paper16
namespace Unitary

noncomputable section

@[simp] lemma mem_carrier_iff {S : NS} {n : ℕ} : n ∈ S.carrier ↔ n ∈ S := Iff.rfl

attribute [local instance] Classical.propDecidable

/-- A pseudo-Frobenius element, in the form needed for a one-element extension. -/
def IsSpecialGap (S : NS) (x : ℕ) : Prop :=
  x ∉ S ∧ ∀ s ∈ S, 0 < s → x + s ∈ S

/-- A special (also called unitary) gap: a pseudo-Frobenius element with `2*x ∈ S`. -/
def IsUnitaryGap (S : NS) (x : ℕ) : Prop :=
  IsSpecialGap S x ∧ 2 * x ∈ S

/-- The carrier obtained by adjoining one element. -/
def adjoinCarrier (S : NS) (x : ℕ) : Set ℕ := S.carrier ∪ {x}

lemma zero_mem_adjoinCarrier (S : NS) (x : ℕ) : 0 ∈ adjoinCarrier S x := by
  exact Or.inl S.zero_mem

lemma add_mem_adjoinCarrier {S : NS} {x : ℕ} (hx : IsUnitaryGap S x)
    {a b : ℕ} (ha : a ∈ adjoinCarrier S x) (hb : b ∈ adjoinCarrier S x) :
    a + b ∈ adjoinCarrier S x := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl (S.add_mem ha hb)
    · rw [Set.mem_singleton_iff] at hb
      subst b
      by_cases ha0 : a = 0
      · subst a
        exact Or.inr (by simp)
      · apply Or.inl
        rw [Nat.add_comm]
        exact hx.1.2 a ha (Nat.pos_of_ne_zero ha0)
  · rw [Set.mem_singleton_iff] at ha
    subst a
    rcases hb with hb | hb
    · by_cases hb0 : b = 0
      · subst b
        exact Or.inr (by simp)
      · rw [Nat.add_comm]
        apply Or.inl
        rw [Nat.add_comm]
        exact hx.1.2 b hb (Nat.pos_of_ne_zero hb0)
    · rw [Set.mem_singleton_iff] at hb
      subst b
      apply Or.inl
      change x + x ∈ S
      simpa [two_mul] using hx.2

lemma gaps_adjoinCarrier_subset {S : NS} {x : ℕ} :
    {n : ℕ | n ∉ adjoinCarrier S x} ⊆ {n : ℕ | n ∉ S} := by
  intro n hn hnS
  exact hn (Or.inl hnS)

lemma finite_compl_adjoinCarrier (S : NS) (x : ℕ) :
    {n : ℕ | n ∉ adjoinCarrier S x}.Finite :=
  S.finite_compl.subset gaps_adjoinCarrier_subset

/-- The one-element extension as a numerical semigroup.  The final hypothesis
is needed because the project type `NS` excludes `ℕ`; adjoining the last gap
can produce `ℕ`. -/
def unitaryExtension (S : NS) (x : ℕ) (hx : IsUnitaryGap S x)
    (hgap : {n : ℕ | n ∉ adjoinCarrier S x}.Nonempty) : NS where
  carrier := adjoinCarrier S x
  zero_mem := zero_mem_adjoinCarrier S x
  add_mem := add_mem_adjoinCarrier hx
  finite_compl := finite_compl_adjoinCarrier S x
  exists_gap := hgap

@[simp] lemma mem_unitaryExtension {S : NS} {x : ℕ} (hx : IsUnitaryGap S x)
    (hgap : {n : ℕ | n ∉ adjoinCarrier S x}.Nonempty) {n : ℕ} :
    n ∈ unitaryExtension S x hx hgap ↔ n ∈ S ∨ n = x := Iff.rfl

/-- The ordinary generating series of a set of natural numbers. -/
def seriesOfSet (A : Set ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n ∈ A then 1 else 0

@[simp] lemma coeff_seriesOfSet (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (seriesOfSet A) = if n ∈ A then 1 else 0 := by
  simp [seriesOfSet, PowerSeries.coeff_mk]

/-- The Hilbert series of a numerical semigroup. -/
def hilbertSeries (S : NS) : ℚ⟦X⟧ := seriesOfSet S.carrier

@[simp] lemma coeff_hilbertSeries (S : NS) (n : ℕ) :
    PowerSeries.coeff n (hilbertSeries S) = if n ∈ S then 1 else 0 := by
  simp [hilbertSeries]

@[simp] lemma constantCoeff_hilbertSeries (S : NS) :
    PowerSeries.constantCoeff (hilbertSeries S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [coeff_hilbertSeries, if_pos (show 0 ∈ S from S.zero_mem)]

/-- Adjoining a gap adds exactly one monomial to the Hilbert series. -/
theorem hilbertSeries_adjoin {S : NS} {x : ℕ} (hx : x ∉ S) :
    seriesOfSet (adjoinCarrier S x) = hilbertSeries S + PowerSeries.X ^ x := by
  ext n
  by_cases hnx : n = x
  · subst n
    simpa [seriesOfSet, hilbertSeries, adjoinCarrier,
      PowerSeries.coeff_X_pow] using hx
  · simp [seriesOfSet, hilbertSeries, adjoinCarrier, hnx,
      PowerSeries.coeff_X_pow]

/-- The reciprocal law for a one-element extension, over an arbitrary field. -/
theorem reciprocal_adjoin {K : Type*} [Field K]
    (H : K⟦X⟧) (hH : PowerSeries.constantCoeff H = 1) (x : ℕ) :
    (H + PowerSeries.X ^ x)⁻¹ =
      H⁻¹ * (1 + PowerSeries.X ^ x * H⁻¹)⁻¹ := by
  have hH0 : PowerSeries.constantCoeff H ≠ 0 := by rw [hH]; exact one_ne_zero
  rw [mul_comm H⁻¹, ← PowerSeries.mul_inv_rev]
  congr 1
  symm
  calc
    H * (1 + PowerSeries.X ^ x * H⁻¹)
        = H + PowerSeries.X ^ x * (H * H⁻¹) := by ring
    _ = H + PowerSeries.X ^ x := by rw [H.mul_inv_cancel hH0, mul_one]

/-- Coefficient extraction after a negative shift; the value is zero when the
shift exceeds the degree. -/
def shiftedCoeff {K : Type*} [Semiring K] (F : K⟦X⟧) (k y : ℕ) : K :=
  if k ≤ y then PowerSeries.coeff (y - k) F else 0

lemma geometric_term {K : Type*} [Field K] (F : K⟦X⟧) (x k : ℕ) :
    F * (-(PowerSeries.X ^ x * F)) ^ k =
      PowerSeries.C ((-1 : K) ^ k) * PowerSeries.X ^ (k * x) * F ^ (k + 1) := by
  rw [neg_pow, mul_pow]
  have hXpow : (PowerSeries.X ^ x : K⟦X⟧) ^ k = PowerSeries.X ^ (k * x) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hXpow, pow_succ]
  have hC : PowerSeries.C ((-1 : K) ^ k) = (-1 : K⟦X⟧) ^ k := by simp
  rw [hC]
  ring

/-- The geometric expansion attached to the reciprocal law. -/
theorem reciprocal_adjoin_geometric {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    (F : K⟦X⟧) (x : ℕ) (hx : 0 < x) :
    F * (1 + PowerSeries.X ^ x * F)⁻¹ =
      ∑' k : ℕ, PowerSeries.C ((-1 : K) ^ k) * PowerSeries.X ^ (k * x) * F ^ (k + 1) := by
  let g : K⟦X⟧ := -(PowerSeries.X ^ x * F)
  have hX : PowerSeries.constantCoeff (PowerSeries.X ^ x : K⟦X⟧) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [PowerSeries.coeff_X_pow, show 0 ≠ x by omega]
  have hg : PowerSeries.constantCoeff g = 0 := by simp [g, hX]
  have hsum : Summable (fun k : ℕ => g ^ k) :=
    PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hg
  have hgeom : (∑' k : ℕ, g ^ k) * (1 - g) = 1 :=
    PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hg
  have hinv : (1 - g)⁻¹ = ∑' k : ℕ, g ^ k := by
    apply (PowerSeries.inv_eq_iff_mul_eq_one (φ := ∑' k : ℕ, g ^ k)
      (ψ := 1 - g) (by simp [hg])).2
    exact hgeom
  have hB : 1 + PowerSeries.X ^ x * F = 1 - g := by simp [g, sub_eq_add_neg]
  rw [hB, hinv, ← hsum.tsum_mul_left F]
  apply tsum_congr
  intro k
  exact geometric_term F x k

/-- Coefficientwise form of the geometric expansion. -/
theorem reciprocal_adjoin_coeff {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    (F : K⟦X⟧) (x : ℕ) (hx : 0 < x) (y : ℕ) :
    PowerSeries.coeff y (F * (1 + PowerSeries.X ^ x * F)⁻¹) =
      ∑' k : ℕ, (-1 : K) ^ k * shiftedCoeff (F ^ (k + 1)) (k * x) y := by
  rw [reciprocal_adjoin_geometric F x hx]
  let term : ℕ → K⟦X⟧ := fun k =>
    PowerSeries.C ((-1 : K) ^ k) * PowerSeries.X ^ (k * x) * F ^ (k + 1)
  have hg : PowerSeries.constantCoeff (-(PowerSeries.X ^ x * F) : K⟦X⟧) = 0 := by
    have hX : PowerSeries.constantCoeff (PowerSeries.X ^ x : K⟦X⟧) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [PowerSeries.coeff_X_pow, show 0 ≠ x by omega]
    simp [hX]
  have hsum : Summable (fun k : ℕ => (-(PowerSeries.X ^ x * F) : K⟦X⟧) ^ k) :=
    PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hg
  have hterm : Summable term := by
    have hs := hsum.mul_left F
    apply hs.congr
    intro k
    exact geometric_term F x k
  have hc := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff (R := K)).1
    hterm.hasSum y
  rw [← hc.tsum_eq]
  apply tsum_congr
  intro k
  change PowerSeries.coeff y
    (PowerSeries.C ((-1 : K) ^ k) * PowerSeries.X ^ (k * x) * F ^ (k + 1)) = _
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  simp [shiftedCoeff, mul_ite]


/-- The Möbius series with rational coefficients. -/
def mobiusSeries (S : NS) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (muS S n : ℚ)

@[simp] lemma coeff_mobiusSeries (S : NS) (n : ℕ) :
    PowerSeries.coeff n (mobiusSeries S) = (muS S n : ℚ) := by
  simp [mobiusSeries, PowerSeries.coeff_mk]

/-- The Hilbert and Möbius series are inverse, directly from the semigroup
Möbius recurrence. -/
theorem mobiusSeries_mul_hilbertSeries (S : NS) :
    mobiusSeries S * hilbertSeries S = 1 := by
  ext n
  rw [PowerSeries.coeff_mul]
  simp only [coeff_mobiusSeries, coeff_hilbertSeries]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun z d => (muS S z : ℚ) * (if d ∈ S then 1 else 0)) n]
  rw [PowerSeries.coeff_one]
  have hrec := muS_recursion_full S n
  have hsum :
      (∑ z ∈ Finset.range (n + 1),
        (muS S z : ℚ) * (if n - z ∈ S then 1 else 0)) =
      ∑ z ∈ Finset.range (n + 1),
        (if z ∈ S ∧ n - z ∈ S then (muS S z : ℚ) else 0) := by
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hzS : z ∈ S
    · by_cases hnzS : n - z ∈ S
      · simp [hzS, hnzS]
      · simp [hzS, hnzS]
    · simp [hzS, muS_of_not_mem]
  rw [hsum]
  exact_mod_cast hrec

/-- `1/H_S` is exactly the Möbius series. -/
theorem inverseHilbertSeries_eq_mobiusSeries (S : NS) :
    (hilbertSeries S)⁻¹ = mobiusSeries S := by
  apply (PowerSeries.inv_eq_iff_mul_eq_one
    (by simp : PowerSeries.constantCoeff (hilbertSeries S) ≠ 0)).2
  exact mobiusSeries_mul_hilbertSeries S

@[simp] lemma coeff_inverseHilbertSeries (S : NS) (n : ℕ) :
    PowerSeries.coeff n ((hilbertSeries S)⁻¹) = (muS S n : ℚ) := by
  rw [inverseHilbertSeries_eq_mobiusSeries, coeff_mobiusSeries]

/-- **Theorem `thm:unitaryseries`.**  The two Hilbert-series identities and
the geometric expansion for a one-element gap extension. -/
theorem thm_unitaryseries (S T : NS) (x : ℕ) (hx : x ∉ S)
    (hT : T.carrier = adjoinCarrier S x) :
    hilbertSeries T = hilbertSeries S + PowerSeries.X ^ x ∧
    (hilbertSeries T)⁻¹ =
      (hilbertSeries S)⁻¹ * (1 + PowerSeries.X ^ x * (hilbertSeries S)⁻¹)⁻¹ ∧
    (hilbertSeries T)⁻¹ =
      ∑' k : ℕ, PowerSeries.C ((-1 : ℚ) ^ k) * PowerSeries.X ^ (k * x) *
        ((hilbertSeries S)⁻¹) ^ (k + 1) := by
  have hxpos : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro hx0
    subst x
    exact hx S.zero_mem
  have hseries : hilbertSeries T = hilbertSeries S + PowerSeries.X ^ x := by
    rw [hilbertSeries, hT, hilbertSeries_adjoin hx]
  refine ⟨hseries, ?_, ?_⟩
  · rw [hseries]
    exact reciprocal_adjoin (hilbertSeries S) (constantCoeff_hilbertSeries S) x
  · rw [hseries, reciprocal_adjoin (hilbertSeries S) (constantCoeff_hilbertSeries S) x]
    exact reciprocal_adjoin_geometric ((hilbertSeries S)⁻¹) x hxpos

/-- **Corollary `cor:unitarymobius`, coefficient formula.** -/
theorem cor_unitarymobius_coeff (S T : NS) (x : ℕ) (hx : x ∉ S)
    (hT : T.carrier = adjoinCarrier S x) (y : ℕ) :
    (muS T y : ℚ) =
      ∑' k : ℕ, (-1 : ℚ) ^ k *
        shiftedCoeff (((hilbertSeries S)⁻¹) ^ (k + 1)) (k * x) y := by
  have hxpos : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro hx0
    subst x
    exact hx S.zero_mem
  have hrec := (thm_unitaryseries S T x hx hT).2.1
  rw [← coeff_inverseHilbertSeries T y, hrec]
  exact reciprocal_adjoin_coeff ((hilbertSeries S)⁻¹) x hxpos y

/-- **Corollary `cor:unitarymobius`, value at the adjoined gap.**
Only degrees zero and `x` contribute after comparing coefficients in
`F_T(1+z^xF_S)=F_S`. -/
theorem cor_unitarymobius_new_gap (S T : NS) (x : ℕ) (hx : x ∉ S)
    (hT : T.carrier = adjoinCarrier S x) : muS T x = -1 := by
  have hxpos : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro hx0
    subst x
    exact hx S.zero_mem
  let FS : ℚ⟦X⟧ := (hilbertSeries S)⁻¹
  let FT : ℚ⟦X⟧ := (hilbertSeries T)⁻¹
  let B : ℚ⟦X⟧ := 1 + PowerSeries.X ^ x * FS
  have hX : PowerSeries.constantCoeff (PowerSeries.X ^ x : ℚ⟦X⟧) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [PowerSeries.coeff_X_pow, show 0 ≠ x by omega]
  have hB : PowerSeries.constantCoeff B = 1 := by simp [B, hX]
  have hFT : FT = FS * B⁻¹ := (thm_unitaryseries S T x hx hT).2.1
  have hmul : FT * B = FS := by
    rw [hFT, mul_assoc, PowerSeries.inv_mul_cancel B (by simp [hB]), mul_one]
  have hcoeff := congrArg (PowerSeries.coeff x) hmul
  have hshift : PowerSeries.coeff x (FT * (PowerSeries.X ^ x * FS)) = 1 := by
    have heq : FT * (PowerSeries.X ^ x * FS) = PowerSeries.X ^ x * (FT * FS) := by ring
    rw [heq, PowerSeries.coeff_X_pow_mul', if_pos le_rfl]
    simp only [Nat.sub_self]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_mul, FT, FS, PowerSeries.constantCoeff_inv,
      constantCoeff_hilbertSeries, inv_one, mul_one]
  dsimp only [B] at hcoeff
  rw [mul_add, mul_one, map_add, hshift] at hcoeff
  have hSx : (muS S x : ℚ) = 0 := by simp [muS_of_not_mem, hx]
  rw [show PowerSeries.coeff x FS = (muS S x : ℚ) from coeff_inverseHilbertSeries S x,
    hSx] at hcoeff
  have hTx : PowerSeries.coeff x FT = (muS T x : ℚ) := coeff_inverseHilbertSeries T x
  rw [hTx] at hcoeff
  have hout : (muS T x : ℚ) = -1 := by linarith
  exact_mod_cast hout

end
end Unitary
end Paper16
end NumericalSemigroup
