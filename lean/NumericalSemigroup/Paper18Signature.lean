import NumericalSemigroup.Paper18Core
import NumericalSemigroup.Paper18TypeII

/-!
# Paper 18: `cor:signature`

A signature `(m,q,ρ,(α_j),(p_j))` is realised by a numerical semigroup iff
there is a carry-Kunz function `ℓ` whose level counts and primitive counts are
`(α_j)` and `(p_j)`.

The printed statement inherits the `q ≥ 2` restriction of corrected
`thm:carry` (part (iii)); the theorem below states the corrected version with
`2 ≤ q`.
-/

set_option linter.unusedVariables false
open scoped BigOperators
open NumericalSemigroup
open Paper18

namespace NumericalSemigroup.Paper18Signature

/-- Number of indices `i < m` with `ell i = j`. -/
def levelTotal (m : ℕ) (ell : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => ell i = j)).card

/-- No carry decomposition criterion for the index `i`. -/
def PrimitiveIndex (m q rho : ℕ) (ell : ℕ → ℕ) (i : ℕ) : Prop :=
  1 ≤ i ∧ i < m ∧
    ¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a < m ∧ b < m ∧
      (a + b) % m = i ∧
      (ell i : ℤ) = (ell a : ℤ) + (ell b : ℤ) + kappaAt m rho a b

/-- Number of primitive indices at level `j`, for `j ≥ 2` in the carry
criterion. -/
noncomputable def primIndexCount (m q rho : ℕ) (ell : ℕ → ℕ) (j : ℕ) : ℕ := by
  classical
  exact ((Finset.range m).filter (fun i => ell i = j ∧ PrimitiveIndex m q rho ell i)).card

/-- The level counts `(α_j)` (with `α_q = |X_q \ P|`) determined by `ell`. -/
def LevelCounts (m q rho : ℕ) (ell : ℕ → ℕ) (α : ℕ → ℕ) : Prop :=
  α 0 = 1 ∧
  (∀ j : ℕ, 1 ≤ j → j < q → α j = levelTotal m ell j) ∧
  α q = levelTotal m ell q - primIndexCount m q rho ell q

/-- The primitive counts `(p_j)` determined by `ell`. -/
def PrimitiveCounts (m q rho : ℕ) (ell : ℕ → ℕ) (p : ℕ → ℕ) : Prop :=
  p 1 = 1 + levelTotal m ell 1 ∧
  (∀ j : ℕ, 2 ≤ j → j ≤ q → p j = primIndexCount m q rho ell j)

/-- A signature realised by an actual numerical semigroup. -/
def RealisedSignature (m q rho : ℕ) (α p : ℕ → ℕ) : Prop :=
  ∃ S : NS, S.mult = m ∧ S.q = q ∧ S.rho = rho ∧
    (∀ j : ℕ, j ≤ q → α j = S.alpha j) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ q → p j = S.p j)

lemma kappaAt_eq_kappaRes (S : NS) (a b : ℕ) :
    kappaAt S.mult S.rho a b = Sumsets.kappaRes S a b := by
  unfold kappaAt Sumsets.kappaRes
  simp only [epsAt_eq_eps]

lemma primitiveIndex_iff_primitive_wRes (S : NS) {i : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult) :
    PrimitiveIndex S.mult S.q S.rho (Sumsets.ell S) i ↔
      S.IsPrimitive (Sumsets.wRes S i) := by
  rw [wRes_primitive_iff_no_carry_decomp S hi1 him]
  unfold PrimitiveIndex
  have hk : ∀ a b : ℕ, kappaAt S.mult S.rho a b = Sumsets.kappaRes S a b :=
    kappaAt_eq_kappaRes S
  constructor
  · rintro ⟨_, _, hno⟩
    rintro ⟨a, b, ha1, hb1, ham, hbm, hmod, hell⟩
    exact hno ⟨a, b, ha1, hb1, ham, hbm, hmod, by rw [hell, hk]⟩
  · intro hno
    refine ⟨hi1, him, ?_⟩
    rintro ⟨a, b, ha1, hb1, ham, hbm, hmod, hell⟩
    exact hno ⟨a, b, ha1, hb1, ham, hbm, hmod, by rw [hell, hk]⟩

lemma primIndexCount_eq_p (S : NS) {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ S.q) :
    S.p j = primIndexCount S.mult S.q S.rho (Sumsets.ell S) j := by
  classical
  rw [p_eq_primitive_index_count S hj2 hjq, primIndexCount]
  have hset : (Finset.range S.mult).filter
        (fun i => Sumsets.ell S i = j ∧ S.IsPrimitive (Sumsets.wRes S i)) =
      (Finset.range S.mult).filter
        (fun i => Sumsets.ell S i = j ∧
          PrimitiveIndex S.mult S.q S.rho (Sumsets.ell S) i) := by
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    constructor
    · rintro ⟨hℓ, hprim⟩
      have hi1 : 1 ≤ i := by
        by_contra hnot
        have hi0 : i = 0 := by omega
        rw [hi0] at hℓ
        have h0 := Sumsets.ell_zero S
        omega
      exact ⟨hℓ, (primitiveIndex_iff_primitive_wRes S hi1 hi).mpr hprim⟩
    · rintro ⟨hℓ, hpidx⟩
      exact ⟨hℓ, (primitiveIndex_iff_primitive_wRes S hpidx.1 hi).mp hpidx⟩
  rw [hset]

lemma Xlevel_eq_image_filter_of_pos (S : NS) {j : ℕ} (hj1 : 1 ≤ j) :
    S.Xlevel j =
      ((Finset.range S.mult).filter (fun i => Sumsets.ell S i = j)).image
        (fun i => Sumsets.wRes S i) := by
  classical
  ext x
  constructor
  · intro hx
    rcases (S.mem_Xlevel).1 hx with ⟨hap, hlev⟩
    let i := x % S.mult
    have hi : i < S.mult := Nat.mod_lt x S.mult_pos
    have hxrep := S.eq_aperyRep_of_mem_apery hap
    have hw : Sumsets.wRes S i = x := by
      unfold Sumsets.wRes
      have hfin : (⟨i % S.mult, Nat.mod_lt i S.mult_pos⟩ : Fin S.mult) =
          ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ := by
        apply Fin.ext
        change (x % S.mult) % S.mult = x % S.mult
        exact Nat.mod_mod _ _
      rw [hfin]
      exact hxrep.symm
    have hell : Sumsets.ell S i = j := by
      apply ell_eq_of_inLevel_wRes (S := S) hj1
      rwa [hw]
    refine Finset.mem_image.mpr ⟨i, ?_, hw⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hi, hell⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
    rw [← hix]
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [S.mem_Xlevel]
    refine ⟨Sumsets.wRes_apery S i, ?_⟩
    have hlev := wRes_inLevel_ell S i
    rwa [hi.2] at hlev

lemma alpha_eq_levelTotal (S : NS) {j : ℕ} (hj1 : 1 ≤ j) (hjq : j < S.q) :
    S.alpha j = levelTotal S.mult (Sumsets.ell S) j := by
  classical
  unfold NS.alpha
  rw [if_pos hjq, levelTotal]
  rw [Xlevel_eq_image_filter_of_pos S hj1, Finset.card_image_of_injOn]
  intro a ha b hb hab
  have haF := Finset.mem_coe.mp ha
  have hbF := Finset.mem_coe.mp hb
  have ham : a < S.mult := Finset.mem_range.mp (Finset.mem_filter.mp haF).1
  have hbm : b < S.mult := Finset.mem_range.mp (Finset.mem_filter.mp hbF).1
  exact wRes_injOn S ham hbm hab

lemma alpha_zero_eq_one (S : NS) (hq : 2 ≤ S.q) : S.alpha 0 = 1 := by
  unfold NS.alpha
  rw [if_pos (by omega : 0 < S.q)]
  rw [Paper28Section2.Xlevel_zero_eq_singleton, Finset.card_singleton]

lemma alpha_q_eq_levelTotal_sub (S : NS) (hq : 2 ≤ S.q) :
    S.alpha S.q =
      levelTotal S.mult (Sumsets.ell S) S.q -
        primIndexCount S.mult S.q S.rho (Sumsets.ell S) S.q := by
  rw [alpha_q_eq_level_count_sub_pq S hq,
    primIndexCount_eq_p S (j := S.q) hq (le_refl _)]
  rfl

lemma p_one_eq_one_add_levelTotal (S : NS) (hq : 2 ≤ S.q) :
    S.p 1 = 1 + levelTotal S.mult (Sumsets.ell S) 1 := by
  have h := (thm_carry S hq).2.2.1
  rw [h]
  have ha := alpha_eq_levelTotal S (by omega : 1 ≤ 1) (by omega : 1 < S.q)
  rw [ha]

/-- `w_i + rho` in terms of `ell i` and the remainder `(i + rho) mod m`. -/
lemma wOf_add_rho_eq (m q rho : ℕ) (ell : ℕ → ℕ) (hm0 : 0 < m) (hρ : rho < m)
    (hC : CarryKunzConds m q rho ell) {i : ℕ} (hi : i < m) :
    wOf m rho ell i + rho = m * ell i + (i + rho) % m := by
  have hεle : epsAt m rho i ≤ ell i := by
    by_cases hi0 : i = 0
    · subst i
      simp [hC.1, epsAt_zero m rho hm0 hρ]
    · have h1 : 1 ≤ i := by omega
      have := hC.2.2.1 i h1 hi
      omega
  have hε01 : epsAt m rho i = 0 ∨ epsAt m rho i = 1 := by
    have := epsAt_le_one m rho i
    omega
  unfold wOf
  rcases hε01 with hε | hε
  · rw [hε, Nat.sub_zero, Nat.add_assoc]
    have hlt : i + rho < m := by
      by_contra hge
      have hcond : m ≤ i % m + rho := by
        rw [Nat.mod_eq_of_lt hi]; omega
      unfold epsAt at hε
      simp [hcond] at hε
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · rw [hε]
    have hcond : m ≤ i % m + rho := by
      by_contra hnot
      unfold epsAt at hε
      simp [hnot] at hε
    rw [Nat.mod_eq_of_lt hi] at hcond
    have hrem : (i + rho) % m = i + rho - m := by
      rw [Nat.mod_eq_sub_mod hcond, Nat.mod_eq_of_lt (by omega)]
    rw [hrem]
    have hell : ell i = (ell i - 1) + 1 := by omega
    have hmul : m * ell i = m * (ell i - 1) + m := by
      calc m * ell i = m * ((ell i - 1) + 1) := congrArg (fun x => m * x) hell
        _ = m * (ell i - 1) + m := by rw [Nat.mul_add, Nat.mul_one]
    rw [hmul]
    omega

lemma ell_eq_of_aperyRep {m q rho : ℕ} {ell : ℕ → ℕ} {S : NS}
    (hm0 : 0 < m) (hρ : rho < m)
    (hmS : S.mult = m) (hρS : S.rho = rho)
    (hC : CarryKunzConds m q rho ell)
    (hw : ∀ i, i < m → ∀ hi : i < S.mult,
      S.aperyRep ⟨i, hi⟩ = wOf m rho ell i)
    {i : ℕ} (hi : i < m) : Sumsets.ell S i = ell i := by
  have hiS : i < S.mult := by rwa [hmS]
  have hwR : Sumsets.wRes S i = wOf m rho ell i := by
    unfold Sumsets.wRes
    have hfin : (⟨i % S.mult, Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) =
        ⟨i, hiS⟩ := by
      apply Fin.ext
      change i % S.mult = i
      rw [hmS, Nat.mod_eq_of_lt hi]
    rw [hfin]
    exact hw i hi hiS
  have hwrho := Sumsets.wRes_add_rho_eq S i
  rw [hwR, hmS, hρS, Nat.mod_eq_of_lt hi] at hwrho
  have hmod := wOf_add_rho_eq m q rho ell hm0 hρ hC hi
  rw [hmod] at hwrho
  have hmul : m * ell i = m * Sumsets.ell S i := Nat.add_right_cancel hwrho
  exact (Nat.mul_left_cancel hm0 hmul).symm

lemma levelTotal_congr_lt {m : ℕ} {ell ell' : ℕ → ℕ}
    (h : ∀ i < m, ell i = ell' i) (j : ℕ) :
    levelTotal m ell j = levelTotal m ell' j := by
  classical
  unfold levelTotal
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hℓ⟩
    exact ⟨hi, by rw [← h i hi]; exact hℓ⟩
  · rintro ⟨hi, hℓ⟩
    exact ⟨hi, by rw [h i hi]; exact hℓ⟩

lemma primIndexCount_congr_lt {m q rho : ℕ} {ell ell' : ℕ → ℕ}
    (h : ∀ i < m, ell i = ell' i) (j : ℕ) :
    primIndexCount m q rho ell j = primIndexCount m q rho ell' j := by
  classical
  unfold primIndexCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hℓ, hi1, him, hno⟩
    refine ⟨hi, by rw [← h i hi]; exact hℓ, hi1, him, ?_⟩
    rintro ⟨a, b, ha1, hb1, ham, hbm, hmod, heq⟩
    apply hno
    refine ⟨a, b, ha1, hb1, ham, hbm, hmod, ?_⟩
    calc (ell i : ℤ) = (ell' i : ℤ) := by rw [h i hi]
      _ = (ell' a : ℤ) + (ell' b : ℤ) + kappaAt m rho a b := heq
      _ = (ell a : ℤ) + (ell b : ℤ) + kappaAt m rho a b := by rw [h a ham, h b hbm]
  · rintro ⟨hi, hℓ, hi1, him, hno⟩
    refine ⟨hi, by rw [h i hi]; exact hℓ, hi1, him, ?_⟩
    rintro ⟨a, b, ha1, hb1, ham, hbm, hmod, heq⟩
    apply hno
    refine ⟨a, b, ha1, hb1, ham, hbm, hmod, ?_⟩
    calc (ell' i : ℤ) = (ell i : ℤ) := by rw [h i hi]
      _ = (ell a : ℤ) + (ell b : ℤ) + kappaAt m rho a b := heq
      _ = (ell' a : ℤ) + (ell' b : ℤ) + kappaAt m rho a b := by rw [h a ham, h b hbm]

/-- Forward direction of `cor:signature`: an actual semigroup gives its level
function as the required `ell`. -/
lemma signature_to_ell {m q rho : ℕ} {α p : ℕ → ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) (hρ : rho < m)
    (h : RealisedSignature m q rho α p) :
    ∃ ell : ℕ → ℕ, CarryKunzConds m q rho ell ∧
      LevelCounts m q rho ell α ∧ PrimitiveCounts m q rho ell p := by
  rcases h with ⟨S, hmS, hqS, hρS, hα, hp⟩
  have hqS2 : 2 ≤ S.q := by omega
  refine ⟨Sumsets.ell S, ?_, ?_, ?_⟩
  · rw [← hmS, ← hqS, ← hρS]
    exact carryKunzConds_of_NS S
  · refine ⟨?_, ?_, ?_⟩
    · have h0 := alpha_zero_eq_one S hqS2
      rw [hα 0 (by omega), h0]
    · intro j hj1 hjq
      rw [hα j (by omega)]
      simpa [hmS] using alpha_eq_levelTotal S hj1 (by omega)
    · rw [hα q (le_refl _)]
      have hqeq : S.alpha q = S.alpha S.q := by rw [hqS]
      rw [hqeq, alpha_q_eq_levelTotal_sub S hqS2]
      rw [hmS, hqS, hρS]
  · constructor
    · have h1 := p_one_eq_one_add_levelTotal S hqS2
      rw [hp 1 (by omega) (by omega), h1, hmS]
    · intro j hj2 hjq
      rw [hp j (by omega) hjq]
      have h := primIndexCount_eq_p S (j := j) hj2 (by omega)
      rw [h, hmS, hqS, hρS]

/-- Reverse direction of `cor:signature`: conditions (i)--(iii) construct a
semigroup whose signature is the one recorded by `ell`. -/
lemma ell_to_signature {m q rho : ℕ} {α p : ℕ → ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) (hρ : rho < m)
    (ell : ℕ → ℕ) (hC : CarryKunzConds m q rho ell)
    (hL : LevelCounts m q rho ell α) (hP : PrimitiveCounts m q rho ell p) :
    RealisedSignature m q rho α p := by
  rcases exists_NS_of_carryKunzConds (q := q) hm (by omega) hρ hC with
    ⟨S, hmS, hc, hqS, hρS, hw⟩
  have hm0 : 0 < m := by omega
  have hell : ∀ i < m, Sumsets.ell S i = ell i :=
    fun i hi => ell_eq_of_aperyRep hm0 hρ hmS hρS hC hw hi
  have hqS2 : 2 ≤ S.q := by omega
  have hlevel_eq : ∀ j : ℕ, levelTotal S.mult (Sumsets.ell S) j = levelTotal m ell j := by
    intro j
    rw [hmS]
    exact levelTotal_congr_lt hell j
  have hprim_eq : ∀ j : ℕ, primIndexCount S.mult S.q S.rho (Sumsets.ell S) j =
      primIndexCount m q rho ell j := by
    intro j
    rw [hmS, hqS, hρS]
    exact primIndexCount_congr_lt hell j
  refine ⟨S, hmS, hqS, hρS, ?_, ?_⟩
  · intro j hjq
    rcases hL with ⟨hL0, hLmid, hLq⟩
    by_cases hj0 : j = 0
    · subst j
      rw [hL0, alpha_zero_eq_one S hqS2]
    · by_cases hjlt : j < q
      · have hj1 : 1 ≤ j := by omega
        rw [hLmid j hj1 hjlt, ← hlevel_eq j]
        exact (alpha_eq_levelTotal S hj1 (by omega)).symm
      · have hjqeq : j = q := by omega
        subst j
        rw [hLq, ← hlevel_eq q, ← hprim_eq q]
        have halphaQ := alpha_q_eq_levelTotal_sub S hqS2
        rw [hqS] at halphaQ
        exact halphaQ.symm
  · intro j hj1 hjq
    by_cases hj1eq : j = 1
    · subst j
      rw [hP.1, ← hlevel_eq 1]
      exact (p_one_eq_one_add_levelTotal S hqS2).symm
    · have hj2 : 2 ≤ j := by omega
      rw [hP.2 j hj2 hjq, ← hprim_eq j]
      exact (primIndexCount_eq_p S hj2 (by omega)).symm

/-- **Paper 18 `cor:signature`** (with the corrected `q ≥ 2` restriction;
see the `q = 1` erratum of `thm:carry`). -/
theorem cor_signature (m q rho : ℕ) (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hρ : rho < m) (hρ2 : rho ≤ m - 2) (α p : ℕ → ℕ) :
    RealisedSignature m q rho α p ↔
      ∃ ell : ℕ → ℕ, CarryKunzConds m q rho ell ∧
        LevelCounts m q rho ell α ∧ PrimitiveCounts m q rho ell p := by
  constructor
  · intro h
    exact signature_to_ell hm hq hρ h
  · rintro ⟨ell, hC, hL, hP⟩
    exact ell_to_signature hm hq hρ ell hC hL hP

end NumericalSemigroup.Paper18Signature
