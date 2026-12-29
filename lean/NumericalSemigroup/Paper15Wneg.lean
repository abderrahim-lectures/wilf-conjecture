import NumericalSemigroup.Paper15Recalled
import NumericalSemigroup.Paper28Foundation

/-!
# Paper 15, Section 11: level-one concentrated semigroups and `W_neg` bounds

This module formalizes Definition `def:level1conc` and the general
level-one concentrated consequences `lem:Wfakeid`, `thm:Wnegidentity`,
`thm:Wnegquad`, `thm:Wnegpq`, `cor:Wnegm`, and `cor:Wnegq4`.  All proofs
use only the existing `NS` API and the recalled `cor:depth4allk`.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- Definition `def:level1conc`: `P ∩ L = {m} ∪ (m + Δ)` for a nonempty
`Δ ⊆ {1, …, m - ρ - 1}`. -/
def IsLevelOneConcentrated (S : NS) : Prop :=
  ∃ Δ : Finset ℕ,
    1 ≤ Δ.card ∧
    (∀ d ∈ Δ, 1 ≤ d ∧ d < S.mult - S.rho) ∧
    S.Pleft = insert S.mult (Δ.image (fun d => S.mult + d))

/-- `W_fake(S) = (A+1)|L| - c = n |L| - c`. -/
def Wfake (S : NS) : ℤ :=
  (nLeft S : ℤ) * (Lcard S : ℤ) - (S.conductor : ℤ)

/-- `B = ∑_{j=2}^{q-1} α_j` of Section 11. -/
def Bsum (S : NS) : ℕ :=
  ∑ j ∈ Finset.Icc 2 (S.q - 1), S.alpha j

/-- `C = ∑_{j=2}^{q-1} (q-j) α_j` of Section 11. -/
def Csum (S : NS) : ℕ :=
  ∑ j ∈ Finset.Icc 2 (S.q - 1), (S.q - j) * S.alpha j

/-- `m` is primitive. -/
lemma mult_isPrimitive (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos hsum
  have hyge := S.mult_le hy hypos
  have hzge := S.mult_le hz hzpos
  omega

lemma mult_mem_Pleft_of_q_ge_four (S : NS) (hq : 4 ≤ S.q) :
    S.mult ∈ S.Pleft := by
  refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 (mult_isPrimitive S), ?_⟩
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hmpos := S.mult_pos
  rw [hc]
  have : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult (by omega)
  omega

/-- `Plevel 1 = Pleft` for a level-one concentrated semigroup. -/
lemma levelOne_Plevel_one_eq_Pleft (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) :
    S.Plevel 1 = S.Pleft := by
  rcases hcone with ⟨Δ, hΔcard, hΔlt, hPleft⟩
  apply Finset.Subset.antisymm
  · intro x hx
    have hx' := (S.mem_Plevel).1 hx
    refine (S.mem_Pleft).2 ⟨hx'.2.2, ?_⟩
    have hlev := hx'.2.1
    have hc := S.conductor_eq_q_mul_sub_rho
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    have hsub : 2 * S.mult - S.rho ≤ S.q * S.mult - S.rho :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult (by omega)) S.rho
    have hxlt : x < 2 * S.mult - S.rho := hlev.2
    rw [hc]
    omega
  · intro x hx
    have hxP := (S.mem_Pleft).1 hx
    have hxprim := (S.mem_primitives).1 hxP.1
    rw [hPleft, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · refine (S.mem_Plevel).2 ⟨S.mult_mem, ?_, (S.mem_primitives).2 (mult_isPrimitive S)⟩
      unfold NS.inLevel
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      constructor <;> omega
    · rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdlt := (hΔlt d hd).2
      have hm := S.mult_pos
      have hr := S.rho_lt_mult
      refine (S.mem_Plevel).2 ⟨hxprim.1, ?_,
        (S.mem_primitives).2 hxprim⟩
      unfold NS.inLevel
      constructor <;> omega

/-- For a level-one concentrated semigroup, `p_1 = n = |P ∩ L|`. -/
lemma levelOne_p_one (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) :
    S.p 1 = nLeft S := by
  unfold NS.p
  rw [levelOne_Plevel_one_eq_Pleft S hq hcone]
  rfl

/-- For a level-one concentrated semigroup, `α_1 = n - 1`. -/
lemma levelOne_alpha_one (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) :
    S.alpha 1 = nLeft S - 1 := by
  have hq2 : 2 ≤ S.q := by omega
  have halpha := Paper7.lem_alpha S hq2
  have hp := levelOne_p_one S hq hcone
  omega

/-- For a level-one concentrated semigroup, all left primitive levels above
one vanish. -/
lemma levelOne_p_zero (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) {j : ℕ} (hj2 : 2 ≤ j)
    (hjq : j ≤ S.q - 1) : S.p j = 0 := by
  have hP1 := levelOne_Plevel_one_eq_Pleft S hq hcone
  have hsub : S.Plevel j ⊆ S.Plevel 1 := by
    intro x hx
    have hx' := (S.mem_Plevel).1 hx
    have hxP : x ∈ S.Pleft := by
      refine (S.mem_Pleft).2 ⟨hx'.2.2, ?_⟩
      have hlev := hx'.2.1
      have hc := S.conductor_eq_q_mul_sub_rho
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      have hle : (j + 1) * S.mult ≤ S.q * S.mult :=
        Nat.mul_le_mul_right S.mult (by omega)
      have hxlt : x < (j + 1) * S.mult - S.rho := hlev.2
      rw [hc]
      omega
    rw [hP1]
    exact hxP
  have hdisj := S.inLevel_disjoint (i := j) (j := 1) (show j ≠ 1 by omega)
  have hempty : S.Plevel j = ∅ := by
    ext x
    constructor
    · intro hx
      have h1 := hsub hx
      have hxlev := (S.mem_Plevel).1 hx |>.2.1
      have h1lev := (S.mem_Plevel).1 h1 |>.2.1
      have hmemj : x ∈ S.levelFinset j :=
        (S.mem_levelFinset).2 ⟨(S.mem_Plevel).1 hx |>.1, hxlev⟩
      have hmem1 : x ∈ S.levelFinset 1 :=
        (S.mem_levelFinset).2 ⟨(S.mem_Plevel).1 h1 |>.1, h1lev⟩
      exfalso
      exact Finset.disjoint_left.mp hdisj hmemj hmem1
    · intro hx; cases hx
  unfold NS.p
  rw [hempty]
  simp

/-- `W_fake = W - p_q |L| = W_0 - q p_q` (`lem:Wfakeid`). -/
lemma Wfake_id (S : NS) :
    Wfake S = S.W - (S.p S.q : ℤ) * (S.L.card : ℤ) ∧
    Wfake S = S.W0 - (S.q : ℤ) * (S.p S.q : ℤ) := by
  have he : (S.embeddingDim : ℤ) =
      (S.Pleft.card : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast S.embeddingDim_eq_Pleft_add_pq
  have hW : S.W = (S.Pleft.card : ℤ) * (S.L.card : ℤ) +
      (S.p S.q : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ) := by
    unfold NS.W
    rw [he]; ring
  have hW0eq : S.W0 = S.W - (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
    have h := S.wilf_eq_pq_add_W0
    linarith
  constructor
  · unfold Wfake nLeft Lcard
    linarith
  · unfold Wfake nLeft Lcard
    linarith

/-- `L = (q-1)n + 1 + C` and `m = n + B + α_q + p_q` for level-one
concentrated semigroups. -/
lemma levelOne_L_m_identities (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) :
    S.L.card = (S.q - 1) * nLeft S + 1 + Csum S ∧
    S.mult = nLeft S + Bsum S + S.alpha S.q + S.p S.q := by
  have hq2 : 2 ≤ S.q := by omega
  have h45 := Paper9.prop_45 S hq2
  have hL := h45.2.1
  have hα0 := h45.2.2
  have hα1 := levelOne_alpha_one S hq hcone
  have hrange : Finset.range S.q =
      ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 (S.q - 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (S.q - 1)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_Icc] at hj
    rcases hi with rfl | rfl <;> omega
  have hsumL : S.L.card =
      (S.q - 0) * S.alpha 0 + (S.q - 1) * S.alpha 1 + Csum S := by
    rw [hL, hrange, Finset.sum_union hdisj]
    unfold Csum
    have h01 : ∑ i ∈ ({0, 1} : Finset ℕ), (S.q - i) * S.alpha i =
        (S.q - 0) * S.alpha 0 + (S.q - 1) * S.alpha 1 := by
      simp
    rw [h01, add_assoc]
  have hnle : 1 ≤ nLeft S :=
    Finset.card_pos.mpr ⟨S.mult, mult_mem_Pleft_of_q_ge_four S hq⟩
  have hLnew : S.L.card = (S.q - 1) * nLeft S + 1 + Csum S := by
    rw [hsumL, hα0, hα1]
    have hq1 : 1 ≤ S.q := by omega
    have hstep : S.q * 1 + (S.q - 1) * (nLeft S - 1) =
        (S.q - 1) * nLeft S + 1 := by
      have hsub : S.q - 1 + 1 = S.q := Nat.sub_add_cancel hq1
      have hn1 : nLeft S - 1 + 1 = nLeft S := Nat.sub_add_cancel hnle
      nlinarith
    rw [Nat.sub_zero, hstep]
  have hH : Htot S = 1 + ∑ i ∈ Finset.Icc 1 (S.q - 1), S.alpha i := by
    unfold Htot Paper7.H
    have hq1 : 1 ≤ S.q := by omega
    have hsum_range : (∑ i ∈ Finset.range S.q, S.alpha i) =
        (∑ i ∈ Finset.range (S.q - 1), S.alpha (i + 1)) + S.alpha 0 := by
      have hqeq : S.q = (S.q - 1) + 1 := (Nat.sub_add_cancel hq1).symm
      conv_lhs => rw [hqeq]
      exact Finset.sum_range_succ' (fun i => S.alpha i) (S.q - 1)
    rw [hsum_range, hα0, add_comm]
    congr 1
    have hmap : (Finset.range (S.q - 1)).image (fun i => i + 1) =
        Finset.Icc 1 (S.q - 1) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨i, hi, rfl⟩; omega
      · intro hj; refine ⟨j - 1, ?_, ?_⟩ <;> omega
    rw [← hmap, Finset.sum_image]
    intro a ha b hb hab
    exact Nat.succ.inj hab
  have hsum1 : ∑ i ∈ Finset.Icc 1 (S.q - 1), S.alpha i =
      S.alpha 1 + Bsum S := by
    have hI1 : Finset.Icc 1 (S.q - 1) = insert 1 (Finset.Icc 2 (S.q - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by simp
    rw [hI1, Finset.sum_insert h1not]
    unfold Bsum
    ring
  have hHnew : Htot S = nLeft S + Bsum S := by
    rw [hH, hsum1, hα1]
    have htmp : 1 + (nLeft S - 1) = nLeft S := by
      rw [add_comm]
      exact Nat.sub_add_cancel hnle
    rw [← add_assoc, htmp]
  have hm := Paper7.lem_rewrite S hq2
  have hHnew' : Paper7.H S = nLeft S + Bsum S := hHnew
  rw [hm.1, hHnew']
  omega

/-- `thm:Wnegidentity`. -/
theorem Wneg_identity (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) :
    (S.q : ℤ) * (S.alpha S.q : ℤ) -
        ((S.q : ℤ) - 1) * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) =
      (nLeft S : ℤ) * (Csum S : ℤ) - (S.q : ℤ) * (Bsum S : ℤ) +
        (S.rho : ℤ) - S.W0 := by
  have hLm := levelOne_L_m_identities S hq hcone
  have hdq : S.dq = S.mult - S.p S.q := by
    have := S.p_q_add_dq
    omega
  have hLZ : (S.L.card : ℤ) =
      (S.q - 1 : ℕ) * (nLeft S : ℤ) + 1 + (Csum S : ℤ) := by
    exact_mod_cast hLm.1
  have hmZ : (S.mult : ℤ) =
      (nLeft S : ℤ) + (Bsum S : ℤ) + (S.alpha S.q : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast hLm.2
  have hq1 : 4 ≤ S.q := hq
  have hpq_le : S.p S.q ≤ S.mult := by
    have := S.p_q_add_dq
    omega
  have hdqZ : (S.dq : ℤ) = (S.mult : ℤ) - (S.p S.q : ℤ) := by
    rw [hdq, Nat.cast_sub hpq_le]
  unfold nLeft at hLZ hmZ ⊢
  unfold NS.W0
  rw [hLZ, hdqZ]
  have hqsub : ((S.q - 1 : ℕ) : ℤ) = (S.q : ℤ) - 1 := by
    have hq1 : 1 ≤ S.q := by omega
    rw [Nat.cast_sub hq1]
    norm_num
  push_cast
  rw [hqsub, hmZ]
  ring

/-- `thm:Wnegquad`. -/
theorem Wneg_quad (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) (hW : S.W < 0)
    (hnq : S.q ≤ nLeft S) :
    S.W0 < 0 ∧
      ((S.q : ℤ) - 1) * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) <
        (S.q : ℤ) * (S.alpha S.q : ℤ) ∧
      (S.q : ℤ) * (nLeft S : ℤ) +
          ((S.q : ℤ) - 1) * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) <
        (S.q : ℤ) * (S.mult : ℤ) := by
  have hLq : (S.q : ℤ) ≤ (S.L.card : ℤ) := by
    exact_mod_cast GeneralQ4Reductions.L_card_ge_q_NS S
  have hW0le : S.W0 ≤ S.W := by
    have h := S.wilf_eq_pq_add_W0
    have hpq : (0 : ℤ) ≤ (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
      apply mul_nonneg (by positivity)
      linarith
    linarith
  have hW0 : S.W0 < 0 := lt_of_le_of_lt hW0le hW
  have hCB : (Bsum S : ℤ) ≤ (Csum S : ℤ) := by
    unfold Bsum Csum
    have hle : ∑ j ∈ Finset.Icc 2 (S.q - 1), S.alpha j ≤
        ∑ j ∈ Finset.Icc 2 (S.q - 1), (S.q - j) * S.alpha j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hcoef : 1 ≤ S.q - j := by omega
      calc S.alpha j = 1 * S.alpha j := by rw [one_mul]
        _ ≤ (S.q - j) * S.alpha j := Nat.mul_le_mul_right _ hcoef
    exact_mod_cast hle
  have hB0 : (0 : ℤ) ≤ (Bsum S : ℤ) := by positivity
  have hnqZ : (S.q : ℤ) ≤ (nLeft S : ℤ) := by exact_mod_cast hnq
  have hdiff : (0 : ℤ) ≤ (nLeft S : ℤ) * (Csum S : ℤ) -
      (S.q : ℤ) * (Bsum S : ℤ) := by
    have hre : (nLeft S : ℤ) * (Csum S : ℤ) - (S.q : ℤ) * (Bsum S : ℤ) =
        (nLeft S : ℤ) * ((Csum S : ℤ) - (Bsum S : ℤ)) +
          ((nLeft S : ℤ) - (S.q : ℤ)) * (Bsum S : ℤ) := by ring
    rw [hre]
    exact add_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (by linarith) hB0)
  have hid := Wneg_identity S hq hcone
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  have hgt : ((S.q : ℤ) - 1) * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) <
      (S.q : ℤ) * (S.alpha S.q : ℤ) := by linarith
  have hmul : (S.q : ℤ) * (S.mult : ℤ) =
      (S.q : ℤ) * (nLeft S : ℤ) + (S.q : ℤ) * (Bsum S : ℤ) +
        (S.q : ℤ) * (S.alpha S.q : ℤ) + (S.q : ℤ) * (S.p S.q : ℤ) := by
    have hm := levelOne_L_m_identities S hq hcone
    have hmZ := congrArg (fun n : ℕ => (n : ℤ)) hm.2
    push_cast at hmZ
    rw [hmZ]; ring
  have hBq0 : (0 : ℤ) ≤ (S.q : ℤ) * (Bsum S : ℤ) := by positivity
  have hpq0 : (0 : ℤ) ≤ (S.q : ℤ) * (S.p S.q : ℤ) := by positivity
  refine ⟨hW0, hgt, ?_⟩
  linarith [hmul, hgt, hBq0, hpq0]

/-- Every positive `S`-element below `c+m` that is not a top-level primitive
is a sum of `k ≤ q` generators from `{m} ∪ (m+Δ)`, with offset sum at most
`k (m-ρ-1)`. -/
lemma exists_generator_sum (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) :
    ∀ w : ℕ, w ∈ S → w < S.conductor + S.mult →
      ¬ (w ∈ S.primitives ∧ S.conductor ≤ w) →
      ∃ k s : ℕ, w = k * S.mult + s ∧ k ≤ S.q ∧
        s ≤ k * (S.mult - S.rho - 1) := by
  rcases hcone with ⟨Δ, hΔcard, hΔlt, hPleft⟩
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hwS hwlt hnot
      by_cases hw0 : w = 0
      · subst w
        refine ⟨0, 0, ?_, ?_, ?_⟩
        · simp
        · omega
        · simp
      · have hwpos : 0 < w := Nat.pos_of_ne_zero hw0
        by_cases hp : S.IsPrimitive w
        · have hwc : w < S.conductor := by
            by_contra hge
            exact hnot ⟨(S.mem_primitives).2 hp, Nat.le_of_not_gt hge⟩
          have hmemP : w ∈ S.Pleft :=
            (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hp, hwc⟩
          rw [hPleft, Finset.mem_insert] at hmemP
          rcases hmemP with rfl | hmemP
          · refine ⟨1, 0, by simp, by omega, ?_⟩
            have hr := S.rho_lt_mult
            have hm := S.mult_pos
            omega
          · rcases Finset.mem_image.mp hmemP with ⟨d, hd, rfl⟩
            have hdle : d ≤ S.mult - S.rho - 1 := by
              have := (hΔlt d hd).2
              omega
            refine ⟨1, d, by ring, by omega, ?_⟩
            simpa using hdle
        · -- `w` is not primitive: decompose into two positive `S`-elements.
          unfold NS.IsPrimitive at hp
          have hnotimp : ¬ (w ∈ S ∧ 0 < w ∧
              ∀ y z, y ∈ S → z ∈ S → 0 < y → 0 < z → w ≠ y + z) := hp
          push_neg at hnotimp
          obtain ⟨y, z, hyS, hzS, hypos, hzpos, hsum⟩ :=
            hnotimp hwS hwpos
          have hy_lt : y < w := by omega
          have hz_lt : z < w := by omega
          have hy_lt_cm : y < S.conductor + S.mult := by omega
          have hz_lt_cm : z < S.conductor + S.mult := by omega
          have hy_not : ¬ (y ∈ S.primitives ∧ S.conductor ≤ y) := by
            rintro ⟨_, hyge⟩
            have hzge : S.mult ≤ z := S.mult_le hzS hzpos
            omega
          have hz_not : ¬ (z ∈ S.primitives ∧ S.conductor ≤ z) := by
            rintro ⟨_, hzge⟩
            have hyge : S.mult ≤ y := S.mult_le hyS hypos
            omega
          obtain ⟨ky, sy, hy_eq, hky, hsy⟩ :=
            ih y hy_lt hyS hy_lt_cm hy_not
          obtain ⟨kz, sz, hz_eq, hkz, hsz⟩ :=
            ih z hz_lt hzS hz_lt_cm hz_not
          have hkq : ky + kz ≤ S.q := by
            have hwge : (ky + kz) * S.mult ≤ w := by
              rw [hsum, hy_eq, hz_eq]
              have : (ky + kz) * S.mult = ky * S.mult + kz * S.mult := by ring
              omega
            have hc_le : S.conductor + S.mult ≤ (S.q + 1) * S.mult := by
              have hcr := S.conductor_add_rho
              have hr := S.rho_lt_mult
              have hm := S.mult_pos
              have hq1 : (S.q + 1) * S.mult = S.q * S.mult + S.mult := by ring
              omega
            have hlt : (ky + kz) * S.mult < (S.q + 1) * S.mult := by omega
            exact Nat.lt_succ_iff.mp (Nat.mul_lt_mul_right S.mult_pos |>.mp hlt)
          refine ⟨ky + kz, sy + sz, ?_, hkq, ?_⟩
          · rw [hsum, hy_eq, hz_eq]; ring
          · have hsy' : sy ≤ ky * (S.mult - S.rho - 1) := hsy
            have hsz' : sz ≤ kz * (S.mult - S.rho - 1) := hsz
            have hring : (ky + kz) * (S.mult - S.rho - 1) =
                ky * (S.mult - S.rho - 1) + kz * (S.mult - S.rho - 1) := by ring
            omega

/-- `thm:Wnegpq` in integer-safe form `p_q + 1 + q(τ-1) ≥ m`. -/
theorem Wneg_pq (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) :
    (S.mult : ℤ) ≤ (S.p S.q : ℤ) + 1 +
      (S.q : ℤ) * ((S.mult : ℤ) - (S.rho : ℤ) - 1) := by
  have hmpos := S.mult_pos
  let T : Finset ℕ := (S.Plevel S.q).image (fun x => x % S.mult)
  have hTsub : T ⊆ Finset.range S.mult := by
    intro r hr
    rw [Finset.mem_range]
    rw [Finset.mem_image] at hr
    rcases hr with ⟨x, -, rfl⟩
    exact Nat.mod_lt _ hmpos
  -- every residue outside `T` has a generator-sum representative
  have hsub : (Finset.range S.mult \ T) ⊆
      (Finset.range (S.q * (S.mult - S.rho - 1) + 1)).image
        (fun s => s % S.mult) := by
    intro r hr
    rw [Finset.mem_sdiff] at hr
    obtain ⟨hrrange, hrnot⟩ := hr
    have hrm : r < S.mult := Finset.mem_range.mp hrrange
    let w := Paper9.aperyW S r
    have hwmod : w % S.mult = r := Paper9.aperyW_mod (S := S) (r := r) hrm
    have hwmem : w ∈ S := Paper9.aperyW_mem (S := S) (r := r) hrm
    have hwapery : w ∈ S.apery := Paper9.aperyW_apery (S := S) (r := r) hrm
    have hwlt : w < S.conductor + S.mult := by
      have hle := S.apery_le_frob_add_mult hwapery
      unfold NS.conductor
      omega
    have hnotTop : ¬ (w ∈ S.primitives ∧ S.conductor ≤ w) := by
      rintro ⟨hprim, hge⟩
      have hlev : S.inLevel S.q w := (S.inLevel_q_iff).2 ⟨hge, hwlt⟩
      have hmemP : w ∈ S.Plevel S.q :=
        (S.mem_Plevel).2 ⟨hwmem, hlev, hprim⟩
      exact hrnot (Finset.mem_image.mpr ⟨w, hmemP, hwmod⟩)
    obtain ⟨k, s, hw_eq, hk, hs⟩ :=
      exists_generator_sum S hq hcone w hwmem hwlt hnotTop
    have hs_bound : s ≤ S.q * (S.mult - S.rho - 1) := by
      have h1 : s ≤ k * (S.mult - S.rho - 1) := hs
      have h2 : k * (S.mult - S.rho - 1) ≤
          S.q * (S.mult - S.rho - 1) := Nat.mul_le_mul_right _ hk
      omega
    refine Finset.mem_image.mpr ⟨s, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · have hmod : w % S.mult = s % S.mult := by
        rw [hw_eq]
        exact Nat.mul_add_mod_self_right k S.mult s
      rw [← hwmod, hmod]
  have hcard_sub : (Finset.range S.mult \ T).card ≤
      S.q * (S.mult - S.rho - 1) + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 : ((Finset.range (S.q * (S.mult - S.rho - 1) + 1)).image
        (fun s => s % S.mult)).card ≤
        (Finset.range (S.q * (S.mult - S.rho - 1) + 1)).card :=
      Finset.card_image_le
    rw [Finset.card_range] at h2
    omega
  have hTcard : T.card ≤ S.p S.q := by
    unfold NS.p
    exact Finset.card_image_le
  have hdiff_card : (Finset.range S.mult \ T).card =
      S.mult - T.card := by
    rw [Finset.card_sdiff, Finset.card_range, Finset.inter_eq_left.mpr hTsub]
  have hp_le : S.p S.q ≤ S.mult := by
    have := S.p_q_add_dq
    omega
  have hnat : S.mult ≤ S.p S.q + 1 + S.q * (S.mult - S.rho - 1) := by
    omega
  have hnatZ : (S.mult : ℤ) ≤
      ((S.p S.q + 1 + S.q * (S.mult - S.rho - 1) : ℕ) : ℤ) := by
    exact_mod_cast hnat
  push_cast at hnatZ
  -- `S.mult - S.rho - 1` cast
  have hsub1 : ((S.mult - S.rho - 1 : ℕ) : ℤ) =
      (S.mult : ℤ) - (S.rho : ℤ) - 1 := by
    have h1 : S.rho + 1 ≤ S.mult := by
      have := S.rho_lt_mult
      omega
    have hrew : S.mult - S.rho - 1 = S.mult - (S.rho + 1) := by omega
    rw [hrew, Nat.cast_sub h1]
    push_cast
    ring
  rw [hsub1] at hnatZ
  exact hnatZ

/-- `cor:Wnegm`. -/
theorem Wneg_m (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) (hW : S.W < 0) :
    (S.mult : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) <
      (S.L.card : ℤ) * ((S.q : ℤ) * ((S.mult : ℤ) - (S.rho : ℤ)) -
        (S.q : ℤ) + 1 - (nLeft S : ℤ)) := by
  have hpq := Wneg_pq S hq hcone
  have hcZ : (S.conductor : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) S.conductor_add_rho
    push_cast at h
    linarith
  have hWdef : S.W = (S.embeddingDim : ℤ) * (S.L.card : ℤ) -
      (S.conductor : ℤ) := rfl
  have hWlt : (S.embeddingDim : ℤ) * (S.L.card : ℤ) <
      (S.q : ℤ) * (S.mult : ℤ) := by
    have hr : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
    rw [hWdef, hcZ] at hW
    linarith
  have he : (S.embeddingDim : ℤ) =
      (nLeft S : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast S.embeddingDim_eq_Pleft_add_pq
  have hLnonneg : (0 : ℤ) ≤ (S.L.card : ℤ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hpq hLnonneg
  -- `(n+p_q)L < q m` and `p_q L ≥ L(m - q(τ-1) - 1)`
  have hpqL : (S.p S.q : ℤ) * (S.L.card : ℤ) ≥
      ((S.mult : ℤ) - (S.q : ℤ) * ((S.mult : ℤ) - (S.rho : ℤ) - 1) - 1) *
        (S.L.card : ℤ) := by
    have htmp := mul_le_mul_of_nonneg_right hpq hLnonneg
    nlinarith
  have hWsplit : (S.embeddingDim : ℤ) * (S.L.card : ℤ) =
      (nLeft S : ℤ) * (S.L.card : ℤ) +
        (S.p S.q : ℤ) * (S.L.card : ℤ) := by
    rw [he]; ring
  nlinarith [hWlt, hWsplit, hpqL, hLnonneg]

/-- `cor:Wnegq4`. -/
theorem Wneg_q4 (S : NS) (hq4 : S.q = 4)
    (hcone : IsLevelOneConcentrated S) (hW : S.W < 0) :
    (S.rho : ℤ) < (Nat.choose (nLeft S) 3 : ℤ) ∧
    (4 : ℤ) * (S.alpha 4 : ℤ) >
      (3 : ℤ) * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) +
        (2 * (nLeft S : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((nLeft S : ℤ) - 4) * (S.alpha 3 : ℤ) + (S.rho : ℤ) := by
  have hq : 4 ≤ S.q := by omega
  have hp1 := levelOne_p_one S hq hcone
  have hp2 := levelOne_p_zero S hq hcone (j := 2) (by omega) (by omega)
  have hp3 := levelOne_p_zero S hq hcone (j := 3) (by omega) (by omega)
  have hall := cor_depth4allk S hq4 (nLeft S) hp1 hp2 hp3
  have hW0lt : S.W0 < 0 := by
    have hLq : (S.q : ℤ) ≤ (S.L.card : ℤ) := by
      exact_mod_cast GeneralQ4Reductions.L_card_ge_q_NS S
    have h := S.wilf_eq_pq_add_W0
    have hpq : (0 : ℤ) ≤ (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
      apply mul_nonneg (by positivity); linarith
    linarith
  have hrho_lt : (S.rho : ℤ) < (Nat.choose (nLeft S) 3 : ℤ) := by
    linarith
  constructor
  · exact hrho_lt
  · have hid := Wneg_identity S hq hcone
    have hB : Bsum S = S.alpha 2 + S.alpha 3 := by
      unfold Bsum
      rw [hq4]
      have hI : Finset.Icc 2 (4 - 1) = {2, 3} := by decide
      rw [hI]
      simp [Finset.sum_insert, Finset.sum_singleton]
    have hC : Csum S = 2 * S.alpha 2 + S.alpha 3 := by
      unfold Csum
      rw [hq4]
      have hI : Finset.Icc 2 (4 - 1) = {2, 3} := by decide
      rw [hI]
      simp [Finset.sum_insert, Finset.sum_singleton]
    rw [hq4, hB, hC] at hid
    push_cast at hid
    -- `hid`: `4 * alpha_q - 3 n (n-1) = n (2a2+a3) - 4(a2+a3) + rho - W0`
    nlinarith [hid, hW0lt]

/-! ## Paper-label aliases -/

/-- Lemma `lem:Wfakeid`. -/
theorem thm_Wfakeid (S : NS) :
    Wfake S = S.W - (S.p S.q : ℤ) * (S.L.card : ℤ) ∧
    Wfake S = S.W0 - (S.q : ℤ) * (S.p S.q : ℤ) :=
  Wfake_id S

/-- Theorem `thm:Wnegidentity`. -/
theorem thm_Wnegidentity (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) :
    (S.q : ℤ) * (S.alpha S.q : ℤ) -
        ((S.q : ℤ) - 1) * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) =
      (nLeft S : ℤ) * (Csum S : ℤ) - (S.q : ℤ) * (Bsum S : ℤ) +
        (S.rho : ℤ) - S.W0 :=
  Wneg_identity S hq hcone

/-- Theorem `thm:Wnegquad`. -/
theorem thm_Wnegquad (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) (hW : S.W < 0)
    (hnq : S.q ≤ nLeft S) :
    S.W0 < 0 ∧
      ((S.q : ℤ) - 1) * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) <
        (S.q : ℤ) * (S.alpha S.q : ℤ) ∧
      (S.q : ℤ) * (nLeft S : ℤ) +
          ((S.q : ℤ) - 1) * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) <
        (S.q : ℤ) * (S.mult : ℤ) :=
  Wneg_quad S hq hcone hW hnq

/-- Theorem `thm:Wnegpq`. -/
theorem thm_Wnegpq (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) :
    (S.mult : ℤ) ≤ (S.p S.q : ℤ) + 1 +
      (S.q : ℤ) * ((S.mult : ℤ) - (S.rho : ℤ) - 1) :=
  Wneg_pq S hq hcone

/-- Corollary `cor:Wnegm`. -/
theorem cor_Wnegm (S : NS) (hq : 4 ≤ S.q)
    (hcone : IsLevelOneConcentrated S) (hW : S.W < 0) :
    (S.mult : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) <
      (S.L.card : ℤ) * ((S.q : ℤ) * ((S.mult : ℤ) - (S.rho : ℤ)) -
        (S.q : ℤ) + 1 - (nLeft S : ℤ)) :=
  Wneg_m S hq hcone hW

/-- Corollary `cor:Wnegq4`. -/
theorem cor_Wnegq4 (S : NS) (hq4 : S.q = 4)
    (hcone : IsLevelOneConcentrated S) (hW : S.W < 0) :
    (S.rho : ℤ) < (Nat.choose (nLeft S) 3 : ℤ) ∧
    (4 : ℤ) * (S.alpha 4 : ℤ) >
      (3 : ℤ) * (nLeft S : ℤ) * ((nLeft S : ℤ) - 1) +
        (2 * (nLeft S : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((nLeft S : ℤ) - 4) * (S.alpha 3 : ℤ) + (S.rho : ℤ) :=
  Wneg_q4 S hq4 hcone hW

end

end Paper15
end NumericalSemigroup
