import Mathlib
import NumericalSemigroup.GeneralQ4Reductions
import NumericalSemigroup.ConcentratedAudit
import NumericalSemigroup.N2FinalConditional

/-!
# General top-layer transfer (`lem:toplayer` of Paper 5)

This file formalises the top-layer transfer reduction of
`papers/wilf-general-profiles.tex`, Lemma `lem:toplayer`, valid at every depth
`q >= 4`.

Given a numerical semigroup `S` of depth `q >= 4`, let
`A = Pleft(S) \ Plevel(q-1)` be the primitive elements below the top strip of
the conductor interval.  We form the cutoff semigroup
`U = <A> ∪ [c,∞)` and prove:

* `U` has the same multiplicity, conductor, depth and `rho` as `S`;
* its profile is `(p_1,...,p_{q-2},0)`;
* `|L(S)| = |L(U)| + p_{q-1}` and `|Pleft(S)| = |Pleft(U)| + p_{q-1}`;
* `d_q(S) - d_q(U) <= p_{q-1}(p_1+p_2)`;
* `|L(S)| >= 1 + (q-1) p_1 + (q-2) p_2 + p_{q-1}` via three chains;
* `W0(S) - W0(U) + Phi_q(k) - Phi_q(n) >= s(3s+1)/2 >= 2`.

Here `Phi_q` is `NumericalSemigroup.FinalConditional.Phi`, the integer
binomial form used in the project.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace TopLayerGeneral

open Section5
open GeneralQ4Reductions

noncomputable section

/-! ## The `Phi_q` difference -/

/-- For `q >= 4`, `Phi_q(k) - Phi_q(k+s)` is at least the difference of the
cubic binomial terms, because the remaining binomial sum is nondecreasing. -/
lemma phi_diff_ge_choose (q k s : ℕ) (hq : 4 ≤ q) :
    (Nat.choose (k + s) 3 : ℤ) - (Nat.choose k 3 : ℤ) ≤
      FinalConditional.Phi q k - FinalConditional.Phi q (k + s) := by
  unfold FinalConditional.Phi
  have hsum :
      (∑ r ∈ Finset.Ico 4 q, (Nat.choose (k + r - 2) r : ℤ))
        ≤ ∑ r ∈ Finset.Ico 4 q, (Nat.choose (k + s + r - 2) r : ℤ) := by
    apply Finset.sum_le_sum
    intro r hr
    have h4 : 4 ≤ r := (Finset.mem_Ico.mp hr).1
    exact Int.ofNat_le.mpr (Nat.choose_le_choose r (by omega))
  linarith

/-- The elementary lower bound for `C(k+s,3) - C(k,3)`:
`C(k+s,3) - C(k,3) = s C(k,2) + k C(s,2) + C(s,3)`
`>= s(k-1) + C(s,2) = s k + s(s-1)/2 - s` for `k >= 1`. -/
lemma choose_three_diff_ge_Q (k s : ℕ) (hk : 1 ≤ k) :
    (s : ℚ) * (k : ℚ) + (s : ℚ) * ((s : ℚ) - 1) / 2 - (s : ℚ) ≤
      (Nat.choose (k + s) 3 : ℚ) - (Nat.choose k 3 : ℚ) := by
  have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hsQ : (0 : ℚ) ≤ (s : ℚ) := by positivity
  -- Vandermonde decomposition of the two cubic binomials.
  have hvand :
      (Nat.choose (k + s) 3 : ℚ) - (Nat.choose k 3 : ℚ) =
        (s : ℚ) * (Nat.choose k 2 : ℚ) +
          (k : ℚ) * (Nat.choose s 2 : ℚ) + (Nat.choose s 3 : ℚ) := by
    rw [ConcentratedAudit.cast_choose_three,
      ConcentratedAudit.cast_choose_three,
      ConcentratedAudit.cast_choose_two,
      ConcentratedAudit.cast_choose_two,
      ConcentratedAudit.cast_choose_three]
    push_cast
    ring
  -- `C(k,2) >= k-1` for `k >= 1` (equality at `k=1,2`).
  have hck2 : (k : ℚ) - 1 ≤ (Nat.choose k 2 : ℚ) := by
    rw [ConcentratedAudit.cast_choose_two]
    rcases eq_or_lt_of_le hk with hk1 | hkgt
    · have hk1' : k = 1 := hk1.symm
      subst k
      norm_num
    · have hk2n : 2 ≤ k := Nat.succ_le_of_lt hkgt
      have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2n
      nlinarith
  have hcs2 : (0 : ℚ) ≤ (Nat.choose s 2 : ℚ) := by positivity
  have hcs3 : (0 : ℚ) ≤ (Nat.choose s 3 : ℚ) := by positivity
  have hm1 : (s : ℚ) * ((k : ℚ) - 1) ≤
      (s : ℚ) * (Nat.choose k 2 : ℚ) :=
    mul_le_mul_of_nonneg_left hck2 hsQ
  have hm2 : (Nat.choose s 2 : ℚ) ≤
      (k : ℚ) * (Nat.choose s 2 : ℚ) := by
    calc
      (Nat.choose s 2 : ℚ) = 1 * (Nat.choose s 2 : ℚ) := by ring
      _ ≤ (k : ℚ) * (Nat.choose s 2 : ℚ) :=
        mul_le_mul_of_nonneg_right hkQ hcs2
  have hs2 : (Nat.choose s 2 : ℚ) = (s : ℚ) * ((s : ℚ) - 1) / 2 :=
    ConcentratedAudit.cast_choose_two s
  rw [hvand]
  linarith [hm1, hm2, hcs3, hs2]

/-- Rational form of the `Phi_q` difference lower bound. -/
lemma phi_diff_ge_linear_Q (q k s : ℕ) (hk : 1 ≤ k) (hq : 4 ≤ q) :
    (s : ℚ) * (k : ℚ) + (s : ℚ) * ((s : ℚ) - 1) / 2 - (s : ℚ) ≤
      ((FinalConditional.Phi q k : ℤ) : ℚ) -
        ((FinalConditional.Phi q (k + s) : ℤ) : ℚ) := by
  have hZ := phi_diff_ge_choose q k s hq
  have hQ : ((Nat.choose (k + s) 3 : ℤ) : ℚ) - ((Nat.choose k 3 : ℤ) : ℚ) ≤
      ((FinalConditional.Phi q k : ℤ) : ℚ) -
        ((FinalConditional.Phi q (k + s) : ℤ) : ℚ) := by
    exact_mod_cast hZ
  have hlin := choose_three_diff_ge_Q k s hk
  push_cast at hQ
  linarith

/-- Pure integer form of the `Δ >= s(1+s-b)` lower bound. -/
lemma delta_arith (q s k p1 b ell delta : ℤ)
    (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hδle : delta ≤ s * (p1 + b))
    (hL : 1 + p1 * (q - 1) + b * (q - 2) + s ≤ ell)
    (hk : p1 + b ≤ k) :
    s * (1 + s - b) ≤ s * (ell + k) - q * delta := by
  have hqδ : q * delta ≤ q * (s * (p1 + b)) :=
    mul_le_mul_of_nonneg_left hδle hq
  have hLk : 1 + p1 * (q - 1) + b * (q - 2) + s + k ≤ ell + k := by linarith
  have hsmul : s * (1 + p1 * (q - 1) + b * (q - 2) + s + k) ≤ s * (ell + k) :=
    mul_le_mul_of_nonneg_left hLk hs
  have hprod : 0 ≤ s * (k - p1 - b) := mul_nonneg hs (by linarith)
  nlinarith [hqδ, hsmul, hprod]

/-! ## The final top-layer arithmetic transfer -/

/-- If `Δ >= s(1+s-b)` and `k >= b+1` and `s >= 1`, then
`Δ + Phi_q(k) - Phi_q(k+s) >= s(3s+1)/2 >= 2`. -/
theorem toplayer_arith (q k s b : ℕ) (Δ : ℤ) (hq : 4 ≤ q) (hs : 1 ≤ s)
    (hb : b + 1 ≤ k)
    (hΔ : (s : ℤ) * (1 + (s : ℤ) - (b : ℤ)) ≤ Δ) :
    (s : ℚ) * (3 * (s : ℚ) + 1) / 2 ≤
        (Δ : ℚ) + ((FinalConditional.Phi q k : ℤ) : ℚ) -
          ((FinalConditional.Phi q (k + s) : ℤ) : ℚ) ∧
      (2 : ℚ) ≤
        (Δ : ℚ) + ((FinalConditional.Phi q k : ℤ) : ℚ) -
          ((FinalConditional.Phi q (k + s) : ℤ) : ℚ) := by
  have hk1 : 1 ≤ k := by omega
  have hΔQ : (s : ℚ) * (1 + (s : ℚ) - (b : ℚ)) ≤ (Δ : ℚ) := by
    exact_mod_cast hΔ
  have hphi := phi_diff_ge_linear_Q q k s hk1 hq
  have hsQ : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
  have hkQ : (b : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hb
  have hlin :
      (s : ℚ) * (1 + (s : ℚ) - (b : ℚ)) +
          ((s : ℚ) * (k : ℚ) + (s : ℚ) * ((s : ℚ) - 1) / 2 - (s : ℚ))
        ≤ (Δ : ℚ) + (((FinalConditional.Phi q k : ℤ) : ℚ) -
            ((FinalConditional.Phi q (k + s) : ℤ) : ℚ)) := by
    linarith
  have hprod : (0 : ℚ) ≤ (s : ℚ) * ((k : ℚ) - (b : ℚ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hmain :
      (s : ℚ) * (3 * (s : ℚ) + 1) / 2 ≤
        (Δ : ℚ) + ((FinalConditional.Phi q k : ℤ) : ℚ) -
          ((FinalConditional.Phi q (k + s) : ℤ) : ℚ) := by
    nlinarith [hlin, hprod]
  have hs2 : (2 : ℚ) ≤ (s : ℚ) * (3 * (s : ℚ) + 1) / 2 := by
    have hfac : (0 : ℚ) ≤ ((s : ℚ) - 1) * (3 * (s : ℚ) + 4) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hfac]
  exact ⟨hmain, le_trans hs2 hmain⟩


/-! ## Basic level and Pleft facts -/

/-- Primitive elements in level `j` lie below the conductor when `j <= q-1`. -/
lemma Plevel_lt_conductor_gen {S : NS} (hq : 1 ≤ S.q) {j x : ℕ}
    (hj : j ≤ S.q - 1) (hx : x ∈ S.Plevel j) : x < S.conductor := by
  have hlev : S.inLevel j x := ((S.mem_Plevel).1 hx).2.1
  unfold NS.inLevel at hlev
  have hup := hlev.2
  have hc := S.conductor_eq_q_mul_sub_rho
  have hmul : (j + 1) * S.mult ≤ S.q * S.mult :=
    Nat.mul_le_mul_right S.mult (by omega)
  have hsub : (j + 1) * S.mult - S.rho ≤ S.q * S.mult - S.rho :=
    Nat.sub_le_sub_right hmul S.rho
  rw [hc]
  exact lt_of_lt_of_le hup hsub

/-- Every primitive element below the conductor lies in one of the levels
`1,...,q-1`. -/
lemma Pleft_eq_biUnion_Plevel_gen (S : NS) (hq : 1 ≤ S.q) :
    S.Pleft = (Finset.Icc 1 (S.q - 1)).biUnion S.Plevel := by
  classical
  ext x
  constructor
  · intro hx
    rcases (S.mem_Pleft).1 hx with ⟨hxprimMem, hxltc⟩
    have hxprim := (S.mem_primitives).1 hxprimMem
    have hxS := hxprim.1
    have hxpos := hxprim.2.1
    let j := (x + S.rho) / S.mult
    have hm := S.mult_pos
    have hdiv := Nat.div_add_mod (x + S.rho) S.mult
    have hmod := Nat.mod_lt (x + S.rho) hm
    have hj : j * S.mult + (x + S.rho) % S.mult = x + S.rho := by
      simpa [j, Nat.mul_comm] using hdiv
    have hxceq : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
    have hmx : S.mult ≤ x := S.mult_le hxS hxpos
    have hjlt : j < S.q := by
      rw [Nat.div_lt_iff_lt_mul hm]
      omega
    have hj1 : 1 ≤ j := by
      rw [Nat.le_div_iff_mul_le hm]
      simp only [one_mul]
      omega
    have hin : S.inLevel j x := by
      unfold NS.inLevel
      have := S.rho_lt_mult
      have hstep : (j + 1) * S.mult = j * S.mult + S.mult := by ring
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩,
      (S.mem_Plevel).2 ⟨hxS, hin, hxprimMem⟩⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    rcases Finset.mem_Icc.mp hj with ⟨_hj1, hjq⟩
    exact (S.mem_Pleft).2 ⟨((S.mem_Plevel).1 hxj).2.2,
      Plevel_lt_conductor_gen hq hjq hxj⟩

/-- The minimal generator `m` is a left primitive for every depth `q >= 4`. -/
lemma mult_mem_Pleft_gen {S : NS} (hq : 4 ≤ S.q) : S.mult ∈ S.Pleft := by
  refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 (GeneralQ4Reductions.mult_isPrimitive S), ?_⟩
  have hc := S.conductor_eq_q_mul_sub_rho
  have hmul : 4 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  rw [hc]
  omega

/-! ## The cutoff semigroup `U = <P_1 ∪ ... ∪ P_{q-2}> ∪ [c,∞)` -/

/-- The top-layer primitive set `P_{q-1}`. -/
noncomputable def topPrims (S : NS) : Finset ℕ :=
  S.Plevel (S.q - 1)

/-- The retained primitive set `Pleft \ P_{q-1}`. -/
noncomputable def lowPrims (S : NS) : Finset ℕ :=
  S.Pleft \ topPrims S

lemma mem_lowPrims {S : NS} {x : ℕ} :
    x ∈ lowPrims S ↔ x ∈ S.Pleft ∧ x ∉ topPrims S := by
  unfold lowPrims
  exact Finset.mem_sdiff

lemma lowPrims_mem_S {S : NS} {x : ℕ} (hx : x ∈ lowPrims S) : x ∈ S := by
  exact ((S.mem_primitives).1 ((S.mem_Pleft).1 (Finset.mem_sdiff.mp hx).1).1).1

lemma lowPrims_ge_mult {S : NS} {x : ℕ} (hx : x ∈ lowPrims S) : S.mult ≤ x := by
  have hp := (S.mem_primitives).1 ((S.mem_Pleft).1 (Finset.mem_sdiff.mp hx).1).1
  exact S.mult_le hp.1 hp.2.1

lemma lowPrims_primitive {S : NS} {x : ℕ} (hx : x ∈ lowPrims S) : S.IsPrimitive x :=
  (S.mem_primitives).1 ((S.mem_Pleft).1 (Finset.mem_sdiff.mp hx).1).1

lemma lowPrims_lt_conductor {S : NS} {x : ℕ} (hx : x ∈ lowPrims S) :
    x < S.conductor :=
  ((S.mem_Pleft).1 (Finset.mem_sdiff.mp hx).1).2

lemma topPrims_subset_Pleft {S : NS} (hq : 4 ≤ S.q) :
    topPrims S ⊆ S.Pleft := by
  intro x hx
  exact (S.mem_Pleft).2 ⟨((S.mem_Plevel).1 hx).2.2,
    Plevel_lt_conductor_gen (by omega) (j := S.q - 1) (le_refl _) hx⟩

/-- The retained primitive set is exactly `P_1 ∪ ... ∪ P_{q-2}`. -/
lemma lowPrims_eq_biUnion_Plevel (S : NS) (hq : 4 ≤ S.q) :
    lowPrims S = (Finset.Icc 1 (S.q - 2)).biUnion S.Plevel := by
  classical
  have hP : S.Pleft = (Finset.Icc 1 (S.q - 1)).biUnion S.Plevel :=
    Pleft_eq_biUnion_Plevel_gen S (by omega)
  ext x
  rw [mem_lowPrims]
  constructor
  · intro ⟨hxP, hxnotTop⟩
    have hx' : x ∈ (Finset.Icc 1 (S.q - 1)).biUnion S.Plevel := by
      rwa [← hP]
    rcases Finset.mem_biUnion.mp hx' with ⟨j, hj, hxj⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjq⟩
    have hne : j ≠ S.q - 1 := by
      intro heq
      have hxTop : x ∈ topPrims S := by
        dsimp [topPrims]
        simpa [heq] using hxj
      exact hxnotTop hxTop
    have hjle : j ≤ S.q - 2 := by omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjle⟩, hxj⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    have hxP : x ∈ S.Pleft := by
      have hxj' : x ∈ (Finset.Icc 1 (S.q - 1)).biUnion S.Plevel :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hxj⟩
      rw [hP]
      exact hxj'
    have hnotTop : x ∉ topPrims S := by
      intro htop
      have heq : j = S.q - 1 :=
        inLevel_unique (Plevel_inLevel hxj) (Plevel_inLevel htop)
      omega
    exact ⟨hxP, hnotTop⟩

lemma mult_mem_lowPrims {S : NS} (hq : 4 ≤ S.q) : S.mult ∈ lowPrims S := by
  have hP : S.mult ∈ S.Pleft := mult_mem_Pleft_gen hq
  have hnotTop : S.mult ∉ topPrims S := by
    intro htop
    have hm1 : S.mult ∈ S.Plevel 1 := GeneralQ4Reductions.mult_mem_Plevel_one S S.q_pos
    have heq : (1 : ℕ) = S.q - 1 :=
      inLevel_unique ((S.mem_Plevel).1 hm1).2.1 ((S.mem_Plevel).1 htop).2.1
    omega
  exact Finset.mem_sdiff.mpr ⟨hP, hnotTop⟩

/-- The cutoff semigroup `U = <lowPrims> ∪ [c,∞)`. -/
noncomputable def topNS (S : NS) (hq : 4 ≤ S.q) : NS :=
  cutoffNS S (lowPrims S)
    (fun _a ha => lowPrims_mem_S ha)
    (fun _a ha => lowPrims_ge_mult ha)

lemma topNS_subset (S : NS) (hq : 4 ≤ S.q) :
    ∀ {n : ℕ}, n ∈ topNS S hq → n ∈ S :=
  cutoffNS_subset S (lowPrims S) (fun _a ha => lowPrims_mem_S ha)
    (fun _a ha => lowPrims_ge_mult ha)

lemma topNS_mem_iff (S : NS) (hq : 4 ≤ S.q) {n : ℕ} :
    n ∈ topNS S hq ↔
      S.conductor ≤ n ∨ ∃ j : ℕ, n ∈ sumExact (lowPrims S) j :=
  mem_cutoffNS S (lowPrims S) (fun _a ha => lowPrims_mem_S ha)
    (fun _a ha => lowPrims_ge_mult ha)

lemma topNS_conductor (S : NS) (hq : 4 ≤ S.q) :
    (topNS S hq).conductor = S.conductor :=
  cutoffNS_conductor S (lowPrims S) (fun _a ha => lowPrims_mem_S ha)
    (fun _a ha => lowPrims_ge_mult ha)

lemma topNS_mult (S : NS) (hq : 4 ≤ S.q) :
    (topNS S hq).mult = S.mult :=
  cutoffNS_mult S (lowPrims S) (fun _a ha => lowPrims_mem_S ha)
    (fun _a ha => lowPrims_ge_mult ha) (mult_mem_lowPrims hq)

lemma topNS_q (S : NS) (hq : 4 ≤ S.q) :
    (topNS S hq).q = S.q :=
  cutoffNS_q S (lowPrims S) (fun _a ha => lowPrims_mem_S ha)
    (fun _a ha => lowPrims_ge_mult ha) (mult_mem_lowPrims hq)

lemma topNS_rho (S : NS) (hq : 4 ≤ S.q) :
    (topNS S hq).rho = S.rho :=
  cutoffNS_rho S (lowPrims S) (fun _a ha => lowPrims_mem_S ha)
    (fun _a ha => lowPrims_ge_mult ha) (mult_mem_lowPrims hq)

lemma topNS_Pleft (S : NS) (hq : 4 ≤ S.q) :
    (topNS S hq).Pleft = lowPrims S :=
  cutoffNS_Pleft_eq S (lowPrims S) (fun _a ha => lowPrims_mem_S ha)
    (fun _a ha => lowPrims_ge_mult ha)
    (fun _a ha => lowPrims_lt_conductor ha)
    (fun _a ha => lowPrims_primitive ha)

/-- Level-`j` primitives for `j <= q-2` are unchanged. -/
lemma topNS_Plevel_eq (S : NS) (hq : 4 ≤ S.q) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ S.q - 2) :
    (topNS S hq).Plevel j = S.Plevel j := by
  classical
  set T := topNS S hq
  have hTm : T.mult = S.mult := topNS_mult S hq
  have hTr : T.rho = S.rho := topNS_rho S hq
  have hTc : T.conductor = S.conductor := topNS_conductor S hq
  have hTq : T.q = S.q := topNS_q S hq
  ext x
  constructor
  · intro hx
    have hxP : x ∈ T.Pleft := by
      refine (T.mem_Pleft).2 ⟨((T.mem_Plevel).1 hx).2.2, ?_⟩
      have hqT : 1 ≤ T.q := by rw [hTq]; omega
      exact Plevel_lt_conductor_gen (S := T) hqT (j := j)
        (by rw [hTq]; omega) hx
    rw [topNS_Pleft S hq] at hxP
    have hxS : x ∈ S := lowPrims_mem_S hxP
    have hxprim : x ∈ S.primitives :=
      (S.mem_primitives).2 (lowPrims_primitive hxP)
    have hxlev : S.inLevel j x := by
      have := ((T.mem_Plevel).1 hx).2.1
      unfold NS.inLevel at this ⊢
      rw [hTm, hTr] at this
      exact this
    exact (S.mem_Plevel).2 ⟨hxS, hxlev, hxprim⟩
  · intro hx
    have hxP : x ∈ S.Pleft :=
      (S.mem_Pleft).2 ⟨((S.mem_Plevel).1 hx).2.2,
        Plevel_lt_conductor_gen (by omega) (by omega) hx⟩
    have hnotTop : x ∉ topPrims S := by
      intro htop
      have heq : j = S.q - 1 :=
        inLevel_unique ((S.mem_Plevel).1 hx).2.1 ((S.mem_Plevel).1 htop).2.1
      omega
    have hxLow : x ∈ lowPrims S := Finset.mem_sdiff.mpr ⟨hxP, hnotTop⟩
    have hxPleftT : x ∈ T.Pleft := by rw [topNS_Pleft S hq]; exact hxLow
    have hxprimT : x ∈ T.primitives := ((T.mem_Pleft).1 hxPleftT).1
    have hxmemT : x ∈ T := ((T.mem_primitives).1 hxprimT).1
    have hxlevT : T.inLevel j x := by
      have := ((S.mem_Plevel).1 hx).2.1
      unfold NS.inLevel at this ⊢
      rw [hTm, hTr]
      exact this
    exact (T.mem_Plevel).2 ⟨hxmemT, hxlevT, hxprimT⟩

/-- The top level `q-1` becomes empty in `U`. -/
lemma topNS_Plevel_last (S : NS) (hq : 4 ≤ S.q) :
    (topNS S hq).Plevel (S.q - 1) = ∅ := by
  classical
  set T := topNS S hq
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hxT := (T.mem_Plevel).1 hx
  have hxPleftT : x ∈ T.Pleft :=
    (T.mem_Pleft).2 ⟨hxT.2.2,
      Plevel_lt_conductor_gen (S := T) (by rw [topNS_q]; omega)
        (by rw [topNS_q]) hx⟩
  rw [topNS_Pleft S hq] at hxPleftT
  have hxS : x ∈ S.Pleft := (Finset.mem_sdiff.mp hxPleftT).1
  have hxnotTop : x ∉ topPrims S := (Finset.mem_sdiff.mp hxPleftT).2
  have hxlevS : S.inLevel (S.q - 1) x := by
    have hlev := hxT.2.1
    unfold NS.inLevel at hlev ⊢
    rw [topNS_mult S hq, topNS_rho S hq] at hlev
    exact hlev
  have hxprim : x ∈ S.primitives := ((S.mem_Pleft).1 hxS).1
  exact hxnotTop ((S.mem_Plevel).2 ⟨((S.mem_primitives).1 hxprim).1, hxlevS, hxprim⟩)

lemma topNS_p_eq (S : NS) (hq : 4 ≤ S.q) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ S.q - 2) :
    (topNS S hq).p j = S.p j := by
  unfold NS.p
  rw [topNS_Plevel_eq S hq hj1 hj2]

lemma topNS_p_last (S : NS) (hq : 4 ≤ S.q) :
    (topNS S hq).p (S.q - 1) = 0 := by
  unfold NS.p
  rw [topNS_Plevel_last S hq]
  simp

/-! ## Comparison of `Pleft`, `L` and `d_q` -/

lemma Pleft_card_eq_lowPrims_add_topPrims (S : NS) (hq : 4 ≤ S.q) :
    S.Pleft.card = (lowPrims S).card + S.p (S.q - 1) := by
  have hsub : topPrims S ⊆ S.Pleft := topPrims_subset_Pleft hq
  have h := Finset.card_sdiff_add_card_eq_card hsub
  -- h : #(Pleft \ topPrims) + #topPrims = #Pleft
  show S.Pleft.card = (S.Pleft \ topPrims S).card + (S.Plevel (S.q - 1)).card
  rw [← h]
  rfl

/-- `P_1 ∪ P_2` lies in the retained primitive set. -/
lemma lowPrims_card_ge_p1_p2 (S : NS) (hq : 4 ≤ S.q) :
    S.p 1 + S.p 2 ≤ (lowPrims S).card := by
  classical
  have hsub : S.Plevel 1 ∪ S.Plevel 2 ⊆ lowPrims S := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · have hxP : x ∈ S.Pleft :=
        (S.mem_Pleft).2 ⟨((S.mem_Plevel).1 h1).2.2,
          Plevel_lt_conductor_gen (by omega) (by omega) h1⟩
      have hnotTop : x ∉ topPrims S := by
        intro htop
        have heq : (1 : ℕ) = S.q - 1 :=
          inLevel_unique ((S.mem_Plevel).1 h1).2.1 ((S.mem_Plevel).1 htop).2.1
        omega
      exact Finset.mem_sdiff.mpr ⟨hxP, hnotTop⟩
    · have hxP : x ∈ S.Pleft :=
        (S.mem_Pleft).2 ⟨((S.mem_Plevel).1 h2).2.2,
          Plevel_lt_conductor_gen (by omega) (by omega) h2⟩
      have hnotTop : x ∉ topPrims S := by
        intro htop
        have heq : (2 : ℕ) = S.q - 1 :=
          inLevel_unique ((S.mem_Plevel).1 h2).2.1 ((S.mem_Plevel).1 htop).2.1
        omega
      exact Finset.mem_sdiff.mpr ⟨hxP, hnotTop⟩
  have hcard : (S.Plevel 1 ∪ S.Plevel 2).card = S.p 1 + S.p 2 := by
    rw [Finset.card_union_of_disjoint (Plevel_disjoint_levels S (by norm_num))]
    rfl
  calc
    S.p 1 + S.p 2 = (S.Plevel 1 ∪ S.Plevel 2).card := hcard.symm
    _ ≤ (lowPrims S).card := Finset.card_le_card hsub

lemma p1_pos (S : NS) : 1 ≤ S.p 1 := by
  unfold NS.p
  exact Finset.card_pos.mpr ⟨S.mult, GeneralQ4Reductions.mult_mem_Plevel_one S S.q_pos⟩

/-- If `b ∈ P_{q-1}` and `z ∈ S` is positive, then `b+z >= c`. -/
lemma topPrims_add_ge_conductor {S : NS} (hq : 4 ≤ S.q) {b z : ℕ}
    (hb : b ∈ topPrims S) (hz : S.mult ≤ z) :
    S.conductor ≤ b + z := by
  have hbge : (S.q - 1) * S.mult - S.rho ≤ b :=
    ((S.mem_Plevel).1 hb).2.1.1
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hqm : S.q * S.mult = (S.q - 1) * S.mult + S.mult := by
    have hsubeq : S.q - 1 + 1 = S.q := by omega
    conv_lhs => rw [← hsubeq]
    rw [Nat.add_mul, one_mul]
  rw [hc]
  omega

/-- `L(S)` is the disjoint union of `L(U)` and `P_{q-1}`. -/
lemma topNS_L_eq (S : NS) (hq : 4 ≤ S.q) :
    S.L = (topNS S hq).L ∪ topPrims S ∧
      Disjoint (topNS S hq).L (topPrims S) := by
  classical
  set T := topNS S hq
  have hTc : T.conductor = S.conductor := topNS_conductor S hq
  have hTP : T.Pleft = lowPrims S := topNS_Pleft S hq
  have hTm : T.mult = S.mult := topNS_mult S hq
  have hTr : T.rho = S.rho := topNS_rho S hq
  have hTq : T.q = S.q := topNS_q S hq
  constructor
  · ext x
    constructor
    · intro hxL
      rcases (S.mem_L).1 hxL with ⟨hxS, hxc⟩
      by_cases hxT : x ∈ T
      · exact Finset.mem_union_left _ ((T.mem_L).2 ⟨hxT, by simpa [hTc] using hxc⟩)
      · apply Finset.mem_union_right
        have hxne0 : x ≠ 0 := by
          intro h0
          apply hxT
          rw [h0]
          exact T.zero_mem
        have hxpos : 0 < x := Nat.pos_of_ne_zero hxne0
        obtain ⟨l, hprim, hsum⟩ := exists_list_primitives S hxS
        have hmemp : ∀ p ∈ l, p ∈ S.Pleft := by
          intro p hp
          have hpS : p ∈ S := (hprim p hp).1
          have hppos : 0 < p := (hprim p hp).2.1
          have hple : p ≤ x := by
            have hle := List.le_sum_of_mem hp
            omega
          exact (S.mem_Pleft).2 ⟨(S.mem_primitives).2 (hprim p hp), by omega⟩
        have hsome : ∃ p ∈ l, p ∉ lowPrims S := by
          by_contra hnot
          push_neg at hnot
          apply hxT
          have hmem : l.sum ∈ sumExact (lowPrims S) l.length :=
            list_sum_mem_sumExact hnot
          exact Or.inr ⟨l.length, by simpa [hsum] using hmem⟩
        obtain ⟨p, hp, hpnotlow⟩ := hsome
        have hpTop : p ∈ topPrims S := by
          have hpP : p ∈ S.Pleft := hmemp p hp
          by_contra hpnt
          exact hpnotlow (Finset.mem_sdiff.mpr ⟨hpP, hpnt⟩)
        have hlen1 : l.length = 1 := by
          by_contra hne
          have hlen2 : 2 ≤ l.length := by
            have hpos := List.length_pos_of_mem hp
            omega
          have hne_erase : l.erase p ≠ [] := by
            apply List.ne_nil_of_length_pos
            have herase := length_erase_eq l p hp
            omega
          obtain ⟨q0, hq0mem⟩ := List.exists_mem_of_ne_nil _ hne_erase
          have hq0prim : S.IsPrimitive q0 := by
            exact hprim q0 (List.mem_of_mem_erase hq0mem)
          have hq0pos : 0 < q0 := hq0prim.2.1
          have hrestpos : 0 < (l.erase p).sum := by
            have hle := List.le_sum_of_mem hq0mem
            omega
          have hrestS : (l.erase p).sum ∈ S := by
            apply list_sum_mem_S
            intro z hz
            exact (hprim z (List.mem_of_mem_erase hz)).1
          have hrestge : S.mult ≤ (l.erase p).sum := S.mult_le hrestS hrestpos
          have hxeq : x = p + (l.erase p).sum := by
            rw [← hsum, sum_eq_add_sum_erase l p hp]
          have hc_le : S.conductor ≤ x := by
            rw [hxeq]
            exact topPrims_add_ge_conductor hq hpTop hrestge
          omega
        have hxp : x = p := by
          rw [← hsum]
          cases l with
          | nil => simp at hp
          | cons a t =>
              cases t with
              | nil =>
                  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
                  have : a = p := by simpa [eq_comm] using hp
                  rw [this]
              | cons b t' => simp at hlen1
        rw [hxp]
        exact hpTop
    · intro hx
      rcases Finset.mem_union.mp hx with hxT | hxTop
      · have hxL := (T.mem_L).1 hxT
        exact (S.mem_L).2 ⟨topNS_subset S hq hxL.1, by simpa [hTc] using hxL.2⟩
      · have hx' := (S.mem_Pleft).1 (topPrims_subset_Pleft hq hxTop)
        exact (S.mem_L).2 ⟨(S.mem_primitives).1 hx'.1 |>.1, hx'.2⟩
  · rw [Finset.disjoint_left]
    intro x hxT hxTop
    have hxT' := (T.mem_L).1 hxT
    have hxc : x < S.conductor := by simpa [hTc] using hxT'.2
    have hprim : S.IsPrimitive x := Plevel_isPrimitive hxTop
    have hxS : x ∈ S := hprim.1
    have hxpos : 0 < x := hprim.2.1
    have hxmem := hxT'.1
    rcases hxmem with htail | ⟨j, hj⟩
    · omega
    · by_cases hj0 : j = 0
      · rw [hj0] at hj
        have hx0 : x = 0 := mem_sumExact_zero.mp hj
        omega
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [mem_sumExact_succ] at hj
        rcases hj with ⟨y, hy, a, ha, hsum⟩
        by_cases hj'0 : j' = 0
        · rw [hj'0] at hy
          have hy0 : y = 0 := mem_sumExact_zero.mp hy
          have hxa : x = a := by omega
          have haTop : a ∈ topPrims S := hxa ▸ hxTop
          exact (Finset.mem_sdiff.mp ha).2 haTop
        · have hj'1 : 1 ≤ j' := Nat.one_le_iff_ne_zero.mpr hj'0
          have hyge : j' * S.mult ≤ y := sumExact_ge (fun a ha => lowPrims_ge_mult ha) hy
          have hypos : 0 < y := by
            have hm := S.mult_pos
            have : 0 < j' * S.mult := Nat.mul_pos hj'1 hm
            omega
          have hapos : 0 < a := lowPrims_primitive ha |>.2.1
          have hyT : y ∈ T := Or.inr ⟨j', hy⟩
          have haT : a ∈ T := Or.inr ⟨1, mem_sumExact_one.mpr ha⟩
          have hyS : y ∈ S := topNS_subset S hq hyT
          have haS : a ∈ S := topNS_subset S hq haT
          exact (hprim.2.2 y a hyS haS hypos hapos hsum.symm).elim

lemma topNS_L_card (S : NS) (hq : 4 ≤ S.q) :
    S.L.card = (topNS S hq).L.card + S.p (S.q - 1) := by
  have h := (topNS_L_eq S hq).1
  have hd := (topNS_L_eq S hq).2
  have hc := congrArg Finset.card h
  rw [Finset.card_union_of_disjoint hd] at hc
  simpa [topPrims, NS.p] using hc

/-- `D_q(U) ⊆ D_q(S)`. -/
lemma topNS_Dq_subset (S : NS) (hq : 4 ≤ S.q) :
    (topNS S hq).Dq ⊆ S.Dq := by
  intro x hx
  set T := topNS S hq
  have hxT := (T.mem_Dq).1 hx
  rcases hxT with ⟨hxmem, hxlev, hxnotprim⟩
  have hxS : x ∈ S := topNS_subset S hq hxmem
  have hxlevS : S.inLevel S.q x := by
    have hlev := hxlev
    unfold NS.inLevel at hlev ⊢
    rw [topNS_q S hq, topNS_mult S hq, topNS_rho S hq] at hlev
    exact hlev
  have hxnotS : x ∉ S.primitives := by
    intro hxprimS
    apply hxnotprim
    rw [T.mem_primitives]
    have hp := (S.mem_primitives).1 hxprimS
    refine ⟨hxmem, hp.2.1, ?_⟩
    intro y z hy hz hypos hzpos heq
    exact hp.2.2 y z (topNS_subset S hq hy) (topNS_subset S hq hz) hypos hzpos heq
  exact (S.mem_Dq).2 ⟨hxS, hxlevS, hxnotS⟩

lemma topNS_dq_mono (S : NS) (hq : 4 ≤ S.q) :
    (topNS S hq).dq ≤ S.dq := by
  unfold NS.dq
  exact Finset.card_le_card (topNS_Dq_subset S hq)

/-- Every new decomposable element in `I_q` is a sum of an element of
`P_{q-1}` and an element of `P_1 ∪ P_2`. -/
lemma topNS_Dq_diff_subset_image (S : NS) (hq : 4 ≤ S.q) :
    S.Dq \ (topNS S hq).Dq ⊆
      ((topPrims S ×ˢ (S.Plevel 1 ∪ S.Plevel 2)).image (fun p : ℕ × ℕ => p.1 + p.2)) := by
  classical
  set T := topNS S hq
  have hTm : T.mult = S.mult := topNS_mult S hq
  have hTr : T.rho = S.rho := topNS_rho S hq
  have hTq : T.q = S.q := topNS_q S hq
  have hL := (topNS_L_eq S hq).1
  intro x hx
  rw [Finset.mem_sdiff] at hx
  rcases hx with ⟨hxDqS, hxnotDqT⟩
  rcases (S.mem_Dq).1 hxDqS with ⟨hxS, hxlev, hxnotprim⟩
  have hxge : S.conductor ≤ x := by
    have hlow := hxlev.1
    unfold NS.inLevel at hlow
    rw [S.conductor_eq_q_mul_sub_rho]
    exact hlow
  have hxup : x < S.conductor + S.mult := by
    have hup := hxlev.2
    unfold NS.inLevel at hup
    rw [S.q_succ_mul_sub_rho] at hup
    exact hup
  have hxpos : 0 < x := by
    have := S.conductor_pos
    omega
  have hnotprim : ¬ S.IsPrimitive x := by
    intro hp
    exact hxnotprim ((S.mem_primitives).2 hp)
  have hdec : ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
    by_contra hno
    apply hnotprim
    refine ⟨hxS, hxpos, ?_⟩
    intro y z hy hz hypos hzpos heq
    exact hno ⟨y, z, hy, hz, hypos, hzpos, heq⟩
  rcases hdec with ⟨y, z, hyS, hzS, hypos, hzpos, hxyz⟩
  have hsome : y ∉ T ∨ z ∉ T := by
    by_contra hboth
    push_neg at hboth
    have hxT : x ∈ T := by
      rw [hxyz]
      exact T.add_mem hboth.1 hboth.2
    have hxlevT : T.inLevel T.q x := by
      unfold NS.inLevel at hxlev ⊢
      rw [hTq, hTm, hTr]
      exact hxlev
    have hxnotprimT : x ∉ T.primitives := by
      intro hp
      have hp' := (T.mem_primitives).1 hp
      exact hp'.2.2 y z hboth.1 hboth.2 hypos hzpos hxyz
    exact hxnotDqT ((T.mem_Dq).2 ⟨hxT, hxlevT, hxnotprimT⟩)
  -- Given a top summand, the other summand lies in `P_1 ∪ P_2`.
  have other_mem : ∀ a b : ℕ, a ∈ S → b ∈ S → 0 < a → 0 < b → x = a + b →
      a ∈ topPrims S → b ∈ S.Plevel 1 ∪ S.Plevel 2 := by
    intro a b haS hbS hapos hbpos hxab haTop
    have hage : (S.q - 1) * S.mult - S.rho ≤ a :=
      ((S.mem_Plevel).1 haTop).2.1.1
    have hb_lt2m : b < 2 * S.mult := by
      have hb_eq : b = x - a := by omega
      rw [hb_eq]
      have hc := S.conductor_eq_q_mul_sub_rho
      have hqm : S.q * S.mult = (S.q - 1) * S.mult + S.mult := by
        have hsubeq : S.q - 1 + 1 = S.q := by omega
        conv_lhs => rw [← hsubeq]
        rw [Nat.add_mul, one_mul]
      omega
    have hb_prim : S.IsPrimitive b := by
      refine ⟨hbS, hbpos, ?_⟩
      intro u v hu hv hupos hvpos heq
      have hum := S.mult_le hu hupos
      have hvm := S.mult_le hv hvpos
      omega
    have hb_ltc : b < S.conductor := by
      have hc := S.conductor_eq_q_mul_sub_rho
      have hmul : 4 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
    have hbP : b ∈ S.Pleft :=
      (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hb_prim, hb_ltc⟩
    have hq1 : 1 ≤ S.q := by omega
    have hPb := Pleft_eq_biUnion_Plevel_gen S hq1
    have hb' : b ∈ (Finset.Icc 1 (S.q - 1)).biUnion S.Plevel := by
      rwa [← hPb]
    rcases Finset.mem_biUnion.mp hb' with ⟨j, hj, hbj⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjq⟩
    have hbjlev : S.inLevel j b := ((S.mem_Plevel).1 hbj).2.1
    have hjle2 : j ≤ 2 := by
      by_contra hgt
      have hj3 : 3 ≤ j := by omega
      have hlow := hbjlev.1
      unfold NS.inLevel at hlow
      have hmul : 3 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj3
      have hr := S.rho_lt_mult
      have hm := S.mult_pos
      omega
    have hjm : j = 1 ∨ j = 2 := by omega
    rcases hjm with rfl | rfl
    · exact Finset.mem_union_left _ hbj
    · exact Finset.mem_union_right _ hbj
  rcases hsome with hyT | hzT
  · have hyc : y < S.conductor := by
      have hzm : S.mult ≤ z := S.mult_le hzS hzpos
      have hy_eq : y = x - z := by omega
      rw [hy_eq]
      omega
    have hyL : y ∈ S.L := (S.mem_L).2 ⟨hyS, hyc⟩
    have hyTop : y ∈ topPrims S := by
      have hyUnion : y ∈ T.L ∪ topPrims S := by
        rwa [hL] at hyL
      rcases Finset.mem_union.mp hyUnion with hyTL | hyTop
      · exact absurd ((T.mem_L).1 hyTL).1 hyT
      · exact hyTop
    have hzP12 := other_mem y z hyS hzS hypos hzpos hxyz hyTop
    exact Finset.mem_image.mpr
      ⟨(y, z), Finset.mem_product.mpr ⟨hyTop, hzP12⟩, by omega⟩
  · have hzc : z < S.conductor := by
      have hym : S.mult ≤ y := S.mult_le hyS hypos
      have hz_eq : z = x - y := by omega
      rw [hz_eq]
      omega
    have hzL : z ∈ S.L := (S.mem_L).2 ⟨hzS, hzc⟩
    have hzTop : z ∈ topPrims S := by
      have hzUnion : z ∈ T.L ∪ topPrims S := by
        rwa [hL] at hzL
      rcases Finset.mem_union.mp hzUnion with hzTL | hzTop
      · exact absurd ((T.mem_L).1 hzTL).1 hzT
      · exact hzTop
    have hyP12 := other_mem z y hzS hyS hzpos hypos (by omega) hzTop
    exact Finset.mem_image.mpr
      ⟨(z, y), Finset.mem_product.mpr ⟨hzTop, hyP12⟩, by omega⟩

/-- `d_q(S) - d_q(U) <= s (p_1 + p_2)`. -/
lemma topNS_dq_le (S : NS) (hq : 4 ≤ S.q) :
    S.dq ≤ (topNS S hq).dq + S.p (S.q - 1) * (S.p 1 + S.p 2) := by
  classical
  set T := topNS S hq
  have hsub : T.Dq ⊆ S.Dq := topNS_Dq_subset S hq
  have hdiffcard : (S.Dq \ T.Dq).card = S.dq - T.dq := by
    unfold NS.dq
    rw [Finset.card_sdiff_of_subset hsub]
  have hsubimg := topNS_Dq_diff_subset_image S hq
  have h1 : (S.Dq \ T.Dq).card ≤
      ((topPrims S ×ˢ (S.Plevel 1 ∪ S.Plevel 2)).image
        (fun p : ℕ × ℕ => p.1 + p.2)).card :=
    Finset.card_le_card hsubimg
  have hd12 : Disjoint (S.Plevel 1) (S.Plevel 2) :=
    Plevel_disjoint_levels S (by norm_num)
  have hcard12 : (S.Plevel 1 ∪ S.Plevel 2).card = S.p 1 + S.p 2 := by
    rw [Finset.card_union_of_disjoint hd12]
    rfl
  have htopcard : (topPrims S).card = S.p (S.q - 1) := rfl
  have hprod_le : (S.Dq \ T.Dq).card ≤
      S.p (S.q - 1) * (S.p 1 + S.p 2) := by
    calc
      (S.Dq \ T.Dq).card ≤
          ((topPrims S ×ˢ (S.Plevel 1 ∪ S.Plevel 2)).image
            (fun p : ℕ × ℕ => p.1 + p.2)).card := h1
      _ ≤ (topPrims S ×ˢ (S.Plevel 1 ∪ S.Plevel 2)).card := Finset.card_image_le
      _ = (topPrims S).card * (S.Plevel 1 ∪ S.Plevel 2).card :=
        Finset.card_product _ _
      _ = S.p (S.q - 1) * (S.p 1 + S.p 2) := by rw [htopcard, hcard12]
  have hmono : T.dq ≤ S.dq := topNS_dq_mono S hq
  have hsub_le : S.dq - T.dq ≤ S.p (S.q - 1) * (S.p 1 + S.p 2) := by
    rw [← hdiffcard]
    exact hprod_le
  omega

/-! ## The lower bound on `|L(S)|` from chains -/

lemma Plevel_mem_S_gen {S : NS} {j x : ℕ} (hx : x ∈ S.Plevel j) : x ∈ S :=
  ((S.mem_Plevel).1 hx).1

lemma Plevel_pos_gen {S : NS} {j x : ℕ} (hx : x ∈ S.Plevel j) : 0 < x :=
  (Plevel_isPrimitive hx).2.1

/-- The chain `a, a+m, ..., a+(q-j-1)m` for `a ∈ P_j`. -/
noncomputable def levelChain (S : NS) (j : ℕ) : Finset ℕ :=
  ((S.Plevel j) ×ˢ (Finset.range (S.q - j))).image
    (fun p : ℕ × ℕ => p.1 + p.2 * S.mult)

lemma Plevel_step_ne {S : NS} {j2 a1 a2 d : ℕ}
    (ha2 : a2 ∈ S.Plevel j2) (ha1S : a1 ∈ S) (ha1pos : 0 < a1) (hdpos : 0 < d) :
    a2 ≠ a1 + d * S.mult := by
  intro heq
  have hprim : S.IsPrimitive a2 := Plevel_isPrimitive ha2
  have hzS : d * S.mult ∈ S := S.mul_mult_mem d
  have hzpos : 0 < d * S.mult := Nat.mul_pos hdpos S.mult_pos
  exact hprim.2.2 a1 (d * S.mult) ha1S hzS ha1pos hzpos heq

lemma levelChain_eq_imp {S : NS} {j1 j2 a1 a2 t1 t2 : ℕ}
    (ha1 : a1 ∈ S.Plevel j1) (ha2 : a2 ∈ S.Plevel j2)
    (heq : a1 + t1 * S.mult = a2 + t2 * S.mult) :
    a1 = a2 ∧ t1 = t2 ∧ j1 = j2 := by
  have haeq : a1 = a2 := by
    rcases lt_trichotomy a1 a2 with hlt | heq' | hgt
    · exfalso
      have ht12 : t2 < t1 := by
        by_contra hle
        have hle' : t1 ≤ t2 := by omega
        have hm := Nat.mul_le_mul_right S.mult hle'
        omega
      have hZ : (a1 : ℤ) + (t1 : ℤ) * S.mult = (a2 : ℤ) + (t2 : ℤ) * S.mult := by
        exact_mod_cast heq
      have hdcast : ((t1 - t2 : ℕ) : ℤ) = (t1 : ℤ) - (t2 : ℤ) := by
        rw [Nat.cast_sub (le_of_lt ht12)]
      have hdiff : (a2 : ℤ) = (a1 : ℤ) + ((t1 - t2 : ℕ) : ℤ) * S.mult := by
        rw [hdcast]; linarith
      have hnat : a2 = a1 + (t1 - t2) * S.mult := by exact_mod_cast hdiff
      exact Plevel_step_ne ha2 (Plevel_mem_S_gen ha1) (Plevel_pos_gen ha1) (by omega) hnat
    · exact heq'
    · exfalso
      have ht12 : t1 < t2 := by
        by_contra hle
        have hle' : t2 ≤ t1 := by omega
        have hm := Nat.mul_le_mul_right S.mult hle'
        omega
      have hZ : (a1 : ℤ) + (t1 : ℤ) * S.mult = (a2 : ℤ) + (t2 : ℤ) * S.mult := by
        exact_mod_cast heq
      have hdcast : ((t2 - t1 : ℕ) : ℤ) = (t2 : ℤ) - (t1 : ℤ) := by
        rw [Nat.cast_sub (le_of_lt ht12)]
      have hdiff : (a1 : ℤ) = (a2 : ℤ) + ((t2 - t1 : ℕ) : ℤ) * S.mult := by
        rw [hdcast]; linarith
      have hnat : a1 = a2 + (t2 - t1) * S.mult := by exact_mod_cast hdiff
      exact Plevel_step_ne ha1 (Plevel_mem_S_gen ha2) (Plevel_pos_gen ha2) (by omega) hnat
  have hteq : t1 = t2 := by
    have heq' : a1 + t1 * S.mult = a1 + t2 * S.mult := by
      rwa [← haeq] at heq
    have hmul : t1 * S.mult = t2 * S.mult := Nat.add_left_cancel heq'
    have hZ : (t1 : ℤ) * S.mult = (t2 : ℤ) * S.mult := by exact_mod_cast hmul
    have hm0 : (S.mult : ℤ) ≠ 0 := by exact_mod_cast S.mult_pos.ne'
    have := mul_right_cancel₀ hm0 hZ
    exact_mod_cast this
  have hjeq : j1 = j2 := by
    have ha2' : a2 ∈ S.Plevel j2 := ha2
    rw [← haeq] at ha2'
    exact inLevel_unique (Plevel_inLevel ha1) (Plevel_inLevel ha2')
  exact ⟨haeq, hteq, hjeq⟩

lemma levelChain_card (S : NS) (j : ℕ) :
    (levelChain S j).card = S.p j * (S.q - j) := by
  unfold levelChain
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_range]
    rfl
  · intro p hp qp hqp heq
    rcases p with ⟨a1, t1⟩
    rcases qp with ⟨a2, t2⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp hqp
    have heq' : a1 + t1 * S.mult = a2 + t2 * S.mult := heq
    have hres := levelChain_eq_imp hp.1 hqp.1 heq'
    exact Prod.ext hres.1 hres.2.1

lemma levelChain_pos (S : NS) {j x : ℕ} (hx : x ∈ levelChain S j) : 0 < x := by
  rcases Finset.mem_image.mp hx with ⟨⟨a, t⟩, hp, rfl⟩
  simp only [Finset.mem_product] at hp
  have hapos := Plevel_pos_gen hp.1
  omega

lemma levelChain_subset_L (S : NS) (hq : 4 ≤ S.q) {j : ℕ}
    (hj1 : 1 ≤ j) (hjq : j ≤ S.q - 1) :
    levelChain S j ⊆ S.L := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨⟨a, t⟩, hp, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range] at hp
  rcases hp with ⟨ha, ht⟩
  rw [NS.mem_L]
  constructor
  · exact S.add_mem (Plevel_mem_S_gen ha) (S.mul_mult_mem t)
  · have hlev := Plevel_inLevel ha
    unfold NS.inLevel at hlev
    have htle : t ≤ S.q - j - 1 := by omega
    have hmul : t * S.mult ≤ (S.q - j - 1) * S.mult :=
      Nat.mul_le_mul_right S.mult htle
    have hc := S.conductor_eq_q_mul_sub_rho
    rw [hc]
    have ha1 : a + 1 ≤ (j + 1) * S.mult - S.rho := Nat.succ_le_of_lt hlev.2
    have hcalc : ((j + 1) * S.mult - S.rho) + (S.q - j - 1) * S.mult =
        S.q * S.mult - S.rho := by
      have hrm := S.rho_lt_mult
      have h1 : (j + 1) * S.mult + (S.q - j - 1) * S.mult =
          S.q * S.mult := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega
    have hadd := Nat.add_le_add ha1 hmul
    rw [hcalc] at hadd
    have hle : a + t * S.mult + 1 ≤ S.q * S.mult - S.rho := by
      calc
        a + t * S.mult + 1 = (a + 1) + t * S.mult := by omega
        _ ≤ S.q * S.mult - S.rho := hadd
    exact Nat.lt_of_succ_le hle

lemma levelChain_disjoint (S : NS) {j1 j2 : ℕ} (hne : j1 ≠ j2) :
    Disjoint (levelChain S j1) (levelChain S j2) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨⟨a1, t1⟩, hp1, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨⟨a2, t2⟩, hp2, heq2⟩
  simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
  have heq : a1 + t1 * S.mult = a2 + t2 * S.mult := by rw [← heq2]
  have hres := levelChain_eq_imp hp1.1 hp2.1 heq
  exact hne hres.2.2

/-- Three chains (`j=1`, `j=2`, `j=q-1`) already give
`|L(S)| >= 1 + (q-1)p_1 + (q-2)p_2 + p_{q-1}`. -/
lemma L_card_ge_three_chains (S : NS) (hq : 4 ≤ S.q) :
    1 + S.p 1 * (S.q - 1) + S.p 2 * (S.q - 2) + S.p (S.q - 1) ≤ S.L.card := by
  classical
  let C1 := levelChain S 1
  let C2 := levelChain S 2
  let C3 := levelChain S (S.q - 1)
  let C := insert 0 (C1 ∪ C2 ∪ C3)
  have hd12 : Disjoint C1 C2 := levelChain_disjoint S (by norm_num)
  have hd123 : Disjoint (C1 ∪ C2) C3 := by
    rw [Finset.disjoint_union_left]
    exact ⟨levelChain_disjoint S (by omega), levelChain_disjoint S (by omega)⟩
  have h0not : (0 : ℕ) ∉ C1 ∪ C2 ∪ C3 := by
    intro h
    rcases Finset.mem_union.mp h with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have := levelChain_pos S h1
        omega
      · have := levelChain_pos S h2
        omega
    · have := levelChain_pos S h3
      omega
  have hcardC : C.card =
      1 + S.p 1 * (S.q - 1) + S.p 2 * (S.q - 2) + S.p (S.q - 1) := by
    dsimp [C]
    rw [Finset.card_insert_of_notMem h0not,
      Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    rw [levelChain_card S 1, levelChain_card S 2, levelChain_card S (S.q - 1)]
    have hq1 : S.q - (S.q - 1) = 1 := by omega
    rw [hq1, mul_one]
    ring
  have hsub : C ⊆ S.L := by
    intro x hx
    simp only [C, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | (h1 | h2) | h3
    · exact (S.mem_L).2 ⟨S.zero_mem, S.conductor_pos⟩
    · exact levelChain_subset_L S hq (j := 1) (by norm_num) (by omega) h1
    · exact levelChain_subset_L S hq (j := 2) (by norm_num) (by omega) h2
    · exact levelChain_subset_L S hq (j := S.q - 1) (by omega) (by omega) h3
  rw [← hcardC]
  exact Finset.card_le_card hsub

/-! ## The `W0` difference and the top-layer inequality -/

lemma topNS_W0_sub (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - (topNS S hq).W0 =
      (S.p (S.q - 1) : ℤ) * ((S.L.card : ℤ) + ((lowPrims S).card : ℤ))
        - (S.q : ℤ) * ((S.dq : ℤ) - ((topNS S hq).dq : ℤ)) := by
  classical
  set T := topNS S hq
  set s : ℕ := S.p (S.q - 1)
  set k : ℕ := (lowPrims S).card
  have hns : S.Pleft.card = k + s := by
    dsimp [k, s]
    exact Pleft_card_eq_lowPrims_add_topPrims S hq
  have hL : S.L.card = T.L.card + s := by
    dsimp [s]
    exact topNS_L_card S hq
  have hk : T.Pleft.card = k := by
    dsimp [k]
    rw [topNS_Pleft S hq]
  have hTq := topNS_q S hq
  have hTr := topNS_rho S hq
  unfold NS.W0
  have hnsZ : (S.Pleft.card : ℤ) = (k : ℤ) + (s : ℤ) := by
    rw [hns]
    push_cast
    ring
  have hLZ : (S.L.card : ℤ) = (T.L.card : ℤ) + (s : ℤ) := by
    rw [hL]
    push_cast
    ring
  have hkZ : (T.Pleft.card : ℤ) = (k : ℤ) := by rw [hk]
  have hqZ : (T.q : ℤ) = (S.q : ℤ) := by rw [hTq]
  have hrZ : (T.rho : ℤ) = (S.rho : ℤ) := by rw [hTr]
  rw [hnsZ, hLZ, hkZ, hqZ, hrZ]
  ring

/-- The exact top-layer lower bound `W0(S) - W0(U) >= s(1+s-p_2)`. -/
lemma topNS_W0_sub_ge (S : NS) (hq : 4 ≤ S.q) :
    (S.p (S.q - 1) : ℤ) * (1 + (S.p (S.q - 1) : ℤ) - (S.p 2 : ℤ)) ≤
      S.W0 - (topNS S hq).W0 := by
  classical
  set T := topNS S hq
  set s : ℕ := S.p (S.q - 1)
  set b : ℕ := S.p 2
  set p1 : ℕ := S.p 1
  set k : ℕ := (lowPrims S).card
  have hW := topNS_W0_sub S hq
  have hdq := topNS_dq_le S hq
  have hmono := topNS_dq_mono S hq
  have hLchain := L_card_ge_three_chains S hq
  have hkge := lowPrims_card_ge_p1_p2 S hq
  have hδnonneg : (0 : ℤ) ≤ (S.dq : ℤ) - (T.dq : ℤ) := by
    have hle : (T.dq : ℤ) ≤ (S.dq : ℤ) := by exact_mod_cast hmono
    linarith
  have hδle : (S.dq : ℤ) - (T.dq : ℤ) ≤ (s : ℤ) * ((p1 : ℤ) + (b : ℤ)) := by
    have hdq' : S.dq ≤ T.dq + s * (p1 + b) := by
      dsimp [s, b, p1]
      exact hdq
    have hcast : (S.dq : ℤ) ≤ (T.dq : ℤ) + (s : ℤ) * ((p1 : ℤ) + (b : ℤ)) := by
      exact_mod_cast hdq'
    push_cast at hcast
    linarith
  have hL : (1 : ℤ) + (p1 : ℤ) * ((S.q : ℤ) - 1) + (b : ℤ) * ((S.q : ℤ) - 2) +
      (s : ℤ) ≤ (S.L.card : ℤ) := by
    have hchain' : 1 + p1 * (S.q - 1) + b * (S.q - 2) + s ≤ S.L.card := by
      dsimp [p1, b, s]
      exact hLchain
    have hcast : ((1 + p1 * (S.q - 1) + b * (S.q - 2) + s : ℕ) : ℤ) ≤
        (S.L.card : ℤ) := by
      exact_mod_cast hchain'
    have hq1 : 1 ≤ S.q := by omega
    have hq2 : 2 ≤ S.q := by omega
    have hsub1 : ((S.q - 1 : ℕ) : ℤ) = (S.q : ℤ) - 1 := by
      rw [Nat.cast_sub hq1]
      norm_num
    have hsub2 : ((S.q - 2 : ℕ) : ℤ) = (S.q : ℤ) - 2 := by
      rw [Nat.cast_sub hq2]
      norm_num
    push_cast at hcast
    rw [hsub1, hsub2] at hcast
    exact hcast
  have hkZ : (p1 : ℤ) + (b : ℤ) ≤ (k : ℤ) := by
    have h := hkge
    dsimp [p1, b, k]
    exact_mod_cast h
  have hqZ : (0 : ℤ) ≤ (S.q : ℤ) := by positivity
  have hsZ : (0 : ℤ) ≤ (s : ℤ) := by positivity
  have hdelta := delta_arith (S.q : ℤ) (s : ℤ) (k : ℤ) (p1 : ℤ) (b : ℤ)
    (S.L.card : ℤ) ((S.dq : ℤ) - (T.dq : ℤ)) hsZ hqZ hδle hL hkZ
  have hW' : S.W0 - T.W0 = (s : ℤ) * ((S.L.card : ℤ) + (k : ℤ)) -
      (S.q : ℤ) * ((S.dq : ℤ) - (T.dq : ℤ)) := by
    dsimp [s, k, T]
    exact hW
  have hgoal : (s : ℤ) * (1 + (s : ℤ) - (b : ℤ)) ≤ S.W0 - T.W0 := by
    rw [hW']
    linarith
  simpa [s, b] using hgoal

/-- `W0(S) - W0(U) + Phi_q(k) - Phi_q(n) >= s(3s+1)/2 >= 2`. -/
theorem toplayer_gap_ge (S : NS) (hq : 4 ≤ S.q)
    (hs : 0 < S.p (S.q - 1)) :
    let T := topNS S hq
    let s := S.p (S.q - 1)
    let k := (lowPrims S).card
    let n := S.Pleft.card
    (s : ℚ) * (3 * (s : ℚ) + 1) / 2 ≤
        ((S.W0 - T.W0 : ℤ) : ℚ) +
          ((FinalConditional.Phi S.q k : ℤ) : ℚ) -
          ((FinalConditional.Phi S.q n : ℤ) : ℚ) ∧
      (2 : ℚ) ≤
        ((S.W0 - T.W0 : ℤ) : ℚ) +
          ((FinalConditional.Phi S.q k : ℤ) : ℚ) -
          ((FinalConditional.Phi S.q n : ℤ) : ℚ) := by
  intro T s k n
  have hns : n = k + s := by
    dsimp [n, k, s]
    exact Pleft_card_eq_lowPrims_add_topPrims S hq
  have hΔ : (s : ℤ) * (1 + (s : ℤ) - (S.p 2 : ℤ)) ≤ S.W0 - T.W0 := by
    dsimp [s, T]
    exact topNS_W0_sub_ge S hq
  have hp1 : 1 ≤ S.p 1 := p1_pos S
  have hkge : S.p 1 + S.p 2 ≤ k := by
    dsimp [k]
    exact lowPrims_card_ge_p1_p2 S hq
  have hb : S.p 2 + 1 ≤ k := by omega
  have hs1 : 1 ≤ s := Nat.succ_le_of_lt hs
  have hmain := toplayer_arith S.q k s (S.p 2) (S.W0 - T.W0) hq hs1 hb hΔ
  rw [hns]
  exact hmain

/-- First consequence of `lem:toplayer`: a bound on `W0(U)` transfers to
`W0(S)`. -/
theorem toplayer_bound (S : NS) (hq : 4 ≤ S.q) (hs : 0 < S.p (S.q - 1))
    (hU : (FinalConditional.Phi S.q (lowPrims S).card : ℚ) ≤
      ((topNS S hq).W0 : ℚ)) :
    (FinalConditional.Phi S.q S.Pleft.card : ℚ) ≤ (S.W0 : ℚ) := by
  have hgap := (toplayer_gap_ge S hq hs).2
  have hns : S.Pleft.card = (lowPrims S).card + S.p (S.q - 1) :=
    Pleft_card_eq_lowPrims_add_topPrims S hq
  rw [hns] at hgap ⊢
  push_cast at hgap hU ⊢
  linarith

/-- Second consequence of `lem:toplayer`: the same transfer for
`W0 - rho`. -/
theorem toplayer_bound_sub_rho (S : NS) (hq : 4 ≤ S.q) (hs : 0 < S.p (S.q - 1))
    (hU : (FinalConditional.Phi S.q (lowPrims S).card : ℚ) ≤
      ((topNS S hq).W0 : ℚ) - (S.rho : ℚ)) :
    (FinalConditional.Phi S.q S.Pleft.card : ℚ) ≤
      (S.W0 : ℚ) - (S.rho : ℚ) := by
  have hgap := (toplayer_gap_ge S hq hs).2
  have hns : S.Pleft.card = (lowPrims S).card + S.p (S.q - 1) :=
    Pleft_card_eq_lowPrims_add_topPrims S hq
  have hρ : ((topNS S hq).rho : ℚ) = (S.rho : ℚ) := by
    rw [topNS_rho S hq]
  rw [hns] at hgap ⊢
  push_cast at hgap hU ⊢
  linarith

/-- **Top-layer transfer (`lem:toplayer`)** at every depth `q >= 4`. -/
theorem toplayer_transfer (S : NS) (hq : 4 ≤ S.q) (hs : 0 < S.p (S.q - 1)) :
    let T := topNS S hq
    let s := S.p (S.q - 1)
    let k := (lowPrims S).card
    let n := S.Pleft.card
    T.mult = S.mult ∧ T.conductor = S.conductor ∧ T.q = S.q ∧ T.rho = S.rho ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ S.q - 2 → T.p j = S.p j) ∧
      T.p (S.q - 1) = 0 ∧
      n = k + s ∧ T.Pleft.card = k ∧
      (s : ℚ) * (3 * (s : ℚ) + 1) / 2 ≤
        ((S.W0 - T.W0 : ℤ) : ℚ) +
          ((FinalConditional.Phi S.q k : ℤ) : ℚ) -
          ((FinalConditional.Phi S.q n : ℤ) : ℚ) ∧
      (2 : ℚ) ≤
        ((S.W0 - T.W0 : ℤ) : ℚ) +
          ((FinalConditional.Phi S.q k : ℤ) : ℚ) -
          ((FinalConditional.Phi S.q n : ℤ) : ℚ) := by
  intro T s k n
  refine ⟨topNS_mult S hq, topNS_conductor S hq, topNS_q S hq, topNS_rho S hq, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    exact topNS_p_eq S hq hj1 hj2
  · exact topNS_p_last S hq
  · dsimp [n, k, s]
    exact Pleft_card_eq_lowPrims_add_topPrims S hq
  · dsimp [k]
    rw [topNS_Pleft S hq]
  · dsimp [T, k, s, n]
    exact toplayer_gap_ge S hq hs

end

end TopLayerGeneral
end NumericalSemigroup

#print axioms NumericalSemigroup.TopLayerGeneral.phi_diff_ge_choose
#print axioms NumericalSemigroup.TopLayerGeneral.choose_three_diff_ge_Q
#print axioms NumericalSemigroup.TopLayerGeneral.phi_diff_ge_linear_Q
#print axioms NumericalSemigroup.TopLayerGeneral.delta_arith
#print axioms NumericalSemigroup.TopLayerGeneral.toplayer_arith
#print axioms NumericalSemigroup.TopLayerGeneral.lowPrims_eq_biUnion_Plevel
#print axioms NumericalSemigroup.TopLayerGeneral.topNS_W0_sub
#print axioms NumericalSemigroup.TopLayerGeneral.topNS_W0_sub_ge
#print axioms NumericalSemigroup.TopLayerGeneral.toplayer_gap_ge
#print axioms NumericalSemigroup.TopLayerGeneral.toplayer_bound
#print axioms NumericalSemigroup.TopLayerGeneral.toplayer_bound_sub_rho
#print axioms NumericalSemigroup.TopLayerGeneral.toplayer_transfer
