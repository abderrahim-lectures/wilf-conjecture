import NumericalSemigroup.Paper10CleanStrata
import NumericalSemigroup.Paper10CleanInvariants
import NumericalSemigroup.Paper10CleanSharpCore

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper10CleanSharp

open Paper10

/-- Translation by `s*m` is injective, so a clean stratum has the same
cardinality as its indexing sumset. -/
lemma cleanStratum_card (s m : ℕ) (Δ : Finset ℕ) :
    (cleanStratum s m Δ).card = (Paper9.sumSetN Δ s).card := by
  classical
  unfold cleanStratum
  apply Finset.card_image_of_injective
  intro a b hab
  exact Nat.add_left_cancel hab

/-- The one-fold symmetric sumset is the original finite set. -/
lemma sumSetN_one (Δ : Finset ℕ) : Paper9.sumSetN Δ 1 = Δ := by
  classical
  ext x
  rw [show 1 = 0 + 1 by omega, mem_sumSetN_succ_iff, sumSetN_zero]
  simp

/-- A primitive element of the generated part of a clean allocation is either
`m` or belongs to the first stratum. -/
lemma primitive_mem_sinf_cases {r m rho x : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ)
    (hxprim : (allocNS r m rho Δ h).IsPrimitive x) (hxSinf : Sinf m Δ x) :
    x = m ∨ x ∈ cleanStratum 1 m Δ := by
  classical
  obtain ⟨j, t, σ, htj, hσ, hx⟩ := cleanNormal_of_Sinf hxSinf
  have hm : 0 < m := by have := h.2.1; omega
  by_cases hj1 : j = 1
  · subst j
    have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with rfl | rfl
    · left
      rw [sumSetN_zero] at hσ
      have hσ0 : σ = 0 := by simpa using hσ
      subst σ
      simpa using hx
    · right
      exact mem_cleanStratum.mpr ⟨σ, hσ, by simpa using hx.symm⟩
  · have hj0 : j ≠ 0 := by
      intro hj0
      subst j
      have ht0 : t = 0 := by omega
      subst t
      rw [sumSetN_zero] at hσ
      have hσ0 : σ = 0 := by simpa using hσ
      subst σ
      have hxpos := hxprim.2.1
      simp at hx
      omega
    have hj2 : 2 ≤ j := by omega
    exfalso
    by_cases ht0 : t = 0
    · subst t
      rw [sumSetN_zero] at hσ
      have hσ0 : σ = 0 := by simpa using hσ
      subst σ
      have hy : m ∈ allocNS r m rho Δ h := by
        apply mem_allocNS.mpr
        left
        apply GenMonoid.of_mem
        simp [cleanGens]
      have hz : (j - 1) * m ∈ allocNS r m rho Δ h :=
        mem_allocNS.mpr (Or.inl (sinf_mul m (j - 1) Δ))
      have hzpos : 0 < (j - 1) * m := Nat.mul_pos (by omega) hm
      apply hxprim.2.2 m ((j - 1) * m) hy hz (by omega) hzpos
      calc
        x = j * m + 0 := hx
        _ = ((j - 1) + 1) * m := by
          have hj : j = (j - 1) + 1 := by omega
          rw [← hj]
          simp
        _ = m + (j - 1) * m := by ring
    · have ht1 : 1 ≤ t := by omega
      have htdecomp : t = (t - 1) + 1 := by omega
      rw [htdecomp, mem_sumSetN_succ_iff] at hσ
      obtain ⟨τ, hτ, d, hd, hστ⟩ := hσ
      have hySinf : Sinf m Δ (m + d) := by
        apply GenMonoid.of_mem
        rw [cleanGens, Finset.mem_insert]
        exact Or.inr (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
      have hzSinf : Sinf m Δ ((j - 1) * m + τ) := by
        apply Sinf_of_cleanNormal
        exact ⟨j - 1, t - 1, τ, by omega, hτ, rfl⟩
      have hy : m + d ∈ allocNS r m rho Δ h :=
        mem_allocNS.mpr (Or.inl hySinf)
      have hz : (j - 1) * m + τ ∈ allocNS r m rho Δ h :=
        mem_allocNS.mpr (Or.inl hzSinf)
      have hzpos : 0 < (j - 1) * m + τ :=
        Nat.add_pos_left (Nat.mul_pos (by omega) hm) τ
      apply hxprim.2.2 (m + d) ((j - 1) * m + τ) hy hz (by omega) hzpos
      have hjm : j * m = m + (j - 1) * m := by
        calc
          j * m = ((j - 1) + 1) * m := by congr 1; omega
          _ = m + (j - 1) * m := by ring
      calc
        x = j * m + σ := hx
        _ = j * m + (τ + d) := by rw [hστ]
        _ = (m + d) + ((j - 1) * m + τ) := by rw [hjm]; ring

/-- The left primitives of a clean allocation are exactly `m` together with
its first stratum. -/
lemma alloc_Pleft (r m rho : ℕ) (Δ : Finset ℕ)
    (h : CleanAlloc r m rho Δ) :
    (allocNS r m rho Δ h).Pleft = insert m (cleanStratum 1 m Δ) := by
  classical
  let S := allocNS r m rho Δ h
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Pleft).1 hx
    have hxprim := (S.mem_primitives).1 hx'.1
    rw [alloc_conductor r m rho Δ h] at hx'
    have hxSinf : Sinf m Δ x := by
      have hxS := hxprim.1
      rw [mem_allocNS] at hxS
      rcases hxS with hgen | htail
      · exact hgen
      · exact False.elim ((Nat.not_le_of_gt hx'.2) htail)
    rcases primitive_mem_sinf_cases h hxprim hxSinf with hxm | hx1
    · subst x
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hx1
  · intro hx
    rcases Finset.mem_insert.mp hx with hxm | hx1
    · subst x
      apply (S.mem_Pleft).2
      have hmprim : S.IsPrimitive S.mult := Paper31.mult_isPrimitive S
      rw [alloc_mult r m rho Δ h] at hmprim
      refine ⟨(S.mem_primitives).2 hmprim, ?_⟩
      rw [alloc_conductor r m rho Δ h]
      have hr := h.1
      have hm := h.2.1
      have hrho := h.2.2.1
      have hmul : 2 * m ≤ 2 * r * m := by nlinarith
      unfold cleanThreshold
      omega
    · have hxX : x ∈ S.Xlevel (2 * 1 - 1) := by
        rw [alloc_Xlevel_odd h (by omega) h.1]
        exact hx1
      have hxAp : S.IsApery x := (S.mem_apery).1 ((S.mem_Xlevel).1 hxX).1
      have hxpos : 0 < x := by
        apply alloc_pos_of_inLevel h (j := 2 * 1 - 1) (by omega)
        exact ((S.mem_Xlevel).1 hxX).2
      have hxlt : x < 2 * m := by
        have hup := ((S.mem_Xlevel).1 hxX).2.2
        rw [alloc_mult r m rho Δ h, alloc_rho r m rho Δ h] at hup
        omega
      have hmprim : S.mult = m := alloc_mult r m rho Δ h
      apply (S.mem_Pleft).2
      refine ⟨(S.mem_primitives).2 ⟨hxAp.1, hxpos, ?_⟩, ?_⟩
      · intro y z hy hz hypos hzpos heq
        have hyge : m ≤ y := by
          rw [← hmprim]
          exact S.mult_le hy hypos
        have hzge : m ≤ z := by
          rw [← hmprim]
          exact S.mult_le hz hzpos
        omega
      · rw [alloc_conductor r m rho Δ h]
        exact stratum_lt_threshold h (by omega) h.1 hx1

/-- The cardinality of the left-primitive set is `|Δ|+1`. -/
lemma alloc_Pleft_card (r m rho : ℕ) (Δ : Finset ℕ)
    (h : CleanAlloc r m rho Δ) :
    (allocNS r m rho Δ h).Pleft.card = Δ.card + 1 := by
  classical
  rw [alloc_Pleft r m rho Δ h]
  have hmnot : m ∉ cleanStratum 1 m Δ := by
    intro hm
    obtain ⟨σ, hσ, heq⟩ := mem_cleanStratum.mp hm
    rw [sumSetN_one] at hσ
    have hpos := (h.2.2.2.2.1 σ hσ).1
    omega
  rw [Finset.card_insert_of_notMem hmnot, cleanStratum_card, sumSetN_one]

/-- A decomposable Apéry element in the top level of a clean allocation lies
in the generated monoid `S_∞`. -/
lemma sinf_of_top_not_primitive {r m rho x : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc r m rho Δ)
    (hxX : x ∈ (allocNS r m rho Δ h).Xlevel (2 * r))
    (hxnot : x ∉ (allocNS r m rho Δ h).primitives) : Sinf m Δ x := by
  classical
  let S := allocNS r m rho Δ h
  have hxAp : S.IsApery x := (S.mem_apery).1 ((S.mem_Xlevel).1 hxX).1
  have hxpos : 0 < x := alloc_pos_of_inLevel h (by have := h.1; omega)
    ((S.mem_Xlevel).1 hxX).2
  have hxlevq : S.inLevel S.q x := by
    rw [alloc_q r m rho Δ h]
    exact ((S.mem_Xlevel).1 hxX).2
  have hxupper := ((S.inLevel_q_iff).1 hxlevq).2
  rw [alloc_conductor r m rho Δ h, alloc_mult r m rho Δ h] at hxupper
  by_contra hnot
  apply hxnot
  apply (S.mem_primitives).2
  refine ⟨hxAp.1, hxpos, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hyge : m ≤ y := by
    have := S.mult_le hy hypos
    rwa [alloc_mult r m rho Δ h] at this
  have hzge : m ≤ z := by
    have := S.mult_le hz hzpos
    rwa [alloc_mult r m rho Δ h] at this
  have hyc : y < cleanThreshold r m rho := by omega
  have hzc : z < cleanThreshold r m rho := by omega
  have hySinf : Sinf m Δ y := by
    rw [mem_allocNS] at hy
    rcases hy with hy | hy
    · exact hy
    · omega
  have hzSinf : Sinf m Δ z := by
    rw [mem_allocNS] at hz
    rcases hz with hz | hz
    · exact hz
    · omega
  apply hnot
  rw [heq]
  exact GenMonoid.add hySinf hzSinf

/-- For the sharp family, the decomposable Apéry part of the top level is
exactly the third stratum. -/
lemma sharp_XqMinusP {w : ℕ} (hw : 1 ≤ w) :
    (allocNS 2 (9 * w + 4) (5 * w + 2) (sharpDelta w)
      (sharpCleanAlloc hw)).XqMinusP =
        cleanStratum 3 (9 * w + 4) (sharpDelta w) := by
  classical
  let h := sharpCleanAlloc hw
  let S := allocNS 2 (9 * w + 4) (5 * w + 2) (sharpDelta w) h
  change S.XqMinusP = cleanStratum 3 (9 * w + 4) (sharpDelta w)
  ext x
  constructor
  · intro hx
    have hx' := Finset.mem_filter.mp hx
    have hxX : x ∈ S.Xlevel (2 * 2) := by
      have hxq := hx'.1
      rw [alloc_q 2 (9 * w + 4) (5 * w + 2) (sharpDelta w) h] at hxq
      exact hxq
    have hxnot : x ∉ S.primitives := hx'.2
    have hxSinf := sinf_of_top_not_primitive h hxX hxnot
    have hxAp : S.IsApery x := (S.mem_apery).1 ((S.mem_Xlevel).1 hxX).1
    unfold NS.IsApery at hxAp
    rw [alloc_mult 2 (9 * w + 4) (5 * w + 2) (sharpDelta w) h] at hxAp
    obtain ⟨j, t, σ, htj, hσ, hxrep⟩ := cleanNormal_of_Sinf hxSinf
    have htjeq : t = j := by
      by_contra hne
      have htlt : t < j := by omega
      have hj1 : 1 ≤ j := by omega
      have hsubeq : x - (9 * w + 4) = (j - 1) * (9 * w + 4) + σ := by
        have hjm : j * (9 * w + 4) =
            (9 * w + 4) + (j - 1) * (9 * w + 4) := by
          calc
            j * (9 * w + 4) = ((j - 1) + 1) * (9 * w + 4) := by
              have hj : j = (j - 1) + 1 := by omega
              rw [← hj]
            _ = (9 * w + 4) + (j - 1) * (9 * w + 4) := by ring
        rw [hxrep, hjm]
        omega
      have hprevSinf : Sinf (9 * w + 4) (sharpDelta w)
          (x - (9 * w + 4)) := by
        rw [hsubeq]
        apply Sinf_of_cleanNormal
        exact ⟨j - 1, t, σ, by omega, hσ, rfl⟩
      have hprevS : x - (9 * w + 4) ∈ S := mem_allocNS.mpr (Or.inl hprevSinf)
      rcases hxAp.2 with hlt | hnot
      · have hmul : 1 * (9 * w + 4) ≤ j * (9 * w + 4) :=
          Nat.mul_le_mul_right (9 * w + 4) hj1
        rw [hxrep] at hlt
        omega
      · exact hnot hprevS
    subst j
    have hxlevq : S.inLevel S.q x := by
      rw [alloc_q 2 (9 * w + 4) (5 * w + 2) (sharpDelta w) h]
      exact ((S.mem_Xlevel).1 hxX).2
    have hxbounds := (S.inLevel_q_iff).1 hxlevq
    rw [alloc_conductor 2 (9 * w + 4) (5 * w + 2) (sharpDelta w) h,
      alloc_mult 2 (9 * w + 4) (5 * w + 2) (sharpDelta w) h] at hxbounds
    have hcl : cleanThreshold 2 (9 * w + 4) (5 * w + 2) = 31 * w + 14 := by
      unfold cleanThreshold
      omega
    have hcum : 31 * w + 14 + (9 * w + 4) = 40 * w + 18 := by omega
    rw [hcl, hcum] at hxbounds
    have hσI : σ ∈ Finset.Icc (t * (2 * w + 1)) (t * (3 * w + 1)) := by
      rw [← sharpDelta_sumSetN]
      exact hσ
    have hσb := Finset.mem_Icc.mp hσI
    have ht3 : t = 3 := by
      by_cases ht3 : t = 3
      · exact ht3
      · by_cases htlow : t ≤ 2
        · interval_cases t <;> norm_num at hσb hxrep <;> omega
        · have ht4 : 4 ≤ t := by omega
          have hm4 : 4 * (9 * w + 4) ≤ t * (9 * w + 4) :=
            Nat.mul_le_mul_right (9 * w + 4) ht4
          have ha4 : 4 * (2 * w + 1) ≤ t * (2 * w + 1) :=
            Nat.mul_le_mul_right (2 * w + 1) ht4
          nlinarith
    subst t
    exact mem_cleanStratum.mpr ⟨σ, hσ, hxrep.symm⟩
  · intro hx
    have hxX4 : x ∈ S.Xlevel (2 * 2) := by
      exact cleanStratum_top_subset h hx
    have hxXq : x ∈ S.Xlevel S.q := by
      rw [alloc_q 2 (9 * w + 4) (5 * w + 2) (sharpDelta w) h]
      exact hxX4
    apply Finset.mem_filter.mpr
    refine ⟨hxXq, ?_⟩
    intro hxp
    have hxprim := (S.mem_primitives).1 hxp
    obtain ⟨σ, hσ, rfl⟩ := mem_cleanStratum.mp hx
    obtain ⟨a, ha, b, hb, c, hc, hσsum⟩ := Paper9.mem_sumSetN_three_iff.mp hσ
    have hySinf : Sinf (9 * w + 4) (sharpDelta w) ((9 * w + 4) + a) := by
      apply GenMonoid.of_mem
      rw [cleanGens, Finset.mem_insert]
      exact Or.inr (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    have hbc : b + c ∈ Paper9.sumSetN (sharpDelta w) 2 :=
      Paper9.mem_sumSetN_two_iff.mpr ⟨b, hb, c, hc, rfl⟩
    have hzSinf : Sinf (9 * w + 4) (sharpDelta w)
        (2 * (9 * w + 4) + (b + c)) := sinf_of_sumSetN hbc
    have hy : (9 * w + 4) + a ∈ S := mem_allocNS.mpr (Or.inl hySinf)
    have hz : 2 * (9 * w + 4) + (b + c) ∈ S := mem_allocNS.mpr (Or.inl hzSinf)
    apply hxprim.2.2 ((9 * w + 4) + a) (2 * (9 * w + 4) + (b + c)) hy hz
      (by omega) (by omega)
    rw [hσsum]
    ring

/-- The weighted odd-level sum for the sharp family is `5w+4`. -/
lemma sharp_cleanT (w : ℕ) :
    cleanT 2 (fun s => (Paper9.sumSetN (sharpDelta w) s).card) = 5 * w + 4 := by
  norm_num [cleanT, Finset.sum_range_succ, sumSetN_one, sharpDelta_card,
    sharpDelta_sumSetN_two_card, sharpDelta_sumSetN_three_card]
  omega

/-- The total number of points in the sharp top-strip strata is `6w+3`. -/
lemma sharp_cleanTotal (w : ℕ) :
    cleanTotal 2 (fun s => (Paper9.sumSetN (sharpDelta w) s).card) = 6 * w + 3 := by
  norm_num [cleanTotal, Finset.sum_range_succ, sumSetN_one, sharpDelta_card,
    sharpDelta_sumSetN_two_card, sharpDelta_sumSetN_three_card]
  omega

/-- The exact level data required by `prop:cleaninv` for the sharp family. -/
noncomputable def sharpInvariantData {w : ℕ} (hw : 1 ≤ w) :
    CleanInvariantData (allocNS 2 (9 * w + 4) (5 * w + 2) (sharpDelta w)
      (sharpCleanAlloc hw)) where
  r := 2
  K := (sharpDelta w).card
  a := fun s => (Paper9.sumSetN (sharpDelta w) s).card
  hr := by norm_num
  hq := alloc_q 2 (9 * w + 4) (5 * w + 2) (sharpDelta w) (sharpCleanAlloc hw)
  hPleft := alloc_Pleft_card 2 (9 * w + 4) (5 * w + 2) (sharpDelta w)
    (sharpCleanAlloc hw)
  ha_one := by rw [sumSetN_one]
  hodd := by
    intro s hs1 hsr
    have hlt : 2 * s - 1 <
        (allocNS 2 (9 * w + 4) (5 * w + 2) (sharpDelta w)
          (sharpCleanAlloc hw)).q := by
      rw [alloc_q 2 (9 * w + 4) (5 * w + 2) (sharpDelta w) (sharpCleanAlloc hw)]
      omega
    unfold NS.alpha
    rw [if_pos hlt, alloc_Xlevel_odd (sharpCleanAlloc hw) hs1 hsr,
      cleanStratum_card]
  heven := by
    intro s hs1 hsr
    have hlt : 2 * s <
        (allocNS 2 (9 * w + 4) (5 * w + 2) (sharpDelta w)
          (sharpCleanAlloc hw)).q := by
      rw [alloc_q 2 (9 * w + 4) (5 * w + 2) (sharpDelta w) (sharpCleanAlloc hw)]
      omega
    unfold NS.alpha
    rw [if_pos hlt, alloc_Xlevel_even (sharpCleanAlloc hw) hs1 hsr]
    simp
  htop := by
    have hq := alloc_q 2 (9 * w + 4) (5 * w + 2) (sharpDelta w)
      (sharpCleanAlloc hw)
    change (allocNS 2 (9 * w + 4) (5 * w + 2) (sharpDelta w)
      (sharpCleanAlloc hw)).alpha
        (allocNS 2 (9 * w + 4) (5 * w + 2) (sharpDelta w)
          (sharpCleanAlloc hw)).q = (Paper9.sumSetN (sharpDelta w) 3).card
    unfold NS.alpha
    rw [hq]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rw [sharp_XqMinusP hw, cleanStratum_card]

/-- **Paper 10, `prop:cleansharp`.**  The explicit consecutive-interval
family is clean of depth four and has all the displayed invariants. -/
theorem prop_cleansharp {w : ℕ} (hw : 1 ≤ w) :
    let S := allocNS 2 (9 * w + 4) (5 * w + 2) (sharpDelta w)
      (sharpCleanAlloc hw)
    S.mult = 9 * w + 4 ∧ S.conductor = 31 * w + 14 ∧ S.q = 4 ∧
      S.rho = 5 * w + 2 ∧ S.L.card = 5 * w + 8 ∧ S.p S.q = 3 * w ∧
      S.p S.q = 3 * (sharpDelta w).card - 3 ∧ S.embeddingDim = 4 * w + 2 ∧
      S.W0 = 5 * (w : ℤ) ^ 2 - w + 2 ∧
      S.W = 20 * (w : ℤ) ^ 2 + 11 * w + 2 ∧ 0 < S.W0 ∧ 0 < S.W := by
  let h := sharpCleanAlloc hw
  let S := allocNS 2 (9 * w + 4) (5 * w + 2) (sharpDelta w) h
  let D := sharpInvariantData hw
  have hmult : S.mult = 9 * w + 4 := alloc_mult 2 _ _ _ h
  have hq : S.q = 4 := alloc_q 2 _ _ _ h
  have hrho : S.rho = 5 * w + 2 := alloc_rho 2 _ _ _ h
  have hc : S.conductor = 31 * w + 14 := by
    rw [alloc_conductor 2 _ _ _ h]
    unfold cleanThreshold
    omega
  have hL : S.L.card = 5 * w + 8 := by
    have hL0 := (prop_cleaninv_of_data S D).1
    change S.L.card = 2 * 2 +
      cleanT 2 (fun s => (Paper9.sumSetN (sharpDelta w) s).card) at hL0
    rw [sharp_cleanT] at hL0
    omega
  have hp : S.p S.q = 3 * w := by
    have hp0 := (prop_cleaninv_of_data S D).2.1
    change S.p S.q = S.mult - 1 -
      cleanTotal 2 (fun s => (Paper9.sumSetN (sharpDelta w) s).card) at hp0
    rw [hmult, sharp_cleanTotal] at hp0
    omega
  have hpK : S.p S.q = 3 * (sharpDelta w).card - 3 := by
    rw [hp, sharpDelta_card]
    omega
  have he : S.embeddingDim = 4 * w + 2 := by
    have he0 := (prop_cleaninv_of_data S D).2.2.1
    change S.embeddingDim = (sharpDelta w).card + 1 + S.p S.q at he0
    rw [hp, sharpDelta_card] at he0
    omega
  have hdq : S.dq = 6 * w + 4 := by
    have hpadd := S.p_q_add_dq
    rw [hp, hmult] at hpadd
    omega
  have hP : S.Pleft.card = w + 2 := by
    rw [alloc_Pleft_card 2 _ _ _ h, sharpDelta_card]
  have hW0 : S.W0 = 5 * (w : ℤ) ^ 2 - w + 2 := by
    unfold NS.W0
    rw [hP, hL, hq, hdq, hrho]
    push_cast
    ring
  have hW : S.W = 20 * (w : ℤ) ^ 2 + 11 * w + 2 := by
    unfold NS.W
    rw [he, hL, hc]
    push_cast
    ring
  have hpos := cleansharp_pos hw
  exact ⟨hmult, hc, hq, hrho, hL, hp, hpK, he, hW0, hW,
    hW0.symm ▸ hpos.1, hW.symm ▸ hpos.2⟩

/-- **Paper 10, `cor:cleansharp`.**  For every `K≥2`, the family contains a
clean depth-four allocation with `|Δ|=K` and `p₄=3K-3`. -/
theorem cor_cleansharp (K : ℕ) (hK : 2 ≤ K) :
    ∃ (w : ℕ) (hw : 1 ≤ w), (sharpDelta w).card = K ∧
      let S := allocNS 2 (9 * w + 4) (5 * w + 2) (sharpDelta w)
        (sharpCleanAlloc hw)
      S.q = 4 ∧ S.p S.q = 3 * K - 3 := by
  let w := K - 1
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hcard : (sharpDelta w).card = K := by
    rw [sharpDelta_card]
    dsimp [w]
    omega
  obtain ⟨hmult, hc, hq, hrho, hL, hp, hpK, he, hW0, hW, hpos0, hposW⟩ :=
    prop_cleansharp hw
  refine ⟨w, hw, hcard, hq, ?_⟩
  rw [hpK, hcard]


end Paper10CleanSharp
end NumericalSemigroup
