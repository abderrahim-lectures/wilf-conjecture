import NumericalSemigroup.Paper16M4AperyPoset

open NumericalSemigroup

namespace Paper16

noncomputable section

variable {ι : Type*} [PartialOrder ι] [Fintype ι] [DecidableEq ι]
local instance : DecidableLE ι := Classical.decRel _
local instance : DecidableLT ι := Classical.decRel _
local instance : Fintype (HeightTwo.QHat ι) := HeightTwo.instFintypeQHat
local instance : LocallyFiniteOrder (HeightTwo.QHat ι) := HeightTwo.instLocallyFiniteOrderQHat

lemma depthTwoX_one_iff_mem {N r : ℕ} (U : Finset ℕ)
    (hr0 : r ≠ 0) (hrN : r ≤ N) : depthTwoX N U r = 1 ↔ r ∈ U := by
  simp [depthTwoX, hr0, show ¬N < r by omega]

lemma depthTwoX_two_iff_not_mem {N r : ℕ} (U : Finset ℕ)
    (hr0 : r ≠ 0) (hrN : r ≤ N) : depthTwoX N U r = 2 ↔ r ∉ U := by
  simp [depthTwoX, hr0, show ¬N < r by omega]

/-- The nonzero Apéry element indexed by a nonzero residue. -/
noncomputable def depthTwoQOfResidue (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    {r : ℕ} (hr0 : r ≠ 0) (hr : r < N + ρ + 1) : Q (depthTwoNS N ρ U hm) := by
  let S := depthTwoNS N ρ U hm
  let rf : Fin S.mult := ⟨r, lt_of_lt_of_eq hr (depthTwoNS_mult N ρ U hm).symm⟩
  refine ⟨S.aperyRep rf, Finset.mem_erase.mpr ⟨?_, S.mem_apery.mpr (S.aperyRep_apery rf)⟩⟩
  have hrep := depthTwoNS_aperyRep_eq N ρ U hm rf
  change S.aperyRep rf ≠ 0
  rw [hrep]
  have hx := depthTwoX_pos (N := N) U hr0
  dsimp [rf]
  omega

lemma depthTwoQOfResidue_val (N ρ : ℕ) (U : Finset ℕ) (hm : 2 ≤ N + ρ + 1)
    {r : ℕ} (hr0 : r ≠ 0) (hr : r < N + ρ + 1) :
    (depthTwoQOfResidue N ρ U hm hr0 hr).1 = r + (N + ρ + 1) * depthTwoX N U r := by
  exact depthTwoNS_aperyRep_eq N ρ U hm _

/-- Primitive nonzero Apéry elements are minimal in `Q`. -/
lemma isMin_of_isPrimitive {S : NS} {x : Q S} (hx : S.IsPrimitive x.1) : IsMin x := by
  rw [isMin_iff_forall_not_lt]
  intro z hz
  have hs := (Q_lt_iff S).mp hz
  have hzx : z.1 < x.1 := hs.1
  have hzS : z.1 ∈ S := (S.mem_apery.mp (Finset.mem_erase.mp z.2).2).1
  have hzpos : 0 < z.1 := by
    have hz0 := (Finset.mem_erase.mp z.2).1
    omega
  apply hx.2.2 (x.1 - z.1) z.1 hs.2 hzS (by omega) hzpos
  omega

/-- A level-one element of any dictionary semigroup is primitive. -/
lemma depthTwo_primitive_of_levelOne (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (x : Q (depthTwoNS N ρ U hm))
    (hx1 : depthTwoX N U (QResidue _ x).1 = 1) :
    (depthTwoNS N ρ U hm).IsPrimitive x.1 := by
  let S := depthTwoNS N ρ U hm
  have hxrep := QResidue_rep S x
  have hform := depthTwoNS_aperyRep_eq N ρ U hm (QResidue S x)
  have hr : (QResidue S x).1 < N + ρ + 1 :=
    lt_of_lt_of_eq (QResidue S x).2 (depthTwoNS_mult N ρ U hm)
  have hxlt : x.1 < 2 * (N + ρ + 1) := by
    rw [← hxrep, hform, hx1]
    omega
  have hxS : x.1 ∈ S := (S.mem_apery.mp (Finset.mem_erase.mp x.2).2).1
  have hxpos : 0 < x.1 := by
    have hx0 := (Finset.mem_erase.mp x.2).1
    omega
  refine ⟨hxS, hxpos, ?_⟩
  intro y z hy hz hypos hzpos
  have hym := S.mult_le hy hypos
  have hzm := S.mult_le hz hzpos
  rw [depthTwoNS_mult] at hym hzm
  omega

/-- Every strict predecessor in a depth-two Apéry poset has level one. -/
lemma depthTwo_source_levelOne (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (hN : 0 < N) (hNU : N ∉ U)
    {x y : Q (depthTwoNS N ρ U hm)} (hxy : x < y) :
    depthTwoX N U (QResidue _ x).1 = 1 := by
  let S := depthTwoNS N ρ U hm
  let r := QResidue S x
  have hr0 : r.1 ≠ 0 := QResidue_ne_zero S x
  dsimp [r] at *
  by_contra hx1
  have hx2 : depthTwoX N U r.1 = 2 := (depthTwoX_eq_one_or_two U hr0).resolve_left hx1
  have hs := (Q_lt_iff S).mp hxy
  have hxrep := QResidue_rep S x
  have hxform := depthTwoNS_aperyRep_eq N ρ U hm r
  have hyrep := QResidue_rep S y
  have hyform := depthTwoNS_aperyRep_le N ρ U hm hN hNU (QResidue S y)
  have hxlower : 2 * (N + ρ + 1) ≤ x.1 := by
    rw [← hxrep, hxform, hx2]
    omega
  have hyupper : y.1 ≤ 2 * (N + ρ + 1) + N := by
    rw [← hyrep]
    exact hyform
  have hdiff : y.1 - x.1 < N + ρ + 1 := by omega
  have hmle := S.mult_le hs.2 (Nat.sub_pos_of_lt hs.1)
  rw [depthTwoNS_mult] at hmle
  omega

/-- Every strict target in a depth-two Apéry poset has level two. -/
lemma depthTwo_target_levelTwo (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (hN : 0 < N) (hNU : N ∉ U)
    {x y : Q (depthTwoNS N ρ U hm)} (hxy : x < y) :
    depthTwoX N U (QResidue _ y).1 = 2 := by
  let S := depthTwoNS N ρ U hm
  let r := QResidue S y
  have hr0 : r.1 ≠ 0 := QResidue_ne_zero S y
  have h12 := depthTwoX_eq_one_or_two (N := N) U hr0
  rcases h12 with h1 | h2
  · have hprim := depthTwo_primitive_of_levelOne N ρ U hm y h1
    have hmin := isMin_of_isPrimitive hprim
    exact (hmin.not_lt hxy).elim
  · exact h2

lemma depthTwo_predecessorsMinimal (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (hN : 0 < N) (hNU : N ∉ U) :
    HeightTwo.PredecessorsMinimal (Q (depthTwoNS N ρ U hm)) := by
  intro x y hxy hy
  exact isMin_of_isPrimitive (depthTwo_primitive_of_levelOne N ρ U hm x
    (depthTwo_source_levelOne N ρ U hm hN hNU hxy))

/-- Strict comparabilities in any dictionary semigroup are counted by ordered
representations with sum in `V`. -/
theorem depthTwo_strictComparable_card (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (hN : 0 < N) (hNU : N ∉ U)
    (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    (HeightTwo.strictComparable (Q (depthTwoNS N ρ U hm))).card = orderedReps N U := by
  let S := depthTwoNS N ρ U hm
  symm
  unfold orderedReps HeightTwo.strictComparable
  apply Finset.card_bij
    (fun p hp =>
      (depthTwoQOfResidue N ρ U hm (r := p.1)
        (by have := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1; have := hU this; simp only [Finset.mem_Icc] at this; omega)
        (by have hp' := (Finset.mem_filter.mp hp).1; have hu := hU (Finset.mem_product.mp hp').1; simp only [Finset.mem_Icc] at hu; omega),
       depthTwoQOfResidue N ρ U hm (r := p.1 + p.2)
        (by have hp' := Finset.mem_filter.mp hp; have hs := (Finset.mem_sdiff.mp hp'.2).1; simp only [Finset.mem_Icc] at hs; omega)
        (by have hp' := Finset.mem_filter.mp hp; have hs := (Finset.mem_sdiff.mp hp'.2).1; simp only [Finset.mem_Icc] at hs; omega)))
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have huv := Finset.mem_product.mp hp'.1
    have hu : p.1 ∈ U := huv.1
    have hv : p.2 ∈ U := huv.2
    have hsV : p.1 + p.2 ∈ V N U := hp'.2
    have hsN : p.1 + p.2 ≤ N := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hsV).1).2
    have hsU : p.1 + p.2 ∉ U := (Finset.mem_sdiff.mp hsV).2
    have hu0 : p.1 ≠ 0 := by have := hU hu; simp only [Finset.mem_Icc] at this; omega
    have hv0 : p.2 ≠ 0 := by have := hU hv; simp only [Finset.mem_Icc] at this; omega
    have hs0 : p.1 + p.2 ≠ 0 := by omega
    have hxu : depthTwoX N U p.1 = 1 := (depthTwoX_one_iff_mem U hu0 (by omega)).mpr hu
    have hxv : depthTwoX N U p.2 = 1 := (depthTwoX_one_iff_mem U hv0 (by omega)).mpr hv
    have hxs : depthTwoX N U (p.1 + p.2) = 2 :=
      (depthTwoX_two_iff_not_mem U hs0 hsN).mpr hsU
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    apply (Q_lt_iff S).mpr
    rw [depthTwoQOfResidue_val, depthTwoQOfResidue_val, hxu, hxs]
    have hvlt : p.2 < N + ρ + 1 := by have := hU hv; simp only [Finset.mem_Icc] at this; omega
    have hvS : (N + ρ + 1) + p.2 ∈ S :=
      (mem_mult_add_depthTwoNS_iff N ρ U hm hvlt).mpr (Or.inr hxv)
    refine ⟨by omega, ?_⟩
    convert hvS using 1 <;> omega
  · intro p hp r hr heq
    have hp' := (Finset.mem_filter.mp hp).1
    have hr' := (Finset.mem_filter.mp hr).1
    have hpu := (Finset.mem_product.mp hp').1
    have hru := (Finset.mem_product.mp hr').1
    have hpuN : p.1 ≤ N := by have hh := hU hpu; simp only [Finset.mem_Icc] at hh; omega
    have hruN : r.1 ≤ N := by have hh := hU hru; simp only [Finset.mem_Icc] at hh; omega
    have hpu0 : p.1 ≠ 0 := by have hh := hU hpu; simp only [Finset.mem_Icc] at hh; omega
    have hru0 : r.1 ≠ 0 := by have hh := hU hru; simp only [Finset.mem_Icc] at hh; omega
    have hxp : depthTwoX N U p.1 = 1 := (depthTwoX_one_iff_mem U hpu0 hpuN).mpr hpu
    have hxr : depthTwoX N U r.1 = 1 := (depthTwoX_one_iff_mem U hru0 hruN).mpr hru
    have h1 := congrArg (fun z => z.1.1) heq
    rw [depthTwoQOfResidue_val, depthTwoQOfResidue_val, hxp, hxr] at h1
    have hpFirst : p.1 = r.1 := by omega
    apply Prod.ext
    · exact hpFirst
    · have h2 := congrArg (fun z => z.2.1) heq
      have hps := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).2).1
      have hrs := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).2).1
      have hps0 : p.1 + p.2 ≠ 0 := by omega
      have hrs0 : r.1 + r.2 ≠ 0 := by omega
      have hps2 : depthTwoX N U (p.1 + p.2) = 2 :=
        (depthTwoX_two_iff_not_mem U hps0 (Finset.mem_Icc.mp hps).2).mpr
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).2).2
      have hrs2 : depthTwoX N U (r.1 + r.2) = 2 :=
        (depthTwoX_two_iff_not_mem U hrs0 (Finset.mem_Icc.mp hrs).2).mpr
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).2).2
      rw [depthTwoQOfResidue_val, depthTwoQOfResidue_val, hps2, hrs2] at h2
      omega
  · intro z hz
    have hlt := (Finset.mem_filter.mp hz).2
    have hs := (Q_lt_iff S).mp hlt
    let r := QResidue S z.1
    let s := QResidue S z.2
    have hr0 : r.1 ≠ 0 := QResidue_ne_zero S z.1
    have hs0 : s.1 ≠ 0 := QResidue_ne_zero S z.2
    have hxr : depthTwoX N U r.1 = 1 := depthTwo_source_levelOne N ρ U hm hN hNU hlt
    have hxs : depthTwoX N U s.1 = 2 := depthTwo_target_levelTwo N ρ U hm hN hNU hlt
    have hrform := depthTwoNS_aperyRep_eq N ρ U hm r
    have hsform := depthTwoNS_aperyRep_eq N ρ U hm s
    have hrrep := QResidue_rep S z.1
    have hsrep := QResidue_rep S z.2
    have hrlt : r.1 < N + ρ + 1 := lt_of_lt_of_eq r.2 (depthTwoNS_mult N ρ U hm)
    have hslt : s.1 < N + ρ + 1 := lt_of_lt_of_eq s.2 (depthTwoNS_mult N ρ U hm)
    have hmle := S.mult_le hs.2 (Nat.sub_pos_of_lt hs.1)
    rw [depthTwoNS_mult] at hmle
    have hrs : r.1 ≤ s.1 := by
      rw [← hrrep, hrform, hxr] at hmle
      rw [← hsrep, hsform, hxs] at hmle
      omega
    have hrsne : r.1 ≠ s.1 := by
      intro heq
      rw [← heq, hxr] at hxs
      omega
    have hsN : s.1 ≤ N := by
      by_contra h
      have hNs : N < s.1 := by omega
      simp [depthTwoX, hs0, hNs] at hxs
    have hsU : s.1 ∉ U := (depthTwoX_two_iff_not_mem U hs0 hsN).mp hxs
    have hrN : r.1 ≤ N := by omega
    have hrU : r.1 ∈ U := (depthTwoX_one_iff_mem U hr0 hrN).mp hxr
    let v := s.1 - r.1
    have hvpos : 0 < v := by dsimp [v]; omega
    have hvN : v ≤ N := by dsimp [v]; omega
    have hdiff : z.2.1 - z.1.1 = (N + ρ + 1) + v := by
      rw [← hrrep, hrform, ← hsrep, hsform, hxr, hxs]
      dsimp [v]
      omega
    have hvS : (N + ρ + 1) + v ∈ S := by rw [← hdiff]; exact hs.2
    have hvlt : v < N + ρ + 1 := by dsimp [v]; omega
    have hxv : depthTwoX N U v = 1 := by
      rcases (mem_mult_add_depthTwoNS_iff N ρ U hm hvlt).mp hvS with hv0 | hxv
      · omega
      · exact hxv
    have hvU : v ∈ U := (depthTwoX_one_iff_mem U (by omega) hvN).mp hxv
    have hrsum : r.1 + v = s.1 := by dsimp [v]; omega
    refine ⟨(r.1, v), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨hrU, hvU⟩, ?_⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, hrsum ▸ hsN⟩, ?_⟩
      rwa [hrsum]
    · apply Prod.ext
      · apply Q.ext
        rw [depthTwoQOfResidue_val, hxr]
        have hrform1 := hrform
        rw [hxr] at hrform1
        exact hrform1.symm.trans hrrep
      · apply Q.ext
        rw [depthTwoQOfResidue_val, hrsum, hxs]
        have hsform2 := hsform
        rw [hxs] at hsform2
        exact hsform2.symm.trans hsrep

/-- **Actual reduced Möbius formula for every depth-two dictionary semigroup.** -/
theorem depthTwo_reducedMu (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (hN : 0 < N) (hNU : N ∉ U)
    (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    (IncidenceAlgebra.mu ℤ) (⊥ : HeightTwo.QHat (Q (depthTwoNS N ρ U hm)))
      (⊤ : HeightTwo.QHat (Q (depthTwoNS N ρ U hm))) = muFormula (N + ρ + 1) N U := by
  rw [HeightTwo.reducedMu_eq_card_sub_one_sub_comparabilities
    (depthTwo_predecessorsMinimal N ρ U hm hN hNU), Q_card,
    depthTwo_strictComparable_card N ρ U hm hN hNU hU, depthTwoNS_mult]
  unfold muFormula
  push_cast
  ring

end
end Paper16
