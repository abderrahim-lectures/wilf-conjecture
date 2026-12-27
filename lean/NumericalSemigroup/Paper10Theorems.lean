import NumericalSemigroup.Paper10K3
import NumericalSemigroup.Paper10K4
import NumericalSemigroup.Paper10CleanBridge
import NumericalSemigroup.Paper10K4Witnesses
import NumericalSemigroup.Paper10K5Clean
import NumericalSemigroup.Paper10CleanSharp
import NumericalSemigroup.Paper10CleanAssembly
import NumericalSemigroup.Paper10CleanK2
import NumericalSemigroup.Paper10Boxes

/-!
# Paper 10: root-namespace interface for the main theorems

This module exposes the finalized paper labels in the root `Paper10`
namespace: the `K = 3`, `K = 4`, `K = 5` clean-region classifications and
their finite-box variants, the conjectural `conj:clean`, and the remark
`rem:cleanK3`.  All hypotheses depending on a finite exhaustive search are
explicit `Prop` predicates (`K3BoxCheck`, `K4AllBoxCheck`,
`K4CleanBoxCheck`, `K5CleanBoxCheck`, `AllBoxesCheck`) checked by
`research/formalization-paper10/verify_boxes10.py`; no search result is an
axiom.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

open Section5

/-! ## `thm:K3` and `cor:K3near` -/

/-- **Paper 10, `thm:K3`**: a depth-four concentrated semigroup with four
left primitives (`K = 3`) satisfies `W₀ ≥ ρ - 4`. -/
theorem thm_K3 (S : NS) (h : K3.Concentrated S) : (S.rho : ℤ) - 4 ≤ S.W0 :=
  K3.thm_K3 S h

/-- **Paper 10, `cor:K3near`**: exact near-miss classification for `K = 3`,
including `m ≥ 30` and `W ≥ 146`, from the explicit finite-box predicate. -/
theorem cor_K3near (hbox : K3BoxCheck) (S : NS) (h : K3.Concentrated S)
    (hneg : S.W0 < 0) :
    S.rho ≤ 3 ∧ S.alpha 0 = 1 ∧ S.alpha 1 = 3 ∧
      S.alpha 2 = 0 ∧ S.alpha 3 = 6 ∧ S.alpha 4 = 10 ∧
      S.dq = 20 ∧ S.L.card = 19 ∧ S.p 4 = S.mult - 20 ∧
      S.W0 = (S.rho : ℤ) - 4 ∧
      S.W = 15 * (S.mult : ℤ) - 304 + (S.rho : ℤ) ∧
      30 ≤ S.mult ∧ 146 ≤ S.W :=
  K3.cor_K3near_of_box hbox S h hneg

/-! ## `K = 4` clean region (`thm:K4clean`, `cor:K4near`,
`cor:K4cleanWilf`, `thm:K4all`) -/

/-- **Paper 10, `thm:K4clean`**: a clean depth-four concentrated semigroup
with `K = |Δ| = 4` has `α₂ = 0`, `α₃ = u ≤ 10`, `α₄ = w ≤ u^{<2>}` and
`W₀ = 60 + u - 4w + ρ`. -/
theorem thm_K4clean (S : NS) (hclean : CleanQ4 S) (hK : (Delta S).card = 4) :
    S.alpha 2 = 0 ∧ S.alpha 3 = u S ∧ u S ≤ 10 ∧
      S.alpha 4 = w S ∧ w S ≤ Macaulay.macaulayRaise 2 (u S) ∧
      S.W0 = 60 + (u S : ℤ) - 4 * (w S : ℤ) + (S.rho : ℤ) :=
  K4.thm_K4clean_of_cleanregion S hclean hK
    (cleanNumerics_of_cleanQ4_K4 hclean hK)

/-- **Paper 10, `cor:K4near`**: the near-miss classification in the clean
`K = 4` region together with the exact identities in a near-miss. -/
theorem cor_K4near (S : NS) (hclean : CleanQ4 S) (hK : (Delta S).card = 4) :
    (S.W0 < 0 ↔ S.alpha 2 = 0 ∧ S.alpha 3 = 10 ∧
      (S.alpha 4 = 18 ∨ S.alpha 4 = 19 ∨ S.alpha 4 = 20) ∧
      (S.rho : ℤ) < 4 * (S.alpha 4 : ℤ) - 70) ∧
    (S.W0 < 0 → S.L.card = 26 ∧ S.dq = 15 + S.alpha 4 ∧
      S.p 4 = S.mult - 15 - S.alpha 4 ∧
      S.W0 = 70 - 4 * (S.alpha 4 : ℤ) + (S.rho : ℤ) ∧
      S.W = 70 - 4 * (S.alpha 4 : ℤ) + (S.rho : ℤ) +
        22 * ((S.mult : ℤ) - 15 - (S.alpha 4 : ℤ))) := by
  have hN := cleanNumerics_of_cleanQ4_K4 hclean hK
  exact ⟨K4.cor_K4near_of_cleanregion S hclean hK hN,
    fun hneg => K4.cor_K4near_identities S hclean hK hN hneg⟩

/-- **Paper 10, `cor:K4cleanWilf`** (large-`m` part): in the clean `K = 4`
region, `W > 0` for `m ≥ 37` without any finite-box input. -/
theorem cor_K4cleanWilf_large (S : NS) (hclean : CleanQ4 S)
    (hK : (Delta S).card = 4) (hm : 37 ≤ S.mult) : 0 < S.W := by
  have hN := cleanNumerics_of_cleanQ4_K4 hclean hK
  rcases hN with ⟨ha2, ha3, ha4, hU, hW⟩
  have hW20 : w S ≤ 20 := le_trans hW (K4.r2_le_twenty hU)
  have hq := hclean.1.1
  have hconc := hclean.1.2
  have hk := K4.pleft_card_five_of_delta S hconc hK
  by_cases h0 : 0 ≤ S.W0
  · have hW22 := Paper9.prop_22 S
    rw [hq, K4.L_card_formula S hq hconc hk, ha2, ha3] at hW22
    have hdq := K4.dq_formula S hq hconc hk
    have hdqle : S.dq ≤ 35 := by rw [hdq, ha2, ha3, ha4]; omega
    have hpadd := S.p_q_add_dq
    rw [hq] at hpadd
    have hpposNat : 0 < S.p 4 := by omega
    have hppos : (0 : ℤ) < S.p 4 := by exact_mod_cast hpposNat
    have hfactor : (0 : ℤ) < ((16 + 2 * 0 + u S : ℕ) : ℤ) - 4 := by
      norm_num
      omega
    have hprod := mul_pos hppos hfactor
    rw [hW22]
    norm_num at hprod ⊢
    linarith
  · exact K4.wilf_pos_of_signature S hq hconc hk hm
      (K4.thm_K4all_signatures S hq hconc hk (lt_of_not_ge h0))

/-- **Paper 10, `cor:K4cleanWilf`**: in the clean `K = 4` region, `W > 0`
for `m ≥ 37` and `W ≥ 0` always, from the explicit finite-box predicate
`K4AllBoxCheck`. -/
theorem cor_K4cleanWilf (hbox : K4AllBoxCheck) (S : NS)
    (hclean : CleanQ4 S) (hK : (Delta S).card = 4) :
    (37 ≤ S.mult → 0 < S.W) ∧ 0 ≤ S.W :=
  K4.cor_K4cleanWilf_of_box hbox S hclean hK
    (cleanNumerics_of_cleanQ4_K4 hclean hK)

/-- **Paper 10, `thm:K4all`** (all concentrated `K = 4`, not necessarily
clean): the six-signature classification for `W₀ < 0`, positivity of `W` for
`m ≥ 37` in all six cases, and `W ≥ 0` for every concentrated `K = 4`
semigroup, from the explicit `K4AllBoxCheck`. -/
theorem thm_K4all (hbox : K4AllBoxCheck) (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hK : (Delta S).card = 4) :
    (S.W0 < 0 → K4.Signature (S.alpha 2) (S.alpha 3) (S.alpha 4)) ∧
    (K4.Signature (S.alpha 2) (S.alpha 3) (S.alpha 4) →
      37 ≤ S.mult → 0 < S.W) ∧
    0 ≤ S.W := by
  have hk : S.Pleft.card = 5 := K4.pleft_card_five_of_delta S hconc hK
  refine ⟨fun hneg => K4.thm_K4all_signatures S hq hconc hk hneg, ?_,
    K4.thm_K4all_of_box hbox S hq hconc hk⟩
  intro hsig hm
  exact K4.wilf_pos_of_signature S hq hconc hk hm hsig

/-- **Paper 10, `thm:K4all`** (realization part): five of the six signatures
are realized by explicit kernel-certified semigroups. -/
theorem thm_K4all_five_realized :
    K4.Witness.Realizes 0 10 18 (-1) K4WitnessData.a01018.data.NS ∧
    K4.Witness.Realizes 0 10 19 (-4) K4WitnessData.a01019.data.NS ∧
    K4.Witness.Realizes 0 10 20 (-2) K4WitnessData.a01020.data.NS ∧
    K4.Witness.Realizes 1 9 19 (-1) K4WitnessData.a1919.data.NS ∧
    K4.Witness.Realizes 1 9 20 (-2) K4WitnessData.a1920.data.NS :=
  K4.Witness.all_five_realized

/-! ## `K = 5` clean region (`thm:K5clean`, `cor:K5near`,
`cor:K5cleanWilf`) -/

/-- **Paper 10, `thm:K5clean`**: a clean depth-four concentrated semigroup
with `K = |Δ| = 5` has `α₂ = 0`, `α₃ = u ≤ 15`, `α₄ = w ≤ u^{<2>}` and
`W₀ = 90 + 2u - 4w + ρ`. -/
theorem thm_K5clean (S : NS) (hclean : CleanQ4 S) (hK : (Delta S).card = 5) :
    S.alpha 2 = 0 ∧ S.alpha 3 = u S ∧ u S ≤ 15 ∧
      S.alpha 4 = w S ∧ w S ≤ Macaulay.macaulayRaise 2 (u S) ∧
      S.W0 = 90 + 2 * (u S : ℤ) - 4 * (w S : ℤ) + (S.rho : ℤ) := by
  have hn : S.Pleft.card = 6 := by
    have := Pleft_card_eq_one_add_Delta S hclean.1.2
    omega
  exact K5.thm_K5clean S hclean hn

/-- **Paper 10, `cor:K5near`**: the six-pair classification in the clean
`K = 5` region and the realization of all six pairs. -/
theorem cor_K5near (S : NS) (hclean : CleanQ4 S) (hK : (Delta S).card = 5) :
    (S.W0 < 0 ↔ K5.NearPair (u S) (w S) ∧
      (S.rho : ℤ) < 4 * (w S : ℤ) - 90 - 2 * (u S : ℤ)) ∧
      K5.RealizesNearPair 14 30 0 ∧ K5.RealizesNearPair 15 31 0 ∧
      K5.RealizesNearPair 15 32 6 ∧ K5.RealizesNearPair 15 33 8 ∧
      K5.RealizesNearPair 15 34 12 ∧ K5.RealizesNearPair 15 35 2 := by
  have hn : S.Pleft.card = 6 := by
    have := Pleft_card_eq_one_add_Delta S hclean.1.2
    omega
  exact K5.cor_K5near S hclean hn

/-- **Paper 10, `cor:K5cleanWilf`** (large-`m` part): in the clean `K = 5`
region, `W > 0` for `m ≥ 57` without any finite-box input. -/
theorem cor_K5cleanWilf_large (S : NS) (hclean : CleanQ4 S)
    (hK : (Delta S).card = 5) (hm : 57 ≤ S.mult) : 0 < S.W := by
  have hn : S.Pleft.card = 6 := by
    have := Pleft_card_eq_one_add_Delta S hclean.1.2
    omega
  exact K5.cor_K5cleanWilf_large S hclean hn hm

/-- **Paper 10, `cor:K5cleanWilf`**: in the clean `K = 5` region, `W > 0`
for `m ≥ 57` and `W ≥ 0` always, from the explicit finite-box predicate
`K5CleanBoxCheck`. -/
theorem cor_K5cleanWilf (hbox : K5CleanBoxCheck) (S : NS)
    (hclean : CleanQ4 S) (hK : (Delta S).card = 5) :
    (57 ≤ S.mult → 0 < S.W) ∧ 0 ≤ S.W := by
  have hn : S.Pleft.card = 6 := by
    have := Pleft_card_eq_one_add_Delta S hclean.1.2
    omega
  exact K5.cor_K5cleanWilf hbox S hclean hn

/-! ## `conj:clean` and `rem:cleanK3` -/

/-- **Paper 10, `conj:clean`** (conjecture, stated but not assumed): every
clean allocation with `r = 2` satisfies `p₄ ≥ 3K - 3` with `K = |Δ|`. -/
def CleanSharpConjecture : Prop :=
  ∀ (m rho : ℕ) (Δ : Finset ℕ) (h : CleanAlloc 2 m rho Δ),
    3 * Δ.card - 3 ≤ (allocNS 2 m rho Δ h).p 4

/-- The equivalently displayed form of `conj:clean`:
`m ≥ |2Δ| + |3Δ| + 4K - 2`. -/
def CleanSharpConjectureAlt : Prop :=
  ∀ (m rho : ℕ) (Δ : Finset ℕ) (_h : CleanAlloc 2 m rho Δ),
    4 * Δ.card + (Paper9.sumSetN Δ 2).card + (Paper9.sumSetN Δ 3).card - 2 ≤ m

/-- The two displayed forms of `conj:clean` are equivalent for clean
allocations with `r = 2`. -/
lemma cleanSharp_pointwise_iff {m rho : ℕ} {Δ : Finset ℕ}
    (h : CleanAlloc 2 m rho Δ) :
    (3 * Δ.card - 3 ≤ (allocNS 2 m rho Δ h).p 4 ↔
      4 * Δ.card + (Paper9.sumSetN Δ 2).card +
        (Paper9.sumSetN Δ 3).card - 2 ≤ m) := by
  let S := allocNS 2 m rho Δ h
  let D := allocCleanInvariantData h
  have hI := prop_cleaninv h
  have hp : S.p S.q = m - 1 - cleanTotal 2 D.a := by
    simpa only [D, S] using hI.2.1
  have hm : m = 1 + Δ.card + cleanA 2 D.a + S.p S.q := by
    simpa only [D, S] using hI.2.2.2.1
  have hq : S.q = 4 := by
    have := (prop_cleanstrata 2 m rho Δ h).2.2.1
    dsimp [S]
    omega
  have hA : cleanA 2 D.a =
      (Paper9.sumSetN Δ 2).card + (Paper9.sumSetN Δ 3).card := by
    simp [cleanA, Finset.sum_range_succ, D, allocCleanInvariantData]
  have htot : cleanTotal 2 D.a =
      Δ.card + (Paper9.sumSetN Δ 2).card +
        (Paper9.sumSetN Δ 3).card := by
    simp [cleanTotal, Finset.sum_range_succ]
    change (Paper9.sumSetN Δ 1).card + (Paper9.sumSetN Δ 2).card +
      (Paper9.sumSetN Δ 3).card = _
    rw [sumSetN_one_eq]
  have hp4 : S.p 4 = m - 1 - cleanTotal 2 D.a := by simpa [hq] using hp
  have hm4 : m = 1 + Δ.card + cleanA 2 D.a + S.p 4 := by
    simpa [hq] using hm
  rw [hA] at hm4
  dsimp only [S] at hp4 hm4 ⊢
  rw [htot] at hp4
  rw [hp4, hm4]
  omega

/-- **Paper 10, `conj:clean`**: the two displayed forms are equivalent. -/
theorem CleanSharpConjecture_iff_alt :
    CleanSharpConjecture ↔ CleanSharpConjectureAlt := by
  constructor
  · intro hC m rho Δ h
    exact (cleanSharp_pointwise_iff h).mp (hC m rho Δ h)
  · intro hC m rho Δ h
    exact (cleanSharp_pointwise_iff h).mpr (hC m rho Δ h)

/-- **Paper 10, `rem:cleanK3`**: every clean allocation with `K ≤ 3`
satisfies `W ≥ 0`; cases `K = 1, 2` are `prop:cleanK1` and `prop:cleanK2`
(the latter from the explicit `RecFGH`), and `K = 3` is the recalled Svoray
input `Paper31.RecSvoray` (`Pleft.card = 4`). -/
theorem rem_cleanK3 (hFGH : RecFGH) (hSvoray : Paper31.RecSvoray)
    {r m rho : ℕ} {Δ : Finset ℕ} (h : CleanAlloc r m rho Δ)
    (hK : Δ.card ≤ 3) : 0 ≤ (allocNS r m rho Δ h).W := by
  have hpos : 1 ≤ Δ.card := Finset.card_pos.mpr h.2.2.2.1
  interval_cases hcard : Δ.card
  · exact (prop_cleanK1 h hcard).2
  · exact (prop_cleanK2 hFGH h hcard).2
  · have hP : (allocNS r m rho Δ h).Pleft.card = 4 := by
      rw [alloc_Pleft_card h, hcard]
    exact prop_svoray hSvoray _ (by omega)

end Paper10
end NumericalSemigroup
