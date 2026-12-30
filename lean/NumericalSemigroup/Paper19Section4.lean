import NumericalSemigroup.Paper19Section2
import NumericalSemigroup.Paper19TypeBound
import NumericalSemigroup.Paper19StrictType
import NumericalSemigroup.Paper19PFBound
import NumericalSemigroup.Paper19Section45M3
import NumericalSemigroup.Paper16TwoGen

/-!
# Paper 19 Sections 4–5: sharpened type bounds and equality loci

This module gives the proved type-bound results (`prop:leveldecomp`,
`cor:typeantichain`, `thm:typeboundsharp`, `thm:typem-refine`,
`cor:typem-e`, `cor:equalm5`, `thm:stricttype` for `e ≥ 4` and the `e = 3`
recalled FGH case, `cor:neareq` from the recalled Svoray lemma,
`cor:conj4mult` from the recalled companion-paper inequality) together with
explicit recalled-source `Prop` hypotheses.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup.NS

namespace NumericalSemigroup
namespace Paper19

noncomputable section

/-! ## Bridge between the two PF/type definitions -/

lemma paper16_PF_eq (S : NS) : Paper16.PF S = S.PF := by
  classical
  ext x
  rw [Paper16.mem_PF, S.mem_PF]
  rfl

lemma type_eq_Paper16_type (S : NS) : S.type = Paper16.type S := by
  unfold NS.type Paper16.type
  rw [paper16_PF_eq S]

/-! ## Level decomposition -/

/-- **Paper 19 `prop:leveldecomp`**: `t = p_q + α_q + ∑_{j<q} μ_j` and
`μ_j ≤ α_j` for `1 ≤ j ≤ q-1`. -/
theorem prop_leveldecomp (S : NS) (hq2 : 2 ≤ S.q) :
    S.type = S.p S.q + S.alpha S.q +
        ∑ j ∈ Finset.Icc 1 (S.q - 1), S.mu j ∧
    ∀ j : ℕ, 1 ≤ j → j < S.q → S.mu j ≤ S.alpha j := by
  constructor
  · exact S.type_eq_p_add_alpha_add_sum_mu hq2
  · intro j hj1 hjq
    exact S.mu_le_alpha hj1 hjq

/-- **Paper 19 `cor:typeantichain`**: `t ≤ m - 1`, with equality iff `e = m`. -/
theorem cor_typeantichain (S : NS) :
    S.type ≤ S.mult - 1 ∧
    (S.type = S.mult - 1 ↔ S.embeddingDim = S.mult) := by
  exact ⟨S.type_le, S.type_eq_mult_sub_one_iff⟩

/-! ## Sharpened D'Anna–Moscariello bound -/

/-- **Paper 19 `thm:typeboundsharp`**: `t ≤ (e - 2)(|L| - q + 1) + 1`. -/
theorem thm_typeboundsharp (S : NS) :
    S.type ≤ (S.embeddingDim - 2) * (S.L.card - S.q + 1) + 1 := by
  have he2 : 2 ≤ S.embeddingDim := Paper19M3.embeddingDim_ge_two S
  by_cases he3 : 3 ≤ S.embeddingDim
  · have h := NS.type_le_e_minus_two_mul_tau_add_one (S := S) he3
    have htau : S.tau + 1 = S.L.card - S.q + 1 := rfl
    simpa [htau] using h
  · have heq2 : S.embeddingDim = 2 := by omega
    have htype16 : Paper16.type S = 1 := by
      apply Paper16.type_eq_one_of_chain
      exact Paper16.prop_chain_converse S heq2
    have htype : S.type = 1 := by
      rw [type_eq_Paper16_type, htype16]
    rw [heq2]
    norm_num
    exact htype.le

/-! ## Recalled Svoray type lower bound and refinements for `e < m` -/

/-- Svoray 2026, Lemma 2.2: if `3 ≤ e < m` and `e|L| ≤ c` then `t ≥ e`. -/
def RecSvorayType : Prop :=
  ∀ S : NS, 3 ≤ S.embeddingDim → S.embeddingDim < S.mult →
    S.embeddingDim * S.L.card ≤ S.conductor → S.embeddingDim ≤ S.type

/-- **Paper 19 `lem:svoray`**, conditional on the explicit recalled-source
proposition `RecSvorayType`. -/
theorem lem_svoray (h : RecSvorayType) (S : NS) (he3 : 3 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hle : S.embeddingDim * S.L.card ≤ S.conductor) :
    S.embeddingDim ≤ S.type :=
  h S he3 hem hle

/-- **Paper 19 `thm:typem-refine`**: `t ≤ (e-2)τ + 1 - u(τ-1)` for `2 ≤ e < m`. -/
theorem thm_typem_refine (S : NS) (he2 : 2 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) :
    (S.type : ℤ) ≤ ((S.embeddingDim : ℤ) - 2) * (S.tau : ℤ) + 1
      - (S.uCount : ℤ) * ((S.tau : ℤ) - 1) := by
  -- the strict-type refinement in `Paper19StrictType` already assumes `3 ≤ e`;
  -- for `e = 2` we use the two-generated type-one bridge and the bound is `1 ≤ 0+1`.
  by_cases he3 : 3 ≤ S.embeddingDim
  · exact S.type_le_e_minus_two_mul_tau_add_one_sub_u he3
  · have heq2 : S.embeddingDim = 2 := by omega
    have htype16 : Paper16.type S = 1 := by
      apply Paper16.type_eq_one_of_chain
      exact Paper16.prop_chain_converse S heq2
    have htype : S.type = 1 := by
      rw [type_eq_Paper16_type, htype16]
    have htau : (S.tau : ℤ) - 1 ≥ -1 := by
      have : (0 : ℤ) ≤ (S.tau : ℤ) := Nat.cast_nonneg _
      linarith
    rw [htype, heq2]
    have hne : (S.primitives.erase S.mult).Nonempty :=
      S.erase_mult_nonempty_of_embeddingDim_ge_two (by omega)
    have hcard : S.primQ.card = 0 := by
      rw [S.card_primQ hne, heq2]
    have hempty : S.primQ = ∅ := Finset.card_eq_zero.mp hcard
    have hu0 : S.uCount = 0 := by
      unfold uCount
      rw [hempty]
      simp
    rw [hu0]
    norm_num

/-- **Paper 19 `cor:typem-e`**: if `2 ≤ e < m`, then
`t ≤ (e - 2)(|L| - q) + 1`. -/
theorem cor_typem_e (S : NS) (he2 : 2 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) :
    S.type ≤ (S.embeddingDim - 2) * S.tau + 1 := by
  have href := thm_typem_refine S he2 hem
  have hτpos : 1 ≤ S.tau := Paper19M3.tau_pos_of_embeddingDim_lt_mult S hem
  have hu : (0 : ℤ) ≤ (S.uCount : ℤ) := Nat.cast_nonneg _
  have hτ1 : (0 : ℤ) ≤ (S.tau : ℤ) - 1 := by
    have : (1 : ℤ) ≤ (S.tau : ℤ) := by exact_mod_cast hτpos
    linarith
  have hprod : (0 : ℤ) ≤ (S.uCount : ℤ) * ((S.tau : ℤ) - 1) :=
    mul_nonneg hu hτ1
  have hZ : (S.type : ℤ) ≤
      ((S.embeddingDim : ℤ) - 2) * (S.tau : ℤ) + 1 := by linarith
  have hcast : (((S.embeddingDim - 2) * S.tau + 1 : ℕ) : ℤ) =
      ((S.embeddingDim : ℤ) - 2) * (S.tau : ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_sub (by omega : 2 ≤ S.embeddingDim)]
    norm_num
  rw [← hcast] at hZ
  exact_mod_cast hZ

/-- **Paper 19 `cor:neareq`**: `3 ≤ e < m` and `W ≤ 0` force `τ ≥ 2`. -/
theorem cor_neareq (hsv : RecSvorayType) (S : NS) (he3 : 3 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hW : S.W ≤ 0) : 2 ≤ S.tau := by
  have he2 : 2 ≤ S.embeddingDim := by omega
  have hle : S.embeddingDim * S.L.card ≤ S.conductor := by
    unfold NS.W at hW
    have : (S.embeddingDim : ℤ) * (S.L.card : ℤ) ≤ (S.conductor : ℤ) := by linarith
    exact_mod_cast this
  have htge : S.embeddingDim ≤ S.type := hsv S he3 hem hle
  have htle := cor_typem_e S he2 hem
  by_contra hlt
  have htau_le : S.tau ≤ 1 := by omega
  have hprod_le : (S.embeddingDim - 2) * S.tau + 1 ≤ S.embeddingDim - 1 := by
    have hcases : S.tau = 0 ∨ S.tau = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0]
      simp
      omega
    · rw [h1]
      simp
      omega
  omega

/-- **Paper 19 `cor:equalm5`**: for `3 ≤ e < m`, the sharpened bound is
`t ≤ (e-2)(|L|-q+1)+1-(e-2)`, so equality in `thm:typeboundsharp` can
only occur when `e = 2` or `e = m`. -/
theorem cor_equalm5 (S : NS) (he3 : 3 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) :
    (S.type : ℤ) ≤ ((S.embeddingDim : ℤ) - 2) *
        ((S.L.card : ℤ) - (S.q : ℤ) + 1) + 1 - ((S.embeddingDim : ℤ) - 2) ∧
    ((S.type = (S.embeddingDim - 2) * (S.L.card - S.q + 1) + 1) →
      S.embeddingDim = 2 ∨ S.embeddingDim = S.mult) := by
  have he2 : 2 ≤ S.embeddingDim := by omega
  have ht := cor_typem_e S he2 hem
  have hqle : S.q ≤ S.L.card := S.q_le_card_L
  have htauZ : (S.tau : ℤ) = (S.L.card : ℤ) - (S.q : ℤ) := by
    unfold NS.tau
    rw [Nat.cast_sub hqle]
  have htZ : (S.type : ℤ) ≤ ((S.embeddingDim : ℤ) - 2) * (S.tau : ℤ) + 1 := by
    have hcast : (((S.embeddingDim - 2) * S.tau + 1 : ℕ) : ℤ) =
        ((S.embeddingDim : ℤ) - 2) * (S.tau : ℤ) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        Nat.cast_sub (by omega : 2 ≤ S.embeddingDim)]
      norm_num
    rw [← hcast]
    exact_mod_cast ht
  have hfirst : (S.type : ℤ) ≤ ((S.embeddingDim : ℤ) - 2) *
        ((S.L.card : ℤ) - (S.q : ℤ) + 1) + 1 - ((S.embeddingDim : ℤ) - 2) := by
    rw [htauZ] at htZ
    have hring : ((S.embeddingDim : ℤ) - 2) * ((S.L.card : ℤ) - (S.q : ℤ)) + 1 =
        ((S.embeddingDim : ℤ) - 2) * ((S.L.card : ℤ) - (S.q : ℤ) + 1) + 1 -
          ((S.embeddingDim : ℤ) - 2) := by ring
    rw [hring] at htZ
    exact htZ
  refine ⟨hfirst, ?_⟩
  intro heq
  by_contra hnot
  have he_gt2 : (3 : ℤ) ≤ (S.embeddingDim : ℤ) := by exact_mod_cast he3
  have hcast_eq : ((S.type : ℕ) : ℤ) =
      ((S.embeddingDim : ℤ) - 2) * ((S.L.card : ℤ) - (S.q : ℤ) + 1) + 1 := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) heq
    have hqle' : S.q ≤ S.L.card := S.q_le_card_L
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_sub (by omega : 2 ≤ S.embeddingDim)] at h
    rw [Nat.cast_add, Nat.cast_sub hqle', Nat.cast_one] at h
    norm_num at h
    linarith
  have hstrict : ((S.embeddingDim : ℤ) - 2) *
        ((S.L.card : ℤ) - (S.q : ℤ) + 1) + 1 - ((S.embeddingDim : ℤ) - 2) <
      ((S.embeddingDim : ℤ) - 2) * ((S.L.card : ℤ) - (S.q : ℤ) + 1) + 1 := by
    linarith
  linarith

/-! ## Recalled FGH type bound and strict type inequality -/

/-- Fröberg–Gottlieb–Häggkvist (as recorded by Delgado 2020): embedding
dimension three implies type at most two. -/
def RecFGHType : Prop :=
  ∀ S : NS, S.embeddingDim = 3 → S.type ≤ 2

/-- **Paper 19 `thm:stricttype`**: for `3 ≤ e < m` and `τ ≥ 2`,
`t ≤ (e - 2)τ`.  For `e ≥ 4` this is proved in `Paper19StrictType`; the
`e = 3` case uses the explicit recalled FGH bound `RecFGHType`. -/
theorem thm_stricttype (hFGH : RecFGHType) (S : NS) (he3 : 3 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) (hτ : 2 ≤ S.tau) :
    S.type ≤ (S.embeddingDim - 2) * S.tau := by
  by_cases he4 : 4 ≤ S.embeddingDim
  · exact S.type_le_e_minus_two_mul_tau_nat he4 hem hτ
  · have he_eq3 : S.embeddingDim = 3 := by omega
    have ht2 : S.type ≤ 2 := hFGH S he_eq3
    rw [he_eq3]
    norm_num
    omega

/-! ## Recalled companion-paper inequality -/

/-- Recalled inequality `thm:conj4recalled` from the companion paper. -/
def RecConj4 : Prop :=
  ∀ S : NS, 3 ≤ S.embeddingDim → S.embeddingDim < S.mult →
    1 ≤ S.L.card - S.q →
    (S.mult : ℤ) - (S.embeddingDim : ℤ) ≤
      ((S.embeddingDim : ℤ) - 1) * ((S.L.card : ℤ) - (S.q : ℤ)) -
        ((S.embeddingDim : ℤ) - 2)

/-- **Paper 19 `thm:conj4recalled`**, conditional on the explicit recalled
companion-paper proposition `RecConj4`. -/
theorem thm_conj4recalled (h : RecConj4) (S : NS) (he3 : 3 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) (hΔ : 1 ≤ S.L.card - S.q) :
    (S.mult : ℤ) - (S.embeddingDim : ℤ) ≤
      ((S.embeddingDim : ℤ) - 1) * ((S.L.card : ℤ) - (S.q : ℤ)) -
        ((S.embeddingDim : ℤ) - 2) :=
  h S he3 hem hΔ

/-- **Paper 19 `cor:conj4mult`**: `m ≤ (e - 1)(|L| - q) + 2`. -/
theorem cor_conj4mult (h : RecConj4) (S : NS) (he3 : 3 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) (hΔ : 1 ≤ S.L.card - S.q) :
    (S.mult : ℤ) ≤ ((S.embeddingDim : ℤ) - 1) * ((S.L.card : ℤ) - (S.q : ℤ)) + 2 := by
  have hb := thm_conj4recalled h S he3 hem hΔ
  linarith

end

end Paper19
end NumericalSemigroup
