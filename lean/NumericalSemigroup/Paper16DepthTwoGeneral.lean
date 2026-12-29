import NumericalSemigroup.Paper16FamilyLabels
import NumericalSemigroup.Paper16QEquiv
import NumericalSemigroup.Paper16M4DepthTwoMobius

open scoped BigOperators
open Finset
open _root_.Paper16

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

lemma strictComparable_card_QType_eq_Q (S : NS) :
    (Finset.univ.filter (fun p : QType S × QType S => p.1 < p.2)).card =
      (_root_.Paper16.HeightTwo.strictComparable (_root_.Paper16.Q S)).card := by
  classical
  let e := qTypeIsoQ S
  let ep : QType S × QType S ≃ _root_.Paper16.Q S × _root_.Paper16.Q S :=
    e.toEquiv.prodCongr e.toEquiv
  have hiff : ∀ p : QType S × QType S,
      (p.1 < p.2) ↔ (ep p).1 < (ep p).2 := by
    intro p
    change p.1 < p.2 ↔ e p.1 < e p.2
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge]
    constructor
    · intro h
      exact ⟨(e.map_rel_iff').mpr h.1,
        fun hback => h.2 ((e.map_rel_iff').mp hback)⟩
    · intro h
      exact ⟨(e.map_rel_iff').mp h.1,
        fun hback => h.2 ((e.map_rel_iff').mpr hback)⟩
  have hcardSub : Fintype.card {p : QType S × QType S // p.1 < p.2} =
      Fintype.card {q : _root_.Paper16.Q S × _root_.Paper16.Q S // q.1 < q.2} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv ep hiff
  have hL : (Finset.univ.filter (fun p : QType S × QType S => p.1 < p.2)).card =
      Fintype.card {p : QType S × QType S // p.1 < p.2} := by
    rw [Fintype.card_subtype]
  have hR : (_root_.Paper16.HeightTwo.strictComparable (_root_.Paper16.Q S)).card =
      Fintype.card {q : _root_.Paper16.Q S × _root_.Paper16.Q S // q.1 < q.2} := by
    unfold _root_.Paper16.HeightTwo.strictComparable
    rw [Fintype.card_subtype, Finset.univ_product_univ]
  rw [hL, hR, hcardSub]

/-- **Paper 16, `thm:depth2formulas`, Möbius half**, for the dictionary
semigroup. -/
theorem depthTwo_muHat_QType (N ρ : ℕ) (U : Finset ℕ)
    (hm : 2 ≤ N + ρ + 1) (hN : 0 < N) (hNU : N ∉ U)
    (hU : U ⊆ Finset.Icc 1 (N - 1)) :
    muHat (P := QType (depthTwoNS N ρ U hm)) = muFormula (N + ρ + 1) N U := by
  classical
  let S := depthTwoNS N ρ U hm
  have hq : S.q = 2 := depthTwoNS_q N ρ U hm hN hNU
  have hqle : S.q ≤ 2 := by omega
  have hP : PredecessorsMinimal (QType S) := predecessorsMinimal_of_q_le_two S hqle
  have h := heightTwo_muHat hP
  let E := (Finset.univ.filter (fun p : QType S × QType S => p.1 < p.2)).card
  have hbridge : E = (_root_.Paper16.HeightTwo.strictComparable (_root_.Paper16.Q S)).card :=
    strictComparable_card_QType_eq_Q S
  have hEtheir := _root_.Paper16.depthTwo_strictComparable_card N ρ U hm hN hNU hU
  have hE : E = orderedReps N U := by
    rw [hbridge, hEtheir]
  rw [show muHat (P := QType S) = (Fintype.card (QType S) : ℤ) - 1 - (E : ℤ) by
    simpa [E] using h]
  have hcard : Fintype.card (QType S) = N + ρ + 1 - 1 := by
    rw [Q_card, depthTwoNS_mult]
  rw [hcard, hE]
  unfold muFormula
  have hcast : ((N + ρ + 1 - 1 : ℕ) : ℤ) = ((N + ρ + 1 : ℕ) : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N + ρ + 1)]
    norm_num
  rw [hcast]
  ring

end

end Paper16
end NumericalSemigroup
