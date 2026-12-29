import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-! # Reduced Möbius value of a finite height-two poset -/

open scoped BigOperators

namespace Paper16
namespace HeightTwo

noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

local instance : DecidableLE α := Classical.decRel _
local instance : DecidableLT α := Classical.decRel _

/-- A finite poset with a new bottom and a new top. -/
abbrev QHat (α : Type*) [LE α] := WithBot (WithTop α)

local instance : Fintype (QHat α) :=
  inferInstanceAs (Fintype (Option (Option α)))

local instance : LocallyFiniteOrder (QHat α) := Fintype.toLocallyFiniteOrder

/-- The embedding of original elements into `QHat`. -/
def emb (q : α) : QHat α := ((q : WithTop α) : WithBot (WithTop α))

lemma emb_inj : Function.Injective (emb : α → QHat α) := by
  intro a b h
  simpa [emb] using h

def embEmbedding : α ↪ QHat α := ⟨emb, emb_inj⟩

@[simp] lemma embEmbedding_apply (a : α) : embEmbedding a = emb a := rfl

/-- Strict predecessors in the original poset. -/
def atomsBelow (q : α) : Finset α := Finset.univ.filter (fun a => a < q)

lemma ico_bot_emb (q : α) :
    Finset.Ico (⊥ : QHat α) (emb q) =
      insert ⊥ ((atomsBelow q).map embEmbedding) := by
  ext x
  induction x using WithBot.recBotCoe with
  | bot => simp [emb, WithBot.bot_lt_iff_ne_bot]
  | coe x =>
    induction x using WithTop.recTopCoe with
    | top => simp [emb, embEmbedding, ← WithBot.coe_top]
    | coe a => simp [emb, embEmbedding, atomsBelow]

lemma ico_bot_top :
    Finset.Ico (⊥ : QHat α) (⊤ : QHat α) =
      insert ⊥ (Finset.univ.map embEmbedding) := by
  ext x
  induction x using WithBot.recBotCoe with
  | bot => simp [emb, WithBot.bot_lt_iff_ne_bot]
  | coe x =>
    induction x using WithTop.recTopCoe with
    | top => simp [emb, embEmbedding, ← WithBot.coe_top]
    | coe a => simp [emb, embEmbedding, ← WithBot.coe_top]

lemma atomsBelow_eq_empty_of_isMin {q : α} (hq : IsMin q) : atomsBelow q = ∅ := by
  ext a
  simp [atomsBelow, hq.not_lt]

lemma mu_bot_emb_of_isMin {q : α} (hq : IsMin q) :
    (IncidenceAlgebra.mu ℤ) (⊥ : QHat α) (emb q) = -1 := by
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (by simp [emb]), ico_bot_emb,
    atomsBelow_eq_empty_of_isMin hq]
  simp

/-- The height-two hypothesis: every predecessor of a nonminimal element is
minimal. No linearity or grading hypothesis is needed. -/
def PredecessorsMinimal (α : Type*) [PartialOrder α] : Prop :=
  ∀ {a q : α}, a < q → ¬IsMin q → IsMin a

variable (hα : PredecessorsMinimal α)

include hα

/-- The height-two interval formula `μ(0,q) = r(q)-1`. -/
lemma mu_bot_emb (q : α) :
    (IncidenceAlgebra.mu ℤ) (⊥ : QHat α) (emb q) =
      ((atomsBelow q).card : ℤ) - 1 := by
  by_cases hq : IsMin q
  · rw [mu_bot_emb_of_isMin hq, atomsBelow_eq_empty_of_isMin hq]
    simp
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (by simp [emb]), ico_bot_emb]
  have hbot : (⊥ : QHat α) ∉ (atomsBelow q).map embEmbedding := by simp [embEmbedding, emb]
  rw [Finset.sum_insert hbot, Finset.sum_map]
  simp only [embEmbedding_apply]
  have hterm : ∀ a ∈ atomsBelow q,
      (IncidenceAlgebra.mu ℤ) (⊥ : QHat α) (emb a) = -1 := by
    intro a ha
    apply mu_bot_emb_of_isMin
    apply hα (Finset.mem_filter.mp ha).2 hq
  rw [Finset.sum_congr rfl hterm]
  simp
  ring

/-- Strict comparabilities in the original finite poset. -/
def strictComparable (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] : Finset (α × α) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)

lemma card_strictComparable_eq_sum :
    (strictComparable α).card = ∑ q : α, (atomsBelow q).card := by
  unfold strictComparable
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← Finset.card_filter]
  rfl

/-- **Height-two Möbius formula.** If every predecessor of a nonminimal
element is minimal, then `μhat(Q) = |Q|-1-E`, where `E` counts strict
comparabilities. -/
theorem reducedMu_eq_card_sub_one_sub_comparabilities :
    (IncidenceAlgebra.mu ℤ) (⊥ : QHat α) (⊤ : QHat α) =
      (Fintype.card α : ℤ) - 1 - (strictComparable α).card := by
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (by simp), ico_bot_top]
  have hbot : (⊥ : QHat α) ∉ Finset.univ.map embEmbedding := by simp [embEmbedding, emb]
  rw [Finset.sum_insert hbot, Finset.sum_map]
  simp only [embEmbedding_apply]
  have hsum : (∑ q : α, (IncidenceAlgebra.mu ℤ) (⊥ : QHat α) (emb q)) =
      ((strictComparable α).card : ℤ) - (Fintype.card α : ℤ) := by
    simp_rw [mu_bot_emb hα]
    rw [Finset.sum_sub_distrib]
    have hcardZ := congrArg (fun n : ℕ => (n : ℤ)) (card_strictComparable_eq_sum (α := α) hα)
    simp only [Nat.cast_sum] at hcardZ
    rw [← hcardZ]
    simp
  rw [hsum]
  simp
  ring

end
end HeightTwo
end Paper16
