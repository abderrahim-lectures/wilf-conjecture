-- Adapted from the Ultramath swarm member m2 (smY9xs9ve) algebra/partner development.
import NumericalSemigroup.Paper21M2Algebra

/-! # Paper 21 v14: the sparse partner bound -/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21M2

noncomputable section

/-- Ordered pairs from `R` inject into unordered pairs with repetition. -/
lemma orderedPairs_card_le_choose (R : Finset ℕ) :
    (Paper13.orderedPairs R).card ≤ Nat.choose (R.card + 1) 2 := by
  classical
  rw [← Finset.card_sym2 R]
  apply Finset.card_le_card_of_injOn (s := Paper13.orderedPairs R)
    (t := R.sym2) (fun p : ℕ × ℕ => Sym2.mk p.1 p.2)
  · intro p hp
    exact Finset.mk_mem_sym2_iff.mpr
      ⟨(Paper13.mem_orderedPairs.mp hp).1, (Paper13.mem_orderedPairs.mp hp).2.1⟩
  · intro p hp q hq heq
    have hp' := Paper13.mem_orderedPairs.mp hp
    have hq' := Paper13.mem_orderedPairs.mp hq
    rw [Sym2.eq_iff] at heq
    rcases heq with h | h
    · exact Prod.ext h.1 h.2
    · have he₁ : p.1 = q.2 := h.1
      have he₂ : p.2 = q.1 := h.2
      have h₁ : p.1 = p.2 := by omega
      have h₂ : q.1 = q.2 := by omega
      apply Prod.ext
      · omega
      · omega

/-- Decomposable targets whose canonical ordered witness crosses from the
fixed large residue `u` to a residue outside `largeDeficitSet`. -/
def partnerCrossTargets (S : NS) (u : ℕ) : Finset ℕ := by
  classical
  exact (Paper9.decomposableResidues S).filter (fun r =>
    ((Paper9.aperyWitness S r).1 = u ∧
        (Paper9.aperyWitness S r).2 ∉ Paper13.largeDeficitSet S) ∨
      ((Paper9.aperyWitness S r).2 = u ∧
        (Paper9.aperyWitness S r).1 ∉ Paper13.largeDeficitSet S))

/-- The non-large source opposite `u` in the canonical witness. -/
def partnerOther (S : NS) (u r : ℕ) : ℕ :=
  if (Paper9.aperyWitness S r).1 = u ∧
      (Paper9.aperyWitness S r).2 ∉ Paper13.largeDeficitSet S then
    (Paper9.aperyWitness S r).2
  else (Paper9.aperyWitness S r).1

lemma mem_partnerCrossTargets {S : NS} {u r : ℕ} :
    r ∈ partnerCrossTargets S u ↔ r ∈ Paper9.decomposableResidues S ∧
      (((Paper9.aperyWitness S r).1 = u ∧
          (Paper9.aperyWitness S r).2 ∉ Paper13.largeDeficitSet S) ∨
        ((Paper9.aperyWitness S r).2 = u ∧
          (Paper9.aperyWitness S r).1 ∉ Paper13.largeDeficitSet S)) := by
  classical
  unfold partnerCrossTargets
  simp only [Finset.mem_filter]

/-- Basic properties of the opposite source, including the ordered shape of
the canonical pair and largeness of `u`. -/
lemma partnerOther_spec (S : NS) {u r : ℕ}
    (hr : r ∈ partnerCrossTargets S u) :
    u ∈ Paper13.largeDeficitSet S ∧
      1 ≤ partnerOther S u r ∧ partnerOther S u r < S.mult ∧
      partnerOther S u r ∉ Paper13.largeDeficitSet S ∧
      Paper9.aperyW S u + Paper9.aperyW S (partnerOther S u r) =
        Paper9.aperyW S r ∧
      (Paper9.aperyWitness S r = (u, partnerOther S u r) ∨
        Paper9.aperyWitness S r = (partnerOther S u r, u)) := by
  classical
  obtain ⟨hrDec, hcross⟩ := mem_partnerCrossTargets.mp hr
  obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
  have hp := Paper9.aperyWitness_spec hrDec
  have hp1m : (Paper9.aperyWitness S r).1 < S.mult := by omega
  have hp2pos : 1 ≤ (Paper9.aperyWitness S r).2 := by omega
  have hlarge := Paper13.cor_large S hp.1 hp1m hp2pos hp.2.2.1 hr1 hrm hp.2.2.2
  by_cases hfirst : (Paper9.aperyWitness S r).1 = u ∧
      (Paper9.aperyWitness S r).2 ∉ Paper13.largeDeficitSet S
  · have hother : partnerOther S u r = (Paper9.aperyWitness S r).2 := by
      simp [partnerOther, hfirst]
    have hu : (Paper9.aperyWitness S r).1 = u := hfirst.1
    have hnot := hfirst.2
    have huL : u ∈ Paper13.largeDeficitSet S := by
      rcases hlarge with h | h
      · rwa [hu] at h
      · exact absurd h hnot
    refine ⟨huL, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hother]; exact hp2pos
    · rw [hother]; exact hp.2.2.1
    · rwa [hother]
    · rw [hother, ← hu]
      exact hp.2.2.2
    · left
      rw [hother, ← hu]
  · have hsecond : (Paper9.aperyWitness S r).2 = u ∧
        (Paper9.aperyWitness S r).1 ∉ Paper13.largeDeficitSet S := by
      rcases hcross with h | h
      · exact absurd h hfirst
      · exact h
    have hother : partnerOther S u r = (Paper9.aperyWitness S r).1 := by
      simp [partnerOther, hfirst]
    have hu : (Paper9.aperyWitness S r).2 = u := hsecond.1
    have hnot := hsecond.2
    have huL : u ∈ Paper13.largeDeficitSet S := by
      rcases hlarge with h | h
      · exact absurd h hnot
      · rwa [hu] at h
    refine ⟨huL, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hother]; exact hp.1
    · rw [hother]; exact hp1m
    · rwa [hother]
    · rw [hother, ← hu, Nat.add_comm]
      exact hp.2.2.2
    · right
      rw [hother, ← hu]

/-- Denominator in the cross-pair estimate, positive whenever `1 ≤ A`. -/
def partnerDenom (A : ℕ) : ℕ := if A = 1 then 1 else A - 1

/-- For a fixed large endpoint, the opposite source determines the target. -/
lemma partnerOther_inj (S : NS) (u : ℕ) :
    Set.InjOn (partnerOther S u) (partnerCrossTargets S u) := by
  classical
  intro r hr t ht heq
  obtain ⟨huL, hrpos, hrm, hrnot, hrsum, hpairR⟩ := partnerOther_spec S hr
  obtain ⟨_, htpos, htm, htnot, htsum, hpairT⟩ := partnerOther_spec S ht
  have hrDec := (mem_partnerCrossTargets.mp hr).1
  have htDec := (mem_partnerCrossTargets.mp ht).1
  have finish : Paper9.aperyWitness S r = Paper9.aperyWitness S t → r = t := by
    intro hp
    apply Paper9.aperyWitnessOccurrence_injOn S hrDec htDec
    unfold Paper9.aperyWitnessOccurrence
    rw [hp]
  have hleR := (Paper9.aperyWitness_spec hrDec).2.1
  have hleT := (Paper9.aperyWitness_spec htDec).2.1
  rcases hpairR with hpairR | hpairR <;> rcases hpairT with hpairT | hpairT
  · apply finish
    rw [hpairR, hpairT, heq]
  · rw [hpairR] at hleR
    rw [hpairT] at hleT
    have hu : u = partnerOther S u r := by omega
    exact (hrnot (hu ▸ huL)).elim
  · rw [hpairR] at hleR
    rw [hpairT] at hleT
    have hu : u = partnerOther S u r := by omega
    exact (hrnot (hu ▸ huL)).elim
  · apply finish
    rw [hpairR, hpairT, heq]

/-- Exact per-endpoint cross-pair bound, including the positive-source
argument when `A_u = 1`. -/
lemma partnerCross_card_le (S : NS) (u : ℕ) :
    let Lset := Paper13.largeDeficitSet S
    let sigma := ∑ r ∈ (Paper9.nonzeroResidues S) \ Lset, Paper9.deficit S r
    (partnerCrossTargets S u).card ≤ crossCharge sigma (S.q - Paper9.deficit S u) := by
  classical
  dsimp only
  let W := partnerCrossTargets S u
  let A := S.q - Paper9.deficit S u
  let A' := if A = 1 then 2 else A
  let sigma := ∑ r ∈ (Paper9.nonzeroResidues S) \ Paper13.largeDeficitSet S,
    Paper9.deficit S r
  by_cases hW : W = ∅
  · simp [W, hW]
  obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hW
  have huL : u ∈ Paper13.largeDeficitSet S := (partnerOther_spec S hr₀).1
  obtain ⟨hu1, hum, hduLarge⟩ := Paper13.mem_largeDeficitSet.mp huL
  have hk := Paper9.kunzK_pos_of_pos hu1 hum
  have hb := Paper9.bcoef_le_q S u
  have hq := S.q_pos
  have hApos : 1 ≤ A := by
    dsimp [A]
    unfold Paper9.deficit
    omega
  have hA' : 2 ≤ A' := by
    dsimp [A']
    split_ifs <;> omega
  have hWsub : ∀ r ∈ W, r ∈ Paper9.decomposableResidues S ∧
      Paper13.witnessVia S u r := by
    intro r hr
    have hs := partnerOther_spec S hr
    exact ⟨(mem_partnerCrossTargets.mp hr).1,
      ⟨partnerOther S u r, hs.2.1, hs.2.2.1, hs.2.2.2.2.1⟩⟩
  have hsrc : ∀ r ∈ W, 1 ≤ partnerOther S u r ∧
      partnerOther S u r < S.mult ∧
      Paper9.aperyW S u + Paper9.aperyW S (partnerOther S u r) =
        Paper9.aperyW S r := by
    intro r hr
    have hs := partnerOther_spec S hr
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.2.1⟩
  have hbound : ∀ r ∈ W, A' - 1 ≤ Paper9.deficit S (partnerOther S u r) := by
    intro r hr
    have hs := partnerOther_spec S hr
    have hrDec := (mem_partnerCrossTargets.mp hr).1
    obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
    have hd := Paper9.lem_deficit S hu1 hum hs.2.1 hs.2.2.1 hr1 hrm hs.2.2.2.2.1
    have hp := Paper13.lem_pairsumbound S hu1 hum hs.2.1 hs.2.2.1 hr1 hrm
      hs.2.2.2.2.1
    by_cases hA1 : A = 1
    · simp [A', hA1]
      exact hd.1.2
    · have hAeq : Paper9.deficit S u + A = S.q := by
        dsimp [A]
        omega
      simp [A', hA1]
      omega
  have hmul := Paper13.card_mul_le_sum_sources S hA' hWsub
    (partnerOther S u) hsrc (partnerOther_inj S u) hbound
  have himage : W.image (partnerOther S u) ⊆
      (Paper9.nonzeroResidues S) \ Paper13.largeDeficitSet S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hs := partnerOther_spec S hr
    exact Finset.mem_sdiff.mpr
      ⟨Paper9.mem_nonzeroResidues.mpr ⟨hs.2.1, hs.2.2.1⟩, hs.2.2.2.1⟩
  have hsum : (∑ j ∈ W.image (partnerOther S u), Paper9.deficit S j) ≤ sigma := by
    dsimp [sigma]
    exact Finset.sum_le_sum_of_subset_of_nonneg himage
      (fun x _ _ => Nat.zero_le _)
  have hdenEq : A' - 1 = partnerDenom A := by
    by_cases h : A = 1 <;> simp [A', partnerDenom, h]
  rw [hdenEq] at hmul
  have hcard : W.card * partnerDenom A ≤ sigma := hmul.trans hsum
  have hden : 0 < partnerDenom A := by
    dsimp [partnerDenom]
    split_ifs <;> omega
  have hdiv : W.card ≤ sigma / partnerDenom A :=
    (Nat.le_div_iff_mul_le hden).2 hcard
  change W.card ≤ crossCharge sigma A
  by_cases h : A = 1
  · simpa [crossCharge, partnerDenom, h] using hdiv
  · simpa [crossCharge, partnerDenom, h] using hdiv

/-- Decomposable targets whose canonical witness has both endpoints in `L`. -/
def partnerLargeLargeTargets (S : NS) : Finset ℕ := by
  classical
  exact (Paper9.decomposableResidues S).filter (fun r =>
    (Paper9.aperyWitness S r).1 ∈ Paper13.largeDeficitSet S ∧
      (Paper9.aperyWitness S r).2 ∈ Paper13.largeDeficitSet S)

/-- Large--large targets inject into ordered pairs from `L`. -/
lemma partnerLargeLarge_card_le (S : NS) :
    (partnerLargeLargeTargets S).card ≤
      Nat.choose ((Paper13.largeDeficitSet S).card + 1) 2 := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := partnerLargeLargeTargets S)
    (t := Paper13.orderedPairs (Paper13.largeDeficitSet S))
    (Paper9.aperyWitness S) (by
      intro p hp
      obtain ⟨hpDec, hpL⟩ := Finset.mem_filter.mp hp
      exact Paper13.mem_orderedPairs.mpr
        ⟨hpL.1, hpL.2, (Paper9.aperyWitness_spec hpDec).2.1⟩) (by
      intro r hr t ht heq
      have hrDec := (Finset.mem_filter.mp hr).1
      have htDec := (Finset.mem_filter.mp ht).1
      apply Paper9.aperyWitnessOccurrence_injOn S hrDec htDec
      unfold Paper9.aperyWitnessOccurrence
      rw [heq])
  exact h.trans (orderedPairs_card_le_choose (Paper13.largeDeficitSet S))

/-- **Lemma `lem:partner`.**  The full sparse partner bound, with no recalled
partner proposition or finite-computation hypothesis. -/
theorem lem_partner (S : NS) :
    let Lset := Paper13.largeDeficitSet S
    let k := Lset.card
    let sigma := ∑ r ∈ (Paper9.nonzeroResidues S) \ Lset, Paper9.deficit S r
    Paper20.D S ≤ Nat.choose (k + 1) 2 +
      ∑ u ∈ Lset, crossCharge sigma (S.q - Paper9.deficit S u) := by
  classical
  dsimp only
  let Lset := Paper13.largeDeficitSet S
  let sigma := ∑ r ∈ (Paper9.nonzeroResidues S) \ Lset, Paper9.deficit S r
  let LL := (Paper9.decomposableResidues S).filter (fun r =>
    (Paper9.aperyWitness S r).1 ∈ Lset ∧ (Paper9.aperyWitness S r).2 ∈ Lset)
  let CC := (Paper9.decomposableResidues S).filter (fun r =>
    ¬((Paper9.aperyWitness S r).1 ∈ Lset ∧ (Paper9.aperyWitness S r).2 ∈ Lset))
  have hsplit : LL.card + CC.card = (Paper9.decomposableResidues S).card := by
    exact Finset.card_filter_add_card_filter_not _
  have hLL : LL.card ≤ Nat.choose (Lset.card + 1) 2 := by
    exact partnerLargeLarge_card_le S
  have hsub : CC ⊆ Lset.biUnion (partnerCrossTargets S) := by
    intro r hr
    obtain ⟨hrDec, hnot⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hrm, _⟩ := Paper9.mem_decomposableResidues.mp hrDec
    have hp := Paper9.aperyWitness_spec hrDec
    have hp1m : (Paper9.aperyWitness S r).1 < S.mult := by omega
    have hp2pos : 1 ≤ (Paper9.aperyWitness S r).2 := by omega
    have hlarge := Paper13.cor_large S hp.1 hp1m hp2pos hp.2.2.1 hr1 hrm hp.2.2.2
    rcases hlarge with h1 | h2
    · by_cases h2 : (Paper9.aperyWitness S r).2 ∈ Lset
      · exact (hnot ⟨h1, h2⟩).elim
      · apply Finset.mem_biUnion.mpr
        refine ⟨(Paper9.aperyWitness S r).1, h1, ?_⟩
        apply mem_partnerCrossTargets.mpr
        exact ⟨hrDec, Or.inl ⟨rfl, h2⟩⟩
    · by_cases h1 : (Paper9.aperyWitness S r).1 ∈ Lset
      · exact (hnot ⟨h1, h2⟩).elim
      · apply Finset.mem_biUnion.mpr
        refine ⟨(Paper9.aperyWitness S r).2, h2, ?_⟩
        apply mem_partnerCrossTargets.mpr
        exact ⟨hrDec, Or.inr ⟨rfl, h1⟩⟩
  have hCC : CC.card ≤ ∑ u ∈ Lset, crossCharge sigma (S.q - Paper9.deficit S u) := by
    calc
      CC.card ≤ (Lset.biUnion (partnerCrossTargets S)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Lset, (partnerCrossTargets S u).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ Lset, crossCharge sigma (S.q - Paper9.deficit S u) := by
        apply Finset.sum_le_sum
        intro u hu
        exact partnerCross_card_le S u
  change (Paper9.decomposableResidues S).card ≤ _
  rw [← hsplit]
  exact add_le_add hLL hCC

end
end Paper21M2
end NumericalSemigroup
