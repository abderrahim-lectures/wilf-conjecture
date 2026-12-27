import NumericalSemigroup.Paper9Deficit
import NumericalSemigroup.Paper9SparseCert
import NumericalSemigroup.Paper32FamiliesBase

/-!
# Paper 9: semigroup-to-certificate bridge for the sparse range

This module constructs the positive-deficit partition of Section 6 and the
ordered Apéry witnesses used by `lem:B3`. Residue-labelled pair occurrences
are kept until after the injection has been proved; only then are they mapped
to deficit values. Consequently equal parts are never identified accidentally.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- The nonzero residues `1,...,m-1` indexing the Apéry table. -/
noncomputable def nonzeroResidues (S : NS) : Finset ℕ :=
  Finset.Icc 1 (S.mult - 1)

/-- Nonzero residues having strictly positive deficit `d_r`. -/
noncomputable def positiveDeficitResidues (S : NS) : Finset ℕ :=
  (nonzeroResidues S).filter (fun r => 0 < deficit S r)

/-- The positive-deficit residues in increasing order. -/
noncomputable def positiveDeficitList (S : NS) : List ℕ :=
  (positiveDeficitResidues S).sort (· ≤ ·)

/-- The multiset `lam` of positive deficits, represented by a list. -/
noncomputable def semigroupDeficitPartition (S : NS) : List ℕ :=
  (positiveDeficitList S).map (deficit S)

/-- Nonzero residues whose Apéry representative is decomposable. -/
noncomputable def decomposableResidues (S : NS) : Finset ℕ := by
  classical
  exact (nonzeroResidues S).filter (fun r => aperyW S r ∈ Paper7.Dset S)

/-- The paper's number `s` of decomposable nonzero Apéry elements. -/
noncomputable def sparseDecomposableCard (S : NS) : ℕ :=
  (decomposableResidues S).card

lemma mem_nonzeroResidues {S : NS} {r : ℕ} :
    r ∈ nonzeroResidues S ↔ 1 ≤ r ∧ r < S.mult := by
  unfold nonzeroResidues
  simp only [Finset.mem_Icc]
  omega

lemma mem_positiveDeficitResidues {S : NS} {r : ℕ} :
    r ∈ positiveDeficitResidues S ↔
      1 ≤ r ∧ r < S.mult ∧ 0 < deficit S r := by
  unfold positiveDeficitResidues
  simp only [Finset.mem_filter, mem_nonzeroResidues]
  tauto

lemma positiveDeficitList_nodup (S : NS) :
    (positiveDeficitList S).Nodup := by
  exact Finset.sort_nodup _ _

lemma positiveDeficitList_sorted (S : NS) :
    (positiveDeficitList S).Pairwise (· ≤ ·) := by
  exact Finset.pairwise_sort _ _

lemma mem_positiveDeficitList {S : NS} {r : ℕ} :
    r ∈ positiveDeficitList S ↔
      1 ≤ r ∧ r < S.mult ∧ 0 < deficit S r := by
  unfold positiveDeficitList
  rw [Finset.mem_sort]
  exact mem_positiveDeficitResidues

lemma positiveDeficitList_toFinset (S : NS) :
    (positiveDeficitList S).toFinset = positiveDeficitResidues S := by
  exact Finset.sort_toFinset _ _

lemma positiveDeficitList_length (S : NS) :
    (positiveDeficitList S).length = (positiveDeficitResidues S).card := by
  exact Finset.length_sort _

lemma mem_decomposableResidues {S : NS} {r : ℕ} :
    r ∈ decomposableResidues S ↔
      1 ≤ r ∧ r < S.mult ∧ aperyW S r ∈ Paper7.Dset S := by
  unfold decomposableResidues
  simp only [Finset.mem_filter, mem_nonzeroResidues]
  tauto

lemma aperyW_mod_eq_of_mem_apery {S : NS} {x : ℕ} (hx : x ∈ S.apery) :
    aperyW S (x % S.mult) = x := by
  unfold aperyW
  rw [dif_pos (Nat.mod_lt x S.mult_pos)]
  exact (S.eq_aperyRep_of_mem_apery hx).symm

/-- Every decomposable nonzero residue has an ordered pair of nonzero
Apéry residues summing to it. -/
lemma exists_ordered_apery_witness {S : NS} {r : ℕ}
    (hr : r ∈ decomposableResidues S) :
    ∃ p : ℕ × ℕ, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < S.mult ∧
      aperyW S p.1 + aperyW S p.2 = aperyW S r := by
  obtain ⟨hr1, hrm, hrD⟩ := mem_decomposableResidues.mp hr
  obtain ⟨a, b, ha, hb, ha0, hb0, hsum⟩ :=
    sparse_apersum_exists (aperyW_apery hrm) hrD
  have hia : aperyW S (a % S.mult) = a := aperyW_mod_eq_of_mem_apery ha
  have hib : aperyW S (b % S.mult) = b := aperyW_mod_eq_of_mem_apery hb
  have hia0 : 1 ≤ a % S.mult := by
    by_contra hzero
    have hz : a % S.mult = 0 := by omega
    rw [hz, aperyW_zero] at hia
    omega
  have hib0 : 1 ≤ b % S.mult := by
    by_contra hzero
    have hz : b % S.mult = 0 := by omega
    rw [hz, aperyW_zero] at hib
    omega
  have hiam : a % S.mult < S.mult := Nat.mod_lt _ S.mult_pos
  have hibm : b % S.mult < S.mult := Nat.mod_lt _ S.mult_pos
  have hw : aperyW S (a % S.mult) + aperyW S (b % S.mult) = aperyW S r := by
    rw [hia, hib]
    exact hsum.symm
  by_cases hab : a % S.mult ≤ b % S.mult
  · exact ⟨(a % S.mult, b % S.mult), hia0, hab, hibm, hw⟩
  · refine ⟨(b % S.mult, a % S.mult), hib0, by omega, hiam, ?_⟩
    rw [Nat.add_comm]
    exact hw

/-- The chosen ordered witness `(i,j)` for a decomposable residue, with
`0` as an irrelevant value outside the decomposable residue set. -/
noncomputable def aperyWitness (S : NS) (r : ℕ) : ℕ × ℕ :=
  if hr : r ∈ decomposableResidues S then
    Classical.choose (exists_ordered_apery_witness hr)
  else 0

lemma aperyWitness_spec {S : NS} {r : ℕ}
    (hr : r ∈ decomposableResidues S) :
    1 ≤ (aperyWitness S r).1 ∧
      (aperyWitness S r).1 ≤ (aperyWitness S r).2 ∧
      (aperyWitness S r).2 < S.mult ∧
      aperyW S (aperyWitness S r).1 + aperyW S (aperyWitness S r).2 =
        aperyW S r := by
  unfold aperyWitness
  rw [dif_pos hr]
  exact Classical.choose_spec (exists_ordered_apery_witness hr)

/-- Residue-labelled pair occurrence attached to a chosen witness. -/
noncomputable def aperyWitnessOccurrence (S : NS) (r : ℕ) : ℕ × ℕ × Bool :=
  ((aperyWitness S r).1, (aperyWitness S r).2,
    decide ((aperyWitness S r).1 = (aperyWitness S r).2))

/-- Deficit-valued grouped source attached to a chosen witness. -/
noncomputable def aperyWitnessGroup (S : NS) (r : ℕ) : SparseGroup :=
  (deficit S (aperyWitness S r).1, deficit S (aperyWitness S r).2,
    decide ((aperyWitness S r).1 = (aperyWitness S r).2))

/-- Map a residue-labelled pair occurrence to its deficit values. -/
noncomputable def mapOccurrenceDeficit (S : NS) (g : ℕ × ℕ × Bool) : SparseGroup :=
  (deficit S g.1, deficit S g.2.1, g.2.2)

lemma mapOccurrenceDeficit_aperyWitness (S : NS) (r : ℕ) :
    mapOccurrenceDeficit S (aperyWitnessOccurrence S r) =
      aperyWitnessGroup S r := rfl

/-- `pairOccurrences` commutes with mapping the residue labels. -/
lemma pairOccurrences_map (f : ℕ → ℕ) : ∀ l : List ℕ,
    pairOccurrences (l.map f) =
      (pairOccurrences l).map (fun g => (f g.1, f g.2.1, g.2.2))
  | [] => rfl
  | a :: l => by
      simp only [List.map_cons, pairOccurrences, List.map_append,
        List.map_cons, List.map_map, pairOccurrences_map f l]
      congr 3

/-- The two labels of any pair occurrence occur in the original list. -/
lemma labels_mem_of_mem_pairOccurrences {g : ℕ × ℕ × Bool} :
    ∀ {l : List ℕ}, g ∈ pairOccurrences l → g.1 ∈ l ∧ g.2.1 ∈ l
  | [], hg => by simp [pairOccurrences] at hg
  | a :: l, hg => by
      simp only [pairOccurrences, List.mem_append, List.mem_cons,
        List.mem_map] at hg
      rcases hg with (hg | hg) | hg
      · subst g
        simp
      · obtain ⟨b, hb, rfl⟩ := hg
        simp [hb]
      · obtain ⟨h1, h2⟩ := labels_mem_of_mem_pairOccurrences hg
        exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

/-- On a nodup input, pair occurrences are pairwise distinct. -/
lemma pairOccurrences_nodup : ∀ {l : List ℕ}, l.Nodup →
    (pairOccurrences l).Nodup
  | [], _ => by simp [pairOccurrences]
  | a :: l, hl => by
      rw [List.nodup_cons] at hl
      have hrec := pairOccurrences_nodup hl.2
      have hcross : (l.map (fun b => (a, b, false))).Nodup := by
        apply List.Nodup.map _ hl.2
        intro x y hxy
        exact congrArg (fun z => z.2.1) hxy
      have hfirst : ((a, a, true) :: l.map (fun b => (a, b, false))).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, hcross⟩
        simp only [List.mem_map]
        rintro ⟨b, hb, heq⟩
        have := congrArg (fun z => z.2.2) heq
        contradiction
      simp only [pairOccurrences, List.nodup_append]
      refine ⟨hfirst, hrec, ?_⟩
      intro g hg1 b hb hgb
      subst b
      have hlabels := labels_mem_of_mem_pairOccurrences hb
      have hga : g.1 = a := by
        simp only [List.mem_cons, List.mem_map] at hg1
        rcases hg1 with hg1 | ⟨b, hb, rfl⟩
        · subst g; rfl
        · rfl
      exact hl.1 (hga ▸ hlabels.1)

/-- In a sorted nodup list, `i ≤ j` determines the exact ordered pair
occurrence, including the diagonal flag. -/
lemma mem_pairOccurrences_of_le {i j : ℕ} : ∀ {l : List ℕ},
    l.Pairwise (· ≤ ·) → l.Nodup → i ∈ l → j ∈ l → i ≤ j →
      (i, j, decide (i = j)) ∈ pairOccurrences l
  | [], _, _, hi, _, _ => by simp at hi
  | a :: l, hs, hn, hi, hj, hij => by
      rw [List.pairwise_cons] at hs
      rw [List.nodup_cons] at hn
      simp only [List.mem_cons] at hi hj
      rcases hi with hia | hi
      · subst i
        rcases hj with hja | hj
        · subst j
          simp [pairOccurrences]
        · have hne : a ≠ j := by
            intro h
            subst j
            exact hn.1 hj
          have hflag : decide (a = j) = false := decide_eq_false hne
          simp only [pairOccurrences, List.mem_append, List.mem_cons,
            List.mem_map, hflag]
          exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
      · rcases hj with hja | hj
        · subst j
          have hja : a ≤ i := hs.1 i hi
          have hia : i = a := le_antisymm hij hja
          exact False.elim (hn.1 (hia ▸ hi))
        · have hmem := mem_pairOccurrences_of_le hs.2 hn.2 hi hj hij
          simp only [pairOccurrences, List.mem_append]
          exact Or.inr hmem

/-- The positive-deficit list really is the deficit partition of `S`. -/
lemma semigroupDeficitPartition_isDeficitPartition (S : NS) (hq : 2 ≤ S.q) :
    IsDeficitPartition S.q (sparseDelta S) (semigroupDeficitPartition S) := by
  constructor
  · unfold semigroupDeficitPartition
    rw [← List.sum_toFinset (deficit S) (positiveDeficitList_nodup S),
      positiveDeficitList_toFinset]
    rw [sparseDelta_eq_sum_deficit]
    unfold positiveDeficitResidues nonzeroResidues
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hpos : 0 < deficit S r
    · simp [hpos]
    · have hz : deficit S r = 0 := by omega
      simp [hpos, hz]
  · intro a ha
    unfold semigroupDeficitPartition at ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hr1, hrm, hdr⟩ := mem_positiveDeficitList.mp hr
    exact ⟨hdr, deficit_le_pred hr1 hrm hq⟩

/-- The zero-deficit residue count is `m-1-h`, where `h=lam.length`. -/
lemma zero_deficit_card (S : NS) :
    ((nonzeroResidues S).filter (fun r => deficit S r = 0)).card =
      S.mult - 1 - (semigroupDeficitPartition S).length := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := nonzeroResidues S) (p := fun r => 0 < deficit S r)
  have hnot : (nonzeroResidues S).filter (fun r => ¬ 0 < deficit S r) =
      (nonzeroResidues S).filter (fun r => deficit S r = 0) := by
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, hz⟩
      exact ⟨hr, by omega⟩
    · rintro ⟨hr, hz⟩
      exact ⟨hr, by omega⟩
  rw [hnot] at hsplit
  have hcard : (nonzeroResidues S).card = S.mult - 1 := by
    unfold nonzeroResidues
    rw [Nat.card_Icc]
    have hm := S.mult_ge_two
    omega
  have hpos : (positiveDeficitResidues S).card =
      (semigroupDeficitPartition S).length := by
    unfold semigroupDeficitPartition
    rw [List.length_map, positiveDeficitList_length]
  unfold positiveDeficitResidues at hpos
  omega

/-- There is always one zero-deficit residue (`r*`), hence `h ≤ m-2`. -/
lemma semigroupDeficitPartition_length_le (S : NS) :
    (semigroupDeficitPartition S).length ≤ S.mult - 2 := by
  have hrstar : rstar S ∈ nonzeroResidues S := by
    exact mem_nonzeroResidues.mpr ⟨rstar_pos S, rstar_lt_mult S⟩
  have hz : rstar S ∈ (nonzeroResidues S).filter (fun r => deficit S r = 0) := by
    exact Finset.mem_filter.mpr ⟨hrstar, deficit_rstar S⟩
  have hcard := Finset.card_pos.mpr ⟨rstar S, hz⟩
  have hzero := zero_deficit_card S
  have hm := S.mult_ge_two
  omega

end Paper9
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- Both source residues of a chosen witness have positive deficit. -/
lemma aperyWitness_deficit_pos {S : NS} {r : ℕ} (hq : 2 ≤ S.q)
    (hr : r ∈ decomposableResidues S) :
    0 < deficit S (aperyWitness S r).1 ∧
      0 < deficit S (aperyWitness S r).2 := by
  obtain ⟨hr1, hrm, _⟩ := mem_decomposableResidues.mp hr
  obtain ⟨hi1, hij, hjm, hw⟩ := aperyWitness_spec hr
  have him : (aperyWitness S r).1 < S.mult := lt_of_le_of_lt hij hjm
  have hd := lem_deficit (S := S) (i := (aperyWitness S r).1)
    (j := (aperyWitness S r).2) (r := r) hi1 him
    (by omega : 1 ≤ (aperyWitness S r).2) hjm hr1 hrm hw
  exact hd.1

lemma aperyWitness_left_mem_positiveDeficitList {S : NS} {r : ℕ}
    (hq : 2 ≤ S.q) (hr : r ∈ decomposableResidues S) :
    (aperyWitness S r).1 ∈ positiveDeficitList S := by
  obtain ⟨hi1, hij, hjm, _⟩ := aperyWitness_spec hr
  have hd := aperyWitness_deficit_pos hq hr
  exact mem_positiveDeficitList.mpr
    ⟨hi1, lt_of_le_of_lt hij hjm, hd.1⟩

lemma aperyWitness_right_mem_positiveDeficitList {S : NS} {r : ℕ}
    (hq : 2 ≤ S.q) (hr : r ∈ decomposableResidues S) :
    (aperyWitness S r).2 ∈ positiveDeficitList S := by
  obtain ⟨hi1, hij, hjm, _⟩ := aperyWitness_spec hr
  have hd := aperyWitness_deficit_pos hq hr
  exact mem_positiveDeficitList.mpr ⟨by omega, hjm, hd.2⟩

/-- Every chosen witness is an actual occurrence in the positive-deficit
partition, not merely a pair of deficit values. -/
lemma aperyWitnessOccurrence_mem_pairOccurrences {S : NS} {r : ℕ}
    (hq : 2 ≤ S.q) (hr : r ∈ decomposableResidues S) :
    aperyWitnessOccurrence S r ∈ pairOccurrences (positiveDeficitList S) := by
  exact mem_pairOccurrences_of_le (positiveDeficitList_sorted S)
    (positiveDeficitList_nodup S)
    (aperyWitness_left_mem_positiveDeficitList hq hr)
    (aperyWitness_right_mem_positiveDeficitList hq hr)
    (aperyWitness_spec hr).2.1

/-- The deficit identity and order constraints packaged as the executable
certificate's `SparseAdmissible` proposition. -/
lemma sparseAdmissible_aperyWitness {S : NS} {r : ℕ} (hq : 2 ≤ S.q)
    (hr : r ∈ decomposableResidues S) :
    SparseAdmissible S.q
      (deficit S (aperyWitness S r).1)
      (deficit S (aperyWitness S r).2)
      (deficit S r)
      (decide ((aperyWitness S r).1 = (aperyWitness S r).2)) := by
  obtain ⟨hr1, hrm, _⟩ := mem_decomposableResidues.mp hr
  obtain ⟨hi1, hij, hjm, hw⟩ := aperyWitness_spec hr
  have him : (aperyWitness S r).1 < S.mult := lt_of_le_of_lt hij hjm
  have hj1 : 1 ≤ (aperyWitness S r).2 := by omega
  have hd := lem_deficit (S := S) (i := (aperyWitness S r).1)
    (j := (aperyWitness S r).2) (r := r) hi1 him hj1 hjm hr1 hrm hw
  have hbit : ∀ x : ℕ, bit (decide (deltaBit S x = 1)) = deltaBit S x := by
    intro x
    have hxle := deltaBit_le_one S x
    by_cases hx : deltaBit S x = 1
    · simp [bit, hx]
    · have hx0 : deltaBit S x = 0 := by omega
      simp [bit, hx, hx0]
  have heps : bit (decide (S.mult ≤
      (aperyWitness S r).1 + (aperyWitness S r).2)) =
      if S.mult ≤ (aperyWitness S r).1 + (aperyWitness S r).2 then 1 else 0 := by
    by_cases he : S.mult ≤ (aperyWitness S r).1 + (aperyWitness S r).2 <;>
      simp [bit, he]
  refine ⟨decide (deltaBit S (aperyWitness S r).1 = 1),
    decide (deltaBit S (aperyWitness S r).2 = 1),
    decide (deltaBit S r = 1),
    decide (S.mult ≤ (aperyWitness S r).1 + (aperyWitness S r).2),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hbit, heps] using hd.2.1.1
  · intro htop
    have hz := deltaBit_eq_zero_of_deficit_top hi1 him hq htop
    simp [hz]
  · intro htop
    have hz := deltaBit_eq_zero_of_deficit_top hj1 hjm hq htop
    simp [hz]
  · intro htop
    have hz := deltaBit_eq_zero_of_deficit_top hr1 hrm hq htop
    simp [hz]
  · intro he0 hsum
    have he0' : (if S.mult ≤ (aperyWitness S r).1 + (aperyWitness S r).2
        then 1 else 0) = 0 := by
      rw [← heps]
      exact he0
    have hsum' : 1 ≤ deltaBit S (aperyWitness S r).1 +
        deltaBit S (aperyWitness S r).2 := by
      simpa only [hbit] using hsum
    have hz := hd.2.2.1 he0' hsum'
    simp [bit, hz]
  · intro he1 hnot
    have he1' : (if S.mult ≤ (aperyWitness S r).1 + (aperyWitness S r).2
        then 1 else 0) = 1 := by
      rw [← heps]
      exact he1
    have hnot' : ¬(deltaBit S (aperyWitness S r).1 = 1 ∧
        deltaBit S (aperyWitness S r).2 = 1) := by
      intro hboth
      apply hnot
      exact ⟨by simp [hboth.1], by simp [hboth.2]⟩
    have hz := hd.2.2.2 he1' hnot'
    simp [bit, hz]
  · intro hsame
    have heq : (aperyWitness S r).1 = (aperyWitness S r).2 := by
      exact of_decide_eq_true hsame
    rw [heq]

/-- Boolean test for admission to at least one positive target value. -/
noncomputable def positiveOccurrenceTest (S : NS) (g : ℕ × ℕ × Bool) : Bool :=
  (semigroupDeficitPartition S).any (fun c =>
    sparseAdmissible S.q (deficit S g.1) (deficit S g.2.1) c g.2.2)

/-- Boolean test for admission to a positive target value or zero. -/
noncomputable def anyOccurrenceTest (S : NS) (g : ℕ × ℕ × Bool) : Bool :=
  (0 :: semigroupDeficitPartition S).any (fun c =>
    sparseAdmissible S.q (deficit S g.1) (deficit S g.2.1) c g.2.2)

/-- Residue-labelled occurrences admitted by a positive target. -/
noncomputable def positiveAdmissibleOccurrences (S : NS) : Finset (ℕ × ℕ × Bool) :=
  (pairOccurrences (positiveDeficitList S)).toFinset.filter
    (fun g => positiveOccurrenceTest S g = true)

/-- Residue-labelled occurrences admitted by a positive target or zero. -/
noncomputable def anyAdmissibleOccurrences (S : NS) : Finset (ℕ × ℕ × Bool) :=
  (pairOccurrences (positiveDeficitList S)).toFinset.filter
    (fun g => anyOccurrenceTest S g = true)

/-- The residue-labelled positive count agrees with `Ppos`. -/
lemma card_positiveAdmissibleOccurrences (S : NS) :
    (positiveAdmissibleOccurrences S).card =
      Ppos S.q (semigroupDeficitPartition S) := by
  unfold positiveAdmissibleOccurrences Ppos semigroupDeficitPartition
  rw [pairOccurrences_map, List.countP_map]
  have hcard := (pairOccurrences_nodup (positiveDeficitList_nodup S)).card_eq_countP
    (P := fun g => positiveOccurrenceTest S g = true)
  have hfun : (fun g => decide (positiveOccurrenceTest S g = true)) =
      positiveOccurrenceTest S := by
    funext g
    exact Bool.decide_eq_true
  rw [hfun] at hcard
  exact hcard

/-- The residue-labelled positive-or-zero count agrees with `Pany`. -/
lemma card_anyAdmissibleOccurrences (S : NS) :
    (anyAdmissibleOccurrences S).card =
      Pany S.q (semigroupDeficitPartition S) := by
  unfold anyAdmissibleOccurrences Pany semigroupDeficitPartition
  rw [pairOccurrences_map, List.countP_map]
  have hcard := (pairOccurrences_nodup (positiveDeficitList_nodup S)).card_eq_countP
    (P := fun g => anyOccurrenceTest S g = true)
  have hfun : (fun g => decide (anyOccurrenceTest S g = true)) =
      anyOccurrenceTest S := by
    funext g
    exact Bool.decide_eq_true
  rw [hfun] at hcard
  exact hcard

lemma positiveOccurrenceTest_aperyWitness {S : NS} {r : ℕ} (hq : 2 ≤ S.q)
    (hr : r ∈ decomposableResidues S) (hdr : 0 < deficit S r) :
    positiveOccurrenceTest S (aperyWitnessOccurrence S r) = true := by
  unfold positiveOccurrenceTest
  apply List.any_eq_true.mpr
  refine ⟨deficit S r, ?_, ?_⟩
  · unfold semigroupDeficitPartition
    apply List.mem_map.mpr
    exact ⟨r, mem_positiveDeficitList.mpr
      ⟨(mem_decomposableResidues.mp hr).1,
        (mem_decomposableResidues.mp hr).2.1, hdr⟩, rfl⟩
  · exact (sparseAdmissible_eq_true_iff _ _ _ _ _).mpr
      (sparseAdmissible_aperyWitness hq hr)

lemma anyOccurrenceTest_aperyWitness {S : NS} {r : ℕ} (hq : 2 ≤ S.q)
    (hr : r ∈ decomposableResidues S) :
    anyOccurrenceTest S (aperyWitnessOccurrence S r) = true := by
  unfold anyOccurrenceTest
  apply List.any_eq_true.mpr
  refine ⟨deficit S r, ?_, ?_⟩
  · by_cases hz : deficit S r = 0
    · exact List.mem_cons.mpr (Or.inl hz)
    · apply List.mem_cons.mpr (Or.inr _)
      unfold semigroupDeficitPartition
      apply List.mem_map.mpr
      exact ⟨r, mem_positiveDeficitList.mpr
        ⟨(mem_decomposableResidues.mp hr).1,
          (mem_decomposableResidues.mp hr).2.1, by omega⟩, rfl⟩
  · exact (sparseAdmissible_eq_true_iff _ _ _ _ _).mpr
      (sparseAdmissible_aperyWitness hq hr)

/-- Distinct decomposable residues receive distinct ordered pairs: the sum of
the pair determines the target residue modulo `m`. -/
lemma aperyWitnessOccurrence_injOn (S : NS) :
    Set.InjOn (aperyWitnessOccurrence S) (decomposableResidues S) := by
  intro r hr t ht heq
  have hp : aperyWitness S r = aperyWitness S t := by
    apply Prod.ext
    · exact congrArg (fun g => g.1) heq
    · exact congrArg (fun g => g.2.1) heq
  have hval : aperyW S r = aperyW S t := by
    calc
      aperyW S r = aperyW S (aperyWitness S r).1 +
          aperyW S (aperyWitness S r).2 := (aperyWitness_spec hr).2.2.2.symm
      _ = aperyW S (aperyWitness S t).1 +
          aperyW S (aperyWitness S t).2 := by rw [hp]
      _ = aperyW S t := (aperyWitness_spec ht).2.2.2
  calc
    r = aperyW S r % S.mult := (aperyW_mod (mem_decomposableResidues.mp hr).2.1).symm
    _ = aperyW S t % S.mult := by rw [hval]
    _ = t := aperyW_mod (mem_decomposableResidues.mp ht).2.1

/-- All decomposable residues inject into the `Pany` occurrences. -/
lemma sparseDecomposableCard_le_Pany (S : NS) (hq : 2 ≤ S.q) :
    sparseDecomposableCard S ≤ Pany S.q (semigroupDeficitPartition S) := by
  rw [← card_anyAdmissibleOccurrences]
  unfold sparseDecomposableCard
  apply Finset.card_le_card_of_injOn (aperyWitnessOccurrence S)
  · intro r hr
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (aperyWitnessOccurrence_mem_pairOccurrences hq hr),
      anyOccurrenceTest_aperyWitness hq hr⟩
  · exact aperyWitnessOccurrence_injOn S

/-- Positive-target decomposable residues inject into the `Ppos` occurrences. -/
lemma positive_decomposable_card_le_Ppos (S : NS) (hq : 2 ≤ S.q) :
    ((decomposableResidues S).filter (fun r => 0 < deficit S r)).card ≤
      Ppos S.q (semigroupDeficitPartition S) := by
  rw [← card_positiveAdmissibleOccurrences]
  apply Finset.card_le_card_of_injOn (aperyWitnessOccurrence S)
  · intro r hr
    obtain ⟨hr, hdr⟩ := Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (aperyWitnessOccurrence_mem_pairOccurrences hq hr),
      positiveOccurrenceTest_aperyWitness hq hr hdr⟩
  · intro r hr t ht hEq
    exact aperyWitnessOccurrence_injOn S (Finset.mem_filter.mp hr).1
      (Finset.mem_filter.mp ht).1 hEq

/-- Zero-target decomposable residues are bounded by all zero-deficit targets. -/
lemma zero_decomposable_card_le (S : NS) :
    ((decomposableResidues S).filter (fun r => deficit S r = 0)).card ≤
      S.mult - 1 - (semigroupDeficitPartition S).length := by
  rw [← zero_deficit_card]
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hr, hz⟩ := Finset.mem_filter.mp hr
  have hr0 : r ∈ nonzeroResidues S := mem_nonzeroResidues.mpr
    ⟨(mem_decomposableResidues.mp hr).1, (mem_decomposableResidues.mp hr).2.1⟩
  exact Finset.mem_filter.mpr ⟨hr0, hz⟩

/-- **Semigroup form of `lem:B3`**: `s` is bounded simultaneously by `Pany`
and by `Ppos` plus the number of zero-deficit residues. -/
theorem lem_B3_semigroup (S : NS) (hq : 2 ≤ S.q) :
    sparseDecomposableCard S ≤
      min (Pany S.q (semigroupDeficitPartition S))
        (Ppos S.q (semigroupDeficitPartition S) +
          (S.mult - 1 - (semigroupDeficitPartition S).length)) := by
  have hany := sparseDecomposableCard_le_Pany S hq
  have hpos := positive_decomposable_card_le_Ppos S hq
  have hzero := zero_decomposable_card_le S
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := decomposableResidues S) (p := fun r => 0 < deficit S r)
  have hnot : (decomposableResidues S).filter (fun r => ¬ 0 < deficit S r) =
      (decomposableResidues S).filter (fun r => deficit S r = 0) := by
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, hz⟩
      exact ⟨hr, by omega⟩
    · rintro ⟨hr, hz⟩
      exact ⟨hr, by omega⟩
  rw [hnot] at hsplit
  unfold sparseDecomposableCard at hany ⊢
  omega

end Paper9
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- Decomposable residues assigned to one grouped source. -/
noncomputable def decomposableGroupFiber (S : NS) (g : SparseGroup) : Finset ℕ :=
  (decomposableResidues S).filter (fun r => aperyWitnessGroup S r = g)

/-- Decomposable residues assigned to one target deficit value. -/
noncomputable def decomposableTargetFiber (S : NS) (c : ℕ) : Finset ℕ :=
  (decomposableResidues S).filter (fun r => deficit S r = c)

/-- Residue-labelled occurrences mapping to one grouped source. -/
noncomputable def groupedOccurrenceFiber (S : NS) (g : SparseGroup) :
    Finset (ℕ × ℕ × Bool) :=
  (pairOccurrences (positiveDeficitList S)).toFinset.filter
    (fun p => mapOccurrenceDeficit S p = g)

/-- The explicit integral flow: one unit for each decomposable residue at its
chosen witness group and target deficit. -/
noncomputable def semigroupSparseFlow (S : NS) : SparseGroup → ℕ → ℕ :=
  fun g c => ((decomposableResidues S).filter
    (fun r => aperyWitnessGroup S r = g ∧ deficit S r = c)).card

lemma aperyWitnessGroup_mem_sourceGroups {S : NS} {r : ℕ} (hq : 2 ≤ S.q)
    (hr : r ∈ decomposableResidues S) :
    aperyWitnessGroup S r ∈ sourceGroups (semigroupDeficitPartition S) := by
  unfold sourceGroups semigroupDeficitPartition
  rw [pairOccurrences_map]
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  exact ⟨aperyWitnessOccurrence S r,
    aperyWitnessOccurrence_mem_pairOccurrences hq hr, rfl⟩

lemma deficit_mem_sparseTargets {S : NS} {r : ℕ}
    (hr : r ∈ decomposableResidues S) :
    deficit S r ∈ sparseTargets (semigroupDeficitPartition S) := by
  by_cases hz : deficit S r = 0
  · unfold sparseTargets
    exact Finset.mem_insert.mpr (Or.inl hz)
  · apply Finset.mem_insert.mpr (Or.inr _)
    apply List.mem_toFinset.mpr
    unfold semigroupDeficitPartition
    apply List.mem_map.mpr
    exact ⟨r, mem_positiveDeficitList.mpr
      ⟨(mem_decomposableResidues.mp hr).1,
        (mem_decomposableResidues.mp hr).2.1, by omega⟩, rfl⟩

lemma exists_decomposable_of_flow_pos {S : NS} {g : SparseGroup} {c : ℕ}
    (h : 0 < semigroupSparseFlow S g c) :
    ∃ r, r ∈ decomposableResidues S ∧
      aperyWitnessGroup S r = g ∧ deficit S r = c := by
  unfold semigroupSparseFlow at h
  obtain ⟨r, hr⟩ := Finset.card_pos.mp h
  obtain ⟨hr, hg, hc⟩ := Finset.mem_filter.mp hr
  exact ⟨r, hr, hg, hc⟩

/-- Every positive flow entry has an allowed source, target and admissible edge. -/
lemma semigroupSparseFlow_support (S : NS) (hq : 2 ≤ S.q) (g : SparseGroup) (c : ℕ) :
    (g ∉ sourceGroups (semigroupDeficitPartition S) ∨
      c ∉ sparseTargets (semigroupDeficitPartition S) ∨
      ¬ SparseAdmissible S.q g.1 g.2.1 c g.2.2) →
      semigroupSparseFlow S g c = 0 := by
  intro hbad
  by_contra hne
  have hpos : 0 < semigroupSparseFlow S g c := Nat.pos_of_ne_zero hne
  obtain ⟨r, hr, rfl, rfl⟩ := exists_decomposable_of_flow_pos hpos
  rcases hbad with hg | hc | hadm
  · exact hg (aperyWitnessGroup_mem_sourceGroups hq hr)
  · exact hc (deficit_mem_sparseTargets hr)
  · exact hadm (sparseAdmissible_aperyWitness hq hr)

/-- A source row counts precisely the decomposable residues in its fiber. -/
lemma semigroupSparseFlow_row (S : NS) (g : SparseGroup) :
    (∑ c ∈ sparseTargets (semigroupDeficitPartition S), semigroupSparseFlow S g c) =
      (decomposableGroupFiber S g).card := by
  have hmaps : (decomposableGroupFiber S g : Set ℕ).MapsTo
      (deficit S) (sparseTargets (semigroupDeficitPartition S)) := by
    intro r hr
    exact deficit_mem_sparseTargets (Finset.mem_filter.mp hr).1
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hcard]
  apply Finset.sum_congr rfl
  intro c hc
  apply congrArg Finset.card
  ext r
  simp only [decomposableGroupFiber, semigroupSparseFlow, Finset.mem_filter]
  tauto

/-- The cardinality of a grouped occurrence fiber is its list multiplicity. -/
lemma card_groupedOccurrenceFiber (S : NS) (g : SparseGroup) :
    (groupedOccurrenceFiber S g).card =
      sourceGroupCap (semigroupDeficitPartition S) g := by
  unfold groupedOccurrenceFiber sourceGroupCap semigroupDeficitPartition
  rw [pairOccurrences_map, List.count_eq_countP, List.countP_map]
  have hcard := (pairOccurrences_nodup (positiveDeficitList_nodup S)).card_eq_countP
    (P := fun p => mapOccurrenceDeficit S p = g)
  simp only [Function.comp_def, Bool.beq_eq_decide_eq, mapOccurrenceDeficit]
  convert hcard using 1 <;> rfl

/-- Residue injection bounds each grouped source fiber by its occurrence capacity. -/
lemma decomposableGroupFiber_card_le (S : NS) (hq : 2 ≤ S.q) (g : SparseGroup) :
    (decomposableGroupFiber S g).card ≤
      sourceGroupCap (semigroupDeficitPartition S) g := by
  rw [← card_groupedOccurrenceFiber]
  apply Finset.card_le_card_of_injOn (aperyWitnessOccurrence S)
  · intro r hr
    obtain ⟨hr, hg⟩ := Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (aperyWitnessOccurrence_mem_pairOccurrences hq hr), ?_⟩
    rw [mapOccurrenceDeficit_aperyWitness]
    exact hg
  · intro r hr t ht heq
    exact aperyWitnessOccurrence_injOn S (Finset.mem_filter.mp hr).1
      (Finset.mem_filter.mp ht).1 heq

lemma semigroupSparseFlow_row_le (S : NS) (hq : 2 ≤ S.q) (g : SparseGroup) :
    (∑ c ∈ sparseTargets (semigroupDeficitPartition S), semigroupSparseFlow S g c) ≤
      sourceGroupCap (semigroupDeficitPartition S) g := by
  rw [semigroupSparseFlow_row]
  exact decomposableGroupFiber_card_le S hq g

/-- A target column counts precisely the decomposable residues at that target. -/
lemma semigroupSparseFlow_column (S : NS) (hq : 2 ≤ S.q) (c : ℕ) :
    (∑ g ∈ sourceGroups (semigroupDeficitPartition S), semigroupSparseFlow S g c) =
      (decomposableTargetFiber S c).card := by
  have hmaps : (decomposableTargetFiber S c : Set ℕ).MapsTo
      (aperyWitnessGroup S) (sourceGroups (semigroupDeficitPartition S)) := by
    intro r hr
    exact aperyWitnessGroup_mem_sourceGroups hq (Finset.mem_filter.mp hr).1
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hcard]
  apply Finset.sum_congr rfl
  intro g hg
  apply congrArg Finset.card
  ext r
  simp only [decomposableTargetFiber, semigroupSparseFlow, Finset.mem_filter]
  tauto

/-- Multiplicity of a value in the deficit partition is its positive-residue count. -/
lemma card_positiveDeficit_value (S : NS) (c : ℕ) :
    ((positiveDeficitResidues S).filter (fun r => deficit S r = c)).card =
      (semigroupDeficitPartition S).count c := by
  unfold semigroupDeficitPartition
  rw [List.count_eq_countP, List.countP_map]
  have hcard := (positiveDeficitList_nodup S).card_eq_countP
    (P := fun r => deficit S r = c)
  rw [positiveDeficitList_toFinset] at hcard
  simpa only [Function.comp_def, Bool.beq_eq_decide_eq] using hcard

lemma decomposableTargetFiber_card_le (S : NS) (c : ℕ) :
    (decomposableTargetFiber S c).card ≤
      sparseTargetCap S.mult (semigroupDeficitPartition S) c := by
  by_cases hz : c = 0
  · subst c
    unfold sparseTargetCap
    simp only [if_pos rfl, ite_true]
    rw [← zero_deficit_card]
    apply Finset.card_le_card
    intro r hr
    obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hr
    have hr0 : r ∈ nonzeroResidues S := mem_nonzeroResidues.mpr
      ⟨(mem_decomposableResidues.mp hr).1, (mem_decomposableResidues.mp hr).2.1⟩
    exact Finset.mem_filter.mpr ⟨hr0, hd⟩
  · unfold sparseTargetCap
    simp only [if_neg hz]
    rw [← card_positiveDeficit_value]
    apply Finset.card_le_card
    intro r hr
    obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨mem_positiveDeficitResidues.mpr
      ⟨(mem_decomposableResidues.mp hr).1,
        (mem_decomposableResidues.mp hr).2.1, by omega⟩, hd⟩

lemma semigroupSparseFlow_column_le (S : NS) (hq : 2 ≤ S.q) (c : ℕ) :
    (∑ g ∈ sourceGroups (semigroupDeficitPartition S), semigroupSparseFlow S g c) ≤
      sparseTargetCap S.mult (semigroupDeficitPartition S) c := by
  rw [semigroupSparseFlow_column S hq]
  exact decomposableTargetFiber_card_le S c

/-- The explicit semigroup assignment satisfies every grouped-flow constraint. -/
theorem isSparseFlow_semigroup (S : NS) (hq : 2 ≤ S.q) :
    IsSparseFlow S.q S.mult (semigroupDeficitPartition S) (semigroupSparseFlow S) := by
  refine ⟨?_, ?_, ?_⟩
  · exact semigroupSparseFlow_support S hq
  · intro g hg
    exact semigroupSparseFlow_row_le S hq g
  · intro c hc
    exact semigroupSparseFlow_column_le S hq c

/-- The total value of the explicit flow is exactly `s`. -/
theorem sparseFlowValue_semigroup (S : NS) (hq : 2 ≤ S.q) :
    sparseFlowValue (semigroupDeficitPartition S) (semigroupSparseFlow S) =
      sparseDecomposableCard S := by
  unfold sparseFlowValue sparseDecomposableCard
  calc
    (∑ g ∈ sourceGroups (semigroupDeficitPartition S),
        ∑ c ∈ sparseTargets (semigroupDeficitPartition S), semigroupSparseFlow S g c) =
      ∑ g ∈ sourceGroups (semigroupDeficitPartition S),
        (decomposableGroupFiber S g).card := by
          apply Finset.sum_congr rfl
          intro g hg
          exact semigroupSparseFlow_row S g
    _ = (decomposableResidues S).card := by
      symm
      apply Finset.card_eq_sum_card_fiberwise
      intro r hr
      exact aperyWitnessGroup_mem_sourceGroups hq hr

/-- **Matching form of the sparse bound.** Any upper bound for every feasible
sparse flow also bounds the semigroup's decomposable Apéry count. -/
theorem sparseDecomposableCard_le_matching (S : NS) (hq : 2 ≤ S.q) (K : ℕ)
    (hmatch : SparseMatchingLe S.q S.mult (semigroupDeficitPartition S) K) :
    sparseDecomposableCard S ≤ K := by
  rw [← sparseFlowValue_semigroup S hq]
  exact hmatch (semigroupSparseFlow S) (isSparseFlow_semigroup S hq)

end Paper9
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- Apéry representatives are injective on the nonzero residue indices. -/
lemma aperyW_injOn_nonzeroResidues (S : NS) :
    Set.InjOn (aperyW S) (nonzeroResidues S) := by
  intro r hr t ht heq
  calc
    r = aperyW S r % S.mult := (aperyW_mod (mem_nonzeroResidues.mp hr).2).symm
    _ = aperyW S t % S.mult := by rw [heq]
    _ = t := aperyW_mod (mem_nonzeroResidues.mp ht).2

/-- The image of the decomposable residue indices is exactly the previously
formalized finite set `X ∩ D` of nonzero decomposable Apéry elements. -/
lemma image_aperyW_decomposableResidues (S : NS) :
    (decomposableResidues S).image (aperyW S) = Paper32Families.XcapD S := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hr1, hrm, hrD⟩ := mem_decomposableResidues.mp hr
    apply Paper32Families.mem_XcapD.mpr
    refine ⟨Paper32Families.mem_X.mpr ⟨aperyW_apery hrm, ?_⟩, hrD⟩
    have hw := aperyW_eq_residue_add_mul_kunzK hrm
    omega
  · intro hx
    obtain ⟨hxX, hxD⟩ := Paper32Families.mem_XcapD.mp hx
    obtain ⟨hxap, hx0⟩ := Paper32Families.mem_X.mp hxX
    have hrep : aperyW S (x % S.mult) = x := aperyW_mod_eq_of_mem_apery hxap
    have hr : x % S.mult ∈ decomposableResidues S := by
      apply mem_decomposableResidues.mpr
      refine ⟨?_, Nat.mod_lt _ S.mult_pos, ?_⟩
      · by_contra hzero
        have hz : x % S.mult = 0 := by omega
        rw [hz, aperyW_zero] at hrep
        exact hx0 hrep.symm
      · rw [hrep]
        exact hxD
    exact Finset.mem_image.mpr ⟨x % S.mult, hr, hrep⟩

/-- The residue count `s` agrees with `|X ∩ D|`. -/
lemma sparseDecomposableCard_eq_XcapD (S : NS) :
    sparseDecomposableCard S = (Paper32Families.XcapD S).card := by
  unfold sparseDecomposableCard
  rw [← image_aperyW_decomposableResidues]
  apply (Finset.card_image_of_injOn (s := decomposableResidues S) ?_).symm
  intro r hr t ht heq
  apply aperyW_injOn_nonzeroResidues S ?_ ?_ heq
  · exact mem_nonzeroResidues.mpr
      ⟨(mem_decomposableResidues.mp hr).1, (mem_decomposableResidues.mp hr).2.1⟩
  · exact mem_nonzeroResidues.mpr
      ⟨(mem_decomposableResidues.mp ht).1, (mem_decomposableResidues.mp ht).2.1⟩

/-- Eliahou's counting identity in the residue form `m=e+s`. -/
theorem mult_eq_embeddingDim_add_sparseDecomposableCard (S : NS) :
    S.mult = S.embeddingDim + sparseDecomposableCard S := by
  rw [sparseDecomposableCard_eq_XcapD]
  exact Paper32Families.mult_eq_embeddingDim_add_card_XcapD S

/-- **Equation `(eq:deficitW)`.** The Wilf number in terms of the deficit and
the number of decomposable nonzero Apéry residues. -/
theorem W_eq_sparse_deficit (S : NS) :
    S.W = (S.mult : ℤ) * (sparseDelta S : ℤ) + (S.rho : ℤ) -
      (sparseDecomposableCard S : ℤ) * ((S.q : ℤ) + (sparseDelta S : ℤ)) := by
  have hΔ : (sparseDelta S : ℤ) = (S.L.card : ℤ) - (S.q : ℤ) := by
    unfold sparseDelta
    exact Nat.cast_sub (q_le_L_card S)
  have hm : (S.mult : ℤ) = (S.embeddingDim : ℤ) +
      (sparseDecomposableCard S : ℤ) := by
    exact_mod_cast mult_eq_embeddingDim_add_sparseDecomposableCard S
  have hc : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast S.conductor_add_rho
  have he : (S.embeddingDim : ℤ) = (S.mult : ℤ) -
      (sparseDecomposableCard S : ℤ) := by linarith
  have hL : (S.L.card : ℤ) = (S.q : ℤ) + (sparseDelta S : ℤ) := by linarith
  have hc' : (S.conductor : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by
    linarith
  unfold NS.W
  rw [he, hL, hc']
  ring

/-- Any bound `s≤B` gives the common sparse Wilf lower estimate. -/
theorem W_lower_of_sparseDecomposableCard_le (S : NS) {B : ℕ}
    (hs : sparseDecomposableCard S ≤ B) :
    S.W ≥ (S.mult : ℤ) * (sparseDelta S : ℤ) -
      (B : ℤ) * ((S.q : ℤ) + (sparseDelta S : ℤ)) := by
  have hsZ : (sparseDecomposableCard S : ℤ) ≤ (B : ℤ) := by exact_mod_cast hs
  have hnonneg : 0 ≤ (S.q : ℤ) + (sparseDelta S : ℤ) := by positivity
  have hprod := mul_le_mul_of_nonneg_right hsZ hnonneg
  have hrho : 0 ≤ (S.rho : ℤ) := by positivity
  rw [W_eq_sparse_deficit]
  linarith

/-- **Paper `lem:B3`.** The actual partition of `S` is an input to `B3Le`,
so every uniform upper bound `B` for the elementary estimate bounds `s` and
gives the displayed Wilf lower bound. -/
theorem lem_B3 (S : NS) (hq : 2 ≤ S.q) {B : ℕ}
    (hB : B3Le S.q (sparseDelta S) S.mult B) :
    sparseDecomposableCard S ≤ B ∧
      S.W ≥ (S.mult : ℤ) * (sparseDelta S : ℤ) -
        (B : ℤ) * ((S.q : ℤ) + (sparseDelta S : ℤ)) := by
  have hsmin := lem_B3_semigroup S hq
  have hs : sparseDecomposableCard S ≤ B := hsmin.trans
    (hB (semigroupDeficitPartition S)
      (semigroupDeficitPartition_isDeficitPartition S hq)
      (semigroupDeficitPartition_length_le S))
  exact ⟨hs, W_lower_of_sparseDecomposableCard_le S hs⟩

/-- A decomposable residue forces the total deficit to be strictly positive. -/
lemma sparseDelta_pos_of_decomposable (S : NS) (hq : 2 ≤ S.q)
    (hs : 0 < sparseDecomposableCard S) : 0 < sparseDelta S := by
  unfold sparseDecomposableCard at hs
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hs
  have hi := aperyWitness_left_mem_positiveDeficitList hq hr
  obtain ⟨hi1, him, hdi⟩ := mem_positiveDeficitList.mp hi
  have hmem : (aperyWitness S r).1 ∈ Finset.Icc 1 (S.mult - 1) := by
    exact Finset.mem_Icc.mpr ⟨hi1, by omega⟩
  have hle := Finset.single_le_sum
    (fun j _ => Nat.zero_le (deficit S j)) hmem
  rw [← sparseDelta_eq_sum_deficit] at hle
  omega

end Paper9
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-- Convert a natural-number certificate inequality into nonnegativity of the
integer Wilf lower bound. -/
lemma sparseWilf_nonnegative_of_bound (S : NS) {B : ℕ}
    (hs : sparseDecomposableCard S ≤ B)
    (hprod : B * (S.q + sparseDelta S) ≤ S.mult * sparseDelta S) :
    0 ≤ S.W := by
  have hprodZ : (B : ℤ) * ((S.q : ℤ) + (sparseDelta S : ℤ)) ≤
      (S.mult : ℤ) * (sparseDelta S : ℤ) := by
    exact_mod_cast hprod
  have hW := W_lower_of_sparseDecomposableCard_le S hs
  linarith

/-- **Theorem `thm:sparse`.** Apart from the explicitly supplied finite exact
check and the recalled Kliem--Stump input, no predicate on semigroups is
assumed. -/
theorem thm_sparse (hcert : SparseFiniteCheck) (hK : Paper31.RecKliem)
    (S : NS) (hq4 : 4 ≤ S.q) (hq25 : S.q ≤ 25)
    (hL : S.L.card ≤ 3 * S.q - 1) : 0 ≤ S.W := by
  by_cases hm19 : S.mult ≤ 19
  · exact prop_kliem hK S hm19
  have hm20 : 20 ≤ S.mult := by omega
  by_cases hs0 : sparseDecomposableCard S = 0
  · rw [W_eq_sparse_deficit, hs0]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    positivity
  have hs : 0 < sparseDecomposableCard S := Nat.pos_of_ne_zero hs0
  have hq2 : 2 ≤ S.q := by omega
  have hDeltaPos : 0 < sparseDelta S := sparseDelta_pos_of_decomposable S hq2 hs
  have hDeltaUpper : sparseDelta S ≤ 2 * S.q - 1 := by
    have hqL := q_le_L_card S
    unfold sparseDelta
    omega
  by_cases hm25 : S.mult ≤ 25
  · obtain ⟨B, hcombined, hprod⟩ := hcert.2 S.q (sparseDelta S) S.mult
      hq4 hq25 (by omega) hDeltaUpper hm20 hm25
    have hpartition := hcombined (semigroupDeficitPartition S)
      (semigroupDeficitPartition_isDeficitPartition S hq2)
      (semigroupDeficitPartition_length_le S)
    rcases hpartition with hB3 | hmatch
    · have hsB := (lem_B3_semigroup S hq2).trans hB3
      exact sparseWilf_nonnegative_of_bound S hsB hprod
    · have hsB := sparseDecomposableCard_le_matching S hq2 B hmatch
      exact sparseWilf_nonnegative_of_bound S hsB hprod
  · have hm26 : 26 ≤ S.mult := by omega
    obtain ⟨M, hM, hM25⟩ := hcert.1 S.q (sparseDelta S)
      hq4 hq25 (by omega) hDeltaUpper
    have hMm : M ≤ S.mult := by omega
    obtain ⟨B, hB3, hprod⟩ := hM.1.2 S.mult hMm
    have hsB := (lem_B3 S hq2 hB3).1
    exact sparseWilf_nonnegative_of_bound S hsB hprod

/-- **Corollary `cor:sparseconsequence`**, now using `thm_sparse` directly
instead of the former `SparseWilfPred` hypothesis. -/
theorem cor_sparseconsequence (hcert : SparseFiniteCheck) (hK : Paper31.RecKliem)
    (h3 : Paper7.RecQ3W0Nonneg) (S : NS) (hW : S.W < 0) :
    26 ≤ S.q ∨ 3 * S.q ≤ S.L.card := by
  by_contra hnot
  push_neg at hnot
  have hq4 : 4 ≤ S.q := Paper7.depth_ge_four_of_W_neg h3 S hW
  have hq25 : S.q ≤ 25 := by omega
  have hL : S.L.card ≤ 3 * S.q - 1 := by omega
  have hnonneg : 0 ≤ S.W := thm_sparse hcert hK S hq4 hq25 hL
  exact (not_le_of_gt hW) hnonneg

end Paper9
end NumericalSemigroup
