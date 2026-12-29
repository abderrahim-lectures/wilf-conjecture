import NumericalSemigroup.Paper11Core
import NumericalSemigroup.Paper11Sparse2
import NumericalSemigroup.Paper31Core
import NumericalSemigroup.BoundedWilf

/-!
# Paper 13 (`wilf-sparse-q40`): core definitions and list/flow helpers

This module fixes the notation of `papers/wilf-sparse-q40.tex` (v3,
2026-12-21) on the project `NS` base and records the reusable list and flow
lemmas.  The deficit coordinates `aperyW`, `kunzK`, `rstar`, `bcoef`,
`deltaBit`, `deficit`, `sparseDelta`, `semigroupDeficitPartition` and
`sparseDecomposableCard` are the existing Paper 9 API (`Paper9.*`); the
value-level admissibility predicate `SparseAdmissible` and the matching-flow
predicate `SparseMatchingLe` are likewise reused from `Paper9SparseCert`.
New here are the numeric matching/B3 values, the failure predicate, the
structural failure predicate, the set `ℒ` of large deficits, the count `s_i`,
and the top-two deficit values `a1`, `a2`.

No new axioms, no `sorry`, no `native_decide`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-! ## Notation aliases from Paper 9 -/

/-- The deficit `d_r = b_r - k_r` of Paper 9 (`Paper9.deficit`). -/
abbrev deficit (S : NS) (r : ℕ) : ℕ := Paper9.deficit S r

/-- The Apéry table entry `w_r` in residue `r mod m` (`Paper9.aperyW`). -/
abbrev aperyW (S : NS) (r : ℕ) : ℕ := Paper9.aperyW S r

/-- The sparse deficit `Δ = |L| - q` of Paper 9 (`Paper9.sparseDelta`). -/
abbrev sparseDelta (S : NS) : ℕ := Paper9.sparseDelta S

/-- The number `s` of decomposable nonzero Apéry elements (`Paper9.sparseDecomposableCard`). -/
abbrev sparseDecomposableCard (S : NS) : ℕ := Paper9.sparseDecomposableCard S

/-- The nonzero residue set `{1, …, m-1}`. -/
abbrev nonzeroResidues (S : NS) : Finset ℕ := Paper9.nonzeroResidues S

/-- The decomposable-residue set of Paper 9. -/
abbrev decomposableResidues (S : NS) : Finset ℕ := Paper9.decomposableResidues S

/-! ## New definitions of Paper 13 -/

/-- The set `ℒ = {r ∈ {1,…,m-1} : d_r ≥ (q-1)/2}` of large deficits,
written in integer form `2 d_r ≥ q-1` to avoid division. -/
def largeDeficitSet (S : NS) : Finset ℕ :=
  (Paper9.nonzeroResidues S).filter (fun r => S.q - 1 ≤ 2 * Paper9.deficit S r)

/-- `r` is a decomposable residue with a witnessing pair `w_i + w_j = w_r`
involving the fixed residue `i` (with `j ∈ {1,…,m-1}`). -/
def witnessVia (S : NS) (i r : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ j < S.mult ∧
    Paper9.aperyW S i + Paper9.aperyW S j = Paper9.aperyW S r

/-- The paper's `s_i`: the number of decomposable residues `r` that have a
witnessing pair `w_i + w_j = w_r` involving `i`. -/
def selfPairCount (S : NS) (i : ℕ) : ℕ := by
  classical
  exact ((Paper9.decomposableResidues S).filter (fun r => witnessVia S i r)).card

/-- The maximum part of a list of positive deficits (0 for the empty list). -/
def maxPart (lam : List ℕ) : ℕ := lam.foldr max 0

/-- The second largest part of a list of positive deficits, with multiplicity
(0 when fewer than two parts occur): remove one occurrence of the maximum. -/
def secondPart (lam : List ℕ) : ℕ := maxPart (lam.erase (maxPart lam))

/-- The largest positive deficit `a_1` of `S`. -/
def a1 (S : NS) : ℕ := maxPart (Paper9.semigroupDeficitPartition S)

/-- The second largest positive deficit `a_2` of `S`, with multiplicity. -/
def a2 (S : NS) : ℕ := secondPart (Paper9.semigroupDeficitPartition S)

/-- The gap parameter `A = q - a_1`. -/
def Acoef (S : NS) : ℕ := S.q - a1 S

/-- The paper's structural conclusion for failure partitions: the largest part
is `q-1` or `q-2` with multiplicity one, the second largest part satisfies
`2 a_2 < q-1` (i.e. `a_2 < (q-1)/2`) and `a_2 < q - 2 A - 2` where `A = q - a_1`. -/
def IsStructuralFailure (q : ℕ) (lam : List ℕ) : Prop :=
  let a1v := maxPart lam
  let a2v := secondPart lam
  let Av := q - a1v
  (a1v = q - 1 ∨ a1v = q - 2) ∧
    lam.count a1v = 1 ∧
    2 * a2v < q - 1 ∧
    a2v < q - 2 * Av - 2

/-- A failure partition of `(q, Δ, m)`: a deficit partition of `Δ` with
`h ≤ m-2` whose exact matching value exceeds `⌊mΔ/(q+Δ)⌋`.  In terms of the
universal flow bound `SparseMatchingLe`, this is the existence of a feasible
flow of value strictly larger than the floor. -/
def IsFailurePartition (q m Δ : ℕ) (lam : List ℕ) : Prop :=
  Paper9.IsDeficitPartition q Δ lam ∧
    lam.length ≤ m - 2 ∧
    ¬ Paper9.SparseMatchingLe q m lam (m * Δ / (q + Δ))

/-- The exact matching value of one partition: `K` bounds every feasible
sparse flow and a feasible flow of value `K` exists. -/
def SparseMatchingEq (q m : ℕ) (lam : List ℕ) (K : ℕ) : Prop :=
  Paper9.SparseMatchingLe q m lam K ∧
    ∃ f : Paper9.SparseGroup → ℕ → ℕ,
      Paper9.IsSparseFlow q m lam f ∧ Paper9.sparseFlowValue lam f = K

/-- `B` is an upper bound for the matching number `M(λ,q,m)` of every deficit
partition `λ` of `Δ` with `h(λ) ≤ m-2`. -/
def BmatchLe (q Δ m B : ℕ) : Prop :=
  ∀ lam : List ℕ, Paper9.IsDeficitPartition q Δ lam → lam.length ≤ m - 2 →
    Paper9.SparseMatchingLe q m lam B

/-- A coarse upper bound for all source occurrences: `Δ(Δ+1)/2`. -/
def pairBound (Δ : ℕ) : ℕ := Δ * (Δ + 1) / 2

/-! ## Basic list facts -/

/-- Every member of a list is at most its maximum part. -/
lemma le_maxPart {lam : List ℕ} {x : ℕ} (hx : x ∈ lam) : x ≤ maxPart lam := by
  induction lam with
  | nil => cases hx
  | cons hd tl ih =>
      have hf : maxPart (hd :: tl) = max hd (maxPart tl) := by
        simp [maxPart]
      rw [hf]
      rcases List.mem_cons.mp hx with heq | hmem
      · rw [heq]; exact le_max_left hd (maxPart tl)
      · exact le_trans (ih hmem) (le_max_right hd (maxPart tl))

/-- A list all of whose members are at most `B` has maximum part at most `B`. -/
lemma maxPart_le_of_forall_le {lam : List ℕ} {B : ℕ} (h : ∀ x ∈ lam, x ≤ B) :
    maxPart lam ≤ B := by
  induction lam with
  | nil => simp [maxPart]
  | cons hd tl ih =>
      have hf : maxPart (hd :: tl) = max hd (maxPart tl) := by
        simp [maxPart]
      rw [hf]
      exact max_le (h hd List.mem_cons_self)
        (ih (fun x hx => h x (List.mem_cons_of_mem hd hx)))

/-- `maxPart` of a list containing a positive element is positive. -/
lemma maxPart_pos {lam : List ℕ} {x : ℕ} (hx : x ∈ lam) (hxpos : 0 < x) :
    0 < maxPart lam :=
  lt_of_lt_of_le hxpos (le_maxPart hx)

/-- If the maximum occurs at least twice, erasing one occurrence leaves the
same maximum. -/
lemma maxPart_erase_eq_of_count_pos {lam : List ℕ} {v : ℕ}
    (hv : v = maxPart lam) (h2 : 2 ≤ lam.count v) : maxPart (lam.erase v) = v := by
  have hmem : v ∈ lam := List.count_pos_iff.mp (by omega)
  have hcnt' : (lam.erase v).count v = lam.count v - 1 := by
    rw [List.count_erase]
    simp
  have hmem' : v ∈ lam.erase v := List.count_pos_iff.mp (by omega)
  have hle : maxPart (lam.erase v) ≤ v := by
    apply maxPart_le_of_forall_le
    intro x hx
    have hxl : x ∈ lam := List.mem_of_mem_erase (b := v) hx
    have hxle : x ≤ maxPart lam := le_maxPart hxl
    rwa [← hv] at hxle
  have hge : v ≤ maxPart (lam.erase v) := le_maxPart hmem'
  exact le_antisymm hle hge

/-- In a list whose maximum occurs exactly once, every other member is at
most `secondPart`. -/
lemma le_secondPart_of_ne_max {lam : List ℕ} {x : ℕ} (hx : x ∈ lam)
    (hne : x ≠ maxPart lam) : x ≤ secondPart lam := by
  unfold secondPart
  have hmem : x ∈ lam.erase (maxPart lam) :=
    (List.mem_erase_of_ne (a := x) (b := maxPart lam) hne).mpr hx
  exact le_maxPart hmem

/-- If the maximum occurs at least twice, `secondPart` equals the maximum. -/
lemma secondPart_eq_maxPart_of_count_pos {lam : List ℕ}
    (h2 : 2 ≤ lam.count (maxPart lam)) : secondPart lam = maxPart lam := by
  unfold secondPart
  exact maxPart_erase_eq_of_count_pos rfl h2

/-- The second largest part never exceeds the largest part. -/
lemma secondPart_le_maxPart (lam : List ℕ) : secondPart lam ≤ maxPart lam := by
  unfold secondPart
  apply maxPart_le_of_forall_le
  intro x hx
  exact le_maxPart (List.mem_of_mem_erase (b := maxPart lam) hx)

/-- The number of parts of a deficit partition is at most its sum. -/
lemma length_le_of_isDeficitPartition {q Δ : ℕ} {lam : List ℕ}
    (h : Paper9.IsDeficitPartition q Δ lam) : lam.length ≤ Δ := by
  have hpos : ∀ x ∈ lam, 1 ≤ x := fun x hx => (h.2 x hx).1
  have hlen := List.length_le_sum_of_one_le lam hpos
  rw [h.1] at hlen
  exact hlen

/-- Monotonicity of `n(n+1)/2`. -/
lemma pairCount_mono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 := by
  have h2 : a * (a + 1) ≤ b * (b + 1) := by nlinarith
  exact Nat.div_le_div_right h2

/-! ## Flow-value bounds and the numeric matching/B3 values -/

/-- Generic count identity: summing the counts of list members selected by a
Boolean predicate over the deduplicated `toFinset` gives the filtered length. -/
lemma sum_count_toFinset_eq_length_filter {α : Type*} [DecidableEq α]
    (l : List α) (p : α → Bool) :
    (∑ x ∈ l.toFinset, if p x then l.count x else 0) = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      by_cases hmem : a ∈ t
      · have hto : (a :: t).toFinset = t.toFinset := by
          ext x
          simp only [List.mem_toFinset, List.mem_cons]
          constructor
          · rintro (rfl | hx); exact hmem; exact hx
          · intro hx; exact Or.inr hx
        have hcnt : ∀ x : α, (a :: t).count x =
            t.count x + (if x = a then 1 else 0) := by
          intro x
          by_cases hxa : x = a
          · subst hxa; simp [List.count_cons_self]
          · have hne : a ≠ x := Ne.symm hxa
            simp [hxa, List.count_cons_of_ne hne]
        rw [hto]
        have hsplit : (∑ x ∈ t.toFinset,
              if p x then (a :: t).count x else 0) =
            (∑ x ∈ t.toFinset, if p x then t.count x else 0) +
              (∑ x ∈ t.toFinset, if p x then (if x = a then 1 else 0) else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x hx
          rw [hcnt x]
          by_cases hp : p x = true <;> simp [hp]
        rw [hsplit, ih]
        have hsingle : (∑ x ∈ t.toFinset, if p x then (if x = a then 1 else 0) else 0) =
            if p a then 1 else 0 := by
          rw [Finset.sum_eq_single a]
          · by_cases hp : p a = true <;> simp [hp]
          · intro b hb hba
            have hne : b ≠ a := hba
            simp [hne]
          · intro ha
            exact absurd (List.mem_toFinset.mpr hmem) ha
        rw [hsingle]
        by_cases hp : p a = true
        · simp [hp, List.filter, Nat.add_comm]
        · have hnf : p a = false := Bool.eq_false_iff.mpr (by simpa using hp)
          simp [hnf, List.filter]
      · have hto : (a :: t).toFinset = insert a t.toFinset := List.toFinset_cons
        have hnot : a ∉ t.toFinset := by simpa using hmem
        rw [hto, Finset.sum_insert hnot]
        have hcnt : ∀ x : α, (a :: t).count x =
            t.count x + (if x = a then 1 else 0) := by
          intro x
          by_cases hxa : x = a
          · subst hxa; simp [List.count_cons_self]
          · have hne : a ≠ x := Ne.symm hxa
            simp [hxa, List.count_cons_of_ne hne]
        rw [hcnt a]
        simp only [↓reduceIte, Nat.add_comm]
        have hcntRest : ∀ x ∈ t.toFinset, (a :: t).count x = t.count x := by
          intro x hx
          have hxa : x ≠ a := by
            intro h; subst h; exact hmem (List.mem_toFinset.mp hx)
          rw [hcnt x]
          simp [hxa]
        rw [Finset.sum_congr rfl (fun x hx => by rw [hcntRest x hx])]
        have hca : t.count a = 0 := List.count_eq_zero.mpr hmem
        by_cases hp : p a = true
        · simp [hp, List.filter, ih, hca, Nat.add_comm]
        · have hnf : p a = false := Bool.eq_false_iff.mpr (by simpa using hp)
          simp [hnf, List.filter, ih]

/-- Sum of the capacities of source groups satisfying a Boolean predicate is
the number of pair occurrences satisfying it. -/
lemma sum_sourceGroupCap_filter (lam : List ℕ) (p : Paper9.SparseGroup → Bool) :
    (∑ g ∈ Paper9.sourceGroups lam,
        if p g then Paper9.sourceGroupCap lam g else 0) =
      (List.filter p (Paper9.pairOccurrences lam)).length := by
  -- `sourceGroups` is the deduplicated occurrence list and `sourceGroupCap`
  -- is the occurrence count, so this is the generic count identity.
  simpa [Paper9.sourceGroups, Paper9.sourceGroupCap] using
    sum_count_toFinset_eq_length_filter (Paper9.pairOccurrences lam) p

/-- Every feasible sparse flow has value at most the total number of source
occurrences, `h(h+1)/2`. -/
lemma sparseFlowValue_le_pairOccurrences {q m : ℕ} {lam : List ℕ}
    {f : Paper9.SparseGroup → ℕ → ℕ} (hf : Paper9.IsSparseFlow q m lam f) :
    Paper9.sparseFlowValue lam f ≤
      lam.length * (lam.length + 1) / 2 := by
  have hrow : Paper9.sparseFlowValue lam f ≤
      ∑ g ∈ Paper9.sourceGroups lam, Paper9.sourceGroupCap lam g := by
    unfold Paper9.sparseFlowValue
    apply Finset.sum_le_sum
    intro g hg
    exact hf.2.1 g hg
  have hsum : (∑ g ∈ Paper9.sourceGroups lam, Paper9.sourceGroupCap lam g) =
      (Paper9.pairOccurrences lam).length := by
    simpa [Paper9.sourceGroups, Paper9.sourceGroupCap] using
      List.sum_toFinset_count_eq_length (Paper9.pairOccurrences lam)
  have hlen := Paper9.pairOccurrences_length lam
  calc
    Paper9.sparseFlowValue lam f
        ≤ ∑ g ∈ Paper9.sourceGroups lam, Paper9.sourceGroupCap lam g := hrow
    _ = (Paper9.pairOccurrences lam).length := hsum
    _ = lam.length * (lam.length + 1) / 2 := hlen

/-- Every feasible sparse flow has value at most `Pany(q, λ)`: each used
source occurrence must be admissible to some positive target or to zero. -/
lemma sparseFlowValue_le_Pany {q m : ℕ} {lam : List ℕ}
    {f : Paper9.SparseGroup → ℕ → ℕ} (hf : Paper9.IsSparseFlow q m lam f) :
    Paper9.sparseFlowValue lam f ≤ Paper9.Pany q lam := by
  let p : Paper9.SparseGroup → Bool := fun g =>
    (0 :: lam).any (fun c => Paper9.sparseAdmissible q g.1 g.2.1 c g.2.2)
  have hrow : ∀ g ∈ Paper9.sourceGroups lam,
      (∑ c ∈ Paper9.sparseTargets lam, f g c) ≤
        if p g then Paper9.sourceGroupCap lam g else 0 := by
    intro g hg
    by_cases hp : p g = true
    · rw [if_pos hp]
      exact hf.2.1 g hg
    · have hpf : p g = false := Bool.eq_false_iff.mpr (by simpa using hp)
      rw [if_neg (by simp [hpf])]
      -- Every term in this row vanishes: no target `c ∈ sparseTargets` is admissible.
      have hzero : ∀ c ∈ Paper9.sparseTargets lam, f g c = 0 := by
        intro c hc
        have hc' : c = 0 ∨ c ∈ lam := by
          have hmem : c ∈ insert 0 lam.toFinset := hc
          rcases Finset.mem_insert.mp hmem with h0 | hL
          · exact Or.inl h0
          · exact Or.inr (List.mem_toFinset.mp hL)
        have hnotad : ¬ Paper9.SparseAdmissible q g.1 g.2.1 c g.2.2 := by
          intro hadm
          have htrue : Paper9.sparseAdmissible q g.1 g.2.1 c g.2.2 = true :=
            (Paper9.sparseAdmissible_eq_true_iff _ _ _ _ _).mpr hadm
          have hmem0 : c ∈ (0 :: lam) := by
            rcases hc' with rfl | hcL
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem 0 hcL
          have hany : p g = true := List.any_eq_true.mpr ⟨c, hmem0, htrue⟩
          simp [hpf] at hany
        exact hf.1 g c (by right; right; exact hnotad)
      rw [Finset.sum_eq_zero hzero]
  calc
    Paper9.sparseFlowValue lam f
        = ∑ g ∈ Paper9.sourceGroups lam,
            ∑ c ∈ Paper9.sparseTargets lam, f g c := rfl
    _ ≤ ∑ g ∈ Paper9.sourceGroups lam,
          if p g then Paper9.sourceGroupCap lam g else 0 := Finset.sum_le_sum hrow
    _ = (List.filter p (Paper9.pairOccurrences lam)).length :=
          sum_sourceGroupCap_filter lam p
    _ = (Paper9.pairOccurrences lam).countP p :=
          (List.countP_eq_length_filter).symm
    _ = Paper9.Pany q lam := rfl

/-- `Pany(q, λ)` is at most the total number of pair occurrences. -/
lemma Pany_le_pairCount (q : ℕ) (lam : List ℕ) :
    Paper9.Pany q lam ≤ lam.length * (lam.length + 1) / 2 := by
  unfold Paper9.Pany
  rw [List.countP_eq_length_filter]
  have hle : (List.filter (fun g : Paper9.SparseGroup =>
      (0 :: lam).any (fun c => Paper9.sparseAdmissible q g.1 g.2.1 c g.2.2))
      (Paper9.pairOccurrences lam)).length ≤ (Paper9.pairOccurrences lam).length :=
    List.length_filter_le _ _
  rw [Paper9.pairOccurrences_length] at hle
  exact hle

/-- If `Pany ≤ K`, then `K` bounds every feasible sparse flow. -/
lemma sparseMatchingLe_of_Pany_le {q m K : ℕ} {lam : List ℕ}
    (h : Paper9.Pany q lam ≤ K) : Paper9.SparseMatchingLe q m lam K := by
  intro f hf
  exact le_trans (sparseFlowValue_le_Pany hf) h

/-- The uniform matching bound predicate holds at `pairBound Δ`. -/
lemma exists_BmatchLe (q Δ m : ℕ) : ∃ B, BmatchLe q Δ m B := by
  refine ⟨pairBound Δ, ?_⟩
  intro lam hp hlen f hf
  have hv := sparseFlowValue_le_pairOccurrences hf
  have h1 := pairCount_mono (length_le_of_isDeficitPartition hp)
  have h2 : lam.length * (lam.length + 1) / 2 ≤ pairBound Δ := h1
  exact le_trans hv h2

/-- The paper's `B_match(q, Δ, m)`: the least common upper bound for the
matching numbers of all deficit partitions of `Δ` of length at most `m-2`. -/
def BmatchValue (q Δ m : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_BmatchLe q Δ m)

/-- `BmatchValue q Δ m` is itself a valid common upper bound. -/
lemma BmatchLe_BmatchValue (q Δ m : ℕ) : BmatchLe q Δ m (BmatchValue q Δ m) := by
  classical
  unfold BmatchValue
  exact Nat.find_spec (exists_BmatchLe q Δ m)

/-- Minimality of `BmatchValue`: every common upper bound dominates it. -/
lemma BmatchValue_le {q Δ m B : ℕ} (h : BmatchLe q Δ m B) :
    BmatchValue q Δ m ≤ B := by
  classical
  unfold BmatchValue
  exact Nat.find_min' (exists_BmatchLe q Δ m) h

/-- At the minimum, `BmatchLe q Δ m B` is equivalent to `BmatchValue ≤ B`. -/
lemma BmatchLe_iff (q Δ m B : ℕ) :
    BmatchLe q Δ m B ↔ BmatchValue q Δ m ≤ B := by
  constructor
  · exact BmatchValue_le
  · intro h
    intro lam hp hlen f hf
    exact le_trans (BmatchLe_BmatchValue q Δ m lam hp hlen f hf) h

/-- The uniform `B3` bound predicate holds at `pairBound Δ`. -/
lemma exists_B3Le (q Δ m : ℕ) : ∃ B, Paper9.B3Le q Δ m B := by
  refine ⟨pairBound Δ, ?_⟩
  intro lam hp hlen
  have hP := Pany_le_pairCount q lam
  have h1 := pairCount_mono (length_le_of_isDeficitPartition hp)
  have hmin : min (Paper9.Pany q lam)
      (Paper9.Ppos q lam + (m - 1 - lam.length)) ≤ Paper9.Pany q lam :=
    min_le_left _ _
  exact le_trans hmin (le_trans hP h1)

/-- The paper's `B_3(q, Δ, m)`: the least uniform upper bound for the
elementary `min(P_any, P_pos + m - 1 - h)` value. -/
def B3Value (q Δ m : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_B3Le q Δ m)

/-- `B3Value` satisfies `B3Le`. -/
lemma B3Le_B3Value (q Δ m : ℕ) : Paper9.B3Le q Δ m (B3Value q Δ m) := by
  classical
  unfold B3Value
  exact Nat.find_spec (exists_B3Le q Δ m)

/-- Minimality of `B3Value`. -/
lemma B3Value_le {q Δ m B : ℕ} (h : Paper9.B3Le q Δ m B) :
    B3Value q Δ m ≤ B := by
  classical
  unfold B3Value
  exact Nat.find_min' (exists_B3Le q Δ m) h

/-- `B3Le q Δ m B` is equivalent to `B3Value q Δ m ≤ B`. -/
lemma B3Le_iff (q Δ m B : ℕ) :
    Paper9.B3Le q Δ m B ↔ B3Value q Δ m ≤ B := by
  constructor
  · exact B3Value_le
  · intro h lam hp hlen
    exact le_trans (B3Le_B3Value q Δ m lam hp hlen) h

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-! ## Deficit multiset, `a1`, `a2` and large-deficit membership -/

/-- Membership in the positive-deficit partition of `S`. -/
lemma mem_semigroupDeficitPartition_iff {S : NS} {x : ℕ} :
    x ∈ Paper9.semigroupDeficitPartition S ↔
      ∃ r : ℕ, 1 ≤ r ∧ r < S.mult ∧ 0 < Paper9.deficit S r ∧
        Paper9.deficit S r = x := by
  unfold Paper9.semigroupDeficitPartition
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hr1, hrm, hd⟩ := Paper9.mem_positiveDeficitList.mp hr
    exact ⟨r, hr1, hrm, hd, rfl⟩
  · rintro ⟨r, hr1, hrm, hd, rfl⟩
    exact List.mem_map.mpr ⟨r, Paper9.mem_positiveDeficitList.mpr ⟨hr1, hrm, hd⟩, rfl⟩

/-- The multiplicity of a value `v` in the deficit partition equals the
number of positive-deficit residues carrying `v`. -/
lemma count_semigroupDeficitPartition_eq (S : NS) (v : ℕ) :
    (Paper9.semigroupDeficitPartition S).count v =
      ((Paper9.positiveDeficitResidues S).filter
        (fun r => Paper9.deficit S r = v)).card := by
  classical
  unfold Paper9.semigroupDeficitPartition
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  change (List.filter ((fun x : ℕ => decide (x = v)) ∘ Paper9.deficit S)
      (Paper9.positiveDeficitList S)).length = _
  let lf := List.filter ((fun x : ℕ => decide (x = v)) ∘ Paper9.deficit S)
    (Paper9.positiveDeficitList S)
  have hnodup : lf.Nodup :=
    (Paper9.positiveDeficitList_nodup S).filter _
  have hcard : lf.length = lf.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
  rw [hcard]
  have hset : lf.toFinset =
      (Paper9.positiveDeficitResidues S).filter (fun r => Paper9.deficit S r = v) := by
    ext r
    simp only [lf, List.mem_toFinset, List.mem_filter, Function.comp_def,
      Finset.mem_filter, Paper9.mem_positiveDeficitList,
      Paper9.mem_positiveDeficitResidues]
    constructor
    · rintro ⟨hmem, hdec⟩
      exact ⟨hmem, of_decide_eq_true hdec⟩
    · rintro ⟨hmem, hdec⟩
      exact ⟨hmem, decide_eq_true hdec⟩
  rw [hset]

/-- Every residue deficit is at most the largest positive deficit `a1`. -/
lemma deficit_le_a1 (S : NS) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < S.mult) :
    Paper9.deficit S r ≤ a1 S := by
  unfold a1
  by_cases hd0 : Paper9.deficit S r = 0
  · rw [hd0]; exact Nat.zero_le _
  · have hpos : 0 < Paper9.deficit S r := Nat.pos_of_ne_zero hd0
    apply le_maxPart
    exact (mem_semigroupDeficitPartition_iff).mpr
      ⟨r, hr1, hrm, hpos, rfl⟩

/-- If `r ≠ t` and `d_t = a1`, then `d_r ≤ a2`. -/
lemma deficit_le_a2_of_ne_a1 (S : NS) {r t : ℕ}
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (ht1 : 1 ≤ t) (htm : t < S.mult)
    (hrt : r ≠ t) (hdt : Paper9.deficit S t = a1 S) :
    Paper9.deficit S r ≤ a2 S := by
  classical
  have hle_a1 : Paper9.deficit S r ≤ a1 S := deficit_le_a1 S hr1 hrm
  by_cases hdr0 : Paper9.deficit S r = 0
  · rw [hdr0]; exact Nat.zero_le _
  · have hdrpos : 0 < Paper9.deficit S r := Nat.pos_of_ne_zero hdr0
    by_cases hdeq : Paper9.deficit S r = a1 S
    · -- two distinct residues attain the maximum, so the maximum has multiplicity ≥ 2
      have ha1pos : 0 < a1 S := by rwa [← hdeq]
      have htmem : t ∈ Paper9.positiveDeficitResidues S := by
        rw [Paper9.mem_positiveDeficitResidues]
        exact ⟨ht1, htm, by rwa [hdt]⟩
      have hrmem : r ∈ Paper9.positiveDeficitResidues S := by
        rw [Paper9.mem_positiveDeficitResidues]
        exact ⟨hr1, hrm, hdrpos⟩
      have hcard2 : 2 ≤ ((Paper9.positiveDeficitResidues S).filter
          (fun x => Paper9.deficit S x = a1 S)).card := by
        have hsub : ({t, r} : Finset ℕ) ⊆
            (Paper9.positiveDeficitResidues S).filter
              (fun x => Paper9.deficit S x = a1 S) := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨htmem, hdt⟩
          · exact Finset.mem_filter.mpr ⟨hrmem, hdeq⟩
        have hc := Finset.card_le_card hsub
        have h2 : ({t, r} : Finset ℕ).card = 2 := by
          rw [Finset.card_pair (Ne.symm hrt)]
        omega
      have hcnt : 2 ≤ (Paper9.semigroupDeficitPartition S).count (a1 S) := by
        rwa [count_semigroupDeficitPartition_eq S (a1 S)]
      have ha2eq : a2 S = a1 S := by
        unfold a2
        exact secondPart_eq_maxPart_of_count_pos (lam := Paper9.semigroupDeficitPartition S) hcnt
      rw [ha2eq, ← hdeq]
    · -- `d_r < maxPart`, so it lies in the erased list and is at most `secondPart`
      have hlt : Paper9.deficit S r < maxPart (Paper9.semigroupDeficitPartition S) := by
        have : Paper9.deficit S r < a1 S := lt_of_le_of_ne hle_a1 hdeq
        exact this
      have hmem : Paper9.deficit S r ∈ Paper9.semigroupDeficitPartition S :=
        (mem_semigroupDeficitPartition_iff).mpr ⟨r, hr1, hrm, hdrpos, rfl⟩
      have hne : Paper9.deficit S r ≠
          maxPart (Paper9.semigroupDeficitPartition S) := by
        intro h; exact hdeq h
      have := le_secondPart_of_ne_max (lam := Paper9.semigroupDeficitPartition S)
        hmem hne
      exact this

/-- The largest positive deficit is at most `q-1`. -/
lemma a1_le_pred (S : NS) (hq : 2 ≤ S.q) : a1 S ≤ S.q - 1 := by
  classical
  by_cases hempty : Paper9.semigroupDeficitPartition S = []
  · change maxPart (Paper9.semigroupDeficitPartition S) ≤ S.q - 1
    rw [hempty]
    simp [maxPart]
  · have hmaxmem : maxPart (Paper9.semigroupDeficitPartition S) ∈
        Paper9.semigroupDeficitPartition S := by
      have : ∀ l : List ℕ, l ≠ [] → maxPart l ∈ l := by
        intro l hl
        induction l with
        | nil => contradiction
        | cons a t ih =>
            by_cases ht : t = []
            · subst ht; simp [maxPart]
            · have hmax_t : maxPart t ∈ t := ih ht
              have hsimp : maxPart (a :: t) = max a (maxPart t) := by simp [maxPart]
              rw [hsimp]
              by_cases hle : a ≤ maxPart t
              · rw [max_eq_right hle]; exact List.mem_cons_of_mem a hmax_t
              · have hge : maxPart t ≤ a := le_of_not_ge hle
                rw [max_eq_left hge]; exact List.mem_cons_self
      exact this _ hempty
    obtain ⟨r0, hr01, hr0m, hd0, hEq⟩ :=
      (mem_semigroupDeficitPartition_iff).mp hmaxmem
    have hmaxpred : Paper9.deficit S r0 ≤ S.q - 1 :=
      Paper9.deficit_le_pred hr01 hr0m hq
    change maxPart (Paper9.semigroupDeficitPartition S) ≤ S.q - 1
    rw [← hEq]
    exact hmaxpred

/-- Every residue deficit is at most the sparse deficit `Δ`. -/
lemma deficit_le_sparseDelta (S : NS) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < S.mult) :
    Paper9.deficit S r ≤ sparseDelta S := by
  change Paper9.deficit S r ≤ Paper9.sparseDelta S
  rw [Paper9.sparseDelta_eq_sum_deficit]
  have hmem : r ∈ Finset.Icc 1 (S.mult - 1) := Finset.mem_Icc.mpr ⟨hr1, by omega⟩
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (Paper9.deficit S j)) hmem

/-- Membership criterion for the large-deficit set `ℒ`. -/
lemma mem_largeDeficitSet {S : NS} {r : ℕ} :
    r ∈ largeDeficitSet S ↔
      1 ≤ r ∧ r < S.mult ∧ S.q - 1 ≤ 2 * Paper9.deficit S r := by
  unfold largeDeficitSet
  simp only [Finset.mem_filter, Paper9.mem_nonzeroResidues]
  tauto

/-- The `a1` value is attained at some positive-deficit residue (when the
deficit partition is nonempty), and every residue deficit is at most it. -/
lemma exists_deficit_eq_a1 (S : NS)
    (hne : Paper9.semigroupDeficitPartition S ≠ []) :
    ∃ i : ℕ, 1 ≤ i ∧ i < S.mult ∧ Paper9.deficit S i = a1 S ∧ 0 < a1 S := by
  classical
  have hmaxmem : maxPart (Paper9.semigroupDeficitPartition S) ∈
      Paper9.semigroupDeficitPartition S := by
    have : ∀ l : List ℕ, l ≠ [] → maxPart l ∈ l := by
      intro l hl
      induction l with
      | nil => contradiction
      | cons a t ih =>
          by_cases ht : t = []
          · subst ht; simp [maxPart]
          · have hmax_t : maxPart t ∈ t := ih ht
            have hsimp : maxPart (a :: t) = max a (maxPart t) := by simp [maxPart]
            rw [hsimp]
            by_cases hle : a ≤ maxPart t
            · rw [max_eq_right hle]; exact List.mem_cons_of_mem a hmax_t
            · have hge : maxPart t ≤ a := le_of_not_ge hle
              rw [max_eq_left hge]; exact List.mem_cons_self
    exact this _ (by simpa using hne)
  obtain ⟨i, hi1, him, hdpos, hEq⟩ :=
    (mem_semigroupDeficitPartition_iff).mp hmaxmem
  have ha1eq : a1 S = maxPart (Paper9.semigroupDeficitPartition S) := rfl
  refine ⟨i, hi1, him, ?_, ?_⟩
  · rw [ha1eq, ← hEq]
  · rw [ha1eq, ← hEq]
    exact hdpos

end

end Paper13
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper13

noncomputable section

/-- A nonempty list has its maximum as a member. -/
lemma maxPart_mem_of_ne_nil {l : List ℕ} (hl : l ≠ []) : maxPart l ∈ l := by
  induction l with
  | nil => contradiction
  | cons hd tl ih =>
      by_cases ht : tl = []
      · subst ht; simp [maxPart]
      · have hmax_t : maxPart tl ∈ tl := ih ht
        have hsimp : maxPart (hd :: tl) = max hd (maxPart tl) := by simp [maxPart]
        rw [hsimp]
        by_cases hle : hd ≤ maxPart tl
        · rw [max_eq_right hle]; exact List.mem_cons_of_mem hd hmax_t
        · have hge : maxPart tl ≤ hd := le_of_not_ge hle
          rw [max_eq_left hge]; exact List.mem_cons_self

/-- If the maximum occurs at least twice, `secondPart` equals the maximum. -/
lemma secondPart_eq_maxPart_of_two_le_count {lam : List ℕ}
    (h2 : 2 ≤ lam.count (maxPart lam)) : secondPart lam = maxPart lam :=
  secondPart_eq_maxPart_of_count_pos h2

/-- A positive second largest part is a member of the list. -/
lemma secondPart_mem_of_pos {lam : List ℕ} (hpos : 0 < secondPart lam) :
    secondPart lam ∈ lam := by
  unfold secondPart at hpos ⊢
  have hne : lam.erase (maxPart lam) ≠ [] := by
    intro hempty
    rw [hempty] at hpos
    simp [maxPart] at hpos
  exact List.mem_of_mem_erase (b := maxPart lam) (maxPart_mem_of_ne_nil hne)

/-- If the maximum is positive and occurs exactly once, the second largest
part is strictly smaller than the maximum. -/
lemma secondPart_lt_maxPart_of_count_eq_one {lam : List ℕ}
    (hposmax : 0 < maxPart lam) (hcnt : lam.count (maxPart lam) = 1) :
    secondPart lam < maxPart lam := by
  by_contra hnot
  have hle : secondPart lam ≤ maxPart lam := secondPart_le_maxPart lam
  have heq : secondPart lam = maxPart lam := le_antisymm hle (le_of_not_gt hnot)
  have hmaxerase : maxPart (lam.erase (maxPart lam)) = maxPart lam := by
    unfold secondPart at heq
    exact heq
  have hne : lam.erase (maxPart lam) ≠ [] := by
    intro hempty
    have hzero : maxPart lam = 0 := by
      rw [← hmaxerase, hempty]
      simp [maxPart]
    omega
  have hmem_erase : maxPart lam ∈ lam.erase (maxPart lam) := by
    have h := maxPart_mem_of_ne_nil hne
    rwa [hmaxerase] at h
  have hcnt_erase : 0 < (lam.erase (maxPart lam)).count (maxPart lam) :=
    List.count_pos_iff.mpr hmem_erase
  rw [List.count_erase] at hcnt_erase
  simp at hcnt_erase
  omega

end

end Paper13
end NumericalSemigroup
