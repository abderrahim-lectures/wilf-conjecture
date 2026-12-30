import NumericalSemigroup.Basic
import NumericalSemigroup.BoundedWilf
import NumericalSemigroup.Paper28AmfRefute

/-!
# Paper 17: numerical duplications

This file formalizes Section `sec:duplication`.  An ideal is a nonempty
`S`-submodule of `S`.  The duplication is constructed as a genuine object of
`NS`; no invariant is inserted as an axiom.  Parity is the main proof tool.
-/

namespace NumericalSemigroup
namespace Paper17Duplication

open scoped BigOperators

-- Membership predicates in this file are noncomputable; use classical decidability locally.
attribute [local instance] Classical.propDecidable

/-- A nonempty ideal of a numerical semigroup, contained in that semigroup. -/
structure Ideal (S : NS) where
  /-- The underlying set of natural numbers. -/
  carrier : Set ℕ
  /-- Ideals in this section are nonempty. -/
  nonempty : carrier.Nonempty
  /-- Every ideal element belongs to the ambient semigroup. -/
  subset : carrier ⊆ S.carrier
  /-- Adding an ambient semigroup element preserves the ideal. -/
  add_mem : ∀ {s e : ℕ}, s ∈ S → e ∈ carrier → s + e ∈ carrier

namespace Ideal

variable {S : NS}

/-- Membership notation for an ideal. -/
instance : Membership ℕ (Ideal S) := ⟨fun E n => n ∈ E.carrier⟩

/-- An ideal absorbs addition on the right as well as on the left. -/
lemma add_mem_right {E : Ideal S} {s e : ℕ} (hs : s ∈ S) (he : e ∈ E) :
    e + s ∈ E := by
  -- Work with the carrier to expose the defining absorption law.
  change e + s ∈ E.carrier
  -- Commutativity reduces this to left absorption.
  simpa [Nat.add_comm] using E.add_mem hs he

/-- Every ideal has an eventual-membership bound. -/
lemma exists_eventually (E : Ideal S) : ∃ C : ℕ, ∀ n : ℕ, C ≤ n → n ∈ E := by
  -- Fix one ideal element to translate the eventual tail of `S`.
  obtain ⟨e, he⟩ := E.nonempty
  -- The translated conductor of `S` is the required bound.
  refine ⟨e + S.conductor, ?_⟩
  -- Take any number beyond that bound.
  intro n hn
  -- Write it as `e` plus a number beyond the conductor of `S`.
  have hn' : n = e + (n - e) := by omega
  -- The second summand belongs to `S`.
  have hmem : n - e ∈ S := S.mem_of_conductor_le (by omega)
  -- Absorption therefore proves ideal membership.
  rw [hn']
  exact E.add_mem_right hmem he

/-- The conductor of an ideal is the least eventual-membership bound. -/
noncomputable def conductor (E : Ideal S) : ℕ :=
  Paper28.AmfRefute.smConductor E.carrier

/-- Every integer from the ideal conductor onward lies in the ideal. -/
lemma mem_of_conductor_le (E : Ideal S) {n : ℕ} (hn : E.conductor ≤ n) : n ∈ E := by
  -- Unpack the generic semimodule conductor API.
  exact Paper28.AmfRefute.smConductor_le_of_mem (C := 0) E.exists_eventually n hn

/-- A nonmember of an ideal lies strictly below its conductor. -/
lemma lt_conductor_of_not_mem (E : Ideal S) {n : ℕ} (hn : n ∉ E) : n < E.conductor := by
  -- Otherwise eventual membership would contradict the hypothesis.
  by_contra h
  exact hn (E.mem_of_conductor_le (Nat.le_of_not_gt h))

/-- The ideal conductor is characterized by a tail and a preceding gap. -/
lemma conductor_eq (E : Ideal S) {C : ℕ}
    (hC : ∀ n : ℕ, C ≤ n → n ∈ E) (hprev : C = 0 ∨ C - 1 ∉ E) :
    E.conductor = C := by
  -- This is exactly the generic least-bound characterization.
  exact Paper28.AmfRefute.smConductor_eq hC hprev

/-- The complement of an ideal is finite. -/
lemma finite_compl (E : Ideal S) : {n : ℕ | n ∉ E}.Finite := by
  -- All gaps lie below the conductor.
  apply Set.Finite.subset (Set.finite_Iio E.conductor)
  -- Convert gap membership to the preceding-gap bound.
  intro n hn
  exact E.lt_conductor_of_not_mem hn

/-- The finite set of ideal gaps. -/
noncomputable def gapsFinset (E : Ideal S) : Finset ℕ := E.finite_compl.toFinset

/-- Membership in the ideal-gap finset is precisely nonmembership. -/
lemma mem_gapsFinset {E : Ideal S} {n : ℕ} : n ∈ E.gapsFinset ↔ n ∉ E := by
  -- This is the specification of `Set.Finite.toFinset`.
  exact Set.Finite.mem_toFinset E.finite_compl

/-- The ideal genus counts all natural numbers outside the ideal. -/
noncomputable def genus (E : Ideal S) : ℕ := E.gapsFinset.card

/-- `S \ E`, represented as the ideal gaps that happen to belong to `S`. -/
noncomputable def differenceFinset (E : Ideal S) : Finset ℕ := by
  -- Ideal membership is noncomputable, so use classical decidability.
  classical
  exact E.gapsFinset.filter (fun n => n ∈ S)

/-- Membership in the difference finset is `n ∈ S` and `n ∉ E`. -/
lemma mem_differenceFinset {E : Ideal S} {n : ℕ} :
    n ∈ E.differenceFinset ↔ n ∈ S ∧ n ∉ E := by
  -- Use classical decidability for the membership filters.
  classical
  -- Expand the filter and the ideal-gap membership lemma.
  simp [differenceFinset, mem_gapsFinset, and_comm]

/-- The paper's `d = |S \ E|`. -/
noncomputable def d (E : Ideal S) : ℕ := E.differenceFinset.card

/-- The paper's `h = c(E) - c(S)`. -/
noncomputable def h (E : Ideal S) : ℕ := E.conductor - S.conductor

/-- The ideal conductor is at least the ambient conductor. -/
lemma conductor_le_conductor (E : Ideal S) : S.conductor ≤ E.conductor := by
  -- Suppose the ideal conductor were below the Frobenius number of `S`.
  by_contra hlt
  have hfrob : E.conductor ≤ S.frob := by
    -- `conductor = frob + 1` turns the strict inequality into this bound.
    unfold NS.conductor at hlt
    omega
  -- Eventual ideal membership would then put the Frobenius number in `S`.
  have hm := E.mem_of_conductor_le hfrob
  exact S.frob_not_mem (E.subset hm)

/-- The exact sum form of `h`, free of truncated subtraction. -/
lemma conductor_eq_add_h (E : Ideal S) : E.conductor = S.conductor + E.h := by
  -- The preceding inequality makes natural subtraction exact.
  have hle := E.conductor_le_conductor
  unfold h
  omega

/-- The ideal gaps not in `S` are exactly the ambient semigroup gaps. -/
lemma filter_not_mem_eq_gaps (E : Ideal S) :
    E.gapsFinset.filter (fun n => n ∉ S) = S.gapsFinset := by
  -- Use classical decidability for semigroup membership.
  classical
  -- Prove equality by extensionality.
  ext n
  -- Simplify both filters to logical membership conditions.
  simp only [Finset.mem_filter, mem_gapsFinset, NS.mem_gapsFinset]
  -- Ideal membership always implies ambient membership.
  constructor
  · intro h
    exact h.2
  · intro hS
    apply And.intro
    · intro he
      exact hS (E.subset he)
    · exact hS

/-- The fundamental identity `g(E) = g(S) + |S \ E|`. -/
lemma genus_eq_add_d (E : Ideal S) : E.genus = S.genus + E.d := by
  -- Use classical decidability for the two membership filters.
  classical
  -- Split ideal gaps according to membership in `S`.
  have hcard := Finset.card_filter_add_card_filter_not
    (s := E.gapsFinset) (p := fun n => n ∈ S)
  -- The positive part is `D` and the negative part is the gaps of `S`.
  rw [filter_not_mem_eq_gaps] at hcard
  -- Identify the definitions and reorder the two summands.
  change E.gapsFinset.card = S.gapsFinset.card +
    (E.gapsFinset.filter (fun n => n ∈ S)).card
  omega

end Ideal

/-- The carrier `2S ∪ (2E+b)` of a numerical duplication. -/
def duplicationCarrier (S : NS) (E : Ideal S) (b : ℕ) : Set ℕ :=
  {n | (∃ s : ℕ, s ∈ S ∧ n = 2 * s) ∨ (∃ e : ℕ, e ∈ E ∧ n = 2 * e + b)}

/-- The two membership disjuncts are available as an iff. -/
lemma mem_duplicationCarrier_iff {S : NS} {E : Ideal S} {b n : ℕ} :
    n ∈ duplicationCarrier S E b ↔
      (∃ s : ℕ, s ∈ S ∧ n = 2 * s) ∨ (∃ e : ℕ, e ∈ E ∧ n = 2 * e + b) := by
  -- The carrier is defined by this predicate.
  rfl

/-- A proper numerical semigroup does not contain `1`. -/
lemma one_not_mem (S : NS) : 1 ∉ S := by
  -- Expose the carrier membership used by the structure fields.
  change 1 ∉ S.carrier
  -- If `1` belonged to `S`, induction would put every natural number in `S`.
  intro h1
  have hall : ∀ n : ℕ, n ∈ S.carrier := by
    intro n
    induction n with
    | zero => exact S.zero_mem
    | succ n ih =>
        -- The successor is the sum of the preceding number and `1`.
        simpa [Nat.succ_eq_add_one, Nat.add_comm] using S.add_mem ih h1
  -- This contradicts the stipulated existence of a gap.
  obtain ⟨g, hg⟩ := S.exists_gap
  exact hg (hall g)

/-- An odd semigroup element is greater than `1`. -/
lemma one_lt_of_mem_odd {S : NS} {b : ℕ} (hb : b ∈ S) (hodd : Odd b) : 1 < b := by
  -- Oddness excludes zero, and the previous lemma excludes one.
  have hb1 : b ≠ 1 := by
    intro h
    apply one_not_mem S
    simpa [h] using hb
  -- Use the standard odd-number division formula for arithmetic.
  have ho := Nat.two_mul_div_two_add_one_of_odd hodd
  omega

/-- Numerical duplication is closed under addition. -/
lemma duplication_add_mem {S : NS} {E : Ideal S} {b : ℕ} (hb : b ∈ S)
    {x y : ℕ} (hx : x ∈ duplicationCarrier S E b)
    (hy : y ∈ duplicationCarrier S E b) : x + y ∈ duplicationCarrier S E b := by
  -- Analyze the parity disjuncts of both summands.
  rcases hx with ⟨s, hs, rfl⟩ | ⟨e, he, rfl⟩ <;>
    rcases hy with ⟨t, ht, rfl⟩ | ⟨f, hf, rfl⟩
  -- Even plus even is twice a semigroup sum.
  · exact Or.inl ⟨s + t, S.add_mem hs ht, by ring⟩
  -- Even plus odd uses ideal absorption.
  · exact Or.inr ⟨s + f, E.add_mem hs hf, by ring⟩
  -- Odd plus even likewise uses ideal absorption.
  · exact Or.inr ⟨e + t, E.add_mem_right ht he, by ring⟩
  -- Odd plus odd is even; `b` supplies the extra semigroup summand.
  · exact Or.inl ⟨e + f + b, S.add_mem (S.add_mem (E.subset he) (E.subset hf)) hb, by ring⟩

/-- The numerical duplication as a genuine numerical semigroup. -/
noncomputable def duplication (S : NS) (E : Ideal S) (b : ℕ)
    (hb : b ∈ S) (hodd : Odd b) : NS where
  -- Use the explicit even/odd carrier.
  carrier := duplicationCarrier S E b
  -- Zero is twice the zero element of `S`.
  zero_mem := Or.inl ⟨0, S.zero_mem, rfl⟩
  -- Closure was proved by the four parity cases above.
  add_mem := duplication_add_mem hb
  finite_compl := by
    -- Let `C` dominate both conductors.
    let C := max S.conductor E.conductor
    -- Every number from `2*C+b` onward belongs to the duplication.
    have hall : ∀ n : ℕ, 2 * C + b ≤ n → n ∈ duplicationCarrier S E b := by
      intro n hn
      rcases Nat.even_or_odd n with heven | hnodd
      -- In the even case, half of `n` is beyond the conductor of `S`.
      · have hnform := Nat.two_mul_div_two_of_even heven
        have hhalf : n / 2 ∈ S := S.mem_of_conductor_le (by
          dsimp [C] at hn
          omega)
        exact Or.inl ⟨n / 2, hhalf, hnform.symm⟩
      -- In the odd case, subtracting `b` and halving lands beyond `c(E)`.
      · have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
        have hnform := Nat.two_mul_div_two_add_one_of_odd hnodd
        have hble : b ≤ n := by omega
        refine Or.inr ⟨(n - b) / 2, E.mem_of_conductor_le ?_, ?_⟩
        · dsimp [C] at hn
          omega
        · omega
    -- Consequently every gap lies in the finite interval below that bound.
    apply Set.Finite.subset (Set.finite_Iio (2 * C + b))
    intro n hn
    exact Nat.lt_of_not_ge (fun hge => hn (hall n hge))
  exists_gap := by
    -- The number `1` is still a gap.
    refine ⟨1, ?_⟩
    intro hmem
    -- Both possible representations contradict `1 < b` or parity.
    have hb1 := one_lt_of_mem_odd hb hodd
    rcases hmem with ⟨s, hs, hsform⟩ | ⟨e, he, heform⟩ <;> omega

/-- Membership in the constructed duplication is the explicit carrier predicate. -/
lemma mem_duplication_iff {S : NS} {E : Ideal S} {b : ℕ}
    {hb : b ∈ S} {hodd : Odd b} {n : ℕ} :
    n ∈ duplication S E b hb hodd ↔
      (∃ s : ℕ, s ∈ S ∧ n = 2 * s) ∨ (∃ e : ℕ, e ∈ E ∧ n = 2 * e + b) := by
  -- The membership instance unfolds directly to the carrier.
  rfl

/-- Even duplication elements are exactly doublings of elements of `S`. -/
lemma even_mem_duplication_iff {S : NS} {E : Ideal S} {b : ℕ}
    {hb : b ∈ S} {hodd : Odd b} {n : ℕ} (heven : Even n) :
    n ∈ duplication S E b hb hodd ↔ n / 2 ∈ S := by
  -- Obtain the even division formula and the odd formula for `b`.
  have hnform := Nat.two_mul_div_two_of_even heven
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  constructor
  · intro hn
    -- An odd representation cannot equal an even number.
    rcases (mem_duplication_iff.mp hn) with ⟨s, hs, hform⟩ | ⟨e, he, hform⟩
    · have : s = n / 2 := by omega
      simpa [this] using hs
    · omega
  · intro hn
    -- Double the specified semigroup element.
    exact mem_duplication_iff.mpr (Or.inl ⟨n / 2, hn, hnform.symm⟩)

/-- Odd duplication elements are exactly shifts of doublings of ideal elements. -/
lemma odd_mem_duplication_iff {S : NS} {E : Ideal S} {b : ℕ}
    {hb : b ∈ S} {hodd : Odd b} {n : ℕ} (hnodd : Odd n) :
    n ∈ duplication S E b hb hodd ↔ b ≤ n ∧ (n - b) / 2 ∈ E := by
  -- Odd division formulas make all subtractions and divisions exact.
  have hnform := Nat.two_mul_div_two_add_one_of_odd hnodd
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  constructor
  · intro hn
    rcases (mem_duplication_iff.mp hn) with ⟨s, hs, hform⟩ | ⟨e, he, hform⟩
    -- An even representation cannot equal an odd number.
    · omega
    -- In the odd representation, solve for the ideal element.
    · constructor
      · omega
      · have heq : (n - b) / 2 = e := by omega
        simpa [heq] using he
  · rintro ⟨hle, he⟩
    -- Use the recovered ideal element in the defining representation.
    refine mem_duplication_iff.mpr (Or.inr ⟨(n - b) / 2, he, ?_⟩)
    omega

/-- Properness of an ideal means that its carrier is not all of `S`. -/
def Ideal.Proper {S : NS} (E : Ideal S) : Prop := E.carrier ≠ S.carrier

/-- A proper ideal does not contain zero. -/
lemma Ideal.zero_not_mem {S : NS} {E : Ideal S} (hproper : E.Proper) : 0 ∉ E := by
  -- Zero in an absorbing ideal forces every semigroup element into the ideal.
  intro h0
  apply hproper
  ext n
  constructor
  · intro hn
    exact E.subset hn
  · intro hn
    have h := E.add_mem_right hn h0
    change n ∈ E.carrier
    change 0 + n ∈ E.carrier at h
    simpa using h

/-- A positive element of a proper ideal is at least the multiplicity of `S`. -/
lemma Ideal.mult_le {S : NS} {E : Ideal S} (hproper : E.Proper)
    {e : ℕ} (he : e ∈ E) : S.mult ≤ e := by
  -- Properness makes every ideal element positive.
  have hpos : 0 < e := by
    by_contra h
    have : e = 0 := by omega
    exact E.zero_not_mem hproper (by simpa [this] using he)
  -- Apply minimality of the multiplicity in `S`.
  exact S.mult_le (E.subset he) hpos

/-- The multiplicity of a proper-ideal duplication doubles. -/
theorem duplication_mult {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) (hproper : E.Proper) :
    (duplication S E b hb hodd).mult = 2 * S.mult := by
  -- The candidate `2*m(S)` is a positive element of the duplication.
  let T := duplication S E b hb hodd
  -- Fold the target to the local abbreviation before applying arithmetic.
  change T.mult = 2 * S.mult
  have hdouble : 2 * S.mult ∈ T :=
    mem_duplication_iff.mpr (Or.inl ⟨S.mult, S.mult_mem, rfl⟩)
  -- Minimality gives one inequality.
  apply Nat.le_antisymm
  · exact T.mult_le hdouble (by have := S.mult_pos; positivity)
  -- For the other inequality, inspect the least positive element by parity.
  · have hmem := T.mult_mem
    have hpos := T.mult_pos
    rcases Nat.even_or_odd T.mult with heven | hnodd
    · have hhalf := (even_mem_duplication_iff heven).mp hmem
      have hform := Nat.two_mul_div_two_of_even heven
      have hhalfpos : 0 < T.mult / 2 := by omega
      have := S.mult_le hhalf hhalfpos
      omega
    · have hoddmem := (odd_mem_duplication_iff hnodd).mp hmem
      have he := hoddmem.2
      have hbpos : 0 < b := by have := one_lt_of_mem_odd hb hodd; omega
      have hbm := S.mult_le hb hbpos
      have hem := E.mult_le hproper he
      have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
      have hnform := Nat.two_mul_div_two_add_one_of_odd hnodd
      omega

namespace Ideal

variable {S : NS}

/-- Any eventual-membership bound dominates the least ideal conductor. -/
lemma conductor_le_of_eventually (E : Ideal S) {C : ℕ}
    (hC : ∀ n : ℕ, C ≤ n → n ∈ E) : E.conductor ≤ C := by
  -- Unfold the generic conductor and apply minimality of `Nat.find`.
  have hex : ∃ C : ℕ, ∀ n : ℕ, C ≤ n → n ∈ E.carrier := E.exists_eventually
  unfold conductor Paper28.AmfRefute.smConductor
  rw [dif_pos hex]
  exact Nat.find_min' hex hC

/-- Every ideal has positive conductor. -/
lemma conductor_pos (E : Ideal S) : 0 < E.conductor := by
  -- Conductor zero would make the ideal, and hence `S`, contain every integer.
  by_contra h
  have hz : E.conductor = 0 := by omega
  obtain ⟨g, hg⟩ := S.exists_gap
  apply hg
  apply E.subset
  exact E.mem_of_conductor_le (by omega)

/-- The integer immediately before an ideal conductor is a gap. -/
lemma pred_conductor_not_mem (E : Ideal S) : E.conductor - 1 ∉ E := by
  -- Membership there would combine with the tail to lower the conductor.
  intro hprev
  have hevent : ∀ n : ℕ, E.conductor - 1 ≤ n → n ∈ E := by
    intro n hn
    by_cases heq : n = E.conductor - 1
    · simpa [heq] using hprev
    · exact E.mem_of_conductor_le (by omega)
  -- This contradicts minimality because the conductor is positive.
  have hle := E.conductor_le_of_eventually hevent
  have hpos := E.conductor_pos
  omega

end Ideal

/-- Doubled gaps of `S`, one source of even gaps in a duplication. -/
noncomputable def doubledGaps (S : NS) : Finset ℕ :=
  S.gapsFinset.image (fun n => 2 * n)

/-- Shifted doubled gaps of `E`, the noninitial odd gaps of a duplication. -/
noncomputable def shiftedGaps {S : NS} (E : Ideal S) (b : ℕ) : Finset ℕ :=
  E.gapsFinset.image (fun n => 2 * n + b)

/-- Odd numbers below `b`, indexed by `0,...,b/2-1` for odd `b`. -/
def initialOddGaps (b : ℕ) : Finset ℕ :=
  (Finset.range (b / 2)).image (fun n => 2 * n + 1)

/-- Exact finite decomposition of the gaps of a numerical duplication. -/
theorem duplication_gaps {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) :
    (duplication S E b hb hodd).gapsFinset =
      (doubledGaps S ∪ shiftedGaps E b) ∪ initialOddGaps b := by
  -- Fix the odd division formula used in all three cases.
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  -- Compare membership on both sides.
  ext n
  rw [NS.mem_gapsFinset]
  constructor
  · intro hn
    rcases Nat.even_or_odd n with heven | hnodd
    -- An even gap is the doubling of a gap of `S`.
    · have hnform := Nat.two_mul_div_two_of_even heven
      have hgap : n / 2 ∉ S := by
        intro hs
        exact hn ((even_mem_duplication_iff heven).mpr hs)
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨n / 2, S.mem_gapsFinset.mpr hgap, hnform⟩
    -- Odd gaps split according to whether they lie below `b`.
    · have hnform := Nat.two_mul_div_two_add_one_of_odd hnodd
      by_cases hle : b ≤ n
      -- Above `b`, recover the corresponding ideal gap.
      · have hgap : (n - b) / 2 ∉ E := by
          intro he
          exact hn ((odd_mem_duplication_iff hnodd).mpr ⟨hle, he⟩)
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(n - b) / 2, E.mem_gapsFinset.mpr hgap, by omega⟩
      -- Below `b`, only the initial odd list is available.
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨n / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro hn
    -- Read the three finite-set alternatives.
    rcases Finset.mem_union.mp hn with hn | hn
    · rcases Finset.mem_union.mp hn with hn | hn
      -- A doubled semigroup gap cannot belong to the duplication.
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
        intro hmem
        have hs' := (even_mem_duplication_iff (even_two_mul s)).mp hmem
        have hs_gap := S.mem_gapsFinset.mp hs
        apply hs_gap
        simpa using hs'
      -- A shifted ideal gap cannot belong to the duplication.
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hn
        intro hmem
        have hoddshift : Odd (2 * e + b) := ⟨e + b / 2, by omega⟩
        have he' := (odd_mem_duplication_iff hoddshift).mp hmem
        apply E.mem_gapsFinset.mp he
        have : (2 * e + b - b) / 2 = e := by omega
        simpa [this] using he'.2
    -- An initial odd number is below `b`, hence is a gap.
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      intro hmem
      have hi' := Finset.mem_range.mp hi
      have hoddinit := odd_two_mul_add_one i
      have hm := (odd_mem_duplication_iff hoddinit).mp hmem
      omega

/-- The doubled gaps are disjoint from both kinds of odd gaps. -/
lemma disjoint_doubledGaps {S : NS} {E : Ideal S} {b : ℕ} (hodd : Odd b) :
    Disjoint (doubledGaps S) (shiftedGaps E b ∪ initialOddGaps b) := by
  -- Use the elementwise disjointness criterion.
  rw [Finset.disjoint_left]
  intro n hnEven hnOdd
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  obtain ⟨s, hs, hns⟩ := Finset.mem_image.mp hnEven
  rcases Finset.mem_union.mp hnOdd with hn | hn
  · obtain ⟨e, he, hne⟩ := Finset.mem_image.mp hn
    omega
  · obtain ⟨i, hi, hni⟩ := Finset.mem_image.mp hn
    omega

/-- Shifted ideal gaps are disjoint from the initial odd gaps. -/
lemma disjoint_shiftedGaps_initialOddGaps {S : NS} {E : Ideal S} {b : ℕ}
    (hodd : Odd b) : Disjoint (shiftedGaps E b) (initialOddGaps b) := by
  -- A shifted gap is at least `b`; an initial odd gap is below `b`.
  rw [Finset.disjoint_left]
  intro n hnShift hnInit
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  obtain ⟨e, he, hne⟩ := Finset.mem_image.mp hnShift
  obtain ⟨i, hi, hni⟩ := Finset.mem_image.mp hnInit
  have hi' := Finset.mem_range.mp hi
  omega

/-- **Genus formula for numerical duplication.** -/
theorem duplication_genus {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) :
    (duplication S E b hb hodd).genus = S.genus + E.genus + b / 2 := by
  -- Start from the exact gap decomposition.
  rw [NS.genus, duplication_gaps hb hodd]
  -- Reassociate to match the even-versus-odd disjointness lemma.
  rw [Finset.union_assoc]
  -- Take cardinalities of the two disjoint unions.
  rw [Finset.card_union_of_disjoint (disjoint_doubledGaps (E := E) hodd)]
  rw [Finset.card_union_of_disjoint (disjoint_shiftedGaps_initialOddGaps hodd)]
  -- Expose the three image finsets for the cardinality lemmas.
  unfold doubledGaps shiftedGaps initialOddGaps
  -- Doubling, shifted doubling, and `i ↦ 2*i+1` are injective.
  rw [Finset.card_image_of_injective _ (fun x y hxy => by omega)]
  rw [Finset.card_image_of_injective _ (fun x y hxy => by omega)]
  rw [Finset.card_image_of_injective _ (fun x y hxy => by omega)]
  -- The initial index set is a range.
  rw [Finset.card_range]
  -- Identify the two genus definitions and reassociate addition.
  unfold NS.genus Ideal.genus
  omega

/-- **Conductor formula for numerical duplication**, in subtraction-free form. -/
theorem duplication_conductor {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) :
    (duplication S E b hb hodd).conductor = 2 * E.conductor + 2 * (b / 2) := by
  -- Name the duplication and its proposed conductor.
  let T := duplication S E b hb hodd
  let N := 2 * E.conductor + 2 * (b / 2)
  change T.conductor = N
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  have hcS := E.conductor_le_conductor
  have hcE := E.conductor_pos
  -- Every integer from `N` onward belongs to `T`.
  have htail : ∀ n : ℕ, N ≤ n → n ∈ T := by
    intro n hn
    rcases Nat.even_or_odd n with heven | hnodd
    -- Even elements reduce to the conductor of `S`.
    · apply (even_mem_duplication_iff heven).mpr
      apply S.mem_of_conductor_le
      have hnform := Nat.two_mul_div_two_of_even heven
      dsimp [N] at hn
      omega
    -- Odd elements reduce to the conductor of `E`.
    · have hnform := Nat.two_mul_div_two_add_one_of_odd hnodd
      apply (odd_mem_duplication_iff hnodd).mpr
      constructor
      · dsimp [N] at hn
        omega
      · apply E.mem_of_conductor_le
        dsimp [N] at hn
        omega
  -- The immediately preceding integer is the shifted preceding ideal gap.
  have hprev : N - 1 ∉ T := by
    have hoddprev : Odd (N - 1) := ⟨E.conductor - 1 + b / 2, by dsimp [N]; omega⟩
    intro hmem
    have hm := (odd_mem_duplication_iff hoddprev).mp hmem
    have heq : (N - 1 - b) / 2 = E.conductor - 1 := by
      dsimp [N]
      omega
    exact E.pred_conductor_not_mem (by simpa [heq] using hm.2)
  -- The tail forces `conductor ≤ N`.
  have hle : T.conductor ≤ N := by
    by_contra h
    have hfrob : N ≤ T.frob := by
      unfold NS.conductor at h
      omega
    exact T.frob_not_mem (htail T.frob hfrob)
  -- The preceding gap forces the reverse inequality.
  have hge : N ≤ T.conductor := by
    have hf := T.le_frob hprev
    unfold NS.conductor
    omega
  exact Nat.le_antisymm hle hge

/-- The conductor formula exactly as printed, `2*c(E)+b-1`. -/
theorem duplication_conductor_paper {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) :
    (duplication S E b hb hodd).conductor = 2 * E.conductor + b - 1 := by
  -- Oddness converts `b-1` to twice `b/2`.
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  rw [duplication_conductor hb hodd]
  omega

/-- The difference `S \ E` has at most `|L(S)| + h` elements. -/
lemma Ideal.d_le_L_card_add_h {S : NS} (E : Ideal S) : E.d ≤ S.L.card + E.h := by
  -- Bound `D` by the semigroup elements below `c(E)`.
  let U := S.L ∪ Finset.Ico S.conductor E.conductor
  have hsub : E.differenceFinset ⊆ U := by
    intro n hn
    have hn' := E.mem_differenceFinset.mp hn
    have hlt := E.lt_conductor_of_not_mem hn'.2
    by_cases hnc : n < S.conductor
    · apply Finset.mem_union_left
      exact S.mem_L.mpr ⟨hn'.1, hnc⟩
    · apply Finset.mem_union_right
      exact Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt hnc, hlt⟩
  -- The two pieces of this bound are disjoint.
  have hdis : Disjoint S.L (Finset.Ico S.conductor E.conductor) := by
    rw [Finset.disjoint_left]
    intro n hnL hnI
    have hlt := (S.mem_L.mp hnL).2
    have hge := (Finset.mem_Ico.mp hnI).1
    omega
  -- Compute the cardinality of the bounding union.
  have hcard : U.card = S.L.card + E.h := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint hdis, Nat.card_Ico]
    unfold Ideal.h
    have := E.conductor_le_conductor
    omega
  -- Apply monotonicity of cardinality and the computation above.
  calc
    E.d = E.differenceFinset.card := rfl
    _ ≤ U.card := Finset.card_le_card hsub
    _ = S.L.card + E.h := hcard

/-- Addition form of the exact cardinality formula for `L(T)`. -/
theorem duplication_L_card_add_d {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) :
    (duplication S E b hb hodd).L.card + E.d =
      2 * S.L.card + 2 * E.h + b / 2 := by
  -- Use `|L|+g=c` for both semigroups and all preceding exact identities.
  have hT := NumericalSemigroup.BoundedWilf.L_card_add_genus_eq_conductor (duplication S E b hb hodd)
  have hS := NumericalSemigroup.BoundedWilf.L_card_add_genus_eq_conductor S
  have hgT := duplication_genus (E := E) hb hodd
  have hcT := duplication_conductor (E := E) hb hodd
  have hgE := E.genus_eq_add_d
  have hcE := E.conductor_eq_add_h
  have hd := E.d_le_L_card_add_h
  omega

/-- **Length formula for numerical duplication**, matching the paper. -/
theorem duplication_L_card {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) :
    (duplication S E b hb hodd).L.card =
      2 * S.L.card + 2 * E.h - E.d + b / 2 := by
  -- The addition form makes the truncated subtraction unambiguous.
  have h := duplication_L_card_add_d (E := E) hb hodd
  have hd := E.d_le_L_card_add_h
  omega

namespace Ideal

variable {S : NS}

/-- A minimal `S`-ideal generator: it is not an old ideal element plus a positive
element of `S`. -/
def IsGenerator (E : Ideal S) (x : ℕ) : Prop :=
  x ∈ E ∧ ∀ e s : ℕ, e ∈ E → s ∈ S → 0 < s → x ≠ e + s

/-- Minimal ideal generators lie below `c(E)+m(S)`. -/
lemma IsGenerator.lt_conductor_add_mult {E : Ideal S} {x : ℕ}
    (hx : E.IsGenerator x) : x < E.conductor + S.mult := by
  -- A larger element can be reduced by the positive multiplicity.
  by_contra hge
  have hge' : E.conductor + S.mult ≤ x := Nat.le_of_not_gt hge
  have hm : S.mult ≤ x := by omega
  have hsub : x - S.mult ∈ E := E.mem_of_conductor_le (by omega)
  -- The defining indecomposability forbids `(x-m)+m`.
  exact hx.2 (x - S.mult) S.mult hsub S.mult_mem S.mult_pos
    (Nat.sub_add_cancel hm).symm

/-- The finite set of minimal `S`-ideal generators. -/
noncomputable def generators (E : Ideal S) : Finset ℕ :=
  (Finset.range (E.conductor + S.mult)).filter E.IsGenerator

/-- Membership in `generators` is exactly the indecomposability predicate. -/
lemma mem_generators {E : Ideal S} {x : ℕ} : x ∈ E.generators ↔ E.IsGenerator x := by
  -- Expand the bounded filter and use the bound just proved.
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.lt_conductor_add_mult, h⟩

/-- The number `γ` of minimal ideal generators. -/
noncomputable def gamma (E : Ideal S) : ℕ := E.generators.card

end Ideal

/-- The odd and even images forming the primitive set are disjoint. -/
lemma disjoint_shiftedGenerators_doubledPrimitives {S : NS} {E : Ideal S} {b : ℕ}
    (hodd : Odd b) :
    Disjoint (E.generators.image (fun e => 2 * e + b))
      (S.primitives.image (fun p => 2 * p)) := by
  -- One side is odd and the other is even.
  rw [Finset.disjoint_left]
  intro n hnOdd hnEven
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  obtain ⟨e, he, hne⟩ := Finset.mem_image.mp hnOdd
  obtain ⟨p, hp, hnp⟩ := Finset.mem_image.mp hnEven
  omega

/-- **Primitive generators of a proper-ideal numerical duplication.** -/
theorem duplication_primitives {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) (hproper : E.Proper) :
    (duplication S E b hb hodd).primitives =
      E.generators.image (fun e => 2 * e + b) ∪
        S.primitives.image (fun p => 2 * p) := by
  -- Name the duplication and record `1 < b` for positivity arguments.
  let T := duplication S E b hb hodd
  have hb1 := one_lt_of_mem_odd hb hodd
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  -- Compare an arbitrary primitive with the two images.
  ext n
  rw [T.mem_primitives]
  constructor
  · intro hn
    -- Inspect whether the primitive is an even or odd carrier element.
    rcases mem_duplication_iff.mp hn.1 with ⟨s, hs, rfl⟩ | ⟨e, he, rfl⟩
    -- In the even case, halving preserves indecomposability.
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      have hnpos := hn.2.1
      refine ⟨s, S.mem_primitives.mpr ⟨hs, by omega, ?_⟩, rfl⟩
      intro y z hy hz hypos hzpos hsEq
      -- Double the alleged semigroup decomposition.
      apply hn.2.2 (2 * y) (2 * z)
        (mem_duplication_iff.mpr (Or.inl ⟨y, hy, rfl⟩))
        (mem_duplication_iff.mpr (Or.inl ⟨z, hz, rfl⟩))
        (by omega) (by omega)
      omega
    -- In the odd case, subtracting `b` and halving gives an ideal generator.
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨e, E.mem_generators.mpr ⟨he, ?_⟩, rfl⟩
      intro f s hf hs hspos heEq
      -- An ideal decomposition gives a decomposition in the duplication.
      apply hn.2.2 (2 * f + b) (2 * s)
        (mem_duplication_iff.mpr (Or.inr ⟨f, hf, rfl⟩))
        (mem_duplication_iff.mpr (Or.inl ⟨s, hs, rfl⟩))
        (by omega) (by omega)
      omega
  · intro hn
    -- Prove primitivity separately for the odd and even images.
    rcases Finset.mem_union.mp hn with hn | hn
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hn
      have hegen := E.mem_generators.mp he
      refine ⟨mem_duplication_iff.mpr (Or.inr ⟨e, hegen.1, rfl⟩), by omega, ?_⟩
      intro y z hy hz hypos hzpos hdecomp
      -- Expand both summands into their four possible parity combinations.
      rcases mem_duplication_iff.mp hy with ⟨s, hs, hsform⟩ | ⟨f, hf, hfform⟩ <;>
        rcases mem_duplication_iff.mp hz with ⟨t, ht, htform⟩ | ⟨g, hg, hgform⟩
      -- Even plus even has the wrong parity.
      · omega
      -- Even plus odd contradicts minimality of the ideal generator.
      · apply hegen.2 g s hg hs (by omega)
        omega
      -- Odd plus even gives the same contradiction after reordering.
      · apply hegen.2 f t hf ht (by omega)
        omega
      -- Odd plus odd also has the wrong parity.
      · omega
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
      have hpprim := S.mem_primitives.mp hp
      have hppos := hpprim.2.1
      refine ⟨mem_duplication_iff.mpr (Or.inl ⟨p, hpprim.1, rfl⟩), by omega, ?_⟩
      intro y z hy hz hypos hzpos hdecomp
      rcases mem_duplication_iff.mp hy with ⟨s, hs, hsform⟩ | ⟨e, he, heform⟩ <;>
        rcases mem_duplication_iff.mp hz with ⟨t, ht, htform⟩ | ⟨f, hf, hfform⟩
      -- Even plus even projects to a forbidden decomposition in `S`.
      · apply hpprim.2.2 s t hs ht (by omega) (by omega)
        omega
      -- Mixed parity cannot produce an even primitive.
      · omega
      · omega
      -- Two odd summands produce `p=e+(f+b)`, with both terms positive.
      · apply hpprim.2.2 e (f + b) (E.subset he)
          (S.add_mem (E.subset hf) hb)
          (by
            by_contra hepos
            have he0 : e = 0 := by omega
            exact E.zero_not_mem hproper (by simpa [he0] using he))
          (Nat.add_pos_right f (by omega))
        omega

/-- **Embedding-dimension formula for numerical duplication.** -/
theorem duplication_embeddingDim {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) (hproper : E.Proper) :
    (duplication S E b hb hodd).embeddingDim = S.embeddingDim + E.gamma := by
  -- Take the cardinality of the disjoint primitive images.
  unfold NS.embeddingDim
  rw [duplication_primitives hb hodd hproper]
  rw [Finset.card_union_of_disjoint (disjoint_shiftedGenerators_doubledPrimitives hodd)]
  -- Both image maps are injective.
  rw [Finset.card_image_of_injective _ (fun x y hxy => by omega)]
  rw [Finset.card_image_of_injective _ (fun x y hxy => by omega)]
  -- Reorder the two summands and identify `γ`.
  unfold Ideal.gamma
  omega

/-- **Paper 17, `thm:dupinvariants`.**  All five formulas are proved from the
constructed carrier. -/
theorem dupinvariants {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) (hproper : E.Proper) :
    (duplication S E b hb hodd).conductor = 2 * E.conductor + b - 1 ∧
    (duplication S E b hb hodd).genus = S.genus + E.genus + b / 2 ∧
    (duplication S E b hb hodd).L.card =
      2 * S.L.card + 2 * E.h - E.d + b / 2 ∧
    (duplication S E b hb hodd).primitives =
      E.generators.image (fun e => 2 * e + b) ∪
        S.primitives.image (fun p => 2 * p) ∧
    (duplication S E b hb hodd).embeddingDim = S.embeddingDim + E.gamma := by
  -- Each component is one of the structural theorems above.
  exact ⟨duplication_conductor_paper hb hodd,
    duplication_genus hb hodd,
    duplication_L_card hb hodd,
    duplication_primitives hb hodd hproper,
    duplication_embeddingDim hb hodd hproper⟩

/-- **Paper 17, `thm:dupW`.**  The integer form uses `b/2 = (b-1)/2`, avoiding
all rational division and all truncated natural subtraction in the statement. -/
theorem dupW {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) (hproper : E.Proper) :
    (duplication S E b hb hodd).W =
      2 * S.W + 2 * (E.gamma : ℤ) * (S.L.card : ℤ) +
      2 * (E.h : ℤ) * ((S.embeddingDim : ℤ) + (E.gamma : ℤ) - 1) -
      ((S.embeddingDim : ℤ) + (E.gamma : ℤ)) * (E.d : ℤ) +
      ((b / 2 : ℕ) : ℤ) * ((S.embeddingDim : ℤ) + (E.gamma : ℤ) - 2) := by
  -- Obtain all natural-number invariant identities.
  have he := duplication_embeddingDim hb hodd hproper
  have hc := duplication_conductor (E := E) hb hodd
  have hL := duplication_L_card_add_d (E := E) hb hodd
  have hcE := E.conductor_eq_add_h
  -- Cast them to the integers, where subtraction is genuine.
  have heZ : ((duplication S E b hb hodd).embeddingDim : ℤ) =
      (S.embeddingDim : ℤ) + (E.gamma : ℤ) := by exact_mod_cast he
  have hcZ : ((duplication S E b hb hodd).conductor : ℤ) =
      2 * (E.conductor : ℤ) + 2 * ((b / 2 : ℕ) : ℤ) := by exact_mod_cast hc
  have hLZ : ((duplication S E b hb hodd).L.card : ℤ) + (E.d : ℤ) =
      2 * (S.L.card : ℤ) + 2 * (E.h : ℤ) + ((b / 2 : ℕ) : ℤ) := by
    exact_mod_cast hL
  have hcEZ : (E.conductor : ℤ) = (S.conductor : ℤ) + (E.h : ℤ) := by
    exact_mod_cast hcE
  -- Solve the addition form for the cardinality of `L(T)`.
  have hLT : ((duplication S E b hb hodd).L.card : ℤ) =
      2 * (S.L.card : ℤ) + 2 * (E.h : ℤ) + ((b / 2 : ℕ) : ℤ) - (E.d : ℤ) := by
    linarith
  -- Substitute into `W=e|L|-c`; the remaining identity is polynomial algebra.
  unfold NS.W
  rw [heZ, hcZ, hLT, hcEZ]
  ring

/-- The improper ideal `S` regarded as an ideal of itself. -/
def selfIdeal (S : NS) : Ideal S where
  -- The carrier is exactly the ambient carrier.
  carrier := S.carrier
  -- Zero witnesses nonemptiness.
  nonempty := ⟨0, S.zero_mem⟩
  -- The inclusion is the identity.
  subset := fun _ h => h
  -- Absorption is semigroup closure.
  add_mem := fun hs he => S.add_mem hs he

/-- Membership in `selfIdeal` is membership in `S`. -/
lemma mem_selfIdeal {S : NS} {n : ℕ} : n ∈ selfIdeal S ↔ n ∈ S := by
  -- Both sides unfold to the same carrier predicate.
  rfl

/-- The conductor of the improper ideal is the ambient conductor. -/
lemma selfIdeal_conductor (S : NS) : (selfIdeal S).conductor = S.conductor := by
  -- Apply the tail/preceding-gap characterization at `c(S)`.
  apply Ideal.conductor_eq
  · intro n hn
    exact S.mem_of_conductor_le hn
  · right
    -- The predecessor of `c(S)` is its Frobenius number.
    have hf : S.frob ∉ selfIdeal S := by
      intro h
      exact S.frob_not_mem (mem_selfIdeal.mp h)
    simpa [NS.conductor] using hf

/-- The improper ideal has the same gaps as `S`. -/
lemma selfIdeal_gaps (S : NS) : (selfIdeal S).gapsFinset = S.gapsFinset := by
  -- Gap membership on both sides is nonmembership in `S`.
  ext n
  rw [Ideal.mem_gapsFinset, NS.mem_gapsFinset]
  exact not_congr mem_selfIdeal

/-- The improper ideal has the same genus as `S`. -/
lemma selfIdeal_genus (S : NS) : (selfIdeal S).genus = S.genus := by
  -- Use equality of the underlying gap finsets.
  unfold Ideal.genus NS.genus
  rw [selfIdeal_gaps]

/-- The difference between `S` and its improper ideal is empty. -/
lemma selfIdeal_d (S : NS) : (selfIdeal S).d = 0 := by
  -- No element can simultaneously belong and not belong to `S`.
  unfold Ideal.d
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  have h := Ideal.mem_differenceFinset.mp hn
  exact h.2 (mem_selfIdeal.mpr h.1)

/-- The conductor increment of the improper ideal is zero. -/
lemma selfIdeal_h (S : NS) : (selfIdeal S).h = 0 := by
  -- Subtract the equal conductors.
  unfold Ideal.h
  rw [selfIdeal_conductor]
  exact Nat.sub_self _

/-- A membership form of the odd element `b` in the self-duplication. -/
lemma self_b_mem_duplication {S : NS} {b : ℕ} (hb : b ∈ S) (hodd : Odd b) :
    b ∈ duplication S (selfIdeal S) b hb hodd := by
  -- Use the ideal element zero in the odd part.
  apply mem_duplication_iff.mpr
  exact Or.inr ⟨0, S.zero_mem, by simp⟩

/-- **Primitive set in the case `E=S`.** -/
theorem duplication_self_primitives {S : NS} {b : ℕ} (hb : b ∈ S) (hodd : Odd b) :
    (duplication S (selfIdeal S) b hb hodd).primitives =
      insert b ((S.primitives.erase b).image (fun p => 2 * p)) := by
  -- Name the duplication and record arithmetic for odd `b`.
  let T := duplication S (selfIdeal S) b hb hodd
  have hb1 := one_lt_of_mem_odd hb hodd
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  ext n
  rw [T.mem_primitives]
  constructor
  · intro hn
    rcases mem_duplication_iff.mp hn.1 with ⟨s, hs, rfl⟩ | ⟨e, he, rfl⟩
    -- An even primitive halves to a primitive different from `b`.
    · apply Finset.mem_insert.mpr
      right
      apply Finset.mem_image.mpr
      have hnpos := hn.2.1
      have hsprim : S.IsPrimitive s := by
        refine ⟨hs, by omega, ?_⟩
        intro y z hy hz hypos hzpos hsEq
        apply hn.2.2 (2 * y) (2 * z)
          (mem_duplication_iff.mpr (Or.inl ⟨y, hy, rfl⟩))
          (mem_duplication_iff.mpr (Or.inl ⟨z, hz, rfl⟩))
          (by omega) (by omega)
        omega
      have hsb : s ≠ b := by
        intro hsb
        subst s
        -- If `s=b`, then `2b=b+b` is decomposable.
        apply hn.2.2 b b (self_b_mem_duplication hb hodd)
          (self_b_mem_duplication hb hodd) (by omega) (by omega)
        omega
      exact ⟨s, Finset.mem_erase.mpr ⟨hsb, S.mem_primitives.mpr hsprim⟩, rfl⟩
    -- A positive `e` would give the decomposition `(2e)+b`.
    · have he0 : e = 0 := by
        by_contra he0
        apply hn.2.2 (2 * e) b
          (mem_duplication_iff.mpr (Or.inl ⟨e, he, rfl⟩))
          (self_b_mem_duplication hb hodd) (by omega) (by omega)
        omega
      subst e
      exact Finset.mem_insert.mpr (Or.inl (by simp))
  · intro hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    -- The odd element `b` itself is primitive.
    · refine ⟨self_b_mem_duplication hb hodd, by omega, ?_⟩
      intro y z hy hz hypos hzpos hdecomp
      rcases mem_duplication_iff.mp hy with ⟨s, hs, hsform⟩ | ⟨e, he, heform⟩ <;>
        rcases mem_duplication_iff.mp hz with ⟨t, ht, htform⟩ | ⟨f, hf, hfform⟩
      · omega
      · omega
      · omega
      · omega
    -- Doubled old primitives remain primitive, except that `p=b` was erased.
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
      have hp' := Finset.mem_erase.mp hp
      have hpprim := S.mem_primitives.mp hp'.2
      have hppos := hpprim.2.1
      refine ⟨mem_duplication_iff.mpr (Or.inl ⟨p, hpprim.1, rfl⟩), by omega, ?_⟩
      intro y z hy hz hypos hzpos hdecomp
      rcases mem_duplication_iff.mp hy with ⟨s, hs, hsform⟩ | ⟨e, he, heform⟩ <;>
        rcases mem_duplication_iff.mp hz with ⟨t, ht, htform⟩ | ⟨f, hf, hfform⟩
      · apply hpprim.2.2 s t hs ht (by omega) (by omega)
        omega
      · omega
      · omega
      -- In the two-odd case use `p≠b` to obtain two positive summands.
      · by_cases he0 : e = 0
        · subst e
          apply hpprim.2.2 f b hf hb (by
            by_contra hf0
            have hfz : f = 0 := by omega
            apply hp'.1
            omega) (by omega)
          omega
        · apply hpprim.2.2 e (f + b) he (S.add_mem hf hb)
            (by omega) (Nat.add_pos_right f (by omega))
          omega

/-- The paper's `δ`, recording whether `b` is already primitive in `S`. -/
noncomputable def primitiveDelta (S : NS) (b : ℕ) : ℕ := if b ∈ S.primitives then 1 else 0

/-- The duplication embedding dimension in addition form, avoiding truncated subtraction. -/
theorem duplication_self_embeddingDim_add_delta {S : NS} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) :
    (duplication S (selfIdeal S) b hb hodd).embeddingDim + primitiveDelta S b =
      S.embeddingDim + 1 := by
  -- The singleton `b` is disjoint from the doubled image by parity.
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  have hbnot : b ∉ (S.primitives.erase b).image (fun p => 2 * p) := by
    intro h
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp h
    omega
  -- Expand the primitive-set cardinality and the injective image.
  unfold NS.embeddingDim
  rw [duplication_self_primitives hb hodd]
  rw [Finset.card_insert_of_notMem hbnot]
  rw [Finset.card_image_of_injective _ (fun x y hxy => by omega)]
  -- Split according to the definition of `δ`.
  by_cases hbp : b ∈ S.primitives
  · rw [primitiveDelta, if_pos hbp]
    have he := Finset.card_erase_add_one hbp
    omega
  · rw [primitiveDelta, if_neg hbp]
    rw [Finset.erase_eq_of_notMem hbp]

/-- The embedding-dimension formula with `e+1-δ`, as printed. -/
theorem duplication_self_embeddingDim {S : NS} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) :
    (duplication S (selfIdeal S) b hb hodd).embeddingDim =
      S.embeddingDim + 1 - primitiveDelta S b := by
  -- The addition form makes this natural subtraction exact.
  have h := duplication_self_embeddingDim_add_delta hb hodd
  omega

/-- **Paper 17, `thm:dupES`: primitive generators, embedding dimension, and
Wilf-number formula in the case `E=S`.** -/
theorem dupES {S : NS} {b : ℕ} (hb : b ∈ S) (hodd : Odd b) :
    (duplication S (selfIdeal S) b hb hodd).primitives =
      insert b ((S.primitives.erase b).image (fun p => 2 * p)) ∧
    (duplication S (selfIdeal S) b hb hodd).embeddingDim =
      S.embeddingDim + 1 - primitiveDelta S b ∧
    (duplication S (selfIdeal S) b hb hodd).W =
      2 * S.W + 2 * (1 - (primitiveDelta S b : ℤ)) * (S.L.card : ℤ) +
      ((S.embeddingDim : ℤ) - 1 - (primitiveDelta S b : ℤ)) * ((b / 2 : ℕ) : ℤ) := by
  -- The first two components were proved above.
  refine ⟨duplication_self_primitives hb hodd, duplication_self_embeddingDim hb hodd, ?_⟩
  -- Cast the addition form of the embedding-dimension formula.
  have he := duplication_self_embeddingDim_add_delta hb hodd
  have heZ : ((duplication S (selfIdeal S) b hb hodd).embeddingDim : ℤ) +
      (primitiveDelta S b : ℤ) = (S.embeddingDim : ℤ) + 1 := by exact_mod_cast he
  -- The self-ideal values simplify the general conductor and length formulas.
  have hc := duplication_conductor (E := selfIdeal S) hb hodd
  rw [selfIdeal_conductor] at hc
  have hL := duplication_L_card_add_d (E := selfIdeal S) hb hodd
  rw [selfIdeal_d, selfIdeal_h] at hL
  have hcZ : ((duplication S (selfIdeal S) b hb hodd).conductor : ℤ) =
      2 * (S.conductor : ℤ) + 2 * ((b / 2 : ℕ) : ℤ) := by exact_mod_cast hc
  have hLZ : ((duplication S (selfIdeal S) b hb hodd).L.card : ℤ) =
      2 * (S.L.card : ℤ) + ((b / 2 : ℕ) : ℤ) := by
    have hL' : (duplication S (selfIdeal S) b hb hodd).L.card =
        2 * S.L.card + b / 2 := by omega
    exact_mod_cast hL'
  -- Substitution and ring expansion complete the formula.
  unfold NS.W
  rw [hcZ, hLZ]
  have heZ' : ((duplication S (selfIdeal S) b hb hodd).embeddingDim : ℤ) =
      (S.embeddingDim : ℤ) + 1 - (primitiveDelta S b : ℤ) := by linarith
  rw [heZ']
  ring

/-- The multiplicity is always a primitive generator. -/
lemma mult_isPrimitive (S : NS) : S.IsPrimitive S.mult := by
  -- Membership and positivity are basic multiplicity lemmas.
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  -- Two positive semigroup summands would each be at least the multiplicity.
  intro y z hy hz hypos hzpos heq
  have hym := S.mult_le hy hypos
  have hzm := S.mult_le hz hzpos
  omega

/-- Every numerical semigroup has positive embedding dimension. -/
lemma embeddingDim_pos (S : NS) : 0 < S.embeddingDim := by
  -- The multiplicity supplies one element of the primitive finset.
  apply Finset.card_pos.mpr
  exact ⟨S.mult, S.mem_primitives.mpr (mult_isPrimitive S)⟩

/-- The principal ideal `x+S`, with a proof that `x∈S`. -/
def principalIdeal (S : NS) (x : ℕ) (hx : x ∈ S) : Ideal S where
  -- An element has the form `x+s` with `s∈S`.
  carrier := {n | ∃ s : ℕ, s ∈ S ∧ n = x + s}
  -- The summand zero witnesses membership of `x`.
  nonempty := ⟨x, 0, S.zero_mem, rfl⟩
  -- Closure in `S` gives the required inclusion.
  subset := by
    rintro n ⟨s, hs, rfl⟩
    exact S.add_mem hx hs
  -- Reassociate a sum to prove absorption.
  add_mem := by
    rintro s e hs ⟨t, ht, rfl⟩
    exact ⟨s + t, S.add_mem hs ht, by ring⟩

/-- Membership in a principal ideal is the displayed shifted-sum form. -/
lemma mem_principalIdeal {S : NS} {x : ℕ} {hx : x ∈ S} {n : ℕ} :
    n ∈ principalIdeal S x hx ↔ ∃ s : ℕ, s ∈ S ∧ n = x + s := by
  -- This is the carrier definition.
  rfl

/-- A positive principal ideal is proper. -/
lemma principalIdeal_proper {S : NS} {x : ℕ} (hx : x ∈ S) (hxpos : 0 < x) :
    (principalIdeal S x hx).Proper := by
  -- Equality with `S` would put zero in `x+S`.
  intro heq
  have h0 : 0 ∈ principalIdeal S x hx := by
    change 0 ∈ (principalIdeal S x hx).carrier
    rw [heq]
    exact S.zero_mem
  obtain ⟨s, hs, hform⟩ := mem_principalIdeal.mp h0
  omega

/-- The conductor of `x+S` is `x+c(S)`. -/
lemma principalIdeal_conductor {S : NS} {x : ℕ} (hx : x ∈ S) :
    (principalIdeal S x hx).conductor = x + S.conductor := by
  -- Use the tail and preceding-gap characterization.
  apply Ideal.conductor_eq
  · intro n hn
    -- Subtract `x` to reach the ambient conductor.
    exact mem_principalIdeal.mpr ⟨n - x, S.mem_of_conductor_le (by omega), by omega⟩
  · right
    intro hmem
    -- The preceding element would force the Frobenius number into `S`.
    obtain ⟨s, hs, hform⟩ := mem_principalIdeal.mp hmem
    have hc := S.conductor_pos
    have hsEq : s = S.frob := by
      unfold NS.conductor at hform
      omega
    exact S.frob_not_mem (by simpa [hsEq] using hs)

/-- Exact gap decomposition of a principal ideal. -/
lemma principalIdeal_gaps {S : NS} {x : ℕ} (hx : x ∈ S) :
    (principalIdeal S x hx).gapsFinset =
      Finset.range x ∪ S.gapsFinset.image (fun s => x + s) := by
  -- Compare gaps below `x` with translated ambient gaps.
  ext n
  rw [Ideal.mem_gapsFinset]
  constructor
  · intro hn
    by_cases hnx : n < x
    · apply Finset.mem_union_left
      exact Finset.mem_range.mpr hnx
    · apply Finset.mem_union_right
      have hgap : n - x ∉ S := by
        intro hs
        exact hn (mem_principalIdeal.mpr ⟨n - x, hs, by omega⟩)
      exact Finset.mem_image.mpr ⟨n - x, S.mem_gapsFinset.mpr hgap, by omega⟩
  · intro hn
    rcases Finset.mem_union.mp hn with hn | hn
    -- Every number below `x` is absent from `x+S`.
    · have hnx := Finset.mem_range.mp hn
      intro hmem
      obtain ⟨s, hs, hform⟩ := mem_principalIdeal.mp hmem
      omega
    -- A translated ambient gap cannot have a second representation.
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
      intro hmem
      obtain ⟨t, ht, heq⟩ := mem_principalIdeal.mp hmem
      have hst : s = t := by omega
      exact S.mem_gapsFinset.mp hs (by simpa [hst] using ht)

/-- The genus of `x+S` is `x+g(S)`. -/
lemma principalIdeal_genus {S : NS} {x : ℕ} (hx : x ∈ S) :
    (principalIdeal S x hx).genus = x + S.genus := by
  -- The initial interval and the translated gap image are disjoint.
  have hdis : Disjoint (Finset.range x) (S.gapsFinset.image (fun s => x + s)) := by
    rw [Finset.disjoint_left]
    intro n hnRange hnImage
    have hnx := Finset.mem_range.mp hnRange
    obtain ⟨s, hs, hform⟩ := Finset.mem_image.mp hnImage
    omega
  -- Take cardinalities in the gap decomposition.
  unfold Ideal.genus
  rw [principalIdeal_gaps hx, Finset.card_union_of_disjoint hdis]
  rw [Finset.card_image_of_injective _ (fun a b hab => by omega)]
  rw [Finset.card_range]
  rfl

/-- For a principal ideal, the difference cardinality `d` is exactly `x`. -/
lemma principalIdeal_d {S : NS} {x : ℕ} (hx : x ∈ S) :
    (principalIdeal S x hx).d = x := by
  -- Compare the general and principal genus formulas.
  have hg := (principalIdeal S x hx).genus_eq_add_d
  rw [principalIdeal_genus hx] at hg
  omega

/-- For a principal ideal, the conductor increment `h` is exactly `x`. -/
lemma principalIdeal_h {S : NS} {x : ℕ} (hx : x ∈ S) :
    (principalIdeal S x hx).h = x := by
  -- Subtract conductors in `c(E)=x+c(S)`.
  unfold Ideal.h
  rw [principalIdeal_conductor hx]
  omega

/-- The unique minimal generator of `x+S` is `x`. -/
lemma principalIdeal_generators {S : NS} {x : ℕ} (hx : x ∈ S) :
    (principalIdeal S x hx).generators = {x} := by
  -- Prove both directions of generator membership.
  ext n
  rw [Ideal.mem_generators, Finset.mem_singleton]
  constructor
  · intro hn
    obtain ⟨s, hs, hform⟩ := mem_principalIdeal.mp hn.1
    -- Any positive shift would decompose the alleged generator.
    have hs0 : s = 0 := by
      by_contra hs0
      apply hn.2 x s (mem_principalIdeal.mpr ⟨0, S.zero_mem, by simp⟩) hs (by omega)
      omega
    omega
  · intro hnx
    subst n
    -- The element `x` belongs to its principal ideal.
    refine ⟨mem_principalIdeal.mpr ⟨0, S.zero_mem, rfl⟩, ?_⟩
    -- A positive summand would make `e+s` strictly larger than `x`.
    intro e s he hs hspos
    obtain ⟨t, ht, heform⟩ := mem_principalIdeal.mp he
    omega

/-- A principal ideal has `γ=1`. -/
lemma principalIdeal_gamma {S : NS} {x : ℕ} (hx : x ∈ S) :
    (principalIdeal S x hx).gamma = 1 := by
  -- The singleton generator finset has cardinality one.
  unfold Ideal.gamma
  rw [principalIdeal_generators hx, Finset.card_singleton]

/-- If every primitive is left of the conductor, `Pleft` is all primitives. -/
lemma Pleft_eq_primitives_of_forall_lt {T : NS}
    (h : ∀ p ∈ T.primitives, p < T.conductor) : T.Pleft = T.primitives := by
  -- Extensionality reduces to the defining filter condition.
  ext p
  rw [T.mem_Pleft]
  exact ⟨fun hp => hp.1, fun hp => ⟨hp, h p hp⟩⟩

/-- Under the same condition, `W0=W` via the project's decomposition theorem. -/
lemma W0_eq_W_of_forall_primitive_lt {T : NS}
    (h : ∀ p ∈ T.primitives, p < T.conductor) : T.W0 = T.W := by
  -- First force the top-level primitive count to vanish.
  have hP := Pleft_eq_primitives_of_forall_lt h
  have he := T.embeddingDim_eq_Pleft_add_pq
  rw [hP] at he
  have hpq : T.p T.q = 0 := by
    unfold NS.embeddingDim at he
    omega
  -- Substitute `p_q=0` into `W=p_q(|L|-q)+W0`.
  have hw := T.wilf_eq_pq_add_W0
  rw [hpq] at hw
  simpa using hw.symm

/-- **Paper 17, `thm:dupprincipal`.** -/
theorem dupprincipal {S : NS} {x b : ℕ} (hx : x ∈ S) (hxpos : 0 < x)
    (hb : b ∈ S) (hodd : Odd b) :
    (∀ p ∈ (duplication S (principalIdeal S x hx) b hb hodd).primitives,
      p < (duplication S (principalIdeal S x hx) b hb hodd).conductor) ∧
    (duplication S (principalIdeal S x hx) b hb hodd).Pleft.card =
      (duplication S (principalIdeal S x hx) b hb hodd).embeddingDim ∧
    (duplication S (principalIdeal S x hx) b hb hodd).embeddingDim = S.embeddingDim + 1 ∧
    (duplication S (principalIdeal S x hx) b hb hodd).W0 =
      (duplication S (principalIdeal S x hx) b hb hodd).W ∧
    (duplication S (principalIdeal S x hx) b hb hodd).W =
      2 * S.W + 2 * (S.L.card : ℤ) +
        ((S.embeddingDim : ℤ) - 1) * ((x : ℤ) + ((b / 2 : ℕ) : ℤ)) ∧
    2 * S.W < (duplication S (principalIdeal S x hx) b hb hodd).W := by
  -- Name the principal ideal and duplication.
  let E := principalIdeal S x hx
  let T := duplication S E b hb hodd
  have hproper : E.Proper := principalIdeal_proper hx hxpos
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  have hb1 := one_lt_of_mem_odd hb hodd
  have hmx := S.mult_le hx hxpos
  -- Compute the conductor in subtraction-free form.
  have hc : T.conductor = 2 * (x + S.conductor) + 2 * (b / 2) := by
    have hc0 := duplication_conductor (E := E) hb hodd
    have hcE : E.conductor = x + S.conductor := principalIdeal_conductor hx
    rw [hcE] at hc0
    exact hc0
  -- Prove that every primitive lies below this conductor.
  have hleft : ∀ p ∈ T.primitives, p < T.conductor := by
    intro p hp
    rw [duplication_primitives hb hodd hproper] at hp
    rcases Finset.mem_union.mp hp with hp | hp
    -- The only odd primitive is `2*x+b`.
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      have he' : e = x := by
        have : e ∈ ({x} : Finset ℕ) := by
          rw [← principalIdeal_generators hx]
          exact he
        exact Finset.mem_singleton.mp this
      subst e
      have hcpos := S.conductor_pos
      omega
    -- Even primitives are bounded by `2(c+m)` and `m≤x`.
    · obtain ⟨q, hq, hqform⟩ := Finset.mem_image.mp hp
      have hpbound := S.primitive_lt_conductor_add_mult (S.mem_primitives.mp hq)
      rw [← hqform]
      omega
  -- Package the primitive and `W0` consequences.
  refine ⟨hleft, ?_, ?_, W0_eq_W_of_forall_primitive_lt hleft, ?_, ?_⟩
  · rw [Pleft_eq_primitives_of_forall_lt hleft]
    rfl
  · have he := duplication_embeddingDim hb hodd hproper
    rw [principalIdeal_gamma hx] at he
    exact he
  -- Specialize the general Wilf formula to `γ=1`, `d=h=x`.
  · have hw := dupW hb hodd hproper
    rw [principalIdeal_gamma hx, principalIdeal_h hx, principalIdeal_d hx] at hw
    simp only [Nat.cast_one] at hw
    -- Only polynomial rearrangement remains.
    convert hw using 1 <;> ring
  -- The displayed formula exceeds `2W(S)` because `|L(S)|>0`.
  · have hLpos : 0 < S.L.card := by
      apply Finset.card_pos.mpr
      exact ⟨0, S.mem_L.mpr ⟨S.zero_mem, S.conductor_pos⟩⟩
    have hLposZ : 0 < (S.L.card : ℤ) := by exact_mod_cast hLpos
    have hformula : T.W = 2 * S.W + 2 * (S.L.card : ℤ) +
        ((S.embeddingDim : ℤ) - 1) * ((x : ℤ) + ((b / 2 : ℕ) : ℤ)) := by
      have hw := dupW hb hodd hproper
      rw [principalIdeal_gamma hx, principalIdeal_h hx, principalIdeal_d hx] at hw
      simp only [Nat.cast_one] at hw
      convert hw using 1 <;> ring
    have hepos := embeddingDim_pos S
    have heZ : 1 ≤ (S.embeddingDim : ℤ) := by exact_mod_cast hepos
    have hnon : 0 ≤ ((S.embeddingDim : ℤ) - 1) * ((x : ℤ) + ((b / 2 : ℕ) : ℤ)) := by
      positivity
    linarith

namespace Ideal

variable {S : NS}

/-- Every nonempty ideal has a minimal generator, namely its least element. -/
lemma exists_generator (E : Ideal S) : ∃ x : ℕ, E.IsGenerator x := by
  -- Choose the least natural number belonging to the ideal.
  let x := Nat.find E.nonempty
  have hx : x ∈ E := Nat.find_spec E.nonempty
  refine ⟨x, hx, ?_⟩
  -- In a decomposition `x=e+s`, positivity of `s` makes `e<x`.
  intro e s he hs hspos heq
  have hle : x ≤ e := Nat.find_min' E.nonempty he
  omega

/-- The number of minimal generators of a nonempty ideal is positive. -/
lemma gamma_pos (E : Ideal S) : 0 < E.gamma := by
  -- The least-element generator supplies a member of the finite generator set.
  obtain ⟨x, hx⟩ := E.exists_generator
  apply Finset.card_pos.mpr
  exact ⟨x, E.mem_generators.mpr hx⟩

end Ideal

/-- The arithmetic inequality used in the `γ≥e` preservation branch. -/
lemma duplication_nat_bound_of_gamma_le {S : NS} (E : Ideal S)
    (hgamma : S.embeddingDim ≤ E.gamma) :
    (S.embeddingDim + E.gamma) * E.d ≤
      2 * E.gamma * S.L.card + 2 * E.h * (S.embeddingDim + E.gamma - 1) := by
  -- Start from `d≤|L|+h` and multiply by `e+γ`.
  have hd := E.d_le_L_card_add_h
  have hmul := Nat.mul_le_mul_left (S.embeddingDim + E.gamma) hd
  have he := embeddingDim_pos S
  have hg := E.gamma_pos
  -- The linear coefficient bounds use `e≤γ` and `2≤e+γ`.
  have hcoef1 : S.embeddingDim + E.gamma ≤ 2 * E.gamma := by omega
  have hcoef2 : S.embeddingDim + E.gamma ≤ 2 * (S.embeddingDim + E.gamma - 1) := by
    omega
  have h1 := Nat.mul_le_mul_right S.L.card hcoef1
  have h2 := Nat.mul_le_mul_right E.h hcoef2
  -- Combine the two bounds after distributing multiplication.
  calc
    (S.embeddingDim + E.gamma) * E.d ≤
        (S.embeddingDim + E.gamma) * (S.L.card + E.h) := hmul
    _ = (S.embeddingDim + E.gamma) * S.L.card +
        (S.embeddingDim + E.gamma) * E.h := by ring
    _ ≤ 2 * E.gamma * S.L.card +
        (2 * (S.embeddingDim + E.gamma - 1)) * E.h := Nat.add_le_add h1 h2
    _ = 2 * E.gamma * S.L.card +
        2 * E.h * (S.embeddingDim + E.gamma - 1) := by ring

/-- The explicit inequality in `cor:duppreserve` implies `W(T)≥2W(S)`. -/
theorem dupW_ge_two_of_nat_bound {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) (hproper : E.Proper)
    (hbound : (S.embeddingDim + E.gamma) * E.d ≤
      2 * E.gamma * S.L.card + 2 * E.h * (S.embeddingDim + E.gamma - 1)) :
    2 * S.W ≤ (duplication S E b hb hodd).W := by
  -- Start with the exact duplication formula.
  have hw := dupW hb hodd hproper
  have he := embeddingDim_pos S
  have hg := E.gamma_pos
  have hsum : 2 ≤ S.embeddingDim + E.gamma := by omega
  -- Cast the natural subtraction in the arithmetic hypothesis exactly.
  have hs1 : (((S.embeddingDim + E.gamma - 1 : ℕ) : ℤ)) =
      (S.embeddingDim : ℤ) + (E.gamma : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hs2 : (((S.embeddingDim + E.gamma - 2 : ℕ) : ℤ)) =
      (S.embeddingDim : ℤ) + (E.gamma : ℤ) - 2 := by
    rw [Nat.cast_sub hsum, Nat.cast_add, Nat.cast_ofNat]
  have hboundZ0 : (((S.embeddingDim + E.gamma) * E.d : ℕ) : ℤ) ≤
      ((2 * E.gamma * S.L.card +
        2 * E.h * (S.embeddingDim + E.gamma - 1) : ℕ) : ℤ) := by
    exact_mod_cast hbound
  -- Normalize only casts of addition and multiplication, not division.
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hboundZ0
  rw [hs1] at hboundZ0
  -- The final summand is nonnegative because `e+γ≥2`.
  have hlast : 0 ≤ ((b / 2 : ℕ) : ℤ) *
      ((S.embeddingDim : ℤ) + (E.gamma : ℤ) - 2) := by
    apply mul_nonneg
    · positivity
    · have hs2' : (0 : ℤ) ≤ (((S.embeddingDim + E.gamma - 2 : ℕ) : ℤ)) := by
        positivity
      rw [hs2] at hs2'
      exact hs2'
  -- The exact formula and the two inequalities now give the claim linearly.
  linarith

/-- Preservation for a proper ideal under either printed alternative. -/
theorem dupPreserve_proper {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) (hproper : E.Proper)
    (hcase : S.embeddingDim ≤ E.gamma ∨
      (S.embeddingDim + E.gamma) * E.d ≤
        2 * E.gamma * S.L.card + 2 * E.h * (S.embeddingDim + E.gamma - 1)) :
    2 * S.W ≤ (duplication S E b hb hodd).W := by
  -- Turn the `γ≥e` alternative into the explicit numerical bound.
  apply dupW_ge_two_of_nat_bound hb hodd hproper
  rcases hcase with hgamma | hbound
  · exact duplication_nat_bound_of_gamma_le E hgamma
  · exact hbound

/-- Preservation in the improper case `E=S`. -/
theorem dupPreserve_self {S : NS} {b : ℕ} (hb : b ∈ S) (hodd : Odd b) :
    2 * S.W ≤ (duplication S (selfIdeal S) b hb hodd).W := by
  -- Use the exact self-duplication formula and split on `δ`.
  have hw := (dupES hb hodd).2.2
  have he2 := NumericalSemigroup.BoundedWilf.two_le_embeddingDim S
  have he2Z : (2 : ℤ) ≤ (S.embeddingDim : ℤ) := by exact_mod_cast he2
  have hLZ : (0 : ℤ) ≤ (S.L.card : ℤ) := by positivity
  have hbdiv : (0 : ℤ) ≤ (b : ℤ) / 2 := Int.ediv_nonneg (by positivity) (by norm_num)
  have hδ : primitiveDelta S b = 0 ∨ primitiveDelta S b = 1 := by
    unfold primitiveDelta
    by_cases h : b ∈ S.primitives
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  rcases hδ with hδ | hδ <;> rw [hδ] at hw <;> norm_num at hw
  -- For `δ=0`, both correction terms are nonnegative.
  · have hnon : 0 ≤ ((S.embeddingDim : ℤ) - 1) * ((b : ℤ) / 2) := by
      exact mul_nonneg (by linarith) hbdiv
    linarith
  -- For `δ=1`, use `e≥2`; the `|L|` coefficient vanishes.
  · have hnon : 0 ≤ ((S.embeddingDim : ℤ) - 2) * ((b : ℤ) / 2) := by
      exact mul_nonneg (by linarith) hbdiv
    linarith

/-- **Paper 17, `cor:duppreserve`.**  The conjunction records principal,
self-ideal, and proper-ideal duplications separately. -/
theorem dupPreserve {S : NS} (hW : 0 ≤ S.W) :
    (∀ x : ℕ, ∀ hx : x ∈ S, 0 < x → ∀ b : ℕ, ∀ hb : b ∈ S, ∀ hodd : Odd b,
      0 ≤ (duplication S (principalIdeal S x hx) b hb hodd).W) ∧
    (∀ b : ℕ, ∀ hb : b ∈ S, ∀ hodd : Odd b,
      2 * S.W ≤ (duplication S (selfIdeal S) b hb hodd).W ∧
      0 ≤ (duplication S (selfIdeal S) b hb hodd).W) ∧
    (∀ E : Ideal S, ∀ b : ℕ, ∀ hb : b ∈ S, ∀ hodd : Odd b, E.Proper →
      (S.embeddingDim ≤ E.gamma ∨
        (S.embeddingDim + E.gamma) * E.d ≤
          2 * E.gamma * S.L.card + 2 * E.h * (S.embeddingDim + E.gamma - 1)) →
      2 * S.W ≤ (duplication S E b hb hodd).W ∧
      0 ≤ (duplication S E b hb hodd).W) := by
  -- Principal preservation follows from strict improvement over `2W(S)`.
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hxpos b hb hodd
    have h := (dupprincipal hx hxpos hb hodd).2.2.2.2.2
    linarith
  -- The self case has `W(T)≥2W(S)≥0`.
  · intro b hb hodd
    have h := dupPreserve_self hb hodd
    exact ⟨h, by linarith⟩
  -- The proper case likewise combines the alternative bound with `W(S)≥0`.
  · intro E b hb hodd hproper hcase
    have h := dupPreserve_proper hb hodd hproper hcase
    exact ⟨h, by linarith⟩

namespace Ideal

variable {S : NS}

/-- Every residue class modulo `m(S)` meets an ideal. -/
lemma exists_mem_mod (E : Ideal S) (r : ℕ) (hr : r < S.mult) :
    ∃ x : ℕ, x ∈ E ∧ x % S.mult = r := by
  -- Take a sufficiently high multiple of `m` and add the residue.
  refine ⟨E.conductor * S.mult + r, E.mem_of_conductor_le ?_, ?_⟩
  · have hm : 1 ≤ S.mult := S.mult_pos
    have hmul : E.conductor ≤ E.conductor * S.mult := by
      simpa using Nat.mul_le_mul_left E.conductor hm
    omega
  · rw [Nat.mul_comm E.conductor S.mult, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hr

/-- The least ideal element in a residue class modulo `m(S)`. -/
noncomputable def aperyRep (E : Ideal S) (r : Fin S.mult) : ℕ :=
  Nat.find (E.exists_mem_mod r.1 r.2)

/-- The ideal Apéry representative has the required membership and residue. -/
lemma aperyRep_spec (E : Ideal S) (r : Fin S.mult) :
    E.aperyRep r ∈ E ∧ E.aperyRep r % S.mult = r.1 := by
  -- This is the specification of `Nat.find`.
  exact Nat.find_spec (E.exists_mem_mod r.1 r.2)

/-- The residue formula for an ideal Apéry representative. -/
lemma aperyRep_mod (E : Ideal S) (r : Fin S.mult) : E.aperyRep r % S.mult = r.1 :=
  (E.aperyRep_spec r).2

/-- The ideal representative is minimal in its residue class. -/
lemma aperyRep_le (E : Ideal S) (r : Fin S.mult) {x : ℕ}
    (hx : x ∈ E) (hmod : x % S.mult = r.1) : E.aperyRep r ≤ x := by
  -- Apply minimality of `Nat.find` to this competitor.
  exact Nat.find_min' (E.exists_mem_mod r.1 r.2) ⟨hx, hmod⟩

/-- The ideal Apéry predicate: subtracting `m` leaves the ideal, unless `x<m`. -/
def IsApery (E : Ideal S) (x : ℕ) : Prop :=
  x ∈ E ∧ (x < S.mult ∨ x - S.mult ∉ E)

/-- The least residue representative satisfies the ideal Apéry predicate. -/
lemma aperyRep_apery (E : Ideal S) (r : Fin S.mult) : E.IsApery (E.aperyRep r) := by
  -- Membership is already known; only the subtraction condition remains.
  refine ⟨(E.aperyRep_spec r).1, ?_⟩
  by_cases hlt : E.aperyRep r < S.mult
  · exact Or.inl hlt
  · apply Or.inr
    intro hsub
    -- The subtraction has the same residue and is a strictly smaller competitor.
    have hm : S.mult ≤ E.aperyRep r := Nat.le_of_not_gt hlt
    have hmod : (E.aperyRep r - S.mult) % S.mult = r.1 := by
      have h := Nat.mod_eq_sub_mod hm
      rw [← h, E.aperyRep_mod]
    have hle := E.aperyRep_le r hsub hmod
    have hpos : 0 < E.aperyRep r := lt_of_lt_of_le S.mult_pos hm
    have hlt' : E.aperyRep r - S.mult < E.aperyRep r := Nat.sub_lt hpos S.mult_pos
    omega

end Ideal

/-- An Apéry element with residue `R` is the representative indexed by `R`. -/
lemma aperyRep_eq_of_isApery_mod {T : NS} {x : ℕ} (hx : T.IsApery x)
    (R : Fin T.mult) (hmod : x % T.mult = R.1) : T.aperyRep R = x := by
  -- Use uniqueness of the representative in the residue class of `x`.
  have heq := T.eq_aperyRep_of_mem_apery (T.mem_apery.mpr hx)
  calc
    T.aperyRep R = T.aperyRep ⟨x % T.mult, Nat.mod_lt x T.mult_pos⟩ := by
      congr 1
      apply Fin.ext
      exact hmod.symm
    _ = x := heq.symm

/-- **Even classes in `thm:dupapery`.** -/
theorem dup_apery_even {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) (hproper : E.Proper) (r : Fin S.mult) :
    let T := duplication S E b hb hodd
    let hmult : T.mult = 2 * S.mult := duplication_mult hb hodd hproper
    T.aperyRep (Fin.cast hmult.symm ⟨2 * r.1, by omega⟩) = 2 * S.aperyRep r := by
  -- Introduce the local duplication and multiplicity equality.
  intro T hmult
  let R : Fin T.mult := Fin.cast hmult.symm ⟨2 * r.1, by omega⟩
  change T.aperyRep R = 2 * S.aperyRep r
  -- Verify that the doubled representative belongs to the duplication.
  have hr := S.aperyRep_apery r
  have hmem : 2 * S.aperyRep r ∈ T :=
    mem_duplication_iff.mpr (Or.inl ⟨S.aperyRep r, hr.1, rfl⟩)
  -- Verify the Apéry subtraction condition after rewriting `m(T)=2m(S)`.
  have hap : T.IsApery (2 * S.aperyRep r) := by
    refine ⟨hmem, ?_⟩
    rw [hmult]
    by_cases hlt : 2 * S.aperyRep r < 2 * S.mult
    · exact Or.inl hlt
    · apply Or.inr
      intro hsub
      have heven : Even (2 * S.aperyRep r - 2 * S.mult) :=
        ⟨S.aperyRep r - S.mult, by omega⟩
      have hm := (even_mem_duplication_iff heven).mp hsub
      have hdiv : (2 * S.aperyRep r - 2 * S.mult) / 2 =
          S.aperyRep r - S.mult := by omega
      have hnot : S.aperyRep r - S.mult ∉ S := by
        rcases hr.2 with hsmall | hnot
        · omega
        · exact hnot
      exact hnot (by simpa [hdiv] using hm)
  -- The residue follows from `Nat.mul_mod_mul_left`.
  apply aperyRep_eq_of_isApery_mod hap R
  change (2 * S.aperyRep r) % T.mult = 2 * r.1
  rw [hmult, Nat.mul_mod_mul_left, S.aperyRep_mod]

/-- **Odd classes in `thm:dupapery`.**  The residue is parametrized by the
source class `s`, with `r=(s+b/2) mod m`; this is equivalent to the paper's
`s=(2r+1-b)/2` for odd `b`. -/
theorem dup_apery_odd {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) (hproper : E.Proper) (s : Fin S.mult) :
    let T := duplication S E b hb hodd
    let hmult : T.mult = 2 * S.mult := duplication_mult hb hodd hproper
    T.aperyRep (Fin.cast hmult.symm
      ⟨2 * ((s.1 + b / 2) % S.mult) + 1, by
        have h := Nat.mod_lt (s.1 + b / 2) S.mult_pos
        omega⟩) = 2 * E.aperyRep s + b := by
  -- Introduce the duplication, residue index, and odd arithmetic formula.
  intro T hmult
  let R : Fin T.mult := Fin.cast hmult.symm
    ⟨2 * ((s.1 + b / 2) % S.mult) + 1, by
      have h := Nat.mod_lt (s.1 + b / 2) S.mult_pos
      omega⟩
  change T.aperyRep R = 2 * E.aperyRep s + b
  have hbform := Nat.two_mul_div_two_add_one_of_odd hodd
  have hs := E.aperyRep_apery s
  have hmY := E.mult_le hproper hs.1
  -- The shifted doubled ideal representative belongs to the duplication.
  have hmem : 2 * E.aperyRep s + b ∈ T :=
    mem_duplication_iff.mpr (Or.inr ⟨E.aperyRep s, hs.1, rfl⟩)
  -- Prove its Apéry subtraction condition.
  have hap : T.IsApery (2 * E.aperyRep s + b) := by
    refine ⟨hmem, ?_⟩
    rw [hmult]
    by_cases hlt : 2 * E.aperyRep s + b < 2 * S.mult
    · exact Or.inl hlt
    · apply Or.inr
      intro hsub
      have hoddsub : Odd (2 * E.aperyRep s + b - 2 * S.mult) :=
        ⟨E.aperyRep s - S.mult + b / 2, by omega⟩
      have hm := (odd_mem_duplication_iff hoddsub).mp hsub
      have hdiv : ((2 * E.aperyRep s + b - 2 * S.mult) - b) / 2 =
          E.aperyRep s - S.mult := by omega
      have hnot : E.aperyRep s - S.mult ∉ E := by
        rcases hs.2 with hsmall | hnot
        · omega
        · exact hnot
      exact hnot (by simpa [hdiv] using hm.2)
  -- Compute the residue by adding `b/2` to the source residue.
  apply aperyRep_eq_of_isApery_mod hap R
  change (2 * E.aperyRep s + b) % T.mult =
    2 * ((s.1 + b / 2) % S.mult) + 1
  rw [hmult]
  have hmodEq : E.aperyRep s ≡ s.1 [MOD S.mult] := by
    show E.aperyRep s % S.mult = s.1 % S.mult
    rw [E.aperyRep_mod, Nat.mod_eq_of_lt s.2]
  have hYa : (E.aperyRep s + b / 2) % S.mult = (s.1 + b / 2) % S.mult :=
    Nat.ModEq.add_right (b / 2) hmodEq
  have hdiv := Nat.div_add_mod (E.aperyRep s + b / 2) S.mult
  let q := (E.aperyRep s + b / 2) / S.mult
  let r := (s.1 + b / 2) % S.mult
  have hdecomp : 2 * E.aperyRep s + b = 2 * S.mult * q + (2 * r + 1) := by
    dsimp [q, r]
    nlinarith
  -- A multiple of the modulus does not affect the residue.
  rw [hdecomp, Nat.mul_add_mod]
  apply Nat.mod_eq_of_lt
  dsimp [r]
  have h := Nat.mod_lt (s.1 + b / 2) S.mult_pos
  omega

/-- **Paper 17, `thm:dupapery`.**  This packages doubled multiplicity and both
Apéry-representative formulas. -/
theorem dupapery {S : NS} {E : Ideal S} {b : ℕ}
    (hb : b ∈ S) (hodd : Odd b) (hproper : E.Proper) :
    (duplication S E b hb hodd).mult = 2 * S.mult ∧
    (∀ r : Fin S.mult,
      let T := duplication S E b hb hodd
      let hmult : T.mult = 2 * S.mult := duplication_mult hb hodd hproper
      T.aperyRep (Fin.cast hmult.symm ⟨2 * r.1, by omega⟩) = 2 * S.aperyRep r) ∧
    (∀ s : Fin S.mult,
      let T := duplication S E b hb hodd
      let hmult : T.mult = 2 * S.mult := duplication_mult hb hodd hproper
      T.aperyRep (Fin.cast hmult.symm
        ⟨2 * ((s.1 + b / 2) % S.mult) + 1, by
          have h := Nat.mod_lt (s.1 + b / 2) S.mult_pos
          omega⟩) = 2 * E.aperyRep s + b) := by
  -- All three components are the structural theorems just proved.
  exact ⟨duplication_mult hb hodd hproper,
    dup_apery_even hb hodd hproper,
    dup_apery_odd hb hodd hproper⟩

/-- The block carrier of `S_k`: zero and `[2ki,2ki+2i]` for every `i≥1`. -/
def tkCarrier (k : ℕ) : Set ℕ :=
  {n | n = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ 2 * k * i ≤ n ∧ n ≤ 2 * k * i + 2 * i}

/-- Membership in the block carrier is available as a logical iff. -/
lemma mem_tkCarrier_iff {k n : ℕ} : n ∈ tkCarrier k ↔
    n = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ 2 * k * i ≤ n ∧ n ≤ 2 * k * i + 2 * i := by
  -- This is the defining predicate.
  rfl

/-- The block carrier is closed under addition when `k≥2`. -/
lemma tkCarrier_add_mem {k x y : ℕ} (hx : x ∈ tkCarrier k) (hy : y ∈ tkCarrier k) :
    x + y ∈ tkCarrier k := by
  -- Zero summands are immediate.
  rcases hx with rfl | ⟨i, hi, hixl, hixu⟩
  · simpa using hy
  rcases hy with rfl | ⟨j, hj, hjyl, hjyu⟩
  · exact mem_tkCarrier_iff.mpr (Or.inr ⟨i, hi, hixl, hixu⟩)
  -- Two nonzero blocks add into the block indexed by `i+j`.
  apply Or.inr
  exact ⟨i + j, by omega, by nlinarith, by nlinarith⟩

/-- Every `n≥2k²` lies in the block carrier, provided `k≥2`. -/
lemma tk_mem_of_conductor_le {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 2 * k * k ≤ n) :
    n ∈ tkCarrier k := by
  -- Strong induction shifts large `n` down by `2k`.
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hsmall : n < 2 * k * k + 2 * k
      -- The initial tail interval is precisely block `k`.
      · exact Or.inr ⟨k, by omega, by nlinarith, by nlinarith⟩
      -- Beyond it, apply the induction hypothesis to `n-2k`.
      · have hk1 : 1 ≤ k := by omega
        have hkk : k ≤ k * k := by
          simpa using Nat.mul_le_mul_left k hk1
        have hkN : 2 * k ≤ n := by nlinarith
        have hnsub : n - 2 * k + 2 * k = n := Nat.sub_add_cancel hkN
        have hprev : 2 * k * k ≤ n - 2 * k := by omega
        have hlt : n - 2 * k < n := by omega
        have hrec := ih (n - 2 * k) hlt hprev
        rcases hrec with hzero | ⟨i, hi, hlower, hupper⟩
        · exfalso
          nlinarith
        -- Adding `2k` moves block `i` into block `i+1`.
        · exact Or.inr ⟨i + 1, by omega, by nlinarith, by nlinarith⟩

/-- The explicit block numerical semigroup `S_k`. -/
noncomputable def tkNS (k : ℕ) (hk : 2 ≤ k) : NS where
  -- Use the block carrier.
  carrier := tkCarrier k
  -- Zero is the first alternative.
  zero_mem := Or.inl rfl
  -- Interval addition proves closure.
  add_mem := tkCarrier_add_mem
  finite_compl := by
    -- The eventual-tail lemma confines all gaps to a finite initial interval.
    apply Set.Finite.subset (Set.finite_Iio (2 * k * k))
    intro n hn
    exact Nat.lt_of_not_ge (fun hge => hn (tk_mem_of_conductor_le hk hge))
  exists_gap := by
    -- The number one belongs to no block when `k≥2`.
    refine ⟨1, ?_⟩
    intro h
    rcases h with hzero | ⟨i, hi, hlower, hupper⟩ <;> nlinarith

/-- Membership in `S_k` is membership in its defining block carrier. -/
lemma mem_tkNS_iff {k : ℕ} {hk : 2 ≤ k} {n : ℕ} : n ∈ tkNS k hk ↔
    n = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ 2 * k * i ≤ n ∧ n ≤ 2 * k * i + 2 * i := by
  -- The numerical-semigroup constructor does not change the carrier.
  rfl

/-- The three proposed generators belong to the first block. -/
lemma tk_two_k_mem {k : ℕ} (hk : 2 ≤ k) : 2 * k ∈ tkNS k hk := by
  -- Use block one and its left endpoint.
  exact mem_tkNS_iff.mpr (Or.inr ⟨1, by omega, by nlinarith, by nlinarith⟩)

/-- The middle generator `2k+1` belongs to `S_k`. -/
lemma tk_two_k_add_one_mem {k : ℕ} (hk : 2 ≤ k) : 2 * k + 1 ∈ tkNS k hk := by
  -- Use block one and its interior.
  exact mem_tkNS_iff.mpr (Or.inr ⟨1, by omega, by nlinarith, by nlinarith⟩)

/-- The right generator `2k+2` belongs to `S_k`. -/
lemma tk_two_k_add_two_mem {k : ℕ} (hk : 2 ≤ k) : 2 * k + 2 ∈ tkNS k hk := by
  -- Use block one and its right endpoint.
  exact mem_tkNS_iff.mpr (Or.inr ⟨1, by omega, by nlinarith, by nlinarith⟩)

/-- The multiplicity of `S_k` is `2k`. -/
lemma tk_mult {k : ℕ} (hk : 2 ≤ k) : (tkNS k hk).mult = 2 * k := by
  -- The candidate belongs to the semigroup, giving one inequality.
  apply Nat.le_antisymm
  · exact (tkNS k hk).mult_le (tk_two_k_mem hk) (by nlinarith)
  -- Every positive block element is at least `2k`.
  · have hmem := (tkNS k hk).mult_mem
    have hpos := (tkNS k hk).mult_pos
    rcases mem_tkNS_iff.mp hmem with hzero | ⟨i, hi, hlower, hupper⟩
    · omega
    · have hmi := (tkNS k hk).mult_le hmem hpos
      nlinarith

/-- The conductor of `S_k` is `2k²`. -/
lemma tk_conductor {k : ℕ} (hk : 2 ≤ k) : (tkNS k hk).conductor = 2 * k * k := by
  -- Apply maximality/minimality through the Frobenius number.
  have htail : ∀ n : ℕ, 2 * k * k ≤ n → n ∈ tkNS k hk := by
    intro n hn
    exact tk_mem_of_conductor_le hk hn
  have hcpos : 1 ≤ 2 * k * k := by nlinarith
  have hcsub : 2 * k * k - 1 + 1 = 2 * k * k := Nat.sub_add_cancel hcpos
  have hprev : 2 * k * k - 1 ∉ tkNS k hk := by
    intro hmem
    rcases mem_tkNS_iff.mp hmem with hzero | ⟨i, hi, hlower, hupper⟩
    · nlinarith
    -- Blocks before `k` end too early; blocks from `k` start too late.
    · by_cases hik : i < k
      · have hile : i ≤ k - 1 := by omega
        have hmul := Nat.mul_le_mul_left (2 * (k + 1)) hile
        have hkpred : k - 1 + 1 = k := by omega
        nlinarith
      · have hki : k ≤ i := by omega
        have hmul := Nat.mul_le_mul_left (2 * k) hki
        nlinarith
  -- The tail gives `c≤2k²`.
  have hle : (tkNS k hk).conductor ≤ 2 * k * k := by
    by_contra h
    have hf : 2 * k * k ≤ (tkNS k hk).frob := by
      unfold NS.conductor at h
      omega
    exact (tkNS k hk).frob_not_mem (htail _ hf)
  -- The preceding gap gives the reverse inequality.
  have hge : 2 * k * k ≤ (tkNS k hk).conductor := by
    have hf := (tkNS k hk).le_frob hprev
    unfold NS.conductor
    omega
  exact Nat.le_antisymm hle hge

/-- The finite `i`-th block of `S_k`. -/
def tkBlockFinset (k i : ℕ) : Finset ℕ := Finset.Icc (2 * k * i) (2 * k * i + 2 * i)

/-- The finite left part of `S_k`: zero and blocks `1,...,k-1`. -/
def tkLeftFinset (k : ℕ) : Finset ℕ :=
  insert 0 ((Finset.range (k - 1)).biUnion (fun j => tkBlockFinset k (j + 1)))

/-- The displayed finite set is exactly `L(S_k)`. -/
lemma tk_L {k : ℕ} (hk : 2 ≤ k) : (tkNS k hk).L = tkLeftFinset k := by
  -- Rewrite the conductor after exposing its occurrence in `mem_L`.
  ext n
  rw [(tkNS k hk).mem_L, tk_conductor hk]
  constructor
  · rintro ⟨hnS, hnlt⟩
    rcases mem_tkNS_iff.mp hnS with rfl | ⟨i, hi, hlower, hupper⟩
    -- Zero is the inserted extra point.
    · apply Finset.mem_insert.mpr
      exact Or.inl rfl
    -- A block below the conductor must have index at most `k-1`.
    · have hik : i < k := by
        by_contra h
        have hki : k ≤ i := by omega
        have hmul := Nat.mul_le_mul_left (2 * k) hki
        nlinarith
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_biUnion.mpr
      exact ⟨j, Finset.mem_range.mpr (by omega),
        Finset.mem_Icc.mpr ⟨hlower, hupper⟩⟩
  · intro hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    -- Zero lies below every conductor.
    · exact ⟨(tkNS k hk).zero_mem, by nlinarith⟩
    -- Read one block interval from the biUnion.
    · obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hn
      have hj' := Finset.mem_range.mp hj
      have hn' := Finset.mem_Icc.mp hn
      have hjk : j + 1 < k := by omega
      constructor
      · exact mem_tkNS_iff.mpr (Or.inr ⟨j + 1, by omega, hn'.1, hn'.2⟩)
      -- The last allowed block still ends below `2k²`.
      · have hile : j + 1 ≤ k - 1 := by omega
        have hmul := Nat.mul_le_mul_left (2 * (k + 1)) hile
        have hkpred : k - 1 + 1 = k := by omega
        nlinarith

/-- Distinct blocks in `tkLeftFinset` are disjoint. -/
lemma tkLeft_blocks_disjoint (k : ℕ) :
    (↑(Finset.range (k - 1)) : Set ℕ).PairwiseDisjoint
      (fun j => tkBlockFinset k (j + 1)) := by
  -- Take two different indices in the range.
  intro i hi j hj hij
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  change Disjoint (tkBlockFinset k (i + 1)) (tkBlockFinset k (j + 1))
  rw [Finset.disjoint_left]
  intro n hni hnj
  have hni' := Finset.mem_Icc.mp hni
  have hnj' := Finset.mem_Icc.mp hnj
  -- In either index order, the earlier block ends before the later one starts.
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have hmul := Nat.mul_le_mul_left (2 * k) (show i + 2 ≤ j + 1 by omega)
    have hik : i + 1 < k := by omega
    nlinarith
  · have hmul := Nat.mul_le_mul_left (2 * k) (show j + 2 ≤ i + 1 by omega)
    have hjk : j + 1 < k := by omega
    nlinarith

/-- The cardinality of block `i` is `2i+1`. -/
lemma tkBlockFinset_card (k i : ℕ) : (tkBlockFinset k i).card = 2 * i + 1 := by
  -- Use `card_Icc` and cancel the common lower endpoint.
  unfold tkBlockFinset
  rw [Nat.card_Icc]
  omega

/-- The exact odd-number sum used to count `L(S_k)`. -/
lemma tk_sum_blocks (n : ℕ) :
    (∑ j ∈ Finset.range n, (2 * (j + 1) + 1)) + 1 = (n + 1) * (n + 1) := by
  -- Induction appends the next odd number `2n+3`.
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      nlinarith [ih]

/-- **The left part of `S_k` has `k²` elements.** -/
lemma tk_L_card {k : ℕ} (hk : 2 ≤ k) : (tkNS k hk).L.card = k * k := by
  -- Rewrite to the explicit disjoint finite blocks.
  rw [tk_L hk]
  unfold tkLeftFinset
  -- Zero is below every block and hence is not in their union.
  have hzero : 0 ∉ (Finset.range (k - 1)).biUnion
      (fun j => tkBlockFinset k (j + 1)) := by
    intro h
    obtain ⟨j, hj, h0⟩ := Finset.mem_biUnion.mp h
    have h0' := Finset.mem_Icc.mp h0
    nlinarith
  -- Compute the inserted point, the biUnion, and each interval cardinality.
  rw [Finset.card_insert_of_notMem hzero]
  rw [Finset.card_biUnion (tkLeft_blocks_disjoint k)]
  simp_rw [tkBlockFinset_card]
  -- Apply the odd-number sum with `n=k-1`.
  have hsum := tk_sum_blocks (k - 1)
  have hkpred : k - 1 + 1 = k := by omega
  rw [hkpred] at hsum
  exact hsum

/-- **The genus of `S_k` is `k²`.** -/
lemma tk_genus {k : ℕ} (hk : 2 ≤ k) : (tkNS k hk).genus = k * k := by
  -- Combine `|L|+g=c` with the two preceding computations.
  have h := NumericalSemigroup.BoundedWilf.L_card_add_genus_eq_conductor (tkNS k hk)
  rw [tk_L_card hk, tk_conductor hk] at h
  nlinarith

/-- Every element of a block of index at least two is decomposable in `S_k`. -/
lemma tk_decomposable_of_block {k x i : ℕ} (hk : 2 ≤ k) (hi : 2 ≤ i)
    (hlower : 2 * k * i ≤ x) (hupper : x ≤ 2 * k * i + 2 * i) :
    ∃ y z : ℕ, y ∈ tkNS k hk ∧ z ∈ tkNS k hk ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
  -- The predecessor block has index `i-1`.
  have hipred : i - 1 + 1 = i := by omega
  by_cases hlow : x + 2 ≤ 2 * k * i + 2 * i
  -- Below the top two points, subtract the first generator `2k`.
  · have hxk : 2 * k ≤ x := by nlinarith
    have hsub : x - 2 * k + 2 * k = x := Nat.sub_add_cancel hxk
    have hz : x - 2 * k ∈ tkNS k hk := by
      apply mem_tkNS_iff.mpr
      apply Or.inr
      exact ⟨i - 1, by omega, by nlinarith, by nlinarith⟩
    exact ⟨2 * k, x - 2 * k, tk_two_k_mem hk, hz, by nlinarith, by nlinarith, by omega⟩
  by_cases hpen : x + 1 = 2 * k * i + 2 * i
  -- At the penultimate point, subtract `2k+1` to reach the preceding top.
  · have hxk : 2 * k + 1 ≤ x := by nlinarith
    have hsub : x - (2 * k + 1) + (2 * k + 1) = x := Nat.sub_add_cancel hxk
    have hz : x - (2 * k + 1) ∈ tkNS k hk := by
      apply mem_tkNS_iff.mpr
      apply Or.inr
      exact ⟨i - 1, by omega, by nlinarith, by nlinarith⟩
    exact ⟨2 * k + 1, x - (2 * k + 1), tk_two_k_add_one_mem hk, hz,
      by nlinarith, by nlinarith, by omega⟩
  -- At the top point, subtract `2k+2`, again reaching the preceding top.
  · have htop : x = 2 * k * i + 2 * i := by omega
    have hxk : 2 * k + 2 ≤ x := by nlinarith
    have hsub : x - (2 * k + 2) + (2 * k + 2) = x := Nat.sub_add_cancel hxk
    have hz : x - (2 * k + 2) ∈ tkNS k hk := by
      apply mem_tkNS_iff.mpr
      apply Or.inr
      exact ⟨i - 1, by omega, by nlinarith, by nlinarith⟩
    exact ⟨2 * k + 2, x - (2 * k + 2), tk_two_k_add_two_mem hk, hz,
      by nlinarith, by nlinarith, by omega⟩

/-- Every first-block element is primitive in `S_k`. -/
lemma tk_isPrimitive_of_first_block {k x : ℕ} (hk : 2 ≤ k)
    (hx : x ∈ tkNS k hk) (hxpos : 0 < x) (hxupper : x ≤ 2 * k + 2) :
    (tkNS k hk).IsPrimitive x := by
  -- Membership and positivity are supplied by the first-block hypotheses.
  refine ⟨hx, hxpos, ?_⟩
  -- Two positive elements would each have size at least `m=2k`.
  intro y z hy hz hypos hzpos hxy
  have hym : 2 * k ≤ y := by
    rw [← tk_mult hk]
    exact (tkNS k hk).mult_le hy hypos
  have hzm : 2 * k ≤ z := by
    rw [← tk_mult hk]
    exact (tkNS k hk).mult_le hz hzpos
  nlinarith

/-- **The primitive set of `S_k` is `{2k,2k+1,2k+2}`.** -/
lemma tk_primitives {k : ℕ} (hk : 2 ≤ k) :
    (tkNS k hk).primitives = {2 * k, 2 * k + 1, 2 * k + 2} := by
  -- Compare primitive membership with the three-element finset.
  ext x
  rw [(tkNS k hk).mem_primitives]
  constructor
  · intro hx
    rcases mem_tkNS_iff.mp hx.1 with hzero | ⟨i, hi, hlower, hupper⟩
    · exfalso
      have := hx.2.1
      omega
    by_cases hi1 : i = 1
    -- The first block has exactly the three proposed points.
    · subst i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    -- Every later-block element has a forbidden decomposition.
    · have hi2 : 2 ≤ i := by omega
      obtain ⟨y, z, hy, hz, hypos, hzpos, hxy⟩ :=
        tk_decomposable_of_block hk hi2 hlower hupper
      exact False.elim (hx.2.2 y z hy hz hypos hzpos hxy)
  · intro hx
    -- Handle each of the three first-block points with the common lemma.
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact tk_isPrimitive_of_first_block hk (tk_two_k_mem hk) (by nlinarith) (by nlinarith)
    · exact tk_isPrimitive_of_first_block hk (tk_two_k_add_one_mem hk) (by nlinarith) (by nlinarith)
    · exact tk_isPrimitive_of_first_block hk (tk_two_k_add_two_mem hk) (by nlinarith) (by nlinarith)

/-- **The embedding dimension of `S_k` is three.** -/
lemma tk_embeddingDim {k : ℕ} (hk : 2 ≤ k) : (tkNS k hk).embeddingDim = 3 := by
  -- The three proposed generators are pairwise distinct for `k≥2`.
  have h01 : 2 * k ≠ 2 * k + 1 := by omega
  have h02 : 2 * k ≠ 2 * k + 2 := by omega
  have h12 : 2 * k + 1 ≠ 2 * k + 2 := by omega
  unfold NS.embeddingDim
  rw [tk_primitives hk]
  simp [h01, h02, h12]

/-- The union of two ideals of the same numerical semigroup. -/
def unionIdeal {S : NS} (E F : Ideal S) : Ideal S where
  -- The carrier is the set union.
  carrier := E.carrier ∪ F.carrier
  -- Use nonemptiness of the left ideal.
  nonempty := E.nonempty.imp (fun _ h => Or.inl h)
  -- Both inclusions land in `S`.
  subset := by
    intro n hn
    exact hn.elim (fun h => E.subset h) (fun h => F.subset h)
  -- Absorption follows by inspecting which summand ideal is used.
  add_mem := by
    intro s e hs he
    exact he.elim (fun h => Or.inl (E.add_mem hs h)) (fun h => Or.inr (F.add_mem hs h))

/-- The ideal `E_k=(2k+S_k)∪(2k+1+S_k)`. -/
noncomputable def tkIdeal (k : ℕ) (hk : 2 ≤ k) : Ideal (tkNS k hk) :=
  unionIdeal (principalIdeal (tkNS k hk) (2 * k) (tk_two_k_mem hk))
    (principalIdeal (tkNS k hk) (2 * k + 1) (tk_two_k_add_one_mem hk))

/-- Membership in `E_k` is one of the two shifted-sum representations. -/
lemma mem_tkIdeal_iff {k : ℕ} {hk : 2 ≤ k} {n : ℕ} : n ∈ tkIdeal k hk ↔
    (∃ s : ℕ, s ∈ tkNS k hk ∧ n = 2 * k + s) ∨
    (∃ s : ℕ, s ∈ tkNS k hk ∧ n = 2 * k + 1 + s) := by
  -- Unfold the union and the two principal ideals.
  constructor
  · intro hn
    exact hn
  · intro hn
    exact hn

/-- The ideal `E_k` is proper because it does not contain zero. -/
lemma tkIdeal_proper {k : ℕ} (hk : 2 ≤ k) : (tkIdeal k hk).Proper := by
  -- Equality with the ambient carrier would put zero in one shifted ideal.
  intro heq
  have h0 : 0 ∈ tkIdeal k hk := by
    change 0 ∈ (tkIdeal k hk).carrier
    rw [heq]
    exact (tkNS k hk).zero_mem
  rcases mem_tkIdeal_iff.mp h0 with ⟨s, hs, hform⟩ | ⟨s, hs, hform⟩ <;> nlinarith

/-- Subtracting `2k` from a block point below its top two gives an element of `S_k`. -/
lemma tk_sub_two_k_mem {k n i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i)
    (hlower : 2 * k * i ≤ n) (hlow : n + 2 ≤ 2 * k * i + 2 * i) :
    n - 2 * k ∈ tkNS k hk := by
  -- In block one, the only such point is `2k`, whose shift is zero.
  by_cases hi1 : i = 1
  · subst i
    have hn : n = 2 * k := by omega
    have hn0 : n - 2 * k = 0 := by omega
    rw [hn0]
    exact (tkNS k hk).zero_mem
  -- In later blocks, use the preceding block.
  · have hi2 : 2 ≤ i := by omega
    have hipred : i - 1 + 1 = i := by omega
    have hxk : 2 * k ≤ n := by nlinarith
    have hsub : n - 2 * k + 2 * k = n := Nat.sub_add_cancel hxk
    apply mem_tkNS_iff.mpr
    apply Or.inr
    exact ⟨i - 1, by omega, by nlinarith, by nlinarith⟩

/-- Subtracting `2k+1` from a penultimate block point gives an element of `S_k`. -/
lemma tk_sub_two_k_add_one_mem {k n i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i)
    (hlower : 2 * k * i ≤ n) (hpen : n + 1 = 2 * k * i + 2 * i) :
    n - (2 * k + 1) ∈ tkNS k hk := by
  -- Block one again gives the summand zero.
  by_cases hi1 : i = 1
  · subst i
    have hn : n = 2 * k + 1 := by omega
    have hn0 : n - (2 * k + 1) = 0 := by omega
    rw [hn0]
    exact (tkNS k hk).zero_mem
  -- Later penultimate points shift to the preceding block's top.
  · have hi2 : 2 ≤ i := by omega
    have hipred : i - 1 + 1 = i := by omega
    have hxk : 2 * k + 1 ≤ n := by nlinarith
    have hsub : n - (2 * k + 1) + (2 * k + 1) = n := Nat.sub_add_cancel hxk
    apply mem_tkNS_iff.mpr
    apply Or.inr
    exact ⟨i - 1, by omega, by nlinarith, by nlinarith⟩

/-- Every non-top point of a block belongs to `E_k`. -/
lemma tk_mem_ideal_of_not_top {k n i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i)
    (hlower : 2 * k * i ≤ n) (hupper : n ≤ 2 * k * i + 2 * i)
    (hnot : n ≠ 2 * k * i + 2 * i) : n ∈ tkIdeal k hk := by
  -- Below the top two, use the left principal ideal.
  by_cases hlow : n + 2 ≤ 2 * k * i + 2 * i
  · apply mem_tkIdeal_iff.mpr
    left
    exact ⟨n - 2 * k, tk_sub_two_k_mem hk hi hlower hlow, by
      have hle : 2 * k ≤ n := by nlinarith
      omega⟩
  -- Otherwise the non-top point is penultimate, so use the right ideal.
  · have hpen : n + 1 = 2 * k * i + 2 * i := by omega
    apply mem_tkIdeal_iff.mpr
    right
    exact ⟨n - (2 * k + 1), tk_sub_two_k_add_one_mem hk hi hlower hpen, by
      have hle : 2 * k + 1 ≤ n := by nlinarith
      omega⟩

/-- A shift of a block top by `2k` or `2k+1` is outside `S_k` when `i<k`. -/
lemma tk_top_shift_not_mem {k i t : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i) (hik : i < k)
    (htlo : 2 * k ≤ t) (hthi : t ≤ 2 * k + 1) :
    2 * k * i + 2 * i - t ∉ tkNS k hk := by
  -- The shifted point lies strictly between blocks `i-1` and `i`.
  have hipred : i - 1 + 1 = i := by omega
  have htople : t ≤ 2 * k * i + 2 * i := by nlinarith
  have hsub : 2 * k * i + 2 * i - t + t = 2 * k * i + 2 * i :=
    Nat.sub_add_cancel htople
  intro hmem
  rcases mem_tkNS_iff.mp hmem with hzero | ⟨j, hj, hlower, hupper⟩
  · nlinarith
  by_cases hji : j < i
  -- Earlier blocks end before this shifted point.
  · have hile : j ≤ i - 1 := by omega
    have hmul := Nat.mul_le_mul_left (2 * (k + 1)) hile
    nlinarith
  -- Later blocks start after this shifted point.
  · have hij : i ≤ j := by omega
    have hmul := Nat.mul_le_mul_left (2 * k) hij
    nlinarith

/-- Every integer from `2k²` onward belongs to `E_k`. -/
lemma tkIdeal_mem_of_conductor_le {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (hn : 2 * k * k ≤ n) : n ∈ tkIdeal k hk := by
  -- Write `n` in a block; zero cannot satisfy the tail inequality.
  have hnS := tk_mem_of_conductor_le hk hn
  rcases hnS with hzero | ⟨i, hi, hlower, hupper⟩
  · nlinarith
  -- Tail blocks have index at least `k`.
  have hki : k ≤ i := by
    by_contra h
    have hik : i < k := by omega
    have hile : i ≤ k - 1 := by omega
    have hmul := Nat.mul_le_mul_left (2 * (k + 1)) hile
    have hkpred : k - 1 + 1 = k := by omega
    nlinarith
  by_cases htop : n = 2 * k * i + 2 * i
  -- At a tail block top, subtract `2k` and remain in the same block.
  · apply mem_tkIdeal_iff.mpr
    left
    refine ⟨n - 2 * k, ?_, by omega⟩
    apply mem_tkNS_iff.mpr
    apply Or.inr
    have hsub : n - 2 * k + 2 * k = n := by
      apply Nat.sub_add_cancel
      nlinarith
    exact ⟨i, hi, by nlinarith, by nlinarith⟩
  -- Every non-top block point was handled uniformly above.
  · exact tk_mem_ideal_of_not_top hk hi hlower hupper htop

/-- **The conductor of `E_k` is also `2k²`.** -/
lemma tkIdeal_conductor {k : ℕ} (hk : 2 ≤ k) :
    (tkIdeal k hk).conductor = 2 * k * k := by
  -- Use the tail just proved and the preceding ambient gap.
  apply Ideal.conductor_eq
  · intro n hn
    exact tkIdeal_mem_of_conductor_le hk hn
  · right
    intro hmem
    have hmS := (tkIdeal k hk).subset hmem
    have hcpos : 1 ≤ 2 * k * k := by nlinarith
    have hcsub : 2 * k * k - 1 + 1 = 2 * k * k := Nat.sub_add_cancel hcpos
    have hgap : 2 * k * k - 1 ∉ tkNS k hk := by
      -- Rewrite the already-computed conductor to its predecessor gap.
      rw [← tk_conductor hk]
      simpa [NS.conductor] using (tkNS k hk).frob_not_mem
    exact hgap hmS

/-- The finite difference `S_k\E_k`: zero and the early block tops. -/
def tkDifferenceFinset (k : ℕ) : Finset ℕ :=
  insert 0 ((Finset.range (k - 1)).image (fun j => 2 * k * (j + 1) + 2 * (j + 1)))

/-- **The difference `S_k\E_k` is the displayed set of `k` points.** -/
lemma tkIdeal_difference {k : ℕ} (hk : 2 ≤ k) :
    (tkIdeal k hk).differenceFinset = tkDifferenceFinset k := by
  -- Compare membership with zero or an early block top.
  ext n
  rw [Ideal.mem_differenceFinset]
  constructor
  · rintro ⟨hnS, hnE⟩
    rcases mem_tkNS_iff.mp hnS with rfl | ⟨i, hi, hlower, hupper⟩
    · exact Finset.mem_insert.mpr (Or.inl rfl)
    -- A block at or beyond `k` lies in the ideal tail.
    have hik : i < k := by
      by_contra h
      have hki : k ≤ i := by omega
      have hmul := Nat.mul_le_mul_left (2 * k) hki
      have hnTail : 2 * k * k ≤ n := by nlinarith
      exact hnE (tkIdeal_mem_of_conductor_le hk hnTail)
    -- Every non-top point would likewise belong to the ideal.
    have htop : n = 2 * k * i + 2 * i := by
      by_contra hnot
      exact hnE (tk_mem_ideal_of_not_top hk hi hlower hupper hnot)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    apply Finset.mem_insert.mpr
    right
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), htop.symm⟩
  · intro hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    -- Zero is in `S_k` but not in either positive shift.
    · constructor
      · exact (tkNS k hk).zero_mem
      · intro h0
        rcases mem_tkIdeal_iff.mp h0 with ⟨s, hs, hform⟩ | ⟨s, hs, hform⟩ <;> nlinarith
    -- An early block top belongs to `S_k` but neither shifted representation is possible.
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      have hj' := Finset.mem_range.mp hj
      have hjk : j + 1 < k := by omega
      constructor
      · exact mem_tkNS_iff.mpr (Or.inr ⟨j + 1, by omega, by nlinarith, by nlinarith⟩)
      · intro hmem
        rcases mem_tkIdeal_iff.mp hmem with ⟨s, hs, hform⟩ | ⟨s, hs, hform⟩
        · have hsEq : s = 2 * k * (j + 1) + 2 * (j + 1) - 2 * k := by omega
          have hgap := tk_top_shift_not_mem hk (i := j + 1) (t := 2 * k)
            (by omega) hjk (by omega) (by omega)
          exact hgap (by simpa [hsEq] using hs)
        · have hsEq : s = 2 * k * (j + 1) + 2 * (j + 1) - (2 * k + 1) := by omega
          have hgap := tk_top_shift_not_mem hk (i := j + 1) (t := 2 * k + 1)
            (by omega) hjk (by omega) (by omega)
          exact hgap (by simpa [hsEq] using hs)

/-- **The difference cardinality for `E_k` is `d=k`.** -/
lemma tkIdeal_d {k : ℕ} (hk : 2 ≤ k) : (tkIdeal k hk).d = k := by
  -- Rewrite to zero plus the injectively indexed early tops.
  unfold Ideal.d
  rw [tkIdeal_difference hk]
  unfold tkDifferenceFinset
  have hzero : 0 ∉ (Finset.range (k - 1)).image
      (fun j => 2 * k * (j + 1) + 2 * (j + 1)) := by
    intro h
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
    nlinarith
  rw [Finset.card_insert_of_notMem hzero]
  -- The top formula is `2(k+1)(j+1)`, hence injective.
  have hinj : Function.Injective (fun j => 2 * k * (j + 1) + 2 * (j + 1)) := by
    intro a b hab
    have hfactor : (2 * (k + 1)) * (a + 1) = (2 * (k + 1)) * (b + 1) := by
      nlinarith
    have hc := Nat.mul_left_cancel (n := 2 * (k + 1)) (by nlinarith) hfactor
    omega
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  omega

/-- The conductor increment of `E_k` is zero. -/
lemma tkIdeal_h {k : ℕ} (hk : 2 ≤ k) : (tkIdeal k hk).h = 0 := by
  -- Both conductors equal `2k²`.
  unfold Ideal.h
  rw [tkIdeal_conductor hk, tk_conductor hk]
  exact Nat.sub_self _

/-- **The minimal generators of `E_k` are `{2k,2k+1}`.** -/
lemma tkIdeal_generators {k : ℕ} (hk : 2 ≤ k) :
    (tkIdeal k hk).generators = {2 * k, 2 * k + 1} := by
  -- Use the general indecomposability characterization.
  ext n
  rw [Ideal.mem_generators]
  constructor
  · intro hn
    rcases mem_tkIdeal_iff.mp hn.1 with ⟨s, hs, hform⟩ | ⟨s, hs, hform⟩
    -- A positive shift would decompose the generator.
    · have hs0 : s = 0 := by
        by_contra hs0
        apply hn.2 (2 * k) s
          (mem_tkIdeal_iff.mpr (Or.inl ⟨0, (tkNS k hk).zero_mem, by simp⟩))
          hs (by omega)
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · have hs0 : s = 0 := by
        by_contra hs0
        apply hn.2 (2 * k + 1) s
          (mem_tkIdeal_iff.mpr (Or.inr ⟨0, (tkNS k hk).zero_mem, by simp⟩))
          hs (by omega)
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    -- The left base is a member and cannot decompose into two positive elements.
    · refine ⟨mem_tkIdeal_iff.mpr (Or.inl ⟨0, (tkNS k hk).zero_mem, by simp⟩), ?_⟩
      intro e s he hs hspos heq
      have hsmin : 2 * k ≤ s := by
        rw [← tk_mult hk]
        exact (tkNS k hk).mult_le hs hspos
      have hemin : 2 * k ≤ e := by
        rcases mem_tkIdeal_iff.mp he with ⟨u, hu, hform⟩ | ⟨u, hu, hform⟩ <;> omega
      nlinarith
    -- The same positive-sum argument applies to the right base.
    · refine ⟨mem_tkIdeal_iff.mpr (Or.inr ⟨0, (tkNS k hk).zero_mem, by simp⟩), ?_⟩
      intro e s he hs hspos heq
      have hsmin : 2 * k ≤ s := by
        rw [← tk_mult hk]
        exact (tkNS k hk).mult_le hs hspos
      have hemin : 2 * k ≤ e := by
        rcases mem_tkIdeal_iff.mp he with ⟨u, hu, hform⟩ | ⟨u, hu, hform⟩ <;> omega
      nlinarith

/-- **The ideal `E_k` has `γ=2`.** -/
lemma tkIdeal_gamma {k : ℕ} (hk : 2 ≤ k) : (tkIdeal k hk).gamma = 2 := by
  -- The two generators are distinct.
  have hne : 2 * k ≠ 2 * k + 1 := by omega
  unfold Ideal.gamma
  rw [tkIdeal_generators hk]
  simp [hne]

/-- The numerical duplication `T_k` from Paper 17. -/
noncomputable def tkDuplication (k : ℕ) (hk : 2 ≤ k) : NS :=
  duplication (tkNS k hk) (tkIdeal k hk) (2 * k + 1)
    (tk_two_k_add_one_mem hk) (odd_two_mul_add_one k)

/-- The multiplicity of `T_k` is `4k`. -/
lemma tkDuplication_mult {k : ℕ} (hk : 2 ≤ k) : (tkDuplication k hk).mult = 4 * k := by
  -- Apply doubled multiplicity and `m(S_k)=2k`.
  have h := duplication_mult (tk_two_k_add_one_mem hk) (odd_two_mul_add_one k)
    (tkIdeal_proper hk)
  rw [tk_mult hk] at h
  unfold tkDuplication
  nlinarith

/-- The conductor of `T_k` is `4k²+2k`. -/
lemma tkDuplication_conductor {k : ℕ} (hk : 2 ≤ k) :
    (tkDuplication k hk).conductor = 4 * k * k + 2 * k := by
  -- Substitute `c(E_k)=2k²` and `b=2k+1` into the general formula.
  have h := duplication_conductor_paper (E := tkIdeal k hk) (tk_two_k_add_one_mem hk)
    (odd_two_mul_add_one k)
  rw [tkIdeal_conductor hk] at h
  unfold tkDuplication
  rw [show 4 * k * k = 2 * (2 * k * k) by ring]
  have hpos : 1 ≤ 2 * (2 * k * k) + (2 * k + 1) := by nlinarith
  omega

/-- The left part of `T_k` has `2k²` elements. -/
lemma tkDuplication_L_card {k : ℕ} (hk : 2 ≤ k) :
    (tkDuplication k hk).L.card = 2 * k * k := by
  -- Use `2|L(S)|+2h-d+b/2` and all explicit parameters.
  have h := duplication_L_card (E := tkIdeal k hk) (tk_two_k_add_one_mem hk)
    (odd_two_mul_add_one k)
  have hbdiv : (2 * k + 1) / 2 = k := by omega
  rw [tk_L_card hk, tkIdeal_h hk, tkIdeal_d hk, hbdiv] at h
  unfold tkDuplication
  rw [show 2 * k * k = 2 * (k * k) by ring]
  have hkk : k ≤ k * k := by
    have hmul := Nat.mul_le_mul_left k (show 1 ≤ k by omega)
    nlinarith
  omega

/-- The embedding dimension of `T_k` is five. -/
lemma tkDuplication_embeddingDim {k : ℕ} (hk : 2 ≤ k) :
    (tkDuplication k hk).embeddingDim = 5 := by
  -- Add `e(S_k)=3` and `γ=2`.
  have h := duplication_embeddingDim (tk_two_k_add_one_mem hk)
    (odd_two_mul_add_one k) (tkIdeal_proper hk)
  rw [tk_embeddingDim hk, tkIdeal_gamma hk] at h
  exact h

/-- **The five primitive generators of `T_k`.** -/
lemma tkDuplication_primitives {k : ℕ} (hk : 2 ≤ k) :
    (tkDuplication k hk).primitives =
      {4 * k, 4 * k + 2, 4 * k + 4, 6 * k + 1, 6 * k + 3} := by
  -- Expand both images and let linear arithmetic compare the five alternatives.
  ext n
  unfold tkDuplication
  rw [duplication_primitives (tk_two_k_add_one_mem hk) (odd_two_mul_add_one k)
    (tkIdeal_proper hk)]
  simp only [tkIdeal_generators hk, tk_primitives hk, Finset.image_insert,
    Finset.image_singleton, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Every primitive of `T_k` lies below its conductor. -/
lemma tkDuplication_primitive_lt_conductor {k : ℕ} (hk : 2 ≤ k) :
    ∀ p ∈ (tkDuplication k hk).primitives, p < (tkDuplication k hk).conductor := by
  -- A quadratic comparison uses `2k≤k²` for `k≥2`.
  have hkmul : 2 * k ≤ k * k := by
    have h := Nat.mul_le_mul_left k hk
    nlinarith
  rw [tkDuplication_conductor hk]
  intro p hp
  rw [tkDuplication_primitives hk] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> nlinarith

/-- All five primitives are in `Pleft(T_k)`. -/
lemma tkDuplication_Pleft_card {k : ℕ} (hk : 2 ≤ k) :
    (tkDuplication k hk).Pleft.card = 5 := by
  -- Rewrite `Pleft` as all primitives and use the embedding dimension.
  have hP := Pleft_eq_primitives_of_forall_lt (tkDuplication_primitive_lt_conductor hk)
  rw [hP]
  exact tkDuplication_embeddingDim hk

/-- The top-level primitive count of `T_k` vanishes. -/
lemma tkDuplication_p_q {k : ℕ} (hk : 2 ≤ k) : (tkDuplication k hk).p (tkDuplication k hk).q = 0 := by
  -- Compare `e=|Pleft|+p_q` with the two values already computed.
  have h := (tkDuplication k hk).embeddingDim_eq_Pleft_add_pq
  rw [tkDuplication_embeddingDim hk, tkDuplication_Pleft_card hk] at h
  omega

/-- `W0(T_k)=W(T_k)` because every primitive is left of the conductor. -/
lemma tkDuplication_W0 {k : ℕ} (hk : 2 ≤ k) :
    (tkDuplication k hk).W0 = (tkDuplication k hk).W :=
  W0_eq_W_of_forall_primitive_lt (tkDuplication_primitive_lt_conductor hk)

/-- **The Wilf number of `T_k` is `6k²-2k`.** -/
lemma tkDuplication_W {k : ℕ} (hk : 2 ≤ k) :
    (tkDuplication k hk).W = 6 * (k : ℤ) * (k : ℤ) - 2 * (k : ℤ) := by
  -- First compute `W(S_k)=3k²-2k²=k²` over the integers.
  have hwS : (tkNS k hk).W = (k : ℤ) * (k : ℤ) := by
    unfold NS.W
    rw [tk_embeddingDim hk, tk_L_card hk, tk_conductor hk]
    norm_num only [Nat.cast_ofNat, Nat.cast_mul]
    ring
  -- Specialize the general duplication Wilf formula.
  have hw := dupW (tk_two_k_add_one_mem hk) (odd_two_mul_add_one k) (tkIdeal_proper hk)
  have hbdiv : (2 * k + 1) / 2 = k := by omega
  rw [tk_embeddingDim hk, tkIdeal_gamma hk, tkIdeal_h hk, tkIdeal_d hk,
    tk_L_card hk, hbdiv, hwS] at hw
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_zero] at hw
  unfold tkDuplication
  convert hw using 1 <;> ring

/-- The depth parameter `q(T_k)` is `k+1`. -/
lemma tkDuplication_q {k : ℕ} (hk : 2 ≤ k) : (tkDuplication k hk).q = k + 1 := by
  -- Unfold the ceiling quotient and use the explicit conductor and multiplicity.
  unfold NS.q
  rw [tkDuplication_conductor hk, tkDuplication_mult hk]
  have hpos : 1 ≤ 4 * k * k + 2 * k + 4 * k := by nlinarith
  have hnum : 4 * k * k + 2 * k + 4 * k - 1 + 1 = 4 * k * k + 2 * k + 4 * k :=
    Nat.sub_add_cancel hpos
  apply Nat.div_eq_of_lt_le (k := k + 1)
  · nlinarith
  · nlinarith

/-- The depth remainder `ρ(T_k)` is `2k`. -/
lemma tkDuplication_rho {k : ℕ} (hk : 2 ≤ k) : (tkDuplication k hk).rho = 2 * k := by
  -- Expand `ρ=qm-c` and cancel the common polynomial.
  unfold NS.rho
  rw [tkDuplication_q hk, tkDuplication_mult hk, tkDuplication_conductor hk]
  have heq : (k + 1) * (4 * k) = 4 * k * k + 2 * k + 2 * k := by ring
  rw [heq]
  omega

/-- The Wilf number is strictly positive. -/
lemma tkDuplication_W_pos {k : ℕ} (hk : 2 ≤ k) : 0 < (tkDuplication k hk).W := by
  -- The quadratic dominates the linear term for `k≥2`.
  rw [tkDuplication_W hk]
  have hkZ : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hkmul : 2 * k ≤ k * k := by
    have h := Nat.mul_le_mul_left k hk
    nlinarith
  have hkmulZ : 2 * (k : ℤ) ≤ (k : ℤ) * (k : ℤ) := by exact_mod_cast hkmul
  nlinarith

/-- **Paper 17, `thm:dupTk`.**  The primitive-set equality encodes the displayed
minimal generating set; all remaining invariants are included explicitly. -/
theorem dupTk {k : ℕ} (hk : 2 ≤ k) :
    (tkDuplication k hk).primitives =
      {4 * k, 4 * k + 2, 4 * k + 4, 6 * k + 1, 6 * k + 3} ∧
    (tkDuplication k hk).mult = 4 * k ∧
    (tkDuplication k hk).embeddingDim = 5 ∧
    (tkDuplication k hk).conductor = 4 * k * k + 2 * k ∧
    (tkDuplication k hk).L.card = 2 * k * k ∧
    (tkDuplication k hk).q = k + 1 ∧
    (tkDuplication k hk).rho = 2 * k ∧
    (tkDuplication k hk).Pleft.card = 5 ∧
    (tkDuplication k hk).p (tkDuplication k hk).q = 0 ∧
    (tkDuplication k hk).W0 = (tkDuplication k hk).W ∧
    (tkDuplication k hk).W = 6 * (k : ℤ) * (k : ℤ) - 2 * (k : ℤ) ∧
    (tkDuplication k hk).W = 2 * (k : ℤ) * (3 * (k : ℤ) - 1) ∧
    0 < (tkDuplication k hk).W := by
  -- Package the previously proved formulas; only the factorization is new algebra.
  refine ⟨tkDuplication_primitives hk, tkDuplication_mult hk,
    tkDuplication_embeddingDim hk, tkDuplication_conductor hk,
    tkDuplication_L_card hk, tkDuplication_q hk, tkDuplication_rho hk,
    tkDuplication_Pleft_card hk, tkDuplication_p_q hk, tkDuplication_W0 hk,
    tkDuplication_W hk, ?_, tkDuplication_W_pos hk⟩
  -- Expand `6k²-2k` as `2k(3k-1)`.
  rw [tkDuplication_W hk]
  ring

end Paper17Duplication
end NumericalSemigroup
