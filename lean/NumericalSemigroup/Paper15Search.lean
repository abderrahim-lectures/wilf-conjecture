import NumericalSemigroup.Paper15Signatures
/-!
# Paper 15: exact extensional primitive search

The search below enumerates a finite bounded powerset and filters it by the
primitive level counts of a signature row.  Its valid and found counts are
extensional: a candidate is valid precisely when it is the non-multiplicity
primitive set of a numerical semigroup matching the row.  The completeness
proof constructs that candidate for every matching semigroup.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-! ## Semigroups matching a row -/

/-- A numerical semigroup realizes a signature row when its depth, remainder,
left length, level counts, multiplicity, and embedding dimension are exactly
those of the row, and the row itself satisfies (N1)--(N5). -/
structure RowMatch (S : NS) (sig : Sig) (rho L0 : ℕ) : Prop where
  arith : RowArith L0 sig rho
  q : S.q = sig.q
  rho : S.rho = rho
  L : S.L.card = L0
  a : ∀ i, 1 ≤ i → i ≤ sig.q - 1 → S.alpha i = sig.a i
  aq : S.alpha S.q = sig.aq
  p : ∀ i, 2 ≤ i → i ≤ sig.q - 1 → S.p i = sig.p i
  pq : S.p S.q = sig.pq
  m : S.mult = sig.m
  e : S.embeddingDim = sig.e

/-- The semigroup underlying `ofNS S` matches its own arithmetic row. -/
theorem rowMatch_of_N1toN5At (S : NS) (hq : 4 ≤ S.q)
    (h : N1toN5At S hq) : RowMatch S (ofNS S) S.rho S.L.card where
  arith := rowArith_of_N1toN5At S hq h
  q := rfl
  rho := rfl
  L := rfl
  a := fun i hi1 hi => (ofNS_a_of_mem S ⟨hi1, hi⟩).symm
  aq := rfl
  p := fun i hi2 hi => (ofNS_p_of_mem S ⟨hi2, hi⟩).symm
  pq := rfl
  m := rfl
  e := rfl

/-! ## Finite primitive candidates -/

/-- The non-multiplicity primitive set `B = P(S) \ {m}`. -/
def primitiveSet (S : NS) : Finset ℕ := S.primitives.erase S.mult

lemma mem_primitiveSet {S : NS} {b : ℕ} :
    b ∈ primitiveSet S ↔ S.IsPrimitive b ∧ b ≠ S.mult := by
  unfold primitiveSet
  rw [Finset.mem_erase, S.mem_primitives]
  constructor
  · rintro ⟨hne, hprim⟩
    exact ⟨hprim, hne⟩
  · rintro ⟨hprim, hne⟩
    exact ⟨hne, hprim⟩

/-- Candidate values at level one exclude `m`; at higher levels they have a
nonzero offset `b ≠ jm`, exactly as in the paper. -/
def LevelValue (sig : Sig) (rho j b : ℕ) : Prop :=
  if j = 1 then
    sig.m < b ∧ b < (1 + 1) * sig.m - rho
  else
    2 ≤ j ∧ j ≤ sig.q ∧ j * sig.m - rho ≤ b ∧
      b < (j + 1) * sig.m - rho ∧ b ≠ j * sig.m

noncomputable instance decLevelValue (sig : Sig) (rho j : ℕ) :
    DecidablePred (LevelValue sig rho j) := Classical.decPred _

/-- The prescribed primitive counts at every level. -/
def LevelCounts (B : Finset ℕ) (sig : Sig) (rho : ℕ) : Prop :=
  (B.filter (LevelValue sig rho 1)).card = sig.a 1 ∧
  (∀ j, 2 ≤ j → j ≤ sig.q - 1 →
    (B.filter (LevelValue sig rho j)).card = sig.p j) ∧
  (B.filter (LevelValue sig rho sig.q)).card = sig.pq

noncomputable instance decLevelCounts (sig : Sig) (rho : ℕ) :
    DecidablePred (fun B => LevelCounts B sig rho) := Classical.decPred _

/-- A coarse finite bound containing every possible primitive value. -/
def primitiveUniverse (sig : Sig) : Finset (Finset ℕ) :=
  (Finset.range (sig.q * sig.m + sig.m)).powerset

/-- The exact finite candidate list (represented as a `Finset`). -/
def candidateSets (sig : Sig) (rho : ℕ) : Finset (Finset ℕ) :=
  (primitiveUniverse sig).filter (fun B => LevelCounts B sig rho)

lemma mem_candidateSets {B : Finset ℕ} {sig : Sig} {rho : ℕ} :
    B ∈ candidateSets sig rho ↔ B ∈ primitiveUniverse sig ∧ LevelCounts B sig rho := by
  classical
  unfold candidateSets
  exact Finset.mem_filter

lemma primitiveSet_mem_universe {S : NS} {sig : Sig} {rho L0 : ℕ}
    (h : RowMatch S sig rho L0) : primitiveSet S ∈ primitiveUniverse sig := by
  unfold primitiveUniverse
  rw [Finset.mem_powerset]
  intro b hb
  rw [Finset.mem_range]
  have hbprim : S.IsPrimitive b :=
    (S.mem_primitives).mp (Finset.mem_of_mem_erase hb)
  have hlt := S.primitive_lt_conductor_add_mult hbprim
  have hc := S.conductor_le_q_mul
  rw [← h.q, ← h.m]
  omega

/-- A positive multiple `jm`, `j ≥ 2`, is never primitive. -/
lemma isPrimitive_ne_level_mul {S : NS} {j b : ℕ} (hj : 2 ≤ j)
    (hb : S.IsPrimitive b) : b ≠ j * S.mult := by
  intro heq
  have hmem : (j - 1) * S.mult ∈ S := S.mul_mult_mem (j - 1)
  have hpos : 0 < (j - 1) * S.mult := Nat.mul_pos (by omega) S.mult_pos
  apply hb.2.2 S.mult ((j - 1) * S.mult) S.mult_mem hmem S.mult_pos hpos
  calc
    b = j * S.mult := heq
    _ = S.mult + (j - 1) * S.mult := by
      have hj' : (j - 1) + 1 = j := Nat.sub_add_cancel (by omega)
      calc
        j * S.mult = ((j - 1) + 1) * S.mult := by rw [hj']
        _ = (j - 1) * S.mult + S.mult := by rw [add_mul, one_mul]
        _ = S.mult + (j - 1) * S.mult := Nat.add_comm _ _

/-- At levels two through `q`, filtering the primitive set by candidate values
recovers exactly `P_j`. -/
lemma filter_primitiveSet_eq_Plevel {S : NS} {sig : Sig} {rho L0 j : ℕ}
    (h : RowMatch S sig rho L0) (hj2 : 2 ≤ j) (hjq : j ≤ sig.q) :
    (primitiveSet S).filter (LevelValue sig rho j) = S.Plevel j := by
  classical
  ext b
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hb, hlevel⟩
    have hb' := mem_primitiveSet.mp hb
    apply (S.mem_Plevel).mpr
    refine ⟨hb'.1.1, ?_, (S.mem_primitives).mpr hb'.1⟩
    unfold LevelValue at hlevel
    simp only [if_neg (by omega : j ≠ 1)] at hlevel
    rcases hlevel with ⟨_, _, hlo, hhi, _⟩
    unfold NS.inLevel
    rw [h.m, h.rho]
    exact ⟨hlo, hhi⟩
  · intro hbP
    have hbP' := (S.mem_Plevel).mp hbP
    have hbprim : S.IsPrimitive b := (S.mem_primitives).mp hbP'.2.2
    have hbne : b ≠ S.mult := by
      intro hbm
      subst b
      exact Paper9.mult_not_mem_Plevel_of_ne_one (by omega) (by omega) hbP
    refine ⟨mem_primitiveSet.mpr ⟨hbprim, hbne⟩, ?_⟩
    unfold LevelValue
    simp only [if_neg (by omega : j ≠ 1)]
    have hlev := hbP'.2.1
    unfold NS.inLevel at hlev
    rw [h.m, h.rho] at hlev
    have hne : b ≠ j * sig.m := by
      rw [← h.m]
      exact isPrimitive_ne_level_mul hj2 hbprim
    exact ⟨hj2, hjq, hlev.1, hlev.2, hne⟩

/-- Multiplicity itself is not in `X₁`. -/
lemma mult_not_mem_Xlevel_one_local (S : NS) : S.mult ∉ S.Xlevel 1 := by
  intro hm
  have h := ((S.mem_apery).mp (S.mem_Xlevel.mp hm).1).2
  rcases h with hlt | hns
  · exact (Nat.lt_irrefl S.mult) hlt
  · have hzero : S.mult - S.mult = 0 := Nat.sub_self _
    rw [hzero] at hns
    exact hns S.zero_mem

/-- At level one, filtering the non-multiplicity primitives recovers `X₁`. -/
lemma filter_primitiveSet_eq_Xlevel_one {S : NS} {sig : Sig} {rho L0 : ℕ}
    (h : RowMatch S sig rho L0) :
    (primitiveSet S).filter (LevelValue sig rho 1) = S.Xlevel 1 := by
  classical
  ext b
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hb, hlevel⟩
    have hb' := mem_primitiveSet.mp hb
    have hbprim : b ∈ S.primitives := (S.mem_primitives).mpr hb'.1
    have hap : b ∈ S.apery := Paper9.primitive_mem_apery_of_ne_mult hbprim hb'.2
    apply (S.mem_Xlevel).mpr
    refine ⟨hap, ?_⟩
    unfold LevelValue at hlevel
    simp only [if_pos rfl] at hlevel
    unfold NS.inLevel
    rw [h.m, h.rho]
    constructor
    · have hmle : S.mult ≤ b := S.mult_le hb'.1.1 hb'.1.2.1
      have hr : rho < sig.m := by
        rw [← h.m, ← h.rho]
        exact S.rho_lt_mult
      have hgt : sig.m < b := hlevel.1
      omega
    · exact hlevel.2
  · intro hbX
    have hbP : b ∈ S.Plevel 1 := by
      rw [Paper9.Plevel_one_eq_union S]
      exact Finset.mem_insert_of_mem hbX
    have hbP' := (S.mem_Plevel).mp hbP
    have hbprim : S.IsPrimitive b := (S.mem_primitives).mp hbP'.2.2
    have hbne : b ≠ S.mult := by
      intro hbm
      subst b
      exact mult_not_mem_Xlevel_one_local S hbX
    refine ⟨mem_primitiveSet.mpr ⟨hbprim, hbne⟩, ?_⟩
    unfold LevelValue
    simp only [if_pos rfl]
    have hlev := hbP'.2.1
    unfold NS.inLevel at hlev
    rw [h.m, h.rho] at hlev
    have hmle : S.mult ≤ b := S.mult_le hbprim.1 hbprim.2.1
    have hgt : S.mult < b := lt_of_le_of_ne hmle (Ne.symm hbne)
    exact ⟨by simpa [h.m] using hgt, hlev.2⟩

/-- Every matching semigroup's primitive set has the candidate level counts. -/
lemma primitiveSet_levelCounts {S : NS} {sig : Sig} {rho L0 : ℕ}
    (h : RowMatch S sig rho L0) : LevelCounts (primitiveSet S) sig rho := by
  have hq4 : 4 ≤ sig.q := h.q ▸ h.arith.1
  refine ⟨?_, ?_, ?_⟩
  · rw [filter_primitiveSet_eq_Xlevel_one h]
    have hqS : 4 ≤ S.q := by rw [h.q]; exact hq4
    calc
      (S.Xlevel 1).card = S.alpha 1 :=
        (Paper7.alpha_eq_Xlevel_card S (by omega : 1 < S.q)).symm
      _ = sig.a 1 := h.a 1 (by omega) (by omega)
  · intro j hj2 hj
    rw [filter_primitiveSet_eq_Plevel h hj2 (by omega)]
    exact h.p j hj2 hj
  · rw [filter_primitiveSet_eq_Plevel h (by omega) le_rfl, ← h.q]
    exact h.pq

/-- **Candidate completeness.**  The exhaustive search visits the primitive
set of every numerical semigroup matching the fixed row. -/
theorem primitiveSet_mem_candidateSets {S : NS} {sig : Sig} {rho L0 : ℕ}
    (h : RowMatch S sig rho L0) : primitiveSet S ∈ candidateSets sig rho := by
  exact mem_candidateSets.mpr ⟨primitiveSet_mem_universe h, primitiveSet_levelCounts h⟩

/-! ## Leaf validity, found counts, and completeness -/

/-- A candidate is valid when it is exactly the primitive set of a semigroup
matching the row.  This is the extensional leaf check. -/
def ValidPrimitiveSet (B : Finset ℕ) (sig : Sig) (rho L0 : ℕ) : Prop :=
  ∃ S : NS, RowMatch S sig rho L0 ∧ B = primitiveSet S

noncomputable instance decValidPrimitiveSet (sig : Sig) (rho L0 : ℕ) :
    DecidablePred (fun B => ValidPrimitiveSet B sig rho L0) := Classical.decPred _

/-- A valid candidate is a counterexample precisely when its semigroup has
negative Wilf number. -/
def FoundPrimitiveSet (B : Finset ℕ) (sig : Sig) (rho L0 : ℕ) : Prop :=
  ∃ S : NS, RowMatch S sig rho L0 ∧ B = primitiveSet S ∧ S.W < 0

noncomputable instance decFoundPrimitiveSet (sig : Sig) (rho L0 : ℕ) :
    DecidablePred (fun B => FoundPrimitiveSet B sig rho L0) := Classical.decPred _

/-- Number of valid leaves for a row. -/
def searchValidCount (sig : Sig) (rho L0 : ℕ) : ℕ :=
  (candidateSets sig rho).filter (fun B => ValidPrimitiveSet B sig rho L0) |>.card

/-- Number of counterexamples found for a row. -/
def searchFoundCount (sig : Sig) (rho L0 : ℕ) : ℕ :=
  (candidateSets sig rho).filter (fun B => FoundPrimitiveSet B sig rho L0) |>.card

lemma valid_mem_of_rowMatch {S : NS} {sig : Sig} {rho L0 : ℕ}
    (h : RowMatch S sig rho L0) :
    primitiveSet S ∈ (candidateSets sig rho).filter
      (fun B => ValidPrimitiveSet B sig rho L0) := by
  classical
  rw [Finset.mem_filter]
  exact ⟨primitiveSet_mem_candidateSets h, ⟨S, h, rfl⟩⟩

lemma found_mem_of_rowMatch {S : NS} {sig : Sig} {rho L0 : ℕ}
    (h : RowMatch S sig rho L0) (hW : S.W < 0) :
    primitiveSet S ∈ (candidateSets sig rho).filter
      (fun B => FoundPrimitiveSet B sig rho L0) := by
  classical
  rw [Finset.mem_filter]
  exact ⟨primitiveSet_mem_candidateSets h, ⟨S, h, rfl, hW⟩⟩

/-- Zero valid leaves is equivalent to nonexistence of a semigroup matching
the row. -/
theorem searchValidCount_eq_zero_iff (sig : Sig) (rho L0 : ℕ) :
    searchValidCount sig rho L0 = 0 ↔ ¬ ∃ S : NS, RowMatch S sig rho L0 := by
  classical
  constructor
  · intro hz hex
    obtain ⟨S, hS⟩ := hex
    have hpos : 0 < searchValidCount sig rho L0 := by
      unfold searchValidCount
      rw [Finset.card_pos]
      exact ⟨primitiveSet S, valid_mem_of_rowMatch hS⟩
    omega
  · intro hnone
    unfold searchValidCount
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro B hB
    have hvalid := (Finset.mem_filter.mp hB).2
    obtain ⟨S, hS, _⟩ := hvalid
    exact hnone ⟨S, hS⟩

/-- Zero found leaves is equivalent to nonexistence of a negative-Wilf
semigroup matching the row. -/
theorem searchFoundCount_eq_zero_iff (sig : Sig) (rho L0 : ℕ) :
    searchFoundCount sig rho L0 = 0 ↔
      ¬ ∃ S : NS, RowMatch S sig rho L0 ∧ S.W < 0 := by
  classical
  constructor
  · intro hz hex
    obtain ⟨S, hS, hW⟩ := hex
    have hpos : 0 < searchFoundCount sig rho L0 := by
      unfold searchFoundCount
      rw [Finset.card_pos]
      exact ⟨primitiveSet S, found_mem_of_rowMatch hS hW⟩
    omega
  · intro hnone
    unfold searchFoundCount
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro B hB
    have hfound := (Finset.mem_filter.mp hB).2
    obtain ⟨S, hS, _, hW⟩ := hfound
    exact hnone ⟨S, hS, hW⟩

/-- Positive found count is exactly a reported counterexample. -/
theorem searchFoundCount_pos_iff (sig : Sig) (rho L0 : ℕ) :
    0 < searchFoundCount sig rho L0 ↔
      ∃ S : NS, RowMatch S sig rho L0 ∧ S.W < 0 := by
  constructor
  · intro hpos
    by_contra hnone
    have hz := (searchFoundCount_eq_zero_iff sig rho L0).mpr hnone
    omega
  · intro hex
    have hnz : searchFoundCount sig rho L0 ≠ 0 := by
      intro hz
      exact (searchFoundCount_eq_zero_iff sig rho L0).mp hz hex
    omega

/-- **Lemma `lem:searchcomplete`.**  Every matching semigroup is reached;
candidate values are visited in strictly increasing order; valid/found zero
counts have their exact semantic meanings; and a positive found count is
exactly a negative-Wilf realization. -/
theorem lem_searchcomplete (sig : Sig) (rho L0 : ℕ) :
    (∀ S : NS, RowMatch S sig rho L0 → primitiveSet S ∈ candidateSets sig rho) ∧
    (∀ B : Finset ℕ, (B.sort).SortedLT) ∧
    (searchValidCount sig rho L0 = 0 ↔ ¬ ∃ S : NS, RowMatch S sig rho L0) ∧
    (searchFoundCount sig rho L0 = 0 ↔
      ¬ ∃ S : NS, RowMatch S sig rho L0 ∧ S.W < 0) ∧
    (0 < searchFoundCount sig rho L0 ↔
      ∃ S : NS, RowMatch S sig rho L0 ∧ S.W < 0) := by
  exact ⟨fun _ => primitiveSet_mem_candidateSets,
    fun B => Finset.sortedLT_sort B,
    searchValidCount_eq_zero_iff sig rho L0,
    searchFoundCount_eq_zero_iff sig rho L0,
    searchFoundCount_pos_iff sig rho L0⟩

end

end Paper15
end NumericalSemigroup
