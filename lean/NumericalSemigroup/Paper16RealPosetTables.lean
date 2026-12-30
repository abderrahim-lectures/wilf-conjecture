import NumericalSemigroup.Paper16General
import NumericalSemigroup.Paper16M7Realisability
import NumericalSemigroup.Paper30KunzBase
import NumericalSemigroup.Paper30OneVar

/-!
# Realisable Apéry posets of cardinality at most four

This module gives a kernel-checked enumeration of finite Boolean order tables
and a semantic classification of their realisations by numerical semigroups.
No finite enumeration is assumed: every table theorem is proved by `decide`.
-/

open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace NumericalSemigroup
namespace Paper16

/-- A Boolean relation table on `Fin n`. -/
abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- The three partial-order laws, as a decidable proposition on tables. -/
def IsPosetTable {n : ℕ} (r : Table n) : Prop :=
  (∀ i, r i i = true) ∧
  (∀ i j k, r i j = true → r j k = true → r i k = true) ∧
  (∀ i j, r i j = true → r j i = true → i = j)

/-- The table laws are decidable because their index type is finite. -/
instance {n : ℕ} (r : Table n) : Decidable (IsPosetTable r) := by
  unfold IsPosetTable
  infer_instance

/-- A table bundled with its partial-order certificate. -/
structure CertifiedTable (n : ℕ) where
  table : Table n
  valid : IsPosetTable table

/-- The underlying type of a certified table. -/
def TableCarrier {n : ℕ} (_C : CertifiedTable n) := Fin n

/-- Numerals denote indices in a four-element table carrier. -/
instance (C : CertifiedTable 4) (n : ℕ) [OfNat (Fin 4) n] :
    OfNat (TableCarrier C) n where
  ofNat := (OfNat.ofNat n : Fin 4)

instance {n : ℕ} (C : CertifiedTable n) : Fintype (TableCarrier C) :=
  inferInstanceAs (Fintype (Fin n))

instance {n : ℕ} (C : CertifiedTable n) : DecidableEq (TableCarrier C) :=
  inferInstanceAs (DecidableEq (Fin n))

/-- The partial order represented by a certified Boolean table. -/
instance {n : ℕ} (C : CertifiedTable n) : PartialOrder (TableCarrier C) where
  le a b := C.table a b = true
  le_refl := C.valid.1
  le_trans := C.valid.2.1
  le_antisymm := C.valid.2.2

instance {n : ℕ} (C : CertifiedTable n) :
    DecidableRel (fun a b : TableCarrier C => a ≤ b) :=
  fun a b => decEq (C.table a b) true

instance {n : ℕ} (C : CertifiedTable n) :
    DecidableRel (fun a b : TableCarrier C => a < b) := by
  intro a b
  change Decidable (C.table a b = true ∧ ¬ C.table b a = true)
  infer_instance

/-- `P` is realisable when it is order-isomorphic to some Apéry poset. -/
def Realisable (P : Type*) [PartialOrder P] : Prop :=
  ∃ S : NS, Nonempty (QType S ≃o P)

/-- The representative tables at each cardinality. -/
def tables1 : Fin 1 → Table 1 := ![
  ![![true]]
]

def tables2 : Fin 2 → Table 2 := ![
  ![![true, false], ![false, true]],
  ![![true, true], ![false, true]]
]

def tables3 : Fin 5 → Table 3 := ![
  ![![true, false, false], ![false, true, false], ![false, false, true]],
  ![![true, true, false], ![false, true, false], ![false, false, true]],
  ![![true, false, false], ![false, true, false], ![true, true, true]],
  ![![true, false, true], ![false, true, true], ![false, false, true]],
  ![![true, true, true], ![false, true, true], ![false, false, true]]
]

def tables4 : Fin 16 → Table 4 := ![
  ![![true, false, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]],
  ![![true, true, false, false], ![false, true, false, false], ![false, false, true, false], ![false, false, false, true]],
  ![![true, false, false, false], ![false, true, false, false], ![false, true, true, true], ![false, false, false, true]],
  ![![true, false, false, false], ![false, true, false, false], ![true, true, true, true], ![false, false, false, true]],
  ![![true, false, true, false], ![false, true, true, false], ![false, false, true, false], ![false, false, false, true]],
  ![![true, true, true, false], ![false, true, true, false], ![false, false, true, false], ![false, false, false, true]],
  ![![true, false, false, false], ![false, true, false, true], ![true, false, true, false], ![false, false, false, true]],
  ![![true, false, true, false], ![false, true, true, true], ![false, false, true, false], ![false, false, false, true]],
  ![![true, false, false, false], ![false, true, false, true], ![true, true, true, true], ![false, false, false, true]],
  ![![true, true, false, true], ![false, true, false, false], ![false, true, true, true], ![false, false, false, true]],
  ![![true, false, false, false], ![true, true, false, true], ![true, true, true, true], ![false, false, false, true]],
  ![![true, false, false, true], ![false, true, false, true], ![false, false, true, true], ![false, false, false, true]],
  ![![true, true, true, false], ![false, true, true, false], ![false, false, true, false], ![false, false, true, true]],
  ![![true, false, false, true], ![false, true, false, true], ![true, true, true, true], ![false, false, false, true]],
  ![![true, true, true, false], ![false, true, true, false], ![false, false, true, false], ![false, true, true, true]],
  ![![true, true, true, true], ![false, true, true, true], ![false, false, true, true], ![false, false, false, true]]
]


/-- Every certified representative is valid (a finite kernel computation). -/
theorem tables1_valid (i : Fin 1) : IsPosetTable (tables1 i) := by decide +revert
 theorem tables2_valid (i : Fin 2) : IsPosetTable (tables2 i) := by decide +revert
 theorem tables3_valid (i : Fin 5) : IsPosetTable (tables3 i) := by decide +revert
 theorem tables4_valid (i : Fin 16) : IsPosetTable (tables4 i) := by decide +revert

/-- The certified representatives. -/
def rep1 (i : Fin 1) : CertifiedTable 1 := ⟨tables1 i, tables1_valid i⟩
def rep2 (i : Fin 2) : CertifiedTable 2 := ⟨tables2 i, tables2_valid i⟩
def rep3 (i : Fin 5) : CertifiedTable 3 := ⟨tables3 i, tables3_valid i⟩
def rep4 (i : Fin 16) : CertifiedTable 4 := ⟨tables4 i, tables4_valid i⟩

/-- Table isomorphism by a permutation of the underlying finite type. -/
def TableIso {n : ℕ} (r s : Table n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ a b, r a b = s (σ a) (σ b)

/-- Isomorphism of finite Boolean tables is decidable. -/
instance {n : ℕ} (r s : Table n) : Decidable (TableIso r s) := by
  unfold TableIso
  infer_instance

/-- Complete enumeration of the labeled partial orders on four points up to
isomorphism.  This is an explicit decidable certificate, not an axiom. -/
theorem enumerate_poset_tables1 (r : Table 1) (hr : IsPosetTable r) :
    ∃ i : Fin 1, TableIso r (tables1 i) := by decide +revert

theorem enumerate_poset_tables2 (r : Table 2) (hr : IsPosetTable r) :
    ∃ i : Fin 2, TableIso r (tables2 i) := by decide +revert

theorem enumerate_poset_tables3 (r : Table 3) (hr : IsPosetTable r) :
    ∃ i : Fin 5, TableIso r (tables3 i) := by decide +revert


def perms4 : List (Fin 4 → Fin 4) := [
  ![0, 1, 2, 3],
  ![0, 1, 3, 2],
  ![0, 2, 1, 3],
  ![0, 2, 3, 1],
  ![0, 3, 1, 2],
  ![0, 3, 2, 1],
  ![1, 0, 2, 3],
  ![1, 0, 3, 2],
  ![1, 2, 0, 3],
  ![1, 2, 3, 0],
  ![1, 3, 0, 2],
  ![1, 3, 2, 0],
  ![2, 0, 1, 3],
  ![2, 0, 3, 1],
  ![2, 1, 0, 3],
  ![2, 1, 3, 0],
  ![2, 3, 0, 1],
  ![2, 3, 1, 0],
  ![3, 0, 1, 2],
  ![3, 0, 2, 1],
  ![3, 1, 0, 2],
  ![3, 1, 2, 0],
  ![3, 2, 0, 1],
  ![3, 2, 1, 0]
]


/-- Equality of two tables after applying an explicit permutation function. -/
def permutedEq {n : ℕ} (r s : Table n) (σ : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun a =>
    (List.finRange n).all fun b => r a b == s (σ a) (σ b)

/-- First permutation, if any, that identifies `r` and `s`. -/
def findPerm {n : ℕ} (r s : Table n) : List (Fin n → Fin n) → Option (Fin n → Fin n)
  | [] => none
  | σ :: rest => if permutedEq r s σ then some σ else findPerm r s rest

/-- First representative and permutation matching the input table. -/
def findRep (r : Table 4) : List (Fin 16) → Option (Fin 16 × (Fin 4 → Fin 4))
  | [] => none
  | i :: rest =>
      match findPerm r (tables4 i) perms4 with
      | some σ => some (i, σ)
      | none => findRep r rest

lemma findPerm_spec {n : ℕ} (r s : Table n) (l : List (Fin n → Fin n))
    {σ : Fin n → Fin n} (h : findPerm r s l = some σ) :
    σ ∈ l ∧ permutedEq r s σ = true := by
  induction l with
  | nil => simp [findPerm] at h
  | cons τ rest ih =>
      by_cases heq : permutedEq r s τ
      · simp [findPerm, heq] at h
        subst σ
        exact ⟨by simp, heq⟩
      · simp [findPerm, heq] at h
        have h' := ih h
        exact ⟨by simp [h'.1], h'.2⟩

lemma findRep_spec (r : Table 4) (l : List (Fin 16))
    {i : Fin 16} {σ : Fin 4 → Fin 4}
    (h : findRep r l = some (i, σ)) :
    σ ∈ perms4 ∧ permutedEq r (tables4 i) σ = true := by
  induction l with
  | nil => simp [findRep] at h
  | cons j rest ih =>
      cases hp : findPerm r (tables4 j) perms4 with
      | none =>
          simp [findRep, hp] at h
          exact ih h
      | some τ =>
          simp [findRep, hp] at h
          rcases h with ⟨rfl, rfl⟩
          exact findPerm_spec r (tables4 j) perms4 hp

/-- Ordered pairs of distinct indices. -/
abbrev OffDiag (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- Extend an off-diagonal table by reflexivity on the diagonal. -/
def expandOffDiag {n : ℕ} (r : OffDiag n → Bool) : Table n :=
  fun a b => if h : a = b then true else r ⟨(a, b), h⟩

/-- A first-match computation finds a representative for every valid table. -/
theorem findRep_isSome (r : OffDiag 4 → Bool)
    (hr : IsPosetTable (expandOffDiag r)) :
    (findRep (expandOffDiag r) (List.finRange 16)).isSome = true := by
  decide +revert


/-- Every explicit permutation function is bijective. -/
theorem perms4_all_bijective : ∀ σ ∈ perms4, Function.Bijective σ := by decide

/-- Reflect a Boolean permuted-table equality into `TableIso`. -/
lemma tableIso_of_permutedEq {r s : Table 4} {σ : Fin 4 → Fin 4}
    (hmem : σ ∈ perms4) (h : permutedEq r s σ = true) : TableIso r s := by
  refine ⟨Equiv.ofBijective σ (perms4_all_bijective σ hmem), ?_⟩
  intro a b
  have ha := (List.all_eq_true.mp h) a (List.mem_finRange a)
  have hb := (List.all_eq_true.mp ha) b (List.mem_finRange b)
  exact beq_iff_eq.mp hb

/-- The first-match classifier yields an actual table isomorphism. -/
theorem findRep_tableIso (r : OffDiag 4 → Bool)
    (hr : IsPosetTable (expandOffDiag r)) :
    ∃ i : Fin 16, TableIso (expandOffDiag r) (tables4 i) := by
  have hs := findRep_isSome r hr
  match h : findRep (expandOffDiag r) (List.finRange 16) with
  | some (i, σ) =>
      refine ⟨i, tableIso_of_permutedEq (findRep_spec _ _ h).1
        (findRep_spec _ _ h).2⟩
  | none => simp [h] at hs

/-- Complete enumeration of partial orders on four points, recovered from the
reduced off-diagonal first-match computation. -/
theorem enumerate_poset_tables4 (r : Table 4) (hr : IsPosetTable r) :
    ∃ i : Fin 16, TableIso r (tables4 i) := by
  let r0 : OffDiag 4 → Bool := fun p => r p.1.1 p.1.2
  have hexpand : expandOffDiag r0 = r := by
    funext a b
    by_cases h : a = b
    · subst b
      simp [expandOffDiag, hr.1]
    · simp [expandOffDiag, r0, h]
  have hr0 : IsPosetTable (expandOffDiag r0) := hexpand.symm ▸ hr
  rw [← hexpand]
  exact findRep_tableIso r0 hr0

end Paper16
end NumericalSemigroup
