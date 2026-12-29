import NumericalSemigroup.Paper15TypeICombinatorics
/-!
# Paper 15, `def:triplebound`

Finite prefix choices and the exact greedy interval-packing function
`N_{Δ³}`.  Natural-number offsets suffice for `Δ`; the possibly negative
level-two offsets were treated separately in `Paper15TypeICombinatorics.lean`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper15.TypeI

/-- Number of `r`-multisets from an `N`-element set. -/
def cmult (N r : ℕ) : ℕ := if r = 0 then 1 else Nat.choose (N + r - 1) r

@[simp] lemma cmult_zero (N : ℕ) : cmult N 0 = 1 := by simp [cmult]
lemma cmult_pos (N r : ℕ) (hr : 0 < r) : cmult N r = Nat.choose (N + r - 1) r := by
  simp [cmult, Nat.ne_of_gt hr]

/-- A finite prefix sequence `d₁ < ⋯ < dₜ < T₀`. -/
def PrefixData (k τ : ℕ) := Σ t : Fin (k + 1), Fin t → Fin (T0 τ)

/-- Valid prefix choices in `def:triplebound`: positive, strictly increasing,
and satisfying the small-pair triangular budget. -/
def PrefixChoice (k τ S : ℕ) :=
  {x : PrefixData k τ // StrictMono (fun i => (x.2 i).val) ∧
    Nat.choose (x.1 + 1) 2 ≤ S ∧ ∀ i, 1 ≤ (x.2 i).val}

namespace PrefixChoice

variable {k τ S : ℕ} (C : PrefixChoice k τ S)

/-- Prefix length. -/
def t : ℕ := C.1.1
/-- Prefix values. -/
def d (i : Fin C.t) : ℕ := (C.1.2 i).val

lemma d_pos (i : Fin C.t) : 1 ≤ C.d i := C.2.2.2 i
lemma d_lt_T0 (i : Fin C.t) : C.d i < T0 τ := (C.1.2 i).2
lemma d_strictMono : StrictMono C.d := C.2.1
lemma triangular_budget : Nat.choose (C.t + 1) 2 ≤ S := C.2.2.1
lemma t_le_k : C.t ≤ k := Nat.lt_succ_iff.mp C.1.1.2

/-- `d₁`, defaulting to zero in the empty-prefix case. -/
def d1 : ℕ := if h : 0 < C.t then C.d ⟨0, h⟩ else 0

/-- Residual small-cross-pair budget and middle/tail sizes. -/
def R : ℕ := S - Nat.choose (C.t + 1) 2
def mM : ℕ := min C.R (k - C.t)
def mT : ℕ := k - C.t - C.mM

/-- A class is an exact prefix multiset `I` and middle/tail multiplicities. -/
abbrev ClassId := Σ i : Fin 4, Sym (Fin C.t) i × Fin 4 × Fin 4

def classValid (id : C.ClassId) : Prop :=
  id.1.1 + id.2.2.1.1 + id.2.2.2.1 = 3

noncomputable def classes : Finset C.ClassId := by
  classical
  exact Finset.univ.filter C.classValid

def prefixSum (id : C.ClassId) : ℕ :=
  ((id.2.1 : Multiset (Fin C.t)).map C.d).sum

def classLower (id : C.ClassId) : ℕ :=
  C.prefixSum id + id.2.2.1.1 * T0 τ + id.2.2.2.1 * (τ - C.d1)

def classCount (id : C.ClassId) : ℕ :=
  cmult C.mM id.2.2.1.1 * cmult C.mT id.2.2.2.1

/-- `W_up = 2τ+ρ = τ+m`. -/
def Wup (τ ρ : ℕ) : ℕ := 2 * τ + ρ

def classWidth (τ ρ : ℕ) (id : C.ClassId) : ℕ :=
  Wup τ ρ - max τ (C.classLower id)

/-- One greedy allocation after `used` earlier values. -/
def allocation (τ ρ : ℕ) (used : ℕ) (id : C.ClassId) : ℕ :=
  min (C.classCount id) (Wup τ ρ - max τ (C.classLower id) - used)

/-- Classes sorted by decreasing lower endpoint. -/
noncomputable def sortedClasses : List C.ClassId :=
  C.classes.toList.mergeSort (fun a b => decide (C.classLower b ≤ C.classLower a))

/-- The exact greedy sum from the paper. -/
noncomputable def greedyCount (τ ρ : ℕ) : ℕ :=
  C.sortedClasses.foldl (fun used id => used + C.allocation τ ρ used id) 0

/-- Global lower endpoint of all triple sums. -/
def globalLower : ℕ := if 0 < C.t then 3 * C.d1 else 3 * T0 τ

/-- One prefix choice's capped bound. -/
noncomputable def choiceBound (τ ρ : ℕ) : ℕ :=
  min (min (C.greedyCount τ ρ) (Nat.choose (k + 2) 3))
    (Wup τ ρ - max τ C.globalLower)

end PrefixChoice

/-- Finite prefix-choice instance, inherited from the finite sigma of
finite-prefix functions. -/
noncomputable instance prefixChoiceFintype (k τ S : ℕ) : Fintype (PrefixChoice k τ S) := by
  classical
  unfold PrefixChoice PrefixData
  infer_instance

/-- `N_{Δ³}(k,τ,ρ,S_*)`: maximum over all valid prefix sequences. -/
noncomputable def NDelta3 (k τ ρ S : ℕ) : ℕ := by
  classical
  exact Finset.univ.sup (fun C : PrefixChoice k τ S => C.choiceBound τ ρ)

lemma choiceBound_le_NDelta3 {k τ ρ S : ℕ} (C : PrefixChoice k τ S) :
    C.choiceBound τ ρ ≤ NDelta3 k τ ρ S := by
  classical
  exact Finset.le_sup (f := fun C : PrefixChoice k τ S => C.choiceBound τ ρ)
    (Finset.mem_univ C)

lemma NDelta3_le_choose (k τ ρ S : ℕ) :
    NDelta3 k τ ρ S ≤ Nat.choose (k + 2) 3 := by
  classical
  unfold NDelta3
  apply Finset.sup_le
  intro C hC
  exact le_trans (min_le_left _ _) (min_le_right _ _)

end Paper15.TypeI
end NumericalSemigroup
