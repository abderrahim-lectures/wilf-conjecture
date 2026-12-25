import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.GetD

/-!
# Paper 32 audit: abstract monomial divsets and residue injection

Exact definitions for the divset boxes `(n,D) = (2,6), (3,3), (4,2)` and
`(2,7)` of `research/etame-matching/verify_divset_residue.py` and the
repaired bridge `research/formalization-paper32/verify_divset32.py`.

* `Mons n D` is the finite set of monomials in `n` variables of total degree
  at most `D` (exponent tuples `Fin n → Nat`).
* `allDivsetsBox n D` is the finite set of divisor-closed subsets of
  `Mons n D` containing the constant monomial.
* `divsetD`, `divsetX1`, `divsetVertexSet`, `divsetNV1` and `divsetVM`
  implement the paper's `|D(X)|`, `|X_1|`, the vertex set of `G(X)` and its
  loopy matching number by the exact subset dynamic program `dvsVmDP`.
* `HasInjection n m X` is the existence of a linear residue injection
  `ℤ^n → ℤ/m` on `X` (given by coefficient residues `a_i ∈ {0,…,m-1}`).
* `activeBool`, `wildBool`, `minInjMod`, `ritmAtMinBool` and the box summary
  evaluators mirror the exact checker.

All arithmetic is exact `ℕ`/`ℤ`.  No `sorry`, no axioms, no `native_decide`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace NumericalSemigroup.Paper32Audit

/-! ## Exact subset-DP evaluator (shared with the compact audit) -/

/-- All lists of length `n` with entries in `{0, ..., q-1}`. -/
def dvsAllVecsRange (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
      (List.range q).flatMap
        (fun a => (dvsAllVecsRange q n).map (fun t => a :: t))

/-- Pointwise update of a `List ℕ` at index `i`. -/
def dvsListUpd : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: dvsListUpd xs i v

def dvsPow2 (i : Nat) : Nat := 2 ^ i

def dvsBitAt (mask i : Nat) : Nat := (mask / dvsPow2 i) % 2

def dvsFirstSetBit (nV mask : Nat) : Nat :=
  ((List.range nV).find? (fun i => dvsBitAt mask i == 1)).getD 0

/-- Exact vertex-subset DP for the maximum number of vertices covered by a
loopy matching on `nV` vertices (`loop a` marks a loop at `a`, `adj a b`
marks a true edge). -/
def dvsVmDP (nV : Nat) (loop : Nat → Bool) (adj : Nat → Nat → Bool) : Nat :=
  let size := dvsPow2 nV
  let init : List Nat := List.replicate size 0
  let arr := (List.range size).foldl
    (fun arr mask =>
      if mask == 0 then arr
      else
        let i := dvsFirstSetBit nV mask
        let rest := mask - dvsPow2 i
        let base := arr.getD rest 0
        let b0 := if loop i then base + 1 else base
        let b1 := (List.range nV).foldl
          (fun best j =>
            if dvsBitAt rest j == 1 && adj i j then
              max best (2 + arr.getD (rest - dvsPow2 j) 0)
            else best)
          b0
        dvsListUpd arr mask b1)
    init
  arr.getD (size - 1) 0

/-! ## Small list/sum helpers -/

/-- Sum of a list of natural numbers. -/
def natSum : List Nat → Nat
  | [] => 0
  | a :: t => a + natSum t

theorem le_natSum_of_mem : ∀ (l : List Nat) (a : Nat), a ∈ l → a ≤ natSum l
  | [], a, h => (List.not_mem_nil h).elim
  | x :: xs, a, h => by
      rw [List.mem_cons] at h
      rcases h with rfl | hx
      · simp [natSum]
      · have ih := le_natSum_of_mem xs a hx
        simp [natSum]
        omega

theorem natSum_le_natSum_of_forall : ∀ (l : List α) (f e : α → Nat),
    (∀ x ∈ l, f x ≤ e x) → natSum (l.map f) ≤ natSum (l.map e)
  | [], _, _, _ => by simp [natSum]
  | a :: t, f, e, h => by
      simp only [List.map_cons, natSum]
      have h1 := h a (by simp)
      have h2 := natSum_le_natSum_of_forall t f e (fun x hx => h x (by simp [hx]))
      omega

/-- Build a finset from a list (without relying on `List.toFinset`). -/
def listToFinset {α : Type*} [DecidableEq α] : List α → Finset α
  | [] => ∅
  | a :: t => insert a (listToFinset t)

theorem mem_listToFinset {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    a ∈ listToFinset l ↔ a ∈ l := by
  induction l with
  | nil => simp [listToFinset]
  | cons x t ih =>
      simp only [listToFinset, Finset.mem_insert, List.mem_cons, ih]

/-! ## Monomials and divsets -/

/-- The constant monomial. -/
def zeroMon {n : Nat} : Fin n → Nat := fun _ => 0

/-- Total degree of a monomial. -/
def monDeg {n : Nat} (e : Fin n → Nat) : Nat :=
  natSum ((List.finRange n).map (fun i => e i))

theorem le_monDeg {n : Nat} (e : Fin n → Nat) (i : Fin n) : e i ≤ monDeg e := by
  unfold monDeg
  have hmem : e i ∈ (List.finRange n).map (fun j => e j) :=
    List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
  exact le_natSum_of_mem _ _ hmem

/-- Boolean pointwise exponent comparison. -/
def monLe {n : Nat} (f e : Fin n → Nat) : Bool :=
  (List.finRange n).all (fun i => decide (f i ≤ e i))

/-- `MonLe f e` is the pointwise exponent order. -/
abbrev MonLe {n : Nat} (f e : Fin n → Nat) : Prop := ∀ i : Fin n, f i ≤ e i

theorem monLe_eq_true_iff {n : Nat} (f e : Fin n → Nat) :
    monLe f e = true ↔ MonLe f e := by
  unfold monLe
  rw [List.all_eq_true]
  constructor
  · intro h i
    exact of_decide_eq_true (h i (List.mem_finRange i))
  · intro h i _
    exact decide_eq_true (h i)

theorem monDeg_nonneg {n : Nat} (e : Fin n → Nat) : 0 ≤ monDeg e :=
  Nat.zero_le _

theorem monDeg_le_of_monLe {n : Nat} {f e : Fin n → Nat} (h : MonLe f e) :
    monDeg f ≤ monDeg e := by
  unfold monDeg
  exact natSum_le_natSum_of_forall (List.finRange n) (fun i => f i) (fun i => e i)
    (fun i _ => h i)

theorem mem_allVecsRange_iff (q : Nat) : ∀ (n : Nat) (l : List Nat),
    l ∈ dvsAllVecsRange q n ↔ l.length = n ∧ ∀ x ∈ l, x < q := by
  intro n
  induction n with
  | zero =>
    intro l
    simp only [dvsAllVecsRange, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · intro h; subst h; simp
    · rintro ⟨h, _⟩; exact h
  | succ n ih =>
    intro l
    unfold dvsAllVecsRange
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, hmem⟩
      rw [List.mem_map] at hmem
      obtain ⟨t, ht, rfl⟩ := hmem
      have ha' : a < q := List.mem_range.1 ha
      have ht' := (ih t).1 ht
      refine ⟨by simp [ht'.1], ?_⟩
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hxt
      · exact ha'
      · exact ht'.2 x hxt
    · rintro ⟨hlen, hlt⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        have hlen' : t.length = n := by simpa using hlen
        have ha : a < q := hlt a (by simp)
        have htlt : ∀ x ∈ t, x < q := fun x hx => hlt x (by simp [hx])
        refine ⟨a, List.mem_range.2 ha, ?_⟩
        rw [List.mem_map]
        exact ⟨t, (ih t).2 ⟨hlen', htlt⟩, rfl⟩

theorem getD_ofFn {n : Nat} (e : Fin n → Nat) (i : Fin n) :
    (List.ofFn e).getD i.val 0 = e i := by
  have h : i.val < (List.ofFn e).length := by
    rw [List.length_ofFn]; exact i.isLt
  rw [List.getD_eq_getElem _ _ h, List.getElem_ofFn]

/-- The explicit list of monomials in `n` variables of total degree at most `D`. -/
def monList (n D : Nat) : List (Fin n → Nat) :=
  ((dvsAllVecsRange (D + 1) n).map (fun l i => l.getD i.val 0)).filter
    (fun e => decide (monDeg e ≤ D))

theorem mem_monList_iff (n D : Nat) (e : Fin n → Nat) :
    e ∈ monList n D ↔ monDeg e ≤ D := by
  unfold monList
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact of_decide_eq_true h
  · intro hdeg
    refine ⟨?_, decide_eq_true hdeg⟩
    rw [List.mem_map]
    refine ⟨List.ofFn e, ?_, ?_⟩
    · rw [mem_allVecsRange_iff]
      refine ⟨List.length_ofFn, ?_⟩
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      have hle := le_monDeg e i
      omega
    · funext i
      exact getD_ofFn e i

/-- The finite set of monomials in `n` variables of total degree at most `D`. -/
def Mons (n D : Nat) : Finset (Fin n → Nat) :=
  listToFinset (monList n D)

theorem mem_Mons_iff (n D : Nat) (e : Fin n → Nat) :
    e ∈ Mons n D ↔ monDeg e ≤ D := by
  unfold Mons
  rw [mem_listToFinset, mem_monList_iff]

/-- Divisor-closed finite monomial sets with the constant monomial. -/
def IsDivsetM {n : Nat} (X : Finset (Fin n → Nat)) : Prop :=
  zeroMon ∈ X ∧ ∀ e ∈ X, ∀ f : Fin n → Nat, MonLe f e → f ∈ X

/-- The finite-box version of divisor closure (only divisors inside `Mons n D`
need to be tested). -/
abbrev IsDivsetIn (n D : Nat) (X : Finset (Fin n → Nat)) : Prop :=
  zeroMon ∈ X ∧ ∀ e ∈ X, ∀ f ∈ Mons n D, MonLe f e → f ∈ X

/-- Boolean box-membership check used by the exact enumerator. -/
def divsetCheck (n D : Nat) (X : Finset (Fin n → Nat)) : Bool :=
  decide (IsDivsetIn n D X)

theorem divsetCheck_eq_true_iff (n D : Nat) (X : Finset (Fin n → Nat)) :
    divsetCheck n D X = true ↔
      zeroMon ∈ X ∧
      ∀ e ∈ X, ∀ f ∈ Mons n D, MonLe f e → f ∈ X := by
  unfold divsetCheck
  constructor
  · intro h; exact of_decide_eq_true h
  · intro h; exact decide_eq_true h

/-- All divisor-closed monomial sets in the box `(n,D)` (the exact box
enumeration of `all_divsets(n,D)` in the reference checker). -/
def allDivsetsBox (n D : Nat) : Finset (Finset (Fin n → Nat)) :=
  (Mons n D).powerset.filter (fun X => divsetCheck n D X = true)

theorem mem_allDivsetsBox_iff (n D : Nat) (X : Finset (Fin n → Nat)) :
    X ∈ allDivsetsBox n D ↔
      IsDivsetM X ∧ ∀ e ∈ X, monDeg e ≤ D := by
  unfold allDivsetsBox
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hcheck⟩
    have hc := (divsetCheck_eq_true_iff n D X).1 hcheck
    refine ⟨⟨hc.1, ?_⟩, ?_⟩
    · intro e he f hle
      have hed : monDeg e ≤ D := (mem_Mons_iff n D e).1 (hsub he)
      have hfM : f ∈ Mons n D := (mem_Mons_iff n D f).2
        (le_trans (monDeg_le_of_monLe hle) hed)
      exact hc.2 e he f hfM hle
    · intro e he
      exact (mem_Mons_iff n D e).1 (hsub he)
  · rintro ⟨⟨h0, hdiv⟩, hdeg⟩
    refine ⟨?_, (divsetCheck_eq_true_iff n D X).2 ⟨h0, ?_⟩⟩
    · intro e he
      exact (mem_Mons_iff n D e).2 (hdeg e he)
    · intro e he f hfM hle
      exact hdiv e he f hle

/-! ## Graph, `X_1`, `D(X)`, `vm(G(X))` -/

/-- Filter a finset by a Boolean predicate. -/
def filterB {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Bool) : Finset α :=
  s.filter (fun x => p x = true)

theorem mem_filterB {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Bool) (x : α) :
    x ∈ filterB s p ↔ x ∈ s ∧ p x = true := by
  unfold filterB
  rw [Finset.mem_filter]

def divsetD {n : Nat} (X : Finset (Fin n → Nat)) : Nat :=
  (filterB X (fun e => decide (2 ≤ monDeg e))).card

def divsetX1 {n : Nat} (X : Finset (Fin n → Nat)) : Nat :=
  (filterB X (fun e => decide (monDeg e = 1))).card

/-- A monomial `w` is a graph vertex iff it is a nonzero member of `X` with a
nonzero partner `y ∈ X` such that `w + y ∈ X`. -/
def isVertex {n : Nat} (X : Finset (Fin n → Nat)) (w : Fin n → Nat) : Bool :=
  decide (w ∈ X) && decide (w ≠ zeroMon) &&
  decide (0 < (filterB X
    (fun y => decide (y ≠ zeroMon) && decide (w + y ∈ X))).card)

theorem isVertex_eq_true_iff {n : Nat} (X : Finset (Fin n → Nat))
    (w : Fin n → Nat) :
    isVertex X w = true ↔
      w ∈ X ∧ w ≠ zeroMon ∧ ∃ y ∈ X, y ≠ zeroMon ∧ w + y ∈ X := by
  unfold isVertex
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hw, hne⟩, hpos⟩
    refine ⟨hw, hne, ?_⟩
    rw [Finset.card_pos] at hpos
    obtain ⟨y, hy⟩ := hpos
    obtain ⟨hyX, hp⟩ := (mem_filterB X _ y).1 hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨y, hyX, hp.1, hp.2⟩
  · rintro ⟨hw, hne, y, hyX, hyne, hsum⟩
    refine ⟨⟨hw, hne⟩, ?_⟩
    rw [Finset.card_pos]
    exact ⟨y, (mem_filterB X _ y).2 ⟨hyX, by simp [hyne, hsum]⟩⟩

/-- Vertex set of the divset graph `G(X)`. -/
def divsetVertexSet {n : Nat} (X : Finset (Fin n → Nat)) :
    Finset (Fin n → Nat) :=
  filterB X (fun w => isVertex X w)

theorem mem_divsetVertexSet {n : Nat} (X : Finset (Fin n → Nat))
    (w : Fin n → Nat) :
    w ∈ divsetVertexSet X ↔
      w ∈ X ∧ w ≠ zeroMon ∧ ∃ y ∈ X, y ≠ zeroMon ∧ w + y ∈ X := by
  unfold divsetVertexSet
  rw [mem_filterB]
  constructor
  · rintro ⟨_, hv⟩
    exact (isVertex_eq_true_iff X w).1 hv
  · intro h
    exact ⟨h.1, (isVertex_eq_true_iff X w).2 h⟩

/-- The vertices of `G(X)` as a duplicate-free list. -/
def divsetVertexList (n D : Nat) (X : Finset (Fin n → Nat)) :
    List (Fin n → Nat) :=
  ((monList n D).filter (fun w => isVertex X w)).eraseDups

theorem divsetVertexList_nodup (n D : Nat) (X : Finset (Fin n → Nat)) :
    (divsetVertexList n D X).Nodup :=
  List.nodup_eraseDups

theorem mem_divsetVertexList_imp (n D : Nat) (X : Finset (Fin n → Nat))
    {w : Fin n → Nat} (hw : w ∈ divsetVertexList n D X) :
    isVertex X w = true := by
  unfold divsetVertexList at hw
  rw [List.mem_eraseDups, List.mem_filter] at hw
  exact hw.2

theorem mem_divsetVertexList_iff (n D : Nat) (X : Finset (Fin n → Nat))
    (hdeg : ∀ e ∈ X, monDeg e ≤ D) (w : Fin n → Nat) :
    w ∈ divsetVertexList n D X ↔ isVertex X w = true := by
  unfold divsetVertexList
  rw [List.mem_eraseDups, List.mem_filter]
  constructor
  · rintro ⟨_, hw⟩; exact hw
  · intro hw
    refine ⟨?_, hw⟩
    rw [mem_monList_iff]
    have hwX : w ∈ X := ((isVertex_eq_true_iff X w).1 hw).1
    exact hdeg w hwX

/-- `vm(G(X))`: maximum number of vertices covered by a loopy matching of
`G(X)`, computed by the exact subset dynamic program `dvsVmDP` on the vertex
list of `G(X)`. -/
def divsetVM (n D : Nat) (X : Finset (Fin n → Nat)) : Nat :=
  let V := divsetVertexList n D X
  dvsVmDP V.length
    (fun a => decide (V.getD a zeroMon + V.getD a zeroMon ∈ X))
    (fun a b => decide (V.getD a zeroMon + V.getD b zeroMon ∈ X))

def divsetNV1 {n : Nat} (X : Finset (Fin n → Nat)) : Nat :=
  (filterB (divsetVertexSet X) (fun v => decide (monDeg v = 1))).card

/-- The e-tame margin `(|X_1|+1)·vm(G(X)) - 2|D(X)|`, as an integer. -/
def divsetMargin (n D : Nat) (X : Finset (Fin n → Nat)) : Int :=
  ((divsetX1 X + 1 : Nat) : Int) * (divsetVM n D X : Int) - 2 * (divsetD X : Int)

/-- Active divset: nonempty `X_1` and `D(X)`, and every degree-one monomial of
`X` occurs as a vertex of `G(X)`. -/
def activeBool {n : Nat} (X : Finset (Fin n → Nat)) : Bool :=
  decide (0 < divsetX1 X) && decide (0 < divsetD X) &&
  (divsetNV1 X == divsetX1 X)

/-- Wild divset: `(|X_1|+1) vm(G(X)) < 2|D(X)|`. -/
def wildBool (n D : Nat) (X : Finset (Fin n → Nat)) : Bool :=
  decide ((divsetX1 X + 1) * divsetVM n D X < 2 * divsetD X)

/-! ## Linear residue injection -/

/-- Sum `Σ_i a_i e_i` of coefficient products. -/
def dotSum {n : Nat} (a e : Fin n → Nat) : Nat :=
  natSum ((List.finRange n).map (fun i => a i * e i))

/-- Residue of the linear form `Σ a_i e_i` modulo `m`. -/
def residueSum {n : Nat} (a : Fin n → Nat) (e : Fin n → Nat) (m : Nat) : Nat :=
  dotSum a e % m

/-- All coefficient vectors of length `n` with entries in `{0,…,m-1}`. -/
def allCoeffs (n m : Nat) : List (Fin n → Nat) :=
  (dvsAllVecsRange m n).map (fun l i => l.getD i.val 0)

/-- Existence of a linear residue injection `ℤ^n → ℤ/m` on `X`, in the
coefficient-residue representation `φ(e) = Σ_i a_i e_i mod m`. -/
def HasInjection (n m : Nat) (X : Finset (Fin n → Nat)) : Prop :=
  ∃ a ∈ allCoeffs n m,
    ∀ u ∈ X, ∀ v ∈ X, residueSum a u m = residueSum a v m → u = v

/-- Boolean injection test: some coefficient vector makes the residue map
injective on `X` (checked by `|image| = |X|`). -/
def injectionCheck (n m : Nat) (X : Finset (Fin n → Nat)) : Bool :=
  (allCoeffs n m).any
    (fun a => decide ((X.image (fun e => residueSum a e m)).card = X.card))

theorem injectionCheck_eq_true_iff (n m : Nat) (X : Finset (Fin n → Nat)) :
    injectionCheck n m X = true ↔ HasInjection n m X := by
  unfold injectionCheck HasInjection
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, ?_⟩
    have hcard : (X.image (fun e => residueSum a e m)).card = X.card :=
      of_decide_eq_true h
    have hinj : Set.InjOn (fun e => residueSum a e m) (X : Set (Fin n → Nat)) :=
      Finset.card_image_iff.1 hcard
    intro u hu v hv heq
    exact hinj hu hv heq
  · rintro ⟨a, ha, hinj⟩
    refine ⟨a, ha, ?_⟩
    apply decide_eq_true
    exact Finset.card_image_iff.2 (fun u hu v hv heq => hinj u hu v hv heq)

/-- Search for the least injective modulus starting at `m` with bounded fuel. -/
def searchInjMod (n : Nat) (X : Finset (Fin n → Nat)) :
    Nat → Nat → Option Nat
  | _, 0 => none
  | m, fuel + 1 =>
      if injectionCheck n m X then some m
      else searchInjMod n X (m + 1) fuel

/-- The minimal injective modulus `m_0`, searching from `|X|` with fuel 50. -/
def minInjMod (n : Nat) (X : Finset (Fin n → Nat)) : Option Nat :=
  searchInjMod n X X.card 50

/-- The RIT test at the minimal injective modulus `m_0`:
`(|X_1|+1+(m_0-|X|)) vm(G(X)) ≥ 2|D(X)|`. -/
def ritmAtMinBool (n D : Nat) (X : Finset (Fin n → Nat)) : Bool :=
  match minInjMod n X with
  | none => false
  | some m0 =>
      decide ((divsetX1 X + 1 + (m0 - X.card)) * divsetVM n D X ≥ 2 * divsetD X)

/-! ## Aggregate box summary -/

def divsetBoxAll (n D : Nat) : Finset (Finset (Fin n → Nat)) :=
  allDivsetsBox n D

def divsetBoxActive (n D : Nat) : Finset (Finset (Fin n → Nat)) :=
  filterB (divsetBoxAll n D) (fun X => activeBool X)

def divsetBoxWild (n D : Nat) : Finset (Finset (Fin n → Nat)) :=
  filterB (divsetBoxActive n D) (fun X => wildBool n D X)

structure DivsetBoxSummary where
  total : Nat
  active : Nat
  tame : Nat
  wild : Nat
  wildFailInj : Nat
  injective : Nat
  injViolations : Nat
  ritmViolations : Nat
deriving DecidableEq, Repr

/-- A compact certificate row for one divset box `(n,D)`. -/
structure DivsetBoxRow where
  n : Nat
  D : Nat
  total : Nat
  active : Nat
  tame : Nat
  wild : Nat
  wildFailInj : Nat
  injective : Nat
  injViolations : Nat
  ritmViolations : Nat
deriving DecidableEq, Repr

def DivsetBoxRow.summary (r : DivsetBoxRow) : DivsetBoxSummary :=
  ⟨r.total, r.active, r.tame, r.wild, r.wildFailInj, r.injective,
    r.injViolations, r.ritmViolations⟩

/-- One row of the minimal-injective-modulus gap histogram. -/
structure RitmHistRow where
  gap : Nat
  count : Nat
deriving DecidableEq, Repr

def divsetBoxSpecs : List (Nat × Nat) := [(2, 6), (3, 3), (4, 2), (2, 7)]

def divsetWildBoxes : List (Nat × Nat) := [(2, 6), (3, 3), (4, 2)]

def divsetTameBoxes : List (Nat × Nat) := [(2, 6), (3, 3), (2, 7)]

/-- Injective divsets with `|D(X)| > 0` counted by `prop:injective-tame`
(the `n ≠ 4` scope matches the reference checker; the paper counts only the
boxes `(2,6)`, `(3,3)`, `(2,7)`). -/
def injCountPred (n : Nat) (X : Finset (Fin n → Nat)) : Bool :=
  decide (n ≠ 4) && decide (0 < divsetD X) && injectionCheck n X.card X

/-- Injective divsets violating the tameness inequality. -/
def injViolationPred (n D : Nat) (X : Finset (Fin n → Nat)) : Bool :=
  injCountPred n X && wildBool n D X

/-- Exact box summary evaluator mirroring `summary_box` of
`research/formalization-paper32/verify_divset32.py`.  The `injective` and
`injViolations` fields follow the checker scope `n ≠ 4` because the reference
checker tests residue injection only in dimensions 2 and 3 (the paper's
`prop:injective-tame` concerns only the boxes `(2,6)`, `(3,3)`, `(2,7)`). -/
def divsetBoxSummary (n D : Nat) : DivsetBoxSummary :=
  let all := divsetBoxAll n D
  let act := divsetBoxActive n D
  let wild := divsetBoxWild n D
  ⟨all.card,
   act.card,
   (filterB act (fun X => !(wildBool n D X))).card,
   wild.card,
   (filterB wild (fun X => !(injectionCheck n X.card X))).card,
   (filterB all (injCountPred n)).card,
   (filterB all (injViolationPred n D)).card,
   (filterB wild (fun X => !(injectionCheck n X.card X) &&
      !(ritmAtMinBool n D X))).card⟩

/-- Number of wild active divsets of gap `g` in box `(n,D)`. -/
def ritmGapCount (n D g : Nat) : Nat :=
  (filterB (divsetBoxWild n D)
    (fun X => minInjMod n X == some (X.card + g))).card

end NumericalSemigroup.Paper32Audit
