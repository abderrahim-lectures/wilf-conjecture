import NumericalSemigroup.Depth7Capacity

/-!
# Depth-seven small-`n` strata and support foundation (Paper 5, `lem:d7n345`)

This module formalizes the finite-model foundation for the depth-seven
small-`n` range (`q = 7`, `p_6 = 0`, `n ∈ {3,4,5}`):

* the exact rational `α = ρ/m` cell partition (24 cells built from the
  breakpoints `{k/d : 1 ≤ d ≤ 6}`);
* the finite profile enumeration (15 + 35 + 70 = 120 profiles);
* the multiset-type variable blocks `x_{τ,j}` and active `β`-pairs
  `(r,j)` of the type/level/band relaxation;
* the support pattern `z` selected by the strata `A_{u,r}(S)` of a
  numerical semigroup `S`;
* the exact big-`M` capacity rows of Lemma `lem:d7n345`, proved to hold
  for the strata of every numerical semigroup from
  `GeneralProfilesD7.capacity_ineq_of_nonempty` and
  `GeneralProfilesD7.beta_sum_le`;
* a generic binary branch-tree interface showing that a tree branching on
  support variables covers every support assignment when all leaves pass
  their local test.

All arithmetic in the finite model uses `Nat` / `Int` only (no floating
point, no `native_decide`).
-/

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

/-! ## 1. Rational cells for `α = ρ/m` -/

/-- A cell of the `α`-partition.  For an open cell `(λ, μ)` we store both
endpoints `ln/ld = λ < μ = rn/rd`; for a point cell `λ = μ`.
`en/ed` is the open-cell rounding correction (`0` on point cells). -/
structure Cell where
  isOpen : Bool
  ln : Nat
  ld : Nat
  rn : Nat
  rd : Nat
  en : Nat
  ed : Nat
  deriving Repr, DecidableEq

/-- The 24 exact cells of `[0,1)`, in the order used by
`research/general-profiles/q7_small_lp_exact.py`: for each consecutive
pair of breakpoints, the closed point at the left endpoint followed by
the open interval between them. -/
def cells : List Cell :=
  [ { isOpen := false, ln := 0, ld := 1, rn := 0, rd := 1, en := 0, ed := 1 },
    { isOpen := true,  ln := 0, ld := 1, rn := 1, rd := 6, en := 1, ed := 1 },
    { isOpen := false, ln := 1, ld := 6, rn := 1, rd := 6, en := 0, ed := 1 },
    { isOpen := true,  ln := 1, ld := 6, rn := 1, rd := 5, en := 1, ed := 6 },
    { isOpen := false, ln := 1, ld := 5, rn := 1, rd := 5, en := 0, ed := 1 },
    { isOpen := true,  ln := 1, ld := 5, rn := 1, rd := 4, en := 1, ed := 5 },
    { isOpen := false, ln := 1, ld := 4, rn := 1, rd := 4, en := 0, ed := 1 },
    { isOpen := true,  ln := 1, ld := 4, rn := 1, rd := 3, en := 1, ed := 4 },
    { isOpen := false, ln := 1, ld := 3, rn := 1, rd := 3, en := 0, ed := 1 },
    { isOpen := true,  ln := 1, ld := 3, rn := 2, rd := 5, en := 1, ed := 3 },
    { isOpen := false, ln := 2, ld := 5, rn := 2, rd := 5, en := 0, ed := 1 },
    { isOpen := true,  ln := 2, ld := 5, rn := 1, rd := 2, en := 1, ed := 5 },
    { isOpen := false, ln := 1, ld := 2, rn := 1, rd := 2, en := 0, ed := 1 },
    { isOpen := true,  ln := 1, ld := 2, rn := 3, rd := 5, en := 1, ed := 2 },
    { isOpen := false, ln := 3, ld := 5, rn := 3, rd := 5, en := 0, ed := 1 },
    { isOpen := true,  ln := 3, ld := 5, rn := 2, rd := 3, en := 1, ed := 5 },
    { isOpen := false, ln := 2, ld := 3, rn := 2, rd := 3, en := 0, ed := 1 },
    { isOpen := true,  ln := 2, ld := 3, rn := 3, rd := 4, en := 1, ed := 3 },
    { isOpen := false, ln := 3, ld := 4, rn := 3, rd := 4, en := 0, ed := 1 },
    { isOpen := true,  ln := 3, ld := 4, rn := 4, rd := 5, en := 1, ed := 4 },
    { isOpen := false, ln := 4, ld := 5, rn := 4, rd := 5, en := 0, ed := 1 },
    { isOpen := true,  ln := 4, ld := 5, rn := 5, rd := 6, en := 1, ed := 5 },
    { isOpen := false, ln := 5, ld := 6, rn := 5, rd := 6, en := 0, ed := 1 },
    { isOpen := true,  ln := 5, ld := 6, rn := 1, rd := 1, en := 1, ed := 6 } ]

def cellAt (i : Nat) : Cell :=
  cells.getD i { isOpen := false, ln := 0, ld := 1, rn := 0, rd := 1, en := 0, ed := 1 }

/-- Membership of `α = ρ/m` in a cell, written without rationals. -/
def Cell.Contains (c : Cell) (ρ m : Nat) : Prop :=
  if c.isOpen then c.ln * m < ρ * c.ld ∧ ρ * c.rd < c.rn * m
  else ρ * c.ld = c.ln * m

/-- Computable boolean version of `Cell.Contains`. -/
def Cell.containsB (c : Cell) (ρ m : Nat) : Bool :=
  if c.isOpen then decide (c.ln * m < ρ * c.ld ∧ ρ * c.rd < c.rn * m)
  else decide (ρ * c.ld = c.ln * m)

lemma Cell.containsB_iff (c : Cell) (ρ m : Nat) :
    c.containsB ρ m = true ↔ c.Contains ρ m := by
  cases c
  simp only [Cell.containsB, Cell.Contains]
  split <;> simp

/-- Every `α = ρ/m ∈ [0,1)` lies in one of the 24 cells. -/
theorem cells_cover (ρ m : Nat) (_hm : 0 < m) (hρ : ρ < m) :
    ∃ c ∈ cells, c.Contains ρ m := by
  -- Reduce to a finite linear disjunction and discharge by `omega`.
  have hany : cells.any (fun c => c.containsB ρ m) = true := by
    unfold cells
    simp only [List.any_cons, List.any_nil, Cell.containsB, decide_eq_true_eq,
      Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true, if_false, if_true]
    omega
  exact List.any_eq_true.mp hany |>.imp (fun c hc => ⟨hc.1, (Cell.containsB_iff c ρ m).mp hc.2⟩)

/-- Cell-count sanity check. -/
theorem cells_length : cells.length = 24 := rfl

/-! ## 2. Profiles and multiset-type blocks -/

/-- Level count `b_u` of `B = Pleft \ {m}` from the 5-entry profile `p`. -/
def bCount (p : List Nat) (u : Nat) : Nat :=
  if u = 1 then p.getD 0 0 - 1
  else if u ≤ 5 then p.getD (u - 1) 0 else 0

/-- Supported levels of `B` (those with positive `b_u`). -/
def supp (p : List Nat) : List Nat :=
  ([1,2,3,4,5]).filter (fun u => 0 < bCount p u)

/-- All nondecreasing length-`k` combinations with repetition from
`levels`, in lexicographic order. -/
def enumCWR : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | u :: us, k + 1 =>
      (List.range (k + 2)).flatMap (fun i =>
        let c := k + 1 - i
        (enumCWR us (k + 1 - c)).map (fun rest => List.replicate c u ++ rest))

/-- Capacity `c_τ = ∏_u C(b_u + n_u - 1, n_u)` of a multiset type `cu`. -/
def capOf (p : List Nat) (cu : List Nat) : Nat :=
  (List.range 5).foldl (fun acc i =>
    let u := i + 1
    let k := cu.count u
    if k = 0 then acc
    else acc * Nat.choose (bCount p u + k - 1) k) 1

/-- Floor of `c * num/den` for a signed integer `c` and naturals. -/
def floorMul (num den : Nat) (c : Int) : Int :=
  if c ≥ 0 then Int.ofNat ((c.toNat * num) / den)
  else - Int.ofNat ((((-c).toNat * num + den - 1) / den))

/-- Ceiling of the positive rational `num/den`. -/
def ceilPos (num den : Nat) : Nat := (num + den - 1) / den

/-- A multiset-type variable block: length `r`, allowable levels `[lo,hi]`,
and multiplicity capacity `cap`. -/
structure TypeInfo where
  r : Nat
  lo : Nat
  hi : Nat
  cap : Nat
  deriving Repr, DecidableEq

/-- Exact type list of the `q = 7` LP model for profile `p` and cell `c`.
The lower bound `tmin` uses `λ` on the left when `n_1+1-r ≥ 0` and the
right endpoint `μ` when `n_1+1-r < 0`; the upper bound uses `λ`. -/
def typesOf (p : List Nat) (c : Cell) : List TypeInfo :=
  let levs := supp p
  (List.range 6).flatMap (fun i =>
    let r := i + 2
    (enumCWR levs r).filterMap (fun cu =>
      let cap := capOf p cu
      if cap = 0 then none
      else
        let n1 := cu.count 1
        let S := cu.sum
        let c1 : Int := Int.ofNat n1 + 1 - Int.ofNat r
        let tmin : Int := Int.ofNat S +
          (if c1 ≥ 0 then floorMul c.ln c.ld c1 else floorMul c.rn c.rd c1)
        let tmax : Int := Int.ofNat S +
          Int.ofNat (ceilPos (r * c.ld - (r - 1) * c.ln) c.ld) - 1
        let loI : Int := max (max (Int.ofNat r) tmin) 2
        let hiI : Int := min 7 tmax
        if loI ≤ hiI then
          some { r := r, lo := loI.toNat, hi := hiI.toNat, cap := cap }
        else none))

/-- `h_1^{(w)} = ∑_{1 ≤ j ≤ min(w,5)} b_j`. -/
def H1 (p : List Nat) (w : Nat) : Nat :=
  let limit := min w 5
  (List.range limit).foldl (fun acc i => acc + bCount p (i + 1)) 0

/-- `K_7(n) = 6 n(n-1) + C(n+5,6) - n^2`. -/
def Kfun (n : Nat) : Int :=
  (n * (n - 1) * 6 : Nat) + Nat.choose (n + 5) 6 - (n * n : Nat)

/-- `L_p = ∑_{j=1}^5 (j-1) p_j`. -/
def LpFun (p : List Nat) : Nat :=
  (List.range 5).foldl (fun acc i => acc + i * p.getD i 0) 0

/-- The big-`M` constant used in the support rows. -/
def Mbig (n : Nat) : Nat :=
  Nat.choose n 2 + Nat.choose (n + 1) 3 + Nat.choose (n + 2) 4 +
    Nat.choose (n + 3) 5 + Nat.choose (n + 4) 6 + Nat.choose (n + 5) 7 +
    (n - 1) + 10

/-- Does a type list have a variable at length `r`, level `j`? -/
def bvNonempty (types : List TypeInfo) (r j : Nat) : Bool :=
  types.any (fun t => t.r == r && t.lo ≤ j && j ≤ t.hi)

/-- Active `β`-pairs `(r,j)` in the order `r = 2..7`, `j = r..7`. -/
def pairsOf (p : List Nat) (c : Cell) : List (Nat × Nat) :=
  (List.range 6).flatMap (fun i =>
    let r := i + 2
    (List.range (8 - r)).filterMap (fun k =>
      let j := r + k
      if bvNonempty (typesOf p c) r j then some (r, j) else none))

/-- Membership characterization of `pairsOf`: pairs `(r,j)` are `r = 2..7`,
`r ≤ j ≤ 7` with a variable at length `r`, level `j`. -/
lemma mem_pairsOf_iff (p : List Nat) (c : Cell) (r j : Nat) :
    (r, j) ∈ pairsOf p c ↔
      2 ≤ r ∧ r ≤ 7 ∧ r ≤ j ∧ j ≤ 7 ∧
        bvNonempty (typesOf p c) r j = true := by
  unfold pairsOf
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hfil⟩
    rw [List.mem_filterMap] at hfil
    rcases hfil with ⟨k, hk, hsome⟩
    have hir : i < 6 := List.mem_range.mp hi
    have hkr : k < 8 - (i + 2) := List.mem_range.mp hk
    by_cases hb : bvNonempty (typesOf p c) (i + 2) (i + 2 + k) = true
    · simp only [hb, if_true, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · omega
      · omega
      · have h1' : r = i + 2 := h1.symm
        have h2' : j = i + 2 + k := h2.symm
        rw [h1', h2']
        exact hb
    · have hb' : bvNonempty (typesOf p c) (i + 2) (i + 2 + k) = false :=
        Bool.eq_false_iff.mpr hb
      simp only [hb', Bool.false_eq_true, if_false] at hsome
      exact absurd hsome (by simp)
  · rintro ⟨hr2, hr7, hrj, hj7, hb⟩
    refine ⟨r - 2, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · rw [List.mem_filterMap]
      refine ⟨j - r, ?_, ?_⟩
      · rw [List.mem_range]; omega
      · have h1 : r - 2 + 2 = r := by omega
        have h2 : r + (j - r) = j := by omega
        simp [h1, h2, hb]

/-- The strata indexing the support rows: the primitive strata `(u,1)`
with `b_u > 0`, followed by the active `β`-pairs `(r,j)`. -/
def strataOf (p : List Nat) (c : Cell) : List (Nat × Nat) :=
  ((supp p).map (fun u => (u, 1))) ++
    ((pairsOf p c).map (fun q => (q.2, q.1)))

/-! ## 3. Profile enumeration -/

/-- All profiles `[p1,p2,p3,p4,p5]` with `p1 ≥ 1` and `p1+...+p5 = n`. -/
def profilesOf (n : Nat) : List (List Nat) :=
  (List.range (n + 1)).flatMap (fun p1 =>
   (List.range (n + 1)).flatMap (fun p2 =>
    (List.range (n + 1)).flatMap (fun p3 =>
     (List.range (n + 1)).flatMap (fun p4 =>
      (List.range (n + 1)).filterMap (fun p5 =>
        if 1 ≤ p1 ∧ p1 + p2 + p3 + p4 + p5 = n then
          some [p1, p2, p3, p4, p5]
        else none)))))

lemma mem_profilesOf_iff (n : Nat) (p : List Nat) :
    p ∈ profilesOf n ↔
      p.length = 5 ∧ 1 ≤ p.getD 0 0 ∧
        p.getD 0 0 + p.getD 1 0 + p.getD 2 0 + p.getD 3 0 + p.getD 4 0 = n := by
  constructor
  · intro h
    unfold profilesOf at h
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
    obtain ⟨p1, hp1, p2, hp2, p3, hp3, p4, hp4, p5, hp5, hEq⟩ := h
    by_cases hc : 1 ≤ p1 ∧ p1 + p2 + p3 + p4 + p5 = n
    · rw [if_pos hc] at hEq
      simp only [Option.some.injEq] at hEq
      subst hEq
      simp [hc.1, hc.2]
    · rw [if_neg hc] at hEq
      exact absurd hEq (by simp)
  · intro h
    have hlen : p.length = 5 := h.1
    rcases p with _ | ⟨a, p1⟩
    · simp at hlen
    rcases p1 with _ | ⟨b, p2⟩
    · simp at hlen
    rcases p2 with _ | ⟨c, p3⟩
    · simp at hlen
    rcases p3 with _ | ⟨d, p4⟩
    · simp at hlen
    rcases p4 with _ | ⟨e, p5⟩
    · simp at hlen
    rcases p5 with _ | ⟨f, p6⟩
    · simp only [List.getD_cons_zero, List.getD_cons_succ] at h
      rcases h with ⟨_, h1, hsum⟩
      unfold profilesOf
      simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
      refine ⟨a, by omega, b, by omega, c, by omega, d, by omega, e, by omega, ?_⟩
      rw [if_pos ⟨h1, hsum⟩]
    · simp at hlen


/-! ## 4. Generic binary support-branch trees -/

/-- A binary branching tree on support variables; leaves carry data `α`. -/
inductive BTree (α : Type) where
  | leaf : α → BTree α
  | branch : Nat → BTree α → BTree α → BTree α

/-- Evaluate the leaf selected by a support assignment `z : Nat → Bool`. -/
def BTree.eval {α : Type} : BTree α → (Nat → Bool) → α
  | BTree.leaf a, _ => a
  | BTree.branch i l r, z => if z i then BTree.eval r z else BTree.eval l z

/-- The list of fixed `(variable, value)` pairs along the path selected by `z`. -/
def BTree.path {α : Type} : BTree α → (Nat → Bool) → List (Nat × Bool) → List (Nat × Bool)
  | BTree.leaf _, _, fixed => fixed
  | BTree.branch i l r, z, fixed =>
      if z i then BTree.path r z (fixed ++ [(i, true)])
      else BTree.path l z (fixed ++ [(i, false)])

/-- Check every leaf against a predicate using the path's fixed assignments. -/
def BTree.check {α : Type} (P : List (Nat × Bool) → α → Prop) :
    BTree α → List (Nat × Bool) → Prop
  | BTree.leaf a, fixed => P fixed a
  | BTree.branch i l r, fixed =>
      BTree.check P l (fixed ++ [(i, false)]) ∧
        BTree.check P r (fixed ++ [(i, true)])

/-- Helper: path fixed assignments are always consistent with the evaluated `z`. -/
lemma BTree.path_consistent {α : Type} (t : BTree α) (z : Nat → Bool)
    (fixed : List (Nat × Bool))
    (hcons : ∀ q ∈ fixed, z q.1 = q.2) :
    ∀ q ∈ t.path z fixed, z q.1 = q.2 := by
  induction t generalizing fixed with
  | leaf a => exact hcons
  | branch i l r ihl ihr =>
      simp only [BTree.path]
      by_cases hzi : z i = true
      · simp only [hzi, if_true]
        apply ihr
        intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | hq
        · exact hcons q hq
        · subst hq; exact hzi
      · have hzi' : z i = false := Bool.eq_false_iff.mpr (by simpa using hzi)
        simp only [hzi', Bool.false_eq_true, if_false]
        apply ihl
        intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | hq
        · exact hcons q hq
        · subst hq; exact hzi'

/-- **Branch-tree coverage**: if every leaf passes its local predicate under the
path's fixed assignments, then every support assignment reaches a leaf whose
predicate holds for the actual path. -/
theorem BTree.check_sound {α : Type} (P : List (Nat × Bool) → α → Prop)
    (t : BTree α) (fixed : List (Nat × Bool))
    (hcheck : t.check P fixed) (z : Nat → Bool)
    (hcons : ∀ q ∈ fixed, z q.1 = q.2) :
    P (t.path z fixed) (t.eval z) := by
  induction t generalizing fixed with
  | leaf a => exact hcheck
  | branch i l r ihl ihr =>
      simp only [BTree.check] at hcheck
      rcases hcheck with ⟨hl, hr⟩
      by_cases hzi : z i = true
      · have hpath : (BTree.branch i l r).path z fixed =
            r.path z (fixed ++ [(i, true)]) := by
          simp [BTree.path, hzi]
        have heval : (BTree.branch i l r).eval z = r.eval z := by
          simp [BTree.eval, hzi]
        rw [hpath, heval]
        apply ihr
        · exact hr
        · intro q hq
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | hq
          · exact hcons q hq
          · subst hq; exact hzi
      · have hzi' : z i = false := Bool.eq_false_iff.mpr (by simpa using hzi)
        have hpath : (BTree.branch i l r).path z fixed =
            l.path z (fixed ++ [(i, false)]) := by
          simp [BTree.path, hzi']
        have heval : (BTree.branch i l r).eval z = l.eval z := by
          simp [BTree.eval, hzi']
        rw [hpath, heval]
        apply ihl
        · exact hl
        · intro q hq
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | hq
          · exact hcons q hq
          · subst hq; exact hzi'

/-- Corollary: a checked tree from the empty context covers every support
assignment by one of its leaves. -/
theorem BTree.check_covers {α : Type} (P : List (Nat × Bool) → α → Prop)
    (t : BTree α) (hcheck : t.check P []) (z : Nat → Bool) :
    P (t.path z []) (t.eval z) :=
  BTree.check_sound P t [] hcheck z (by simp)

/-! ## 5. Depth-seven strata, profiles, and support patterns -/

/-- The five-entry left profile of `S` at depth seven with `p_6 = 0`. -/
def profileOf (S : NS) : List Nat :=
  [S.p 1, S.p 2, S.p 3, S.p 4, S.p 5]

lemma p_one_pos (S : NS) (hq : 2 ≤ S.q) : 1 ≤ S.p 1 := by
  unfold NS.p
  rw [Depth5Gen.Plevel_one_eq hq]
  exact Finset.card_pos.mpr ⟨S.mult, Finset.mem_insert_self S.mult (S.Xlevel 1)⟩

lemma Plevel_lt_conductor7 {S : NS} (hq : S.q = 7) {j : ℕ}
    (hj1 : 1 ≤ j) (hj6 : j ≤ 6) {x : ℕ} (hx : x ∈ S.Plevel j) :
    x < S.conductor := by
  have hlev := ((S.mem_Plevel).1 hx).2.1
  have hup := hlev.2
  have hc := S.conductor_eq_q_mul_sub_rho
  have hmul : (j + 1) * S.mult ≤ 7 * S.mult := Nat.mul_le_mul_right _ (by omega)
  rw [hc, hq]
  omega

lemma Xlevel_inter_Pleft_eq7 {S : NS} (hq : S.q = 7) {j : ℕ}
    (hj2 : 2 ≤ j) (hj6 : j ≤ 6) :
    S.Xlevel j ∩ S.Pleft = S.Plevel j := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hxX, hxP⟩
    exact (S.mem_Plevel).2 ⟨Xlevel_mem_S hxX, ((S.mem_Xlevel).1 hxX).2,
      ((S.mem_Pleft).1 hxP).1⟩
  · intro hx
    rcases (S.mem_Plevel).1 hx with ⟨hxS, hlev, hxprimMem⟩
    have hprim := (S.mem_primitives).1 hxprimMem
    apply Finset.mem_inter.mpr
    constructor
    · apply (S.mem_Xlevel).2
      refine ⟨(S.mem_apery).2 ⟨hxS, ?_⟩, hlev⟩
      by_cases hlt : x < S.mult
      · exact Or.inl hlt
      · right
        intro hsub
        have hj : 2 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right _ hj2
        have hlow := hlev.1
        have := S.rho_lt_mult
        have hpos : 0 < x - S.mult := by omega
        exact hprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos
          (by omega : x = S.mult + (x - S.mult))
    · exact (S.mem_Pleft).2 ⟨hxprimMem, Plevel_lt_conductor7 hq (by omega) hj6 hx⟩

/-- Every left primitive lies in exactly one of the levels `1..6`. -/
lemma Pleft_eq_biUnion_Plevel7 {S : NS} (hq : S.q = 7) :
    S.Pleft = (Finset.Icc 1 6).biUnion S.Plevel := by
  ext x
  constructor
  · intro hx
    rcases (S.mem_Pleft).1 hx with ⟨hxprimMem, hxltc⟩
    have hxprim := (S.mem_primitives).1 hxprimMem
    have hxS := hxprim.1
    have hxpos := hxprim.2.1
    let j := (x + S.rho) / S.mult
    have hm := S.mult_pos
    have hdiv := Nat.div_add_mod (x + S.rho) S.mult
    have hmod := Nat.mod_lt (x + S.rho) hm
    have hj : j * S.mult + (x + S.rho) % S.mult = x + S.rho := by
      simpa [j, Nat.mul_comm] using hdiv
    have hxceq : S.conductor = 7 * S.mult - S.rho := by
      rw [S.conductor_eq_q_mul_sub_rho, hq]
    have hjlt : j < 7 := by
      rw [Nat.div_lt_iff_lt_mul hm]
      omega
    have hj1 : 1 ≤ j := by
      rw [Nat.le_div_iff_mul_le hm]
      have hmx : S.mult ≤ x := S.mult_le hxS hxpos
      simp only [one_mul]
      omega
    have hin : S.inLevel j x := by
      unfold NS.inLevel
      have := S.rho_lt_mult
      have hstep : (j + 1) * S.mult = j * S.mult + S.mult := by ring
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩,
      (S.mem_Plevel).2 ⟨hxS, hin, hxprimMem⟩⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hj' := Finset.mem_Icc.mp hj
    exact (S.mem_Pleft).2 ⟨(S.mem_Plevel).1 hxj |>.2.2,
      Plevel_lt_conductor7 hq hj'.1 hj'.2 hxj⟩

/-- `|Pleft|` in terms of the five-entry profile when `p_6 = 0`. -/
lemma Pleft_card_eq_profile7 {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    S.Pleft.card = S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 := by
  classical
  have hsum : (∑ j ∈ Finset.Icc 1 6, (S.Plevel j).card) =
      (S.Plevel 1).card + (S.Plevel 2).card + (S.Plevel 3).card +
        (S.Plevel 4).card + (S.Plevel 5).card + (S.Plevel 6).card := by
    norm_num [Finset.sum_Icc_succ_top]
  rw [Pleft_eq_biUnion_Plevel7 hq, Finset.card_biUnion]
  · rw [hsum]
    unfold NS.p at hp6 ⊢
    omega
  · intro i hi j hj hij
    exact Finset.disjoint_left.mpr (fun x hxi hxj =>
      hij (inLevel_unique ((S.mem_Plevel).1 hxi).2.1 ((S.mem_Plevel).1 hxj).2.1))

/-- `B = Pleft \ {m}` is contained in `Pleft`. -/
lemma Bset_subset_Pleft (S : NS) : Bset S ⊆ S.Pleft := Finset.erase_subset _ _

/-- Level number `(b + rho) / m` of an integer `b`. -/
def lvlOf (S : NS) (b : ℕ) : ℕ := (b + S.rho) / S.mult

lemma lvlOf_inLevel {S : NS} {x : ℕ} (hx : x ∈ S.apery) :
    S.inLevel (lvlOf S x) x := by
  unfold lvlOf
  set j := (x + S.rho) / S.mult
  have hm := S.mult_pos
  have hdiv := Nat.div_add_mod (x + S.rho) S.mult
  have hmod := Nat.mod_lt (x + S.rho) hm
  have hdiv' : j * S.mult + (x + S.rho) % S.mult = x + S.rho := by
    simpa [j, Nat.mul_comm] using hdiv
  unfold NS.inLevel
  have hstep : (j + 1) * S.mult = j * S.mult + S.mult := by ring
  constructor
  · apply Nat.sub_le_iff_le_add.mpr
    omega
  · apply Nat.lt_sub_iff_add_lt.mpr
    omega

lemma lvlOf_eq_of_inLevel {S : NS} {j x : ℕ} (h : S.inLevel j x) :
    lvlOf S x = j := by
  unfold lvlOf
  have hm := S.mult_pos
  have hlow : j * S.mult ≤ x + S.rho := by
    unfold NS.inLevel at h; omega
  have hup : x + S.rho < (j + 1) * S.mult := by
    unfold NS.inLevel at h; omega
  exact Nat.div_eq_of_lt_le hlow hup

lemma Bset_mem_apery {S : NS} {b : ℕ} (hb : b ∈ Bset S) : b ∈ S.apery := by
  have herase := Finset.mem_erase.mp hb
  have hbne : b ≠ S.mult := herase.1
  have hbP : b ∈ S.Pleft := herase.2
  have hb' := (S.mem_Pleft).1 hbP
  have hprim := (S.mem_primitives).1 hb'.1
  have hS := hprim.1
  have hpos := hprim.2.1
  have hge : S.mult ≤ b := S.mult_le hS hpos
  refine (S.mem_apery).2 ⟨hS, ?_⟩
  by_cases hlt : b < S.mult
  · exact Or.inl hlt
  · right
    intro hsub
    have hbgt : S.mult < b := by omega
    have hpossub : 0 < b - S.mult := by omega
    exact hprim.2.2 S.mult (b - S.mult) S.mult_mem hsub S.mult_pos hpossub
      (by omega : b = S.mult + (b - S.mult))

/-- Every element of `B` has level in `1..5` at depth seven with `p_6 = 0`. -/
lemma Bset_lvl_mem_Icc15 {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {b : ℕ} (hb : b ∈ Bset S) : lvlOf S b ∈ Finset.Icc 1 5 := by
  have hap := Bset_mem_apery hb
  have hin := lvlOf_inLevel hap
  have hbP : b ∈ S.Pleft := Bset_subset_Pleft S hb
  rw [Pleft_eq_biUnion_Plevel7 hq] at hbP
  rcases Finset.mem_biUnion.mp hbP with ⟨j, hj, hbPj⟩
  have hjle : j ≤ 6 := (Finset.mem_Icc.mp hj).2
  have hjge : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hlevj : S.inLevel j b := ((S.mem_Plevel).1 hbPj).2.1
  have hlj : lvlOf S b = j := lvlOf_eq_of_inLevel hlevj
  have hjne6 : j ≠ 6 := by
    intro hj6
    subst hj6
    have hcard : S.p 6 = (S.Plevel 6).card := rfl
    have hpos : 0 < (S.Plevel 6).card := Finset.card_pos.mpr ⟨b, hbPj⟩
    omega
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · omega
  · omega

/-- The level-`u` part of `B`. -/
def Bpart (S : NS) (u : ℕ) : Finset ℕ :=
  (Bset S).filter (fun b => lvlOf S b = u)

lemma mem_Bpart {S : NS} {u b : ℕ} :
    b ∈ Bpart S u ↔ b ∈ Bset S ∧ lvlOf S b = u := by
  unfold Bpart
  exact Finset.mem_filter

lemma Bpart_one_eq_Xlevel {S : NS} (hq : S.q = 7) :
    Bpart S 1 = S.Xlevel 1 := by
  ext b
  rw [mem_Bpart]
  constructor
  · rintro ⟨hbB, hb1⟩
    have hbP := Bset_subset_Pleft S hbB
    have hbne : b ≠ S.mult := by
      intro h; subst h
      have hmem := (Finset.mem_erase.mp hbB).1
      exact hmem rfl
    have hprim := ((S.mem_Pleft).1 hbP).1
    have hbS : b ∈ S := ((S.mem_primitives).1 hprim).1
    have hlev : S.inLevel 1 b := by
      have := lvlOf_inLevel (Bset_mem_apery hbB)
      rwa [hb1] at this
    have hP1 : b ∈ S.Plevel 1 := (S.mem_Plevel).2 ⟨hbS, hlev, hprim⟩
    have hp1 := Depth5Gen.Plevel_one_eq (S := S) (by omega : 2 ≤ S.q)
    rw [hp1] at hP1
    rcases Finset.mem_insert.mp hP1 with h | h
    · exact absurd h hbne
    · exact h
  · intro hbX
    have hq2 : 2 ≤ S.q := by omega
    have hbP : b ∈ S.Pleft := Depth5Gen.Xlevel_one_subset_Pleft hq2 hbX
    have hbne : b ≠ S.mult := by
      intro h; subst h; exact mult_not_mem_Xlevel_one S hbX
    have hbB : b ∈ Bset S := by
      unfold Bset
      exact Finset.mem_erase.mpr ⟨hbne, hbP⟩
    have hlev : S.inLevel 1 b := ((S.mem_Xlevel).1 hbX).2
    have hl : lvlOf S b = 1 := lvlOf_eq_of_inLevel hlev
    exact ⟨hbB, hl⟩

lemma Bpart_eq_Plevel {S : NS} (hq : S.q = 7) {u : ℕ} (hu2 : 2 ≤ u) (hu5 : u ≤ 5) :
    Bpart S u = S.Plevel u := by
  ext b
  rw [mem_Bpart]
  constructor
  · rintro ⟨hbB, hbu⟩
    have hbP := Bset_subset_Pleft S hbB
    have hprim := ((S.mem_Pleft).1 hbP).1
    have hbS : b ∈ S := ((S.mem_primitives).1 hprim).1
    have hlev : S.inLevel u b := by
      have := lvlOf_inLevel (Bset_mem_apery hbB)
      rwa [hbu] at this
    exact (S.mem_Plevel).2 ⟨hbS, hlev, hprim⟩
  · intro hbPu
    have hb' := (S.mem_Plevel).1 hbPu
    have hbS := hb'.1
    have hlev := hb'.2.1
    have hprim := hb'.2.2
    have hbne : b ≠ S.mult := by
      intro h; subst h
      have hlevm : S.inLevel 1 S.mult := by
        unfold NS.inLevel
        have := S.rho_lt_mult; have := S.mult_pos; omega
      have := inLevel_unique hlevm hlev
      omega
    have hbc : b < S.conductor := Plevel_lt_conductor7 hq (by omega) (by omega) hbPu
    have hbP : b ∈ S.Pleft := (S.mem_Pleft).2 ⟨hprim, hbc⟩
    have hbB : b ∈ Bset S := Finset.mem_erase.mpr ⟨hbne, hbP⟩
    exact ⟨hbB, lvlOf_eq_of_inLevel hlev⟩

lemma card_Bpart_one {S : NS} (hq : S.q = 7) :
    (Bpart S 1).card = S.p 1 - 1 := by
  have h := Bpart_one_eq_Xlevel hq
  rw [h]
  have hp1 : S.p 1 = (S.Xlevel 1).card + 1 := by
    unfold NS.p
    rw [Depth5Gen.Plevel_one_eq (S := S) (by omega : 2 ≤ S.q),
      Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]
  omega

lemma card_Bpart {S : NS} (hq : S.q = 7) {u : ℕ} (hu2 : 2 ≤ u) (hu5 : u ≤ 5) :
    (Bpart S u).card = S.p u := by
  rw [Bpart_eq_Plevel hq hu2 hu5]
  rfl

/-- Primitive stratum `A_{u,1}` equals the level-`u` part of `B`. -/
lemma AStrata_one_eq_Bpart (S : NS) (u : ℕ) : AStrata S u 1 = Bpart S u := by
  classical
  ext x
  constructor
  · intro hx
    rcases mem_AStrata_one.mp hx with ⟨hxB, hlev⟩
    have hlx : lvlOf S x = u := lvlOf_eq_of_inLevel hlev
    exact mem_Bpart.mpr ⟨hxB, hlx⟩
  · intro hx
    rcases mem_Bpart.mp hx with ⟨hxB, hlx⟩
    have hlev : S.inLevel (lvlOf S x) x := lvlOf_inLevel (Bset_mem_apery hxB)
    rw [hlx] at hlev
    exact mem_AStrata_one.mpr ⟨hxB, hlev⟩

/-- Cardinality of a primitive stratum in terms of `bCount` of the profile. -/
lemma card_AStrata_one_eq_bCount {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {u : ℕ} (hu : 1 ≤ u) :
    (AStrata S u 1).card = bCount (profileOf S) u := by
  rw [AStrata_one_eq_Bpart]
  by_cases hu5 : u ≤ 5
  · interval_cases u
    · rw [card_Bpart_one hq]; rfl
    · rw [card_Bpart hq (by norm_num) (by norm_num)]; rfl
    · rw [card_Bpart hq (by norm_num) (by norm_num)]; rfl
    · rw [card_Bpart hq (by norm_num) (by norm_num)]; rfl
    · rw [card_Bpart hq (by norm_num) (by norm_num)]; rfl
  · have hu6 : 6 ≤ u := by omega
    have hempty : Bpart S u = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rcases mem_Bpart.mp hb with ⟨hxB, hlx⟩
      have hle := (Finset.mem_Icc.mp (Bset_lvl_mem_Icc15 hq hp6 hxB)).2
      omega
    rw [hempty, Finset.card_empty]
    unfold bCount profileOf
    have hu1 : u ≠ 1 := by omega
    have hu5' : ¬ (u ≤ 5) := by omega
    simp [hu1, hu5']

/-- Cardinality of a non-primitive stratum is bounded by the multiset count. -/
lemma card_AStrata_le_choose {S : NS} (hq : S.q = 7)
    {u r : ℕ} (hr : 2 ≤ r) :
    (AStrata S u r).card ≤ Nat.choose (S.Pleft.card + r - 2) r := by
  have hsub : AStrata S u r ⊆ sumExact (Bset S) r := by
    intro x hx
    exact AStrata_mem_sumExact hx
  have hcard := Finset.card_le_card hsub
  have hsum := Depth5Bands.card_sumExact_le (Bset S) r
  have hBcard := Bset_card hq
  have hnpos : 0 < S.Pleft.card :=
    Finset.card_pos.mpr ⟨S.mult, mult_mem_Pleft hq⟩
  have harg : (Bset S).card + r - 1 = S.Pleft.card + r - 2 := by omega
  have hchoose : Nat.choose ((Bset S).card + r - 1) r =
      Nat.choose (S.Pleft.card + r - 2) r := by rw [harg]
  exact hcard.trans (hsum.trans_eq hchoose)

/-- `n = |Pleft|` in terms of the profile sum. -/
lemma profileOf_sum {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0) :
    (profileOf S).getD 0 0 + (profileOf S).getD 1 0 + (profileOf S).getD 2 0 +
        (profileOf S).getD 3 0 + (profileOf S).getD 4 0 = S.Pleft.card := by
  have h := Pleft_card_eq_profile7 hq hp6
  simp only [profileOf, List.getD_cons_zero, List.getD_cons_succ]
  omega

/-- Every depth-seven semigroup with `p_6 = 0` and `n ∈ {3,4,5}` has its
profile in the finite profile list and its `α = ρ/m` in one of the 24 cells. -/
theorem semigroup_case_covered (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    (hn3 : 3 ≤ S.Pleft.card) (hn5 : S.Pleft.card ≤ 5) :
    profileOf S ∈ profilesOf S.Pleft.card ∧
      ∃ c ∈ cells, c.Contains S.rho S.mult := by
  constructor
  · rw [mem_profilesOf_iff]
    refine ⟨by simp [profileOf], ?_, profileOf_sum hq hp6⟩
    simp [profileOf]
    exact p_one_pos S (by omega)
  · exact cells_cover S.rho S.mult S.mult_pos S.rho_lt_mult

/-- The support indicator of a stratum: `1` iff the stratum is nonempty. -/
def zval (S : NS) (u r : ℕ) : Nat :=
  if (AStrata S u r).Nonempty then 1 else 0

lemma zval_eq_one_of_nonempty {S : NS} {u r : ℕ}
    (h : (AStrata S u r).Nonempty) : zval S u r = 1 := by
  simp [zval, h]

lemma zval_eq_zero_of_empty {S : NS} {u r : ℕ}
    (h : ¬ (AStrata S u r).Nonempty) : zval S u r = 0 := by
  simp [zval, h]

lemma card_AStrata_eq_zero_of_empty {S : NS} {u r : ℕ}
    (h : ¬ (AStrata S u r).Nonempty) : (AStrata S u r).card = 0 := by
  rw [Finset.card_eq_zero]
  exact Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x, hx⟩)

/-! ## 6. The big-`M` capacity rows -/

lemma Mbig_ge_pred (n : ℕ) : n - 1 ≤ Mbig n := by
  unfold Mbig
  omega

lemma choose_le_Mbig {n s : ℕ} (hs2 : 2 ≤ s) (hs7 : s ≤ 7) :
    Nat.choose (n + s - 2) s ≤ Mbig n := by
  interval_cases s <;> simp [Mbig] <;> omega

/-- The two strata are entries of the support-row list of the model. -/
def isStrataEntry (S : NS) (c : Cell) (u r : ℕ) : Prop :=
  (u, r) ∈ strataOf (profileOf S) c

/-- Entry characterization for `strataOf`: either a supported primitive
level `r = 1`, or an active pair with `2 ≤ r ≤ 7` and `r ≤ u ≤ 7`. -/
lemma strata_entry_cases (S : NS) (c : Cell) {u r : ℕ}
    (h : isStrataEntry S c u r) :
    (r = 1 ∧ 1 ≤ u ∧ u ≤ 5 ∧ 0 < bCount (profileOf S) u) ∨
      (2 ≤ r ∧ r ≤ 7 ∧ r ≤ u ∧ u ≤ 7) := by
  unfold isStrataEntry strataOf at h
  rw [List.mem_append] at h
  rcases h with hprim | hpair
  · simp only [List.mem_map] at hprim
    rcases hprim with ⟨u0, hu0, hru⟩
    have hmem := List.mem_filter.mp hu0
    have hrng : u0 ∈ ([1,2,3,4,5] : List Nat) := hmem.1
    have hpos : 0 < bCount (profileOf S) u0 := of_decide_eq_true hmem.2
    simp at hrng
    have hu : u = u0 := by simpa using (congrArg Prod.fst hru).symm
    have hr : r = 1 := by simpa using (congrArg Prod.snd hru).symm
    subst hu; subst hr
    exact Or.inl ⟨rfl, by omega, by omega, hpos⟩
  · simp only [List.mem_map] at hpair
    rcases hpair with ⟨q, hq, hqr⟩
    have hq' := (mem_pairsOf_iff (profileOf S) c q.1 q.2).mp hq
    have hu : u = q.2 := by simpa using (congrArg Prod.fst hqr).symm
    have hr : r = q.1 := by simpa using (congrArg Prod.snd hqr).symm
    subst hu; subst hr
    exact Or.inr ⟨hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2.1⟩

/-- Left-hand side of the capacity row for strata `(u,r)` and `(v,s)`,
evaluated at the actual strata counts and support indicators of `S`. -/
def capRowLHS (S : NS) (u r v s : ℕ) : ℕ :=
  (∑ ell ∈ Finset.Ico (r + s) (min 7 (u + v - 2) + 1),
      Depth5Gen.gbeta S (Bset S) ell (r + s))
    + (if 2 ≤ r then (AStrata S u r).card else 0)
    + (if 2 ≤ s then (AStrata S v s).card else 0)
    + (if 2 ≤ r then Mbig S.Pleft.card * zval S u r else 0)
    + (if 2 ≤ s then Mbig S.Pleft.card * zval S v s else 0)

/-- Right-hand side of the capacity row (with the fixed primitive-stratum
constants `b_u`, `b_v` and the big-`M` slack terms). -/
def capRowRHS (S : NS) (p : List Nat) (u r v s : ℕ) : ℕ :=
  Nat.choose (S.Pleft.card + (r + s) - 2) (r + s) + 1
    + ((if 2 ≤ r then 1 else 0) + (if 2 ≤ s then 1 else 0)) * Mbig S.Pleft.card
    - (if r = 1 then bCount p u else 0)
    - (if s = 1 then bCount p v else 0)

/-- The capacity row inequality for strata `(u,r)`, `(v,s)`. -/
def capRowHolds (S : NS) (p : List Nat) (u r v s : ℕ) : Prop :=
  capRowLHS S u r v s ≤ capRowRHS S p u r v s

/-- Supported primitive counts are at most `n - 1 = |B|`. -/
lemma bCount_le_pred {S : NS} (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {u : ℕ} (hu : 1 ≤ u) :
    bCount (profileOf S) u ≤ S.Pleft.card - 1 := by
  classical
  by_cases hu5 : u ≤ 5
  · have hcard := card_AStrata_one_eq_bCount hq hp6 hu
    have hsub : AStrata S u 1 ⊆ Bset S := by
      intro x hx
      exact (mem_AStrata_one.mp hx).1
    have hle := Finset.card_le_card hsub
    have hBcard := Bset_card hq
    omega
  · have hu6 : 6 ≤ u := by omega
    have hu1 : u ≠ 1 := by omega
    have hzero : bCount (profileOf S) u = 0 := by
      unfold bCount profileOf
      have hu5' : ¬ (u ≤ 5) := by omega
      simp [hu1, hu5']
    rw [hzero]
    exact Nat.zero_le _

/-- Helper: an active pair entry has bounds on its coordinates. -/
lemma strata_pair_bounds (S : NS) (c : Cell) {u r : ℕ}
    (h : isStrataEntry S c u r) (hr : 2 ≤ r) :
    r ≤ 7 ∧ r ≤ u ∧ u ≤ 7 := by
  rcases strata_entry_cases S c h with h1 | h2
  · omega
  · exact ⟨h2.2.1, h2.2.2.1, h2.2.2.2⟩

/-- **Semigroup capacity rows.**  For every depth-seven semigroup `S` with
`p_6 = 0`, every cell `c`, and every pair of strata entries in
`strataOf (profileOf S) c`, the big-`M` capacity row holds at the actual
strata counts `β` and support indicators `z`. -/
theorem semigroup_capacity_row (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    (c : Cell) {u r v s : ℕ}
    (he1 : isStrataEntry S c u r) (he2 : isStrataEntry S c v s) :
    capRowHolds S (profileOf S) u r v s := by
  classical
  -- Extract the structural bounds of the two strata entries.
  have hcases1 := strata_entry_cases S c he1
  have hcases2 := strata_entry_cases S c he2
  have hr1 : 1 ≤ r := by
    rcases hcases1 with h | h <;> omega
  have hs1 : 1 ≤ s := by
    rcases hcases2 with h | h <;> omega
  have hu1 : 1 ≤ u := by
    rcases hcases1 with h | h <;> omega
  have hv1 : 1 ≤ v := by
    rcases hcases2 with h | h <;> omega
  -- Counting bounds from `Depth7Capacity`.
  have hlow := beta_sum_le (S := S) hq (r := r) (s := s) (u := u) (v := v) hr1 hs1
  have hchooseU := card_AStrata_le_choose (S := S) hq (u := u) (r := r)
  have hchooseV := card_AStrata_le_choose (S := S) hq (u := v) (r := s)
  -- Primitive strata helper: if `r = 1` and the entry is supported then
  -- the stratum is nonempty with cardinal `b_u`.
  have prim_data : ∀ {a b : ℕ}, isStrataEntry S c a b → b = 1 →
      (AStrata S a 1).card = bCount (profileOf S) a ∧
        (AStrata S a 1).Nonempty ∧ 0 < bCount (profileOf S) a ∧ a ≤ 5 := by
    intro a b hab hb1
    rcases strata_entry_cases S c hab with h1 | h2
    · have ha1 : 1 ≤ a := h1.2.1
      have hcard := card_AStrata_one_eq_bCount hq hp6 ha1
      have hpos : 0 < bCount (profileOf S) a := h1.2.2.2
      have hne : (AStrata S a 1).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hz
        have hzcard := congrArg Finset.card hz
        rw [hcard] at hzcard
        simp at hzcard
        omega
      exact ⟨hcard, hne, hpos, h1.2.2.1⟩
    · omega
  have hbnd_U : ∀ {a b : ℕ}, isStrataEntry S c a b → b ≠ 1 →
      (AStrata S a b).card ≤ Nat.choose (S.Pleft.card + b - 2) b ∧
        (AStrata S a b).card ≤ Mbig S.Pleft.card := by
    intro a b hab hbne
    rcases strata_entry_cases S c hab with h1 | h2
    · omega
    · have hb2 : 2 ≤ b := h2.1
      have hb7 : b ≤ 7 := h2.2.1
      have hc := card_AStrata_le_choose (S := S) hq (u := a) (r := b) hb2
      exact ⟨hc, hc.trans (choose_le_Mbig hb2 hb7)⟩
  have hMb := Mbig_ge_pred S.Pleft.card
  -- Case split on `r = 1`/`2 ≤ r` and `s = 1`/`2 ≤ s`.
  by_cases hr_eq1 : r = 1
  · by_cases hs_eq1 : s = 1
    · -- r = s = 1: both primitive strata are supported
      subst hr_eq1; subst hs_eq1
      obtain ⟨hucard, hUne, hupos, hu5⟩ := prim_data he1 rfl
      obtain ⟨hvcard, hVne, hvpos, hv5⟩ := prim_data he2 rfl
      have hcap := capacity_ineq_of_nonempty (S := S) hq hr1 hs1 hu1 hv1 hUne hVne
      have hzU : zval S u 1 = 1 := zval_eq_one_of_nonempty hUne
      have hzV : zval S v 1 = 1 := zval_eq_one_of_nonempty hVne
      simp [capRowHolds, capRowLHS, capRowRHS, hucard, hvcard, hzU, hzV] at *
      omega
    · -- r = 1, 2 ≤ s
      subst hr_eq1
      have hs2 : 2 ≤ s := by omega
      obtain ⟨hucard, hUne, hupos, hu5⟩ := prim_data he1 rfl
      obtain ⟨hVbound, hVM⟩ := hbnd_U he2 hs_eq1
      have hbule : bCount (profileOf S) u ≤ S.Pleft.card - 1 :=
        bCount_le_pred hq hp6 hu1
      have hzU : zval S u 1 = 1 := zval_eq_one_of_nonempty hUne
      by_cases hVne : (AStrata S v s).Nonempty
      · have hcap := capacity_ineq_of_nonempty (S := S) hq hr1 hs1 hu1 hv1 hUne hVne
        have hzV : zval S v s = 1 := zval_eq_one_of_nonempty hVne
        simp [capRowHolds, capRowLHS, capRowRHS, hucard, hzU, hzV, hs2, hs_eq1] at *
        omega
      · have hzV : zval S v s = 0 := zval_eq_zero_of_empty hVne
        have hcardV : (AStrata S v s).card = 0 := card_AStrata_eq_zero_of_empty hVne
        simp [capRowHolds, capRowLHS, capRowRHS, hucard, hzU, hzV, hcardV,
          hs2, hs_eq1] at *
        omega
  · have hr2 : 2 ≤ r := by omega
    obtain ⟨hUbound, hUM⟩ := hbnd_U he1 hr_eq1
    by_cases hs_eq1 : s = 1
    · -- 2 ≤ r, s = 1
      subst hs_eq1
      obtain ⟨hvcard, hVne, hvpos, hv5⟩ := prim_data he2 rfl
      have hbvle : bCount (profileOf S) v ≤ S.Pleft.card - 1 :=
        bCount_le_pred hq hp6 hv1
      have hzV : zval S v 1 = 1 := zval_eq_one_of_nonempty hVne
      by_cases hUne : (AStrata S u r).Nonempty
      · have hcap := capacity_ineq_of_nonempty (S := S) hq hr1 hs1 hu1 hv1 hUne hVne
        have hzU : zval S u r = 1 := zval_eq_one_of_nonempty hUne
        simp [capRowHolds, capRowLHS, capRowRHS, hvcard, hzU, hzV, hr2, hr_eq1] at *
        omega
      · have hzU : zval S u r = 0 := zval_eq_zero_of_empty hUne
        have hcardU : (AStrata S u r).card = 0 := card_AStrata_eq_zero_of_empty hUne
        simp [capRowHolds, capRowLHS, capRowRHS, hvcard, hzU, hzV, hcardU,
          hr2, hr_eq1] at *
        omega
    · -- 2 ≤ r, 2 ≤ s
      have hs2 : 2 ≤ s := by omega
      have hVM : (AStrata S v s).card ≤ Mbig S.Pleft.card := (hbnd_U he2 hs_eq1).2
      by_cases hUne : (AStrata S u r).Nonempty <;>
        by_cases hVne : (AStrata S v s).Nonempty
      · have hcap := capacity_ineq_of_nonempty (S := S) hq hr1 hs1 hu1 hv1 hUne hVne
        have hzU : zval S u r = 1 := zval_eq_one_of_nonempty hUne
        have hzV : zval S v s = 1 := zval_eq_one_of_nonempty hVne
        simp [capRowHolds, capRowLHS, capRowRHS, hzU, hzV, hr2, hs2, hr_eq1, hs_eq1] at *
        omega
      · have hzU : zval S u r = 1 := zval_eq_one_of_nonempty hUne
        have hzV : zval S v s = 0 := zval_eq_zero_of_empty hVne
        have hcardV : (AStrata S v s).card = 0 := card_AStrata_eq_zero_of_empty hVne
        simp [capRowHolds, capRowLHS, capRowRHS, hzU, hzV, hcardV, hr2, hs2,
          hr_eq1, hs_eq1] at *
        omega
      · have hzU : zval S u r = 0 := zval_eq_zero_of_empty hUne
        have hcardU : (AStrata S u r).card = 0 := card_AStrata_eq_zero_of_empty hUne
        have hzV : zval S v s = 1 := zval_eq_one_of_nonempty hVne
        simp [capRowHolds, capRowLHS, capRowRHS, hzU, hzV, hcardU, hr2, hs2,
          hr_eq1, hs_eq1] at *
        omega
      · have hzU : zval S u r = 0 := zval_eq_zero_of_empty hUne
        have hzV : zval S v s = 0 := zval_eq_zero_of_empty hVne
        have hcardU : (AStrata S u r).card = 0 := card_AStrata_eq_zero_of_empty hUne
        have hcardV : (AStrata S v s).card = 0 := card_AStrata_eq_zero_of_empty hVne
        simp [capRowHolds, capRowLHS, capRowRHS, hzU, hzV, hcardU, hcardV,
          hr2, hs2, hr_eq1, hs_eq1] at *
        omega

/-- Packaged interface: the capacity rows hold for all pairs of strata
entries. -/
theorem semigroup_capacity_rows_hold (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    (c : Cell) :
    ∀ e1 ∈ strataOf (profileOf S) c, ∀ e2 ∈ strataOf (profileOf S) c,
      capRowHolds S (profileOf S) e1.1 e1.2 e2.1 e2.2 := by
  intro e1 he1 e2 he2
  exact semigroup_capacity_row S hq hp6 c he1 he2


/-! ## 7. Concrete support interface and finite case list -/

/-- The `k`-th active `β`-pair `(r,j)` of the model `(profileOf S, c)`. -/
def pairAt (p : List Nat) (c : Cell) (k : Nat) : Option (Nat × Nat) :=
  (pairsOf p c)[k]?

/-- The support assignment selected by the actual strata of `S`:
`true` iff the stratum `A_{j,r}(S)` is nonempty.  Entries outside the
active pair list are `false`. -/
def supportAt (S : NS) (c : Cell) (k : Nat) : Bool :=
  match pairAt (profileOf S) c k with
  | none => false
  | some q => decide ((AStrata S q.2 q.1).Nonempty)

lemma supportAt_eq_true_iff (S : NS) (c : Cell) {k : Nat} {r j : Nat}
    (hk : pairAt (profileOf S) c k = some (r, j)) :
    supportAt S c k = true ↔ (AStrata S j r).Nonempty := by
  unfold supportAt
  rw [hk]
  simp

lemma supportAt_eq_false_iff (S : NS) (c : Cell) {k : Nat} {r j : Nat}
    (hk : pairAt (profileOf S) c k = some (r, j)) :
    supportAt S c k = false ↔ ¬ (AStrata S j r).Nonempty := by
  unfold supportAt
  rw [hk]
  simp

/-- The finite list of model cases `(profile, cell)` for `n ∈ {3,4,5}`:
`15 + 35 + 70 = 120` profiles and `24` cells each, `2880` cases total. -/
def casesFor (n : Nat) : List (List Nat × Cell) :=
  (profilesOf n).flatMap (fun p => cells.map (fun c => (p, c)))

def cases345 : List (List Nat × Cell) :=
  casesFor 3 ++ casesFor 4 ++ casesFor 5

lemma mem_casesFor_iff (n : Nat) (p : List Nat) (c : Cell) :
    (p, c) ∈ casesFor n ↔ p ∈ profilesOf n ∧ c ∈ cells := by
  unfold casesFor
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p0, hp0, hmem⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨c0, hc0, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨hp0, hc0⟩
  · rintro ⟨hp, hc⟩
    exact ⟨p, hp, List.mem_map.mpr ⟨c, hc, rfl⟩⟩

/-- Every admissible semigroup `S` (`q = 7`, `p_6 = 0`, `3 ≤ n ≤ 5`)
together with any containing cell lies in the finite case list. -/
theorem semigroup_case_mem_cases345 (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    (hn3 : 3 ≤ S.Pleft.card) (hn5 : S.Pleft.card ≤ 5)
    {c : Cell} (hc : c ∈ cells) (hcont : c.Contains S.rho S.mult) :
    (profileOf S, c) ∈ casesFor S.Pleft.card ∧
      (profileOf S, c) ∈ cases345 := by
  have hprof : profileOf S ∈ profilesOf S.Pleft.card :=
    (semigroup_case_covered S hq hp6 hn3 hn5).1
  have hmemn : (profileOf S, c) ∈ casesFor S.Pleft.card :=
    (mem_casesFor_iff S.Pleft.card (profileOf S) c).mpr ⟨hprof, hc⟩
  refine ⟨hmemn, ?_⟩
  have hn : S.Pleft.card = 3 ∨ S.Pleft.card = 4 ∨ S.Pleft.card = 5 := by omega
  unfold cases345
  rw [List.mem_append, List.mem_append]
  rcases hn with h3 | h4 | h5
  · rw [h3] at hmemn
    exact Or.inl (Or.inl hmemn)
  · rw [h4] at hmemn
    exact Or.inl (Or.inr hmemn)
  · rw [h5] at hmemn
    exact Or.inr hmemn

/-- **Combined small-`n` interface.**  For every depth-seven semigroup `S`
with `p_6 = 0` and `3 ≤ n ≤ 5`:
1. its profile is one of the `120` finite profiles and `α = ρ/m` lies in one
   of the `24` cells;
2. its strata select a concrete support assignment on the active pairs;
3. all big-`M` capacity rows hold at the actual strata counts. -/
theorem semigroup_small_interface (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    (hn3 : 3 ≤ S.Pleft.card) (hn5 : S.Pleft.card ≤ 5) :
    profileOf S ∈ profilesOf S.Pleft.card ∧
      (∃ c ∈ cells, c.Contains S.rho S.mult ∧
        (∀ e1 ∈ strataOf (profileOf S) c, ∀ e2 ∈ strataOf (profileOf S) c,
          capRowHolds S (profileOf S) e1.1 e1.2 e2.1 e2.2)) := by
  obtain ⟨hprof, c, hc, hcontains⟩ := semigroup_case_covered S hq hp6 hn3 hn5
  refine ⟨hprof, c, hc, hcontains, ?_⟩
  exact semigroup_capacity_rows_hold S hq hp6 c



/-- Applied form of branch-tree coverage for the concrete semigroup
support `supportAt S c`. -/
theorem semigroup_tree_covers (S : NS) (c : Cell) {α : Type}
    (P : List (Nat × Bool) → α → Prop) (t : BTree α)
    (hcheck : t.check P []) :
    P (t.path (supportAt S c) []) (t.eval (supportAt S c)) :=
  BTree.check_covers P t hcheck (supportAt S c)

end

end Q7Small
end GeneralProfilesD7
