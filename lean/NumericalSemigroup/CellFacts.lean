import NumericalSemigroup.Q6CheckerCore
import Mathlib

/-!
# Cell arithmetic for the `q = 6` LP relaxation

This module provides the exact rational `α = ρ / m` cell partition used by
`GeneralProfilesQ6.cells` (20 cells: 10 open intervals between the
breakpoints `{k/d : 1 ≤ d ≤ 5}`, then the 10 point cells), together with the
elementary level-bound inequalities `k * α ≤ ce_k` and
`(r - 1) - to_r ≤ (r - 1) * α` needed in the semigroup-to-LP feasibility
proof.

All finite checks are performed on natural/integer cross-multiplied
inequalities, so kernel `decide` reduces them without touching `Rat`
normalization.
-/

open GeneralProfilesQ6

namespace Q6LP

noncomputable section

/-- Left endpoint `a = ln/ld` of a cell. -/
def aOf (c : Cell) : ℚ := (c.ln : ℚ) / (c.ld : ℚ)

/-- Midpoint `μ = mn/md` stored in a cell. -/
def muOf (c : Cell) : ℚ := (c.mn : ℚ) / (c.md : ℚ)

/-- Right endpoint of an open cell; for a midpoint `μ` and left end `a`,
`right = 2μ - a`. -/
def rightOf (c : Cell) : ℚ := 2 * muOf c - aOf c

/-- Precomputed `ceil(k * μ)` table entry (`k = 1..5`). -/
def ceOf (c : Cell) : Nat → Nat
  | 1 => c.ce1
  | 2 => c.ce2
  | 3 => c.ce3
  | 4 => c.ce4
  | _ => c.ce5

/-- Precomputed `r - 1 - floor((r - 1) * μ)` table entry (`r = 2..6`). -/
def toOf (c : Cell) : Nat → Nat
  | 2 => c.to2
  | 3 => c.to3
  | 4 => c.to4
  | 5 => c.to5
  | _ => c.to6

/-- Membership of `α` in the cell `c`: an open interval or a point. -/
def InCell (c : Cell) (α : ℚ) : Prop :=
  if c.isOpen then aOf c < α ∧ α < rightOf c else α = aOf c

/-- Membership of `α` in cell index `i` of the fixed `20`-cell list. -/
def InCellAt (i : Nat) (α : ℚ) : Prop := InCell (cellAt i) α

/-! ## Finite kernel checks on the 20 concrete cells -/

/-- `goodA c` checks, with cross-multiplied natural arithmetic:
* nonnegativity of the right-endpoint numerator,
* `k * right(c) ≤ ce_k` for `k = 1..5`,
* `k * a(c) ≤ ce_k` for `k = 1..5`.
All three hold on every one of the 20 cells. -/
def goodA (c : Cell) : Bool :=
  (List.range 5).all (fun i =>
    let k := i + 1
    decide (c.ln * c.md ≤ 2 * c.mn * c.ld) &&
    decide (k * (2 * c.mn * c.ld - c.ln * c.md) ≤ ceOf c k * c.md * c.ld) &&
    decide (k * c.ln ≤ ceOf c k * c.ld))

/-- `goodB c` checks, with natural arithmetic, that
`z_d = d - to_{d+1} ≤ d * a(c)` for `d = 1..5` (with `to ≤ d`). -/
def goodB (c : Cell) : Bool :=
  (List.range 5).all (fun i =>
    let r := i + 2
    let d := r - 1
    decide (toOf c r ≤ d) && decide ((d - toOf c r) * c.ld ≤ d * c.ln))

/-- `goodPos c` records positivity of the denominators of the cell. -/
def goodPos (c : Cell) : Bool :=
  0 < c.ld && 0 < c.md

/-- Master finite check over 20 cells. -/
lemma allCellsGood :
    (List.finRange 20).all (fun i =>
      goodA (cellAt i.val) && goodB (cellAt i.val) && goodPos (cellAt i.val)) = true := by
  decide

lemma goodA_of_lt {i : Nat} (hi : i < 20) : goodA (cellAt i) = true := by
  have h := allCellsGood
  rw [List.all_eq_true] at h
  have h1 := h ⟨i, by simpa using hi⟩ (by simp)
  simp only [Bool.and_eq_true] at h1
  exact h1.1.1

lemma goodB_of_lt {i : Nat} (hi : i < 20) : goodB (cellAt i) = true := by
  have h := allCellsGood
  rw [List.all_eq_true] at h
  have h1 := h ⟨i, by simpa using hi⟩ (by simp)
  simp only [Bool.and_eq_true] at h1
  exact h1.1.2

lemma goodPos_of_lt {i : Nat} (hi : i < 20) :
    0 < (cellAt i).ld ∧ 0 < (cellAt i).md := by
  have h := allCellsGood
  rw [List.all_eq_true] at h
  have h1 := h ⟨i, by simpa using hi⟩ (by simp)
  simp only [Bool.and_eq_true, goodPos, decide_eq_true_eq] at h1
  exact h1.2

/-! ## Breakpoints `b_j = 0, 1/5, 1/4, ..., 4/5, 1` as natural pairs -/

/-- Breakpoints as exact reduced pairs `(numerator, denominator)`. -/
def bpn : List (Nat × Nat) :=
  [(0, 1), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (3, 5), (2, 3), (3, 4), (4, 5), (1, 1)]

/-- The `j`-th breakpoint as a rational number. -/
def bp (j : Nat) : ℚ :=
  let p := bpn.getD j (0, 1)
  (p.1 : ℚ) / (p.2 : ℚ)

/-- `bpn` denominators are positive. -/
lemma bpnPos :
    (List.finRange 11).all (fun i => decide (0 < (bpn.getD i.val (0, 1)).2)) = true := by
  decide

/-- `bpn` is strictly increasing on `0..10`. -/
lemma bpnLt :
    (List.finRange 10).all (fun i =>
      let p := bpn.getD i.val (0, 1)
      let q := bpn.getD (i.val + 1) (0, 1)
      decide (p.1 * q.2 < q.1 * p.2)) = true := by
  decide

lemma bpn_den_pos {j : Nat} (hj : j < 11) : 0 < (bpn.getD j (0, 1)).2 := by
  have h := bpnPos
  rw [List.all_eq_true] at h
  have := h ⟨j, by simpa using hj⟩ (by simp)
  simpa using this

lemma bp_zero : bp 0 = 0 := by
  norm_num [bp, bpn]

lemma bp_ten : bp 10 = 1 := by
  norm_num [bp, bpn]

lemma bp_lt_succ (i : Fin 10) : bp i.val < bp (i.val + 1) := by
  have h := bpnLt
  rw [List.all_eq_true] at h
  have hlt := h i (by simp)
  set p := bpn.getD i.val (0, 1)
  set q := bpn.getD (i.val + 1) (0, 1)
  have hnat : p.1 * q.2 < q.1 * p.2 := by simpa [p, q] using hlt
  have hp : 0 < p.2 := by simpa [p] using bpn_den_pos (j := i.val) (by omega)
  have hq : 0 < q.2 := by simpa [q] using bpn_den_pos (j := i.val + 1) (by omega)
  have hp2q : ((p.2 : ℚ)) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hq2q : ((q.2 : ℚ)) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  change (p.1 : ℚ) / (p.2 : ℚ) < (q.1 : ℚ) / (q.2 : ℚ)
  field_simp [hp2q, hq2q]
  exact_mod_cast (by simpa [mul_comm, mul_left_comm, mul_assoc] using hnat)

/-! ## Open and point cell field specifications -/

/-- Check that open cell `i` (`i < 10`) has left endpoint `bp i` and right
endpoint `bp (i+1)` (cross-multiplied natural form), plus nonnegativity of
the right-endpoint numerator. -/
def openOk (i : Nat) : Bool :=
  let c := cellAt i
  let p := bpn.getD i (0, 1)
  let q := bpn.getD (i + 1) (0, 1)
  c.isOpen && (c.ln == p.1) && (c.ld == p.2) &&
    decide (c.ln * c.md ≤ 2 * c.mn * c.ld) &&
    ((2 * c.mn * c.ld - c.ln * c.md) * q.2 == q.1 * c.md * c.ld)

/-- Check that point cell `10+i` has all rational fields equal to `bp i`. -/
def pointOk (i : Nat) : Bool :=
  let c := cellAt (10 + i)
  let p := bpn.getD i (0, 1)
  (!c.isOpen) && (c.ln == p.1) && (c.ld == p.2) &&
    (c.mn == p.1) && (c.md == p.2)

lemma openOkAll : (List.finRange 10).all (fun i => openOk i.val) = true := by decide
lemma pointOkAll : (List.finRange 10).all (fun i => pointOk i.val) = true := by decide

lemma openOk_of_lt {i : Nat} (hi : i < 10) : openOk i = true := by
  have h := openOkAll
  rw [List.all_eq_true] at h
  have := h ⟨i, by simpa using hi⟩ (by simp)
  simpa using this

lemma pointOk_of_lt {i : Nat} (hi : i < 10) : pointOk i = true := by
  have h := pointOkAll
  rw [List.all_eq_true] at h
  have := h ⟨i, by simpa using hi⟩ (by simp)
  simpa using this

/-- For open cell `i < 10`, its left endpoint is `bp i`. -/
lemma open_a_eq (i : Fin 10) : aOf (cellAt i.val) = bp i.val := by
  have h := openOk_of_lt i.isLt
  simp only [openOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hopen, hln⟩, hld⟩, _⟩, _⟩
  unfold aOf bp
  rw [hln, hld]

/-- For open cell `i < 10`, its right endpoint is `bp (i+1)`. -/
lemma open_right_eq (i : Fin 10) : rightOf (cellAt i.val) = bp (i.val + 1) := by
  have h := openOk_of_lt i.isLt
  simp only [openOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hopen, hln⟩, hld⟩, hnn⟩, hright⟩
  have hpos := goodPos_of_lt (i := i.val) (by omega)
  have hp : 0 < (bpn.getD i.val (0, 1)).2 := bpn_den_pos (by omega)
  have hq : 0 < (bpn.getD (i.val + 1) (0, 1)).2 := bpn_den_pos (by omega)
  have hmdc : (cellAt i.val).md ≠ 0 := Nat.ne_of_gt hpos.2
  have hpq : (bpn.getD i.val (0, 1)).2 ≠ 0 := Nat.ne_of_gt hp
  have hqq : (bpn.getD (i.val + 1) (0, 1)).2 ≠ 0 := Nat.ne_of_gt hq
  rw [hln, hld] at hnn hright
  unfold rightOf muOf aOf
  rw [hln, hld]
  change 2 * (((cellAt i.val).mn : ℚ) / ((cellAt i.val).md : ℚ)) -
      ((bpn.getD i.val (0, 1)).1 : ℚ) / ((bpn.getD i.val (0, 1)).2 : ℚ) = bp (i.val + 1)
  dsimp only [bp]
  have hcast : ((2 * (cellAt i.val).mn * (bpn.getD i.val (0, 1)).2 -
      (bpn.getD i.val (0, 1)).1 * (cellAt i.val).md : ℕ) : ℚ) =
      2 * ((cellAt i.val).mn : ℚ) * ((bpn.getD i.val (0, 1)).2 : ℚ) -
        ((bpn.getD i.val (0, 1)).1 : ℚ) * ((cellAt i.val).md : ℚ) := by
    rw [Nat.cast_sub hnn]; push_cast; ring
  have hrightq : ((2 * (cellAt i.val).mn * (bpn.getD i.val (0, 1)).2 -
      (bpn.getD i.val (0, 1)).1 * (cellAt i.val).md : ℕ) : ℚ) *
      ((bpn.getD (i.val + 1) (0, 1)).2 : ℚ) =
      ((bpn.getD (i.val + 1) (0, 1)).1 : ℚ) *
        ((cellAt i.val).md : ℚ) * ((bpn.getD i.val (0, 1)).2 : ℚ) := by
    exact_mod_cast hright
  rw [hcast] at hrightq
  have h1 : ((cellAt i.val).md : ℚ) ≠ 0 := by exact_mod_cast hmdc
  have h2 : ((bpn.getD i.val (0, 1)).2 : ℚ) ≠ 0 := by exact_mod_cast hpq
  have h3 : ((bpn.getD (i.val + 1) (0, 1)).2 : ℚ) ≠ 0 := by exact_mod_cast hqq
  field_simp [h1, h2, h3]
  nlinarith [hrightq]

/-- For point cell `10+i`, its left endpoint and midpoint are both `bp i`. -/
lemma point_a_eq (i : Fin 10) : aOf (cellAt (10 + i.val)) = bp i.val := by
  have h := pointOk_of_lt i.isLt
  simp only [pointOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨_, hln⟩, hld⟩, _⟩, _⟩
  unfold aOf bp
  rw [hln, hld]

/-- Point cells are not open. -/
lemma point_not_open (i : Fin 10) : (cellAt (10 + i.val)).isOpen = false := by
  have h := pointOk_of_lt i.isLt
  cases hb : (cellAt (10 + i.val)).isOpen
  · rfl
  · simp [pointOk, hb] at h

/-- The cell membership predicate for open cells is the open interval. -/
lemma inCellAt_open (i : Fin 10) {α : ℚ} :
    InCellAt i.val α ↔ bp i.val < α ∧ α < bp (i.val + 1) := by
  have hopen : (cellAt i.val).isOpen = true := by
    have h := openOk_of_lt i.isLt
    simp only [openOk, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1
  unfold InCellAt InCell
  simp only [hopen, ite_true]
  rw [open_a_eq i, open_right_eq i]

/-- The cell membership predicate for point cells is equality to `bp i`. -/
lemma inCellAt_point (i : Fin 10) {α : ℚ} :
    InCellAt (10 + i.val) α ↔ α = bp i.val := by
  unfold InCellAt InCell
  simp only [point_not_open i, Bool.false_eq_true, ite_false, point_a_eq i]

/-! ## Consequences of cell membership: the level-bound inequalities -/

lemma goodA_open_bound {i k : Nat} (hi : i < 20)
    (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    (k : ℚ) * rightOf (cellAt i) ≤ (ceOf (cellAt i) k : ℚ) := by
  have h := goodA_of_lt hi
  unfold goodA at h
  rw [List.all_eq_true] at h
  have hmem : k - 1 ∈ List.range 5 := by simp only [List.mem_range]; omega
  have hf := h (k - 1) hmem
  have hk : (k - 1) + 1 = k := by omega
  dsimp only at hf
  rw [hk] at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ⟨⟨hnn, hle⟩, _⟩
  have hpos := goodPos_of_lt hi
  have h1 : ((cellAt i).md : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos.2)
  have h2 : ((cellAt i).ld : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos.1)
  have hcast : ((2 * (cellAt i).mn * (cellAt i).ld - (cellAt i).ln * (cellAt i).md : ℕ) : ℚ) =
      2 * ((cellAt i).mn : ℚ) * ((cellAt i).ld : ℚ) -
        ((cellAt i).ln : ℚ) * ((cellAt i).md : ℚ) := by
    rw [Nat.cast_sub hnn]; push_cast; ring
  have hleq : ((k : ℚ) * ((2 * (cellAt i).mn * (cellAt i).ld -
      (cellAt i).ln * (cellAt i).md : ℕ) : ℚ)) ≤
      ((ceOf (cellAt i) k : ℕ) : ℚ) * ((cellAt i).md : ℚ) * ((cellAt i).ld : ℚ) := by
    exact_mod_cast hle
  unfold rightOf muOf aOf
  rw [hcast] at hleq
  field_simp [h1, h2]
  nlinarith [hleq]

lemma goodA_point_bound {i k : Nat} (hi : i < 20)
    (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    (k : ℚ) * aOf (cellAt i) ≤ (ceOf (cellAt i) k : ℚ) := by
  have h := goodA_of_lt hi
  unfold goodA at h
  rw [List.all_eq_true] at h
  have hmem : k - 1 ∈ List.range 5 := by simp only [List.mem_range]; omega
  have hf := h (k - 1) hmem
  have hk : (k - 1) + 1 = k := by omega
  dsimp only at hf
  rw [hk] at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  have hle := hf.2
  have hpos := goodPos_of_lt hi
  have h2 : ((cellAt i).ld : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos.1)
  have hleq : ((k : ℚ) * ((cellAt i).ln : ℚ)) ≤
      ((ceOf (cellAt i) k : ℕ) : ℚ) * ((cellAt i).ld : ℚ) := by
    exact_mod_cast hle
  unfold aOf
  field_simp [h2]
  nlinarith [hleq]

lemma goodB_bound {i r : Nat} (hi : i < 20) (hr2 : 2 ≤ r) (hr6 : r ≤ 6) :
    ((r - 1 : ℕ) : ℚ) - (toOf (cellAt i) r : ℚ) ≤ ((r - 1 : ℕ) : ℚ) * aOf (cellAt i) := by
  have h := goodB_of_lt hi
  unfold goodB at h
  rw [List.all_eq_true] at h
  have hmem : r - 2 ∈ List.range 5 := by simp only [List.mem_range]; omega
  have hf := h (r - 2) hmem
  have hr' : (r - 2) + 2 = r := by omega
  dsimp only at hf
  rw [hr'] at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ⟨htole, hle⟩
  have hpos := goodPos_of_lt hi
  have h2 : ((cellAt i).ld : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos.1)
  have hcast : ((r - 1 - toOf (cellAt i) r : ℕ) : ℚ) =
      ((r - 1 : ℕ) : ℚ) - (toOf (cellAt i) r : ℚ) := by
    rw [Nat.cast_sub htole]
  have hleq : (((r - 1 - toOf (cellAt i) r : ℕ) : ℚ)) * ((cellAt i).ld : ℚ) ≤
      ((r - 1 : ℕ) : ℚ) * ((cellAt i).ln : ℚ) := by
    exact_mod_cast hle
  rw [hcast] at hleq
  unfold aOf
  field_simp [h2]
  try nlinarith [hleq]

/-- For any cell index `i < 20` and `k ∈ 1..5`, `k * α ≤ ce_k` holds for
`α` in the cell. -/
lemma inCell_ce_bound {i k : Nat} (hi : i < 20) (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    {α : ℚ} (hα : InCellAt i α) :
    (k : ℚ) * α ≤ (ceOf (cellAt i) k : ℚ) := by
  unfold InCellAt InCell at hα
  by_cases hb : (cellAt i).isOpen = true
  · simp only [hb, ite_true] at hα
    have hle := goodA_open_bound (i := i) (k := k) hi hk1 hk5
    have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
    nlinarith [hα.2, hle]
  · have hbf : (cellAt i).isOpen = false := by simpa using hb
    simp only [hbf, Bool.false_eq_true, ite_false] at hα
    have hle := goodA_point_bound (i := i) (k := k) hi hk1 hk5
    rw [hα]
    exact hle

/-- For any cell index `i < 20` and `r ∈ 2..6`, `(r-1) - to_r ≤ (r-1) * α`
holds for `α` in the cell. -/
lemma inCell_to_bound {i r : Nat} (hi : i < 20) (hr2 : 2 ≤ r) (hr6 : r ≤ 6)
    {α : ℚ} (hα : InCellAt i α) :
    ((r - 1 : ℕ) : ℚ) - (toOf (cellAt i) r : ℚ) ≤ ((r - 1 : ℕ) : ℚ) * α := by
  have hle := goodB_bound (i := i) (r := r) hi hr2 hr6
  unfold InCellAt InCell at hα
  by_cases hb : (cellAt i).isOpen = true
  · simp only [hb, ite_true] at hα
    have hdpos : (0 : ℚ) < ((r - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < r - 1)
    nlinarith [hα.1, hle]
  · have hbf : (cellAt i).isOpen = false := by simpa using hb
    simp only [hbf, Bool.false_eq_true, ite_false] at hα
    rw [hα]
    exact hle

/-! ## Every `α ∈ [0,1)` lies in one of the 20 cells -/

lemma exists_cell (α : ℚ) (h0 : 0 ≤ α) (h1 : α < 1) :
    ∃ i : Fin 20, InCellAt i.val α := by
  by_cases hα0 : α = 0
  · refine ⟨⟨10, by norm_num⟩, ?_⟩
    have h := (inCellAt_point (i := ⟨0, by norm_num⟩) (α := α)).2 ?_
    · simpa using h
    · simpa [bp_zero] using hα0
  have hα0pos : 0 < α := lt_of_le_of_ne h0 (Ne.symm hα0)
  by_cases h1a : α < 1/5
  · refine ⟨⟨0, by norm_num⟩, ?_⟩
    apply (inCellAt_open (i := ⟨0, by norm_num⟩) (α := α)).2
    exact ⟨by simpa [bp_zero] using hα0pos, by simpa [bp, bpn] using h1a⟩
  have h1b : (1/5 : ℚ) ≤ α := by linarith
  by_cases h1c : α = 1/5
  · refine ⟨⟨11, by norm_num⟩, ?_⟩
    have h := (inCellAt_point (i := ⟨1, by norm_num⟩) (α := α)).2 ?_
    · simpa using h
    · simpa [bp, bpn] using h1c
  have h1d : (1/5 : ℚ) < α := lt_of_le_of_ne h1b (Ne.symm h1c)
  by_cases h2a : α < 1/4
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    apply (inCellAt_open (i := ⟨1, by norm_num⟩) (α := α)).2
    exact ⟨by simpa [bp, bpn] using h1d, by simpa [bp, bpn] using h2a⟩
  have h2b : (1/4 : ℚ) ≤ α := by linarith
  by_cases h2c : α = 1/4
  · refine ⟨⟨12, by norm_num⟩, ?_⟩
    have h := (inCellAt_point (i := ⟨2, by norm_num⟩) (α := α)).2 ?_
    · simpa using h
    · simpa [bp, bpn] using h2c
  have h2d : (1/4 : ℚ) < α := lt_of_le_of_ne h2b (Ne.symm h2c)
  by_cases h3a : α < 1/3
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    apply (inCellAt_open (i := ⟨2, by norm_num⟩) (α := α)).2
    exact ⟨by simpa [bp, bpn] using h2d, by simpa [bp, bpn] using h3a⟩
  have h3b : (1/3 : ℚ) ≤ α := by linarith
  by_cases h3c : α = 1/3
  · refine ⟨⟨13, by norm_num⟩, ?_⟩
    have h := (inCellAt_point (i := ⟨3, by norm_num⟩) (α := α)).2 ?_
    · simpa using h
    · simpa [bp, bpn] using h3c
  have h3d : (1/3 : ℚ) < α := lt_of_le_of_ne h3b (Ne.symm h3c)
  by_cases h4a : α < 2/5
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    apply (inCellAt_open (i := ⟨3, by norm_num⟩) (α := α)).2
    exact ⟨by simpa [bp, bpn] using h3d, by simpa [bp, bpn] using h4a⟩
  have h4b : (2/5 : ℚ) ≤ α := by linarith
  by_cases h4c : α = 2/5
  · refine ⟨⟨14, by norm_num⟩, ?_⟩
    have h := (inCellAt_point (i := ⟨4, by norm_num⟩) (α := α)).2 ?_
    · simpa using h
    · simpa [bp, bpn] using h4c
  have h4d : (2/5 : ℚ) < α := lt_of_le_of_ne h4b (Ne.symm h4c)
  by_cases h5a : α < 1/2
  · refine ⟨⟨4, by norm_num⟩, ?_⟩
    apply (inCellAt_open (i := ⟨4, by norm_num⟩) (α := α)).2
    exact ⟨by simpa [bp, bpn] using h4d, by simpa [bp, bpn] using h5a⟩
  have h5b : (1/2 : ℚ) ≤ α := by linarith
  by_cases h5c : α = 1/2
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    have h := (inCellAt_point (i := ⟨5, by norm_num⟩) (α := α)).2 ?_
    · simpa using h
    · simpa [bp, bpn] using h5c
  have h5d : (1/2 : ℚ) < α := lt_of_le_of_ne h5b (Ne.symm h5c)
  by_cases h6a : α < 3/5
  · refine ⟨⟨5, by norm_num⟩, ?_⟩
    apply (inCellAt_open (i := ⟨5, by norm_num⟩) (α := α)).2
    exact ⟨by simpa [bp, bpn] using h5d, by simpa [bp, bpn] using h6a⟩
  have h6b : (3/5 : ℚ) ≤ α := by linarith
  by_cases h6c : α = 3/5
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    have h := (inCellAt_point (i := ⟨6, by norm_num⟩) (α := α)).2 ?_
    · simpa using h
    · simpa [bp, bpn] using h6c
  have h6d : (3/5 : ℚ) < α := lt_of_le_of_ne h6b (Ne.symm h6c)
  by_cases h7a : α < 2/3
  · refine ⟨⟨6, by norm_num⟩, ?_⟩
    apply (inCellAt_open (i := ⟨6, by norm_num⟩) (α := α)).2
    exact ⟨by simpa [bp, bpn] using h6d, by simpa [bp, bpn] using h7a⟩
  have h7b : (2/3 : ℚ) ≤ α := by linarith
  by_cases h7c : α = 2/3
  · refine ⟨⟨17, by norm_num⟩, ?_⟩
    have h := (inCellAt_point (i := ⟨7, by norm_num⟩) (α := α)).2 ?_
    · simpa using h
    · simpa [bp, bpn] using h7c
  have h7d : (2/3 : ℚ) < α := lt_of_le_of_ne h7b (Ne.symm h7c)
  by_cases h8a : α < 3/4
  · refine ⟨⟨7, by norm_num⟩, ?_⟩
    apply (inCellAt_open (i := ⟨7, by norm_num⟩) (α := α)).2
    exact ⟨by simpa [bp, bpn] using h7d, by simpa [bp, bpn] using h8a⟩
  have h8b : (3/4 : ℚ) ≤ α := by linarith
  by_cases h8c : α = 3/4
  · refine ⟨⟨18, by norm_num⟩, ?_⟩
    have h := (inCellAt_point (i := ⟨8, by norm_num⟩) (α := α)).2 ?_
    · simpa using h
    · simpa [bp, bpn] using h8c
  have h8d : (3/4 : ℚ) < α := lt_of_le_of_ne h8b (Ne.symm h8c)
  by_cases h9a : α < 4/5
  · refine ⟨⟨8, by norm_num⟩, ?_⟩
    apply (inCellAt_open (i := ⟨8, by norm_num⟩) (α := α)).2
    exact ⟨by simpa [bp, bpn] using h8d, by simpa [bp, bpn] using h9a⟩
  have h9b : (4/5 : ℚ) ≤ α := by linarith
  by_cases h9c : α = 4/5
  · refine ⟨⟨19, by norm_num⟩, ?_⟩
    have h := (inCellAt_point (i := ⟨9, by norm_num⟩) (α := α)).2 ?_
    · simpa using h
    · simpa [bp, bpn] using h9c
  have h9d : (4/5 : ℚ) < α := lt_of_le_of_ne h9b (Ne.symm h9c)
  refine ⟨⟨9, by norm_num⟩, ?_⟩
  apply (inCellAt_open (i := ⟨9, by norm_num⟩) (α := α)).2
  exact ⟨by simpa [bp, bpn] using h9d, by simpa [bp, bpn, bp_ten] using h1⟩

end
end Q6LP
