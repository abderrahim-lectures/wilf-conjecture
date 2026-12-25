import NumericalSemigroup.Paper33Base
import NumericalSemigroup.Paper32Divset

/-!
# Paper 33, Wave-1 workstream `twod`: shared definitions and API

This file sets up two-dimensional downsets `Y ⊂ ℕ²`, their row widths,
heights, coordinate transposition, the loopy matching number `γ(Y)` of the
loopy graph `G₂(Y)` on all of `Y`, the matching number `vm(G(Y))` of the
divisor graph `G(Y)` on `Y \ {0}`, the dilation `D_t(Y)`, and the elementary
Ferrers/row-width lemmas used by the proofs of:

* `lem:dilationlift`
* `thm:2dmatching`
* `cor:ritm2d`
* `thm:strongL2`
* `lem:L2row`

All statements are over the concrete type `ℕ × ℕ`; arithmetic is exact
`Nat`/`Int`, and there are no axioms beyond the standard Lean/Mathlib ones.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

/-- Exponent vectors of a two-variable monomial in `ℕ²`. -/
abbrev P2 := ℕ × ℕ

/-- The origin `(0,0)` of `ℕ²`. -/
def z2 : P2 := (0, 0)

/-- Coordinatewise order on `ℕ²`. -/
def ple2 (u v : P2) : Prop := u.1 ≤ v.1 ∧ u.2 ≤ v.2

/-- A finite two-dimensional downset: contains `0` and is closed under taking
coordinatewise divisors. This is the two-variable specialization of the
paper's `divset` definition. -/
def IsDown2 (Y : Finset P2) : Prop :=
  z2 ∈ Y ∧ ∀ u ∈ Y, ∀ v : P2, v.1 ≤ u.1 → v.2 ≤ u.2 → v ∈ Y

lemma isDown2_iff_paper32 {Y : Finset P2} : IsDown2 Y ↔ Paper32.DivClosed2 Y := Iff.rfl

lemma z2_mem {Y : Finset P2} (hY : IsDown2 Y) : z2 ∈ Y := hY.1

lemma isDown2_nonempty {Y : Finset P2} (hY : IsDown2 Y) : Y.Nonempty := ⟨z2, hY.1⟩

lemma isDown2_card_pos {Y : Finset P2} (hY : IsDown2 Y) : 0 < Y.card :=
  Finset.card_pos.mpr (isDown2_nonempty hY)

lemma z2_coord (u : P2) (h : u = z2) : u.1 = 0 ∧ u.2 = 0 := by
  rw [h]; simp [z2]

lemma eq_z2_of_coords {u : P2} (h1 : u.1 = 0) (h2 : u.2 = 0) : u = z2 := by
  ext <;> simp [z2, h1, h2]

lemma ple2_refl (u : P2) : ple2 u u := ⟨le_rfl, le_rfl⟩

lemma ple2_trans {a b c : P2} (h1 : ple2 a b) (h2 : ple2 b c) : ple2 a c :=
  ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩

lemma ple2_antisymm {a b : P2} (h1 : ple2 a b) (h2 : ple2 b a) : a = b :=
  Prod.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)

/-- Transposition of `ℕ²` (swapping the two coordinates). -/
def swap2 (p : P2) : P2 := (p.2, p.1)

@[simp] lemma swap2_swap2 (p : P2) : swap2 (swap2 p) = p := rfl

lemma swap2_injective : Function.Injective swap2 := by
  intro a b h
  have h1 : a.2 = b.2 := congrArg Prod.fst h
  have h2 : a.1 = b.1 := congrArg Prod.snd h
  exact Prod.ext h2 h1

/-- Coordinate transposition of a finite set in `ℕ²`. -/
def transpose (Y : Finset P2) : Finset P2 := Y.image swap2

lemma mem_transpose {Y : Finset P2} {p : P2} : p ∈ transpose Y ↔ swap2 p ∈ Y := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, hqp⟩
    have : swap2 p = q := by rw [← hqp]; simp
    simpa [this] using hq
  · intro hp
    exact Finset.mem_image.mpr ⟨swap2 p, hp, by simp⟩

lemma transpose_transpose (Y : Finset P2) : transpose (transpose Y) = Y := by
  ext p
  simp [mem_transpose]

lemma card_transpose (Y : Finset P2) : (transpose Y).card = Y.card := by
  unfold transpose
  rw [Finset.card_image_of_injOn]
  intro a _ b _ h
  exact swap2_injective h

lemma isDown2_transpose {Y : Finset P2} (hY : IsDown2 Y) : IsDown2 (transpose Y) := by
  constructor
  · exact mem_transpose.mpr (by simpa [swap2, z2] using hY.1)
  · intro u hu v hv1 hv2
    rw [mem_transpose] at hu ⊢
    -- `swap2 v ≤ swap2 u` coordinatewise
    exact hY.2 (swap2 u) hu (swap2 v) hv2 hv1

/-- The `i`-th row of `Y` (points with first coordinate `i`). -/
def rowFinset (Y : Finset P2) (i : ℕ) : Finset P2 :=
  Y.filter (fun p => p.1 = i)

/-- Row width `λ_i`: number of points in the `i`-th row. -/
def rowWidth (Y : Finset P2) (i : ℕ) : ℕ :=
  (rowFinset Y i).card

/-- Height `r`: the number of nonempty rows (largest first coordinate + 1). -/
def height (Y : Finset P2) : ℕ :=
  Y.sup (fun p => p.1) + 1

lemma mem_rowFinset {Y : Finset P2} {i : ℕ} {p : P2} :
    p ∈ rowFinset Y i ↔ p ∈ Y ∧ p.1 = i := by
  simp [rowFinset]

/-- The set of second coordinates occurring in row `i`. -/
def rowSecondSet (Y : Finset P2) (i : ℕ) : Finset ℕ :=
  (rowFinset Y i).image (fun p => p.2)

lemma rowSecondSet_card (Y : Finset P2) (i : ℕ) :
    (rowSecondSet Y i).card = rowWidth Y i := by
  unfold rowSecondSet rowWidth
  rw [Finset.card_image_of_injOn]
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_rowFinset] at hp hq
  apply Prod.ext
  · exact hp.2.trans hq.2.symm
  · exact hpq

lemma rowSecondSet_downclosed (Y : Finset P2) (hY : IsDown2 Y) (i : ℕ) :
    ∀ j ∈ rowSecondSet Y i, ∀ j' : ℕ, j' ≤ j → j' ∈ rowSecondSet Y i := by
  intro j hj j' hj'
  rcases Finset.mem_image.mp hj with ⟨p, hp, hpj⟩
  rw [mem_rowFinset] at hp
  obtain ⟨hpY, hpi⟩ := hp
  refine Finset.mem_image.mpr ⟨(i, j'), ?_, rfl⟩
  rw [mem_rowFinset]
  refine ⟨hY.2 p hpY (i, j') ?_ ?_, rfl⟩
  · rw [hpi]
  · rw [hpj]; exact hj'

lemma rowSecondSet_eq_range (Y : Finset P2) (hY : IsDown2 Y) (i : ℕ) :
    rowSecondSet Y i = Finset.range (rowWidth Y i) := by
  rw [← rowSecondSet_card Y i]
  exact Paper32.eq_range_card_of_downclosed (rowSecondSet Y i)
    (rowSecondSet_downclosed Y hY i)

/-- Ferrers membership: `(i,j) ∈ Y` iff `j` lies below the `i`-th row width. -/
lemma mem_row_iff (Y : Finset P2) (hY : IsDown2 Y) (i j : ℕ) :
    ((i, j) ∈ Y) ↔ j < rowWidth Y i := by
  constructor
  · intro h
    have hj : j ∈ rowSecondSet Y i := by
      refine Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩
      rw [mem_rowFinset]
      exact ⟨h, rfl⟩
    rw [rowSecondSet_eq_range Y hY i] at hj
    exact Finset.mem_range.mp hj
  · intro hj
    have hj' : j ∈ rowSecondSet Y i := by
      rw [rowSecondSet_eq_range Y hY i]
      exact Finset.mem_range.mpr hj
    rcases Finset.mem_image.mp hj' with ⟨p, hp, hp2⟩
    rw [mem_rowFinset] at hp
    have hpeq : p = (i, j) := Prod.ext hp.2 hp2
    rw [hpeq] at hp
    exact hp.1

/-- Row widths are nonincreasing in the row index. -/
lemma rowWidth_mono (Y : Finset P2) (hY : IsDown2 Y) {i i' : ℕ} (hii : i ≤ i') :
    rowWidth Y i' ≤ rowWidth Y i := by
  have hsub : Finset.range (rowWidth Y i') ⊆ Finset.range (rowWidth Y i) := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    have hmem : (i', j) ∈ Y := (mem_row_iff Y hY i' j).mpr hj
    have hmem2 : (i, j) ∈ Y := hY.2 (i', j) hmem (i, j) hii le_rfl
    exact (mem_row_iff Y hY i j).mp hmem2
  have := Finset.card_le_card hsub
  simpa using this

lemma rowWidth_anti (Y : Finset P2) (hY : IsDown2 Y) {i i' : ℕ} (hii : i ≤ i') :
    rowWidth Y i' ≤ rowWidth Y i := rowWidth_mono Y hY hii

lemma height_spec (Y : Finset P2) (hY : IsDown2 Y) :
    ∃ p ∈ Y, p.1 + 1 = height Y := by
  obtain ⟨p, hpY, hmax⟩ := Finset.exists_max_image Y (fun u => u.1) (isDown2_nonempty hY)
  refine ⟨p, hpY, ?_⟩
  have hsup : Y.sup (fun u => u.1) = p.1 := by
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro b hb
      exact hmax b hb
    · exact Finset.le_sup (f := fun u : P2 => u.1) hpY
  unfold height
  omega

lemma height_pos (Y : Finset P2) (hY : IsDown2 Y) : 0 < height Y := by
  obtain ⟨p, hpY, hp⟩ := height_spec Y hY
  have : 0 ≤ p.1 := Nat.zero_le _
  omega

lemma rowWidth_pos_iff_lt_height (Y : Finset P2) (hY : IsDown2 Y) (i : ℕ) :
    0 < rowWidth Y i ↔ i < height Y := by
  constructor
  · intro hw
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hw
    -- `j` is a second coordinate of a point in row `i`
    -- obtain directly a point in row i from cardinality
    rcases Finset.card_pos.mp hw with ⟨p, hp⟩
    rw [mem_rowFinset] at hp
    have hle : p.1 ≤ Y.sup (fun v : P2 => v.1) :=
      Finset.le_sup (f := fun v : P2 => v.1) hp.1
    have hpi : p.1 = i := hp.2
    unfold height
    omega
  · intro hi
    obtain ⟨p, hpY, hpheight⟩ := height_spec Y hY
    have hjp : i ≤ p.1 := by omega
    have hmem : (i, 0) ∈ Y := hY.2 p hpY (i, 0) hjp (Nat.zero_le _)
    have := (mem_row_iff Y hY i 0).mp hmem
    exact Nat.zero_lt_of_lt this

lemma rowWidth_zero_of_ge_height (Y : Finset P2) (hY : IsDown2 Y) {i : ℕ}
    (hi : height Y ≤ i) : rowWidth Y i = 0 := by
  have hnot : ¬ 0 < rowWidth Y i := by
    rw [rowWidth_pos_iff_lt_height Y hY]
    omega
  omega

/-- Sum of row widths recovers the cardinality of `Y`. -/
lemma card_eq_sum_rowWidth (Y : Finset P2) (hY : IsDown2 Y) :
    Y.card = ∑ i ∈ Finset.range (height Y), rowWidth Y i := by
  have hcover : (Finset.range (height Y)).biUnion (fun i => rowFinset Y i) = Y := by
    ext p
    constructor
    · intro hp
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨i, hi, hpi⟩
      exact (mem_rowFinset.mp hpi).1
    · intro hp
      rw [Finset.mem_biUnion]
      refine ⟨p.1, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hj : p.2 < rowWidth Y p.1 := (mem_row_iff Y hY p.1 p.2).mp hp
        exact (rowWidth_pos_iff_lt_height Y hY p.1).mp (Nat.zero_lt_of_lt hj)
      · rw [mem_rowFinset]; exact ⟨hp, rfl⟩
  have hpair : ((Finset.range (height Y) : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun i => rowFinset Y i) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    rw [mem_rowFinset] at hpi hpj
    exact hij (hpi.2.symm.trans hpj.2)
  have hc := Finset.card_biUnion hpair
  rw [hcover] at hc
  exact hc

/-- Column width: number of points with second coordinate `j`. -/
def colWidth (Y : Finset P2) (j : ℕ) : ℕ :=
  (Y.filter (fun p => p.2 = j)).card

lemma rowWidth_transpose (Y : Finset P2) (j : ℕ) :
    rowWidth (transpose Y) j = colWidth Y j := by
  have himg : rowFinset (transpose Y) j =
      (Y.filter (fun p => p.2 = j)).image swap2 := by
    ext p
    constructor
    · intro hp
      rw [mem_rowFinset] at hp
      obtain ⟨hpT, hp1⟩ := hp
      rw [mem_transpose] at hpT
      refine Finset.mem_image.mpr ⟨swap2 p, ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨hpT, hp1⟩
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, hqp⟩
      rw [Finset.mem_filter] at hq
      rw [mem_rowFinset]
      refine ⟨?_, ?_⟩
      · rw [mem_transpose, ← hqp]
        simpa using hq.1
      · rw [← hqp]
        simpa [swap2] using hq.2
  unfold rowWidth colWidth
  rw [himg, Finset.card_image_of_injOn]
  intro a _ b _ hab
  exact swap2_injective hab

/-- For a nonempty downset, the height of the transpose equals the first row
width. -/
lemma height_transpose_eq_rowWidth_zero (Y : Finset P2) (hY : IsDown2 Y) :
    height (transpose Y) = rowWidth Y 0 := by
  have hYt : IsDown2 (transpose Y) := isDown2_transpose hY
  have hiff : ∀ j : ℕ, j < height (transpose Y) ↔ j < rowWidth Y 0 := by
    intro j
    rw [← rowWidth_pos_iff_lt_height (transpose Y) hYt j, rowWidth_transpose]
    constructor
    · intro h
      obtain ⟨p, hp⟩ := Finset.card_pos.mp h
      rw [Finset.mem_filter] at hp
      have hmem : (0, j) ∈ Y := by
        refine hY.2 p hp.1 (0, j) (Nat.zero_le _) ?_
        rw [hp.2]
      exact (mem_row_iff Y hY 0 j).mp hmem
    · intro hj
      have hmem : (0, j) ∈ Y := (mem_row_iff Y hY 0 j).mpr hj
      exact Finset.card_pos.mpr ⟨(0, j), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
  apply le_antisymm
  · have hpos : 0 < height (transpose Y) := height_pos (transpose Y) hYt
    have := (hiff (height (transpose Y) - 1)).mp (by omega)
    omega
  · by_contra hlt
    push Not at hlt
    have := (hiff (height (transpose Y))).mpr hlt
    omega

/-- Column width equals the number of rows whose width exceeds `j`. -/
lemma colWidth_eq_card_lt (Y : Finset P2) (hY : IsDown2 Y) (j : ℕ) :
    colWidth Y j =
      ((Finset.range (height Y)).filter (fun i => j < rowWidth Y i)).card := by
  unfold colWidth
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hpY, hp2⟩ := hp
    have hpeq : p = (p.1, j) := Prod.ext rfl hp2
    rw [hpeq] at hpY
    have hjlt : j < rowWidth Y p.1 := (mem_row_iff Y hY p.1 j).mp hpY
    have hpos : 0 < rowWidth Y p.1 := Nat.zero_lt_of_lt hjlt
    have hlt : p.1 < height Y := (rowWidth_pos_iff_lt_height Y hY p.1).mp hpos
    exact ⟨Finset.mem_range.mpr hlt, hjlt⟩
  · intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    apply Prod.ext
    · exact hab
    · rw [ha.2, hb.2]
  · intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hiRange, hjlt⟩ := hi
    rw [Finset.mem_range] at hiRange
    refine ⟨(i, j), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨(mem_row_iff Y hY i j).mpr hjlt, rfl⟩


/-! ## Loopy matchings and matching numbers -/

/-- A matching of the loopy sum graph on `Y`: a partner involution on a
covered vertex set `S ⊆ Y`, with `u + partner u ∈ Y` for every covered `u`
(a fixed point is a loop, a two-point orbit is a true edge). -/
structure LoopyMatch (Y : Finset P2) where
  S : Finset P2
  partner : P2 → P2
  hS : ∀ u ∈ S, u ∈ Y
  hpartner : ∀ u ∈ S, partner u ∈ S
  hinvol : ∀ u ∈ S, partner (partner u) = u
  hsum : ∀ u ∈ S, u + partner u ∈ Y

/-- A matching of `G(Y)` (rather than `G₂(Y)`): no covered vertex is `0`. -/
def LoopyMatch.IsG {Y : Finset P2} (M : LoopyMatch Y) : Prop :=
  ∀ u ∈ M.S, u ≠ z2

lemma LoopyMatch.card_le {Y : Finset P2} (M : LoopyMatch Y) : M.S.card ≤ Y.card :=
  Finset.card_le_card (fun u hu => M.hS u hu)

def emptyMatch (Y : Finset P2) : LoopyMatch Y where
  S := ∅
  partner := fun _ => z2
  hS := by simp
  hpartner := by simp
  hinvol := by simp
  hsum := by simp

lemma emptyMatch_isG (Y : Finset P2) : (emptyMatch Y).IsG := by
  intro u hu
  simp [emptyMatch] at hu

/-- `γ(Y)`: maximum number of vertices covered by a matching of the loopy
graph `G₂(Y)` on all of `Y`. -/
noncomputable def γ (Y : Finset P2) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ M : LoopyMatch Y, M.S.card = k) Y.card

lemma le_γ {Y : Finset P2} (M : LoopyMatch Y) : M.S.card ≤ γ Y := by
  classical
  unfold γ
  by_contra hnot
  have hlt : Nat.findGreatest (fun k => ∃ M : LoopyMatch Y, M.S.card = k) Y.card < M.S.card :=
    Nat.lt_of_not_ge hnot
  exact Nat.findGreatest_is_greatest hlt M.card_le ⟨M, rfl⟩

lemma exists_γ_matching (Y : Finset P2) :
    ∃ M : LoopyMatch Y, M.S.card = γ Y := by
  classical
  unfold γ
  have hP0 : (fun k => ∃ M : LoopyMatch Y, M.S.card = k) 0 :=
    ⟨emptyMatch Y, by simp [emptyMatch]⟩
  exact Nat.findGreatest_spec (P := fun k => ∃ M : LoopyMatch Y, M.S.card = k)
    (Nat.zero_le Y.card) hP0

/-- `vm(G(Y))`: maximum number of nonzero vertices covered by a matching of
the divisor graph `G(Y)` on `Y \ {0}`. -/
noncomputable def vmG (Y : Finset P2) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ M : LoopyMatch Y, M.IsG ∧ M.S.card = k) Y.card

lemma le_vmG {Y : Finset P2} {M : LoopyMatch Y} (hM : M.IsG) :
    M.S.card ≤ vmG Y := by
  classical
  unfold vmG
  by_contra hnot
  have hlt : Nat.findGreatest (fun k => ∃ M : LoopyMatch Y, M.IsG ∧ M.S.card = k) Y.card < M.S.card :=
    Nat.lt_of_not_ge hnot
  exact Nat.findGreatest_is_greatest hlt M.card_le ⟨M, hM, rfl⟩

lemma exists_vmG_matching (Y : Finset P2) :
    ∃ M : LoopyMatch Y, M.IsG ∧ M.S.card = vmG Y := by
  classical
  unfold vmG
  have hP0 : (fun k => ∃ M : LoopyMatch Y, M.IsG ∧ M.S.card = k) 0 :=
    ⟨emptyMatch Y, emptyMatch_isG Y, by simp [emptyMatch]⟩
  exact Nat.findGreatest_spec (P := fun k => ∃ M : LoopyMatch Y, M.IsG ∧ M.S.card = k)
    (Nat.zero_le Y.card) hP0

/-- Union of two loopy matchings on disjoint covered sets. -/
def LoopyMatch.union {Y : Finset P2} (M1 M2 : LoopyMatch Y)
    (hdisj : Disjoint M1.S M2.S) : LoopyMatch Y where
  S := M1.S ∪ M2.S
  partner := fun u => if u ∈ M1.S then M1.partner u else M2.partner u
  hS := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact M1.hS u h1
    · exact M2.hS u h2
  hpartner := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · rw [Finset.mem_union]
      left
      simp only [if_pos h1]
      exact M1.hpartner u h1
    · have hnot1 : u ∉ M1.S := by
        intro h; exact (Finset.disjoint_left.mp hdisj) h h2
      rw [Finset.mem_union]
      right
      simp only [if_neg hnot1]
      exact M2.hpartner u h2
  hinvol := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · have hp1 : M1.partner u ∈ M1.S := M1.hpartner u h1
      have hpnot2 : M1.partner u ∉ M2.S := by
        intro h; exact (Finset.disjoint_left.mp hdisj) hp1 h
      simp only [if_pos h1, if_pos hp1]
      exact M1.hinvol u h1
    · have hnot1 : u ∉ M1.S := by
        intro h; exact (Finset.disjoint_left.mp hdisj) h h2
      have hp2 : M2.partner u ∈ M2.S := M2.hpartner u h2
      have hpnot1 : M2.partner u ∉ M1.S := by
        intro h; exact (Finset.disjoint_left.mp hdisj) h hp2
      simp only [if_neg hnot1, if_neg hpnot1]
      exact M2.hinvol u h2
  hsum := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · simp only [if_pos h1]
      exact M1.hsum u h1
    · have hnot1 : u ∉ M1.S := by
        intro h; exact (Finset.disjoint_left.mp hdisj) h h2
      simp only [if_neg hnot1]
      exact M2.hsum u h2

lemma LoopyMatch.union_card {Y : Finset P2} (M1 M2 : LoopyMatch Y)
    (hdisj : Disjoint M1.S M2.S) :
    (M1.union M2 hdisj).S.card = M1.S.card + M2.S.card := by
  unfold LoopyMatch.union
  exact Finset.card_union_of_disjoint hdisj

lemma LoopyMatch.union_isG {Y : Finset P2} {M1 M2 : LoopyMatch Y}
    (hdisj : Disjoint M1.S M2.S) (h1 : M1.IsG) (h2 : M2.IsG) :
    (M1.union M2 hdisj).IsG := by
  intro u hu
  rcases Finset.mem_union.mp hu with h | h
  · exact h1 u h
  · exact h2 u h

/-- Coordinate swap of a loopy matching gives a matching on the transpose. -/
def LoopyMatch.swapMatch {Y : Finset P2} (M : LoopyMatch Y) :
    LoopyMatch (transpose Y) where
  S := M.S.image swap2
  partner := fun u => swap2 (M.partner (swap2 u))
  hS := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hpS, rfl⟩
    rw [mem_transpose]
    simpa using M.hS p hpS
  hpartner := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hpS, rfl⟩
    refine Finset.mem_image.mpr ⟨M.partner p, M.hpartner p hpS, ?_⟩
    simp
  hinvol := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hpS, rfl⟩
    simp only [swap2_swap2]
    rw [M.hinvol p hpS]
  hsum := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hpS, rfl⟩
    rw [mem_transpose]
    have hsumY : p + M.partner p ∈ Y := M.hsum p hpS
    have hrew : swap2 (swap2 p + swap2 (M.partner (swap2 (swap2 p)))) =
        p + M.partner p := by
      simp only [swap2_swap2]
      ext <;> simp [swap2] <;> omega
    rw [hrew]
    exact hsumY

lemma LoopyMatch.card_swapMatch {Y : Finset P2} (M : LoopyMatch Y) :
    M.swapMatch.S.card = M.S.card := by
  unfold LoopyMatch.swapMatch
  rw [Finset.card_image_of_injOn]
  intro a _ b _ h
  exact swap2_injective h

lemma LoopyMatch.isG_swapMatch {Y : Finset P2} {M : LoopyMatch Y}
    (hM : M.IsG) : M.swapMatch.IsG := by
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨p, hpS, rfl⟩
  intro hzero
  have hpz : swap2 p = z2 := hzero
  have hpp : p = swap2 z2 := by
    calc p = swap2 (swap2 p) := (swap2_swap2 p).symm
      _ = swap2 z2 := by rw [hpz]
  have hz : swap2 z2 = z2 := by simp [swap2, z2]
  rw [hz] at hpp
  exact hM p hpS hpp

/-- Coordinate swap of a matching on the transpose gives a matching on `Y`. -/
def LoopyMatch.unswapMatch {Y : Finset P2} (M : LoopyMatch (transpose Y)) :
    LoopyMatch Y where
  S := M.S.image swap2
  partner := fun u => swap2 (M.partner (swap2 u))
  hS := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hpS, rfl⟩
    have hpT : swap2 p ∈ Y := by
      have := M.hS p hpS
      rw [mem_transpose] at this
      simpa using this
    simpa [swap2_swap2] using hpT
  hpartner := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hpS, rfl⟩
    refine Finset.mem_image.mpr ⟨M.partner p, M.hpartner p hpS, ?_⟩
    simp
  hinvol := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hpS, rfl⟩
    simp only [swap2_swap2]
    rw [M.hinvol p hpS]
  hsum := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hpS, rfl⟩
    have hsumT : p + M.partner p ∈ transpose Y := M.hsum p hpS
    rw [mem_transpose] at hsumT
    have hsumY : swap2 (p + M.partner p) ∈ Y := hsumT
    convert hsumY using 1
    simp only [swap2_swap2]
    ext <;> simp [swap2] <;> omega

lemma LoopyMatch.card_unswapMatch {Y : Finset P2} (M : LoopyMatch (transpose Y)) :
    M.unswapMatch.S.card = M.S.card := by
  unfold LoopyMatch.unswapMatch
  rw [Finset.card_image_of_injOn]
  intro a _ b _ h
  exact swap2_injective h

lemma LoopyMatch.isG_unswapMatch {Y : Finset P2}
    {M : LoopyMatch (transpose Y)} (hM : M.IsG) : M.unswapMatch.IsG := by
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨p, hpS, rfl⟩
  intro hzero
  have hpz : swap2 p = z2 := hzero
  have hpp : p = swap2 z2 := by
    calc p = swap2 (swap2 p) := (swap2_swap2 p).symm
      _ = swap2 z2 := by rw [hpz]
  have hz : swap2 z2 = z2 := by simp [swap2, z2]
  rw [hz] at hpp
  exact hM p hpS hpp

lemma γ_transpose (Y : Finset P2) : γ (transpose Y) = γ Y := by
  apply le_antisymm
  · obtain ⟨M, hM⟩ := exists_γ_matching (transpose Y)
    have hle := le_γ M.unswapMatch
    rw [M.card_unswapMatch, hM] at hle
    exact hle
  · obtain ⟨M, hM⟩ := exists_γ_matching Y
    have hle := le_γ M.swapMatch
    rw [M.card_swapMatch, hM] at hle
    exact hle

lemma vmG_transpose (Y : Finset P2) : vmG (transpose Y) = vmG Y := by
  apply le_antisymm
  · obtain ⟨M, hG, hM⟩ := exists_vmG_matching (transpose Y)
    have hle := le_vmG (M := M.unswapMatch) (LoopyMatch.isG_unswapMatch (M := M) hG)
    rw [M.card_unswapMatch, hM] at hle
    exact hle
  · obtain ⟨M, hG, hM⟩ := exists_vmG_matching Y
    have hle := le_vmG (M := M.swapMatch) (LoopyMatch.isG_swapMatch (M := M) hG)
    rw [M.card_swapMatch, hM] at hle
    exact hle

/-- A corner (maximal nonzero monomial) of a 2D downset. -/
def IsCorner2 (Y : Finset P2) (c : P2) : Prop :=
  c ∈ Y ∧ c ≠ z2 ∧ ∀ v ∈ Y, c.1 ≤ v.1 → c.2 ≤ v.2 → v = c

lemma exists_corner2 (Y : Finset P2) (hY : IsDown2 Y) (hcard : 2 ≤ Y.card) :
    ∃ c, IsCorner2 Y c := by
  classical
  obtain ⟨c, hcY, hmax⟩ :=
    Finset.exists_max_image Y (fun p => p.1 + p.2) (isDown2_nonempty hY)
  have hcne : c ≠ z2 := by
    intro hcz
    have hsub : ∀ p ∈ Y, p = z2 := by
      intro p hp
      have hle : p.1 + p.2 ≤ c.1 + c.2 := hmax p hp
      rw [hcz] at hle
      simp [z2] at hle
      have h1 : p.1 = 0 := by omega
      have h2 : p.2 = 0 := by omega
      exact eq_z2_of_coords h1 h2
    have hYeq : Y = {z2} := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_singleton]
        exact hsub p hp
      · intro hp
        rw [Finset.mem_singleton] at hp
        rw [hp]
        exact hY.1
    rw [hYeq] at hcard
    simp at hcard
  refine ⟨c, hcY, hcne, ?_⟩
  intro v hvY h1 h2
  by_contra hne
  have hlt : c.1 + c.2 < v.1 + v.2 := by
    have hstrict : c.1 < v.1 ∨ c.2 < v.2 := by
      by_contra hnot
      push Not at hnot
      apply hne
      exact Prod.ext (le_antisymm hnot.1 h1) (le_antisymm hnot.2 h2)
    omega
  have := hmax v hvY
  omega

lemma corner_not_mem_match {Y : Finset P2} {M : LoopyMatch Y} (hM : M.IsG)
    {c : P2} (hc : IsCorner2 Y c) : c ∉ M.S := by
  intro hcS
  have hcp : M.partner c ∈ M.S := M.hpartner c hcS
  have hpne : M.partner c ≠ z2 := hM _ hcp
  have hsum : c + M.partner c ∈ Y := M.hsum c hcS
  have hcle : c.1 ≤ (c + M.partner c).1 ∧ c.2 ≤ (c + M.partner c).2 := by
    constructor
    · simpa using Nat.le_add_right c.1 (M.partner c).1
    · simpa using Nat.le_add_right c.2 (M.partner c).2
  have hne : (c + M.partner c) ≠ c := by
    intro h
    have h1 : c.1 + (M.partner c).1 = c.1 := by
      have := congrArg Prod.fst h
      simpa using this
    have h2 : c.2 + (M.partner c).2 = c.2 := by
      have := congrArg Prod.snd h
      simpa using this
    have hp1 : (M.partner c).1 = 0 := by omega
    have hp2 : (M.partner c).2 = 0 := by omega
    exact hpne (eq_z2_of_coords hp1 hp2)
  have heq : c + M.partner c = c := hc.2.2 (c + M.partner c) hsum hcle.1 hcle.2
  exact hne heq

/-! ## Dilations -/

/-- The `t × t` block `B_y = {t y + (a,b) : 0 ≤ a,b < t}`. -/
def block (t : ℕ) (y : P2) : Finset P2 :=
  ((Finset.range t).product (Finset.range t)).image
    (fun ab : P2 => (t * y.1 + ab.1, t * y.2 + ab.2))

lemma mem_block {t : ℕ} {y z : P2} :
    z ∈ block t y ↔
      ∃ a b : ℕ, a < t ∧ b < t ∧ z = (t * y.1 + a, t * y.2 + b) := by
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨ab, hab, hzab⟩
    rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
    exact ⟨ab.1, ab.2, hab.1, hab.2, hzab.symm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
    rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨ha, hb⟩

lemma mul_add_div_mod (t y a : ℕ) (ht : 0 < t) (ha : a < t) :
    (t * y + a) / t = y ∧ (t * y + a) % t = a := by
  constructor
  · rw [Nat.mul_add_div ht y a, Nat.div_eq_of_lt ha, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

lemma block_mem_iff_div {t : ℕ} (ht : 0 < t) {y z : P2} :
    z ∈ block t y ↔ z.1 / t = y.1 ∧ z.2 / t = y.2 := by
  constructor
  · intro hz
    rcases mem_block.mp hz with ⟨a, b, ha, hb, rfl⟩
    exact ⟨(mul_add_div_mod t y.1 a ht ha).1, (mul_add_div_mod t y.2 b ht hb).1⟩
  · rintro ⟨h1, h2⟩
    have hz1 : t * (z.1 / t) + z.1 % t = z.1 := Nat.div_add_mod z.1 t
    have hz2 : t * (z.2 / t) + z.2 % t = z.2 := Nat.div_add_mod z.2 t
    refine mem_block.mpr ⟨z.1 % t, z.2 % t, Nat.mod_lt _ ht, Nat.mod_lt _ ht, ?_⟩
    apply Prod.ext
    · calc z.1 = t * (z.1 / t) + z.1 % t := hz1.symm
        _ = t * y.1 + z.1 % t := by rw [h1]
    · calc z.2 = t * (z.2 / t) + z.2 % t := hz2.symm
        _ = t * y.2 + z.2 % t := by rw [h2]

lemma block_card (t : ℕ) (y : P2) : (block t y).card = t * t := by
  unfold block
  rw [Finset.card_image_of_injOn]
  · rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range]
  · intro a _ b _ hab
    have h1 : a.1 = b.1 := by
      have := congrArg Prod.fst hab
      simp only at this
      exact Nat.add_left_cancel this
    have h2 : a.2 = b.2 := by
      have := congrArg Prod.snd hab
      simp only at this
      exact Nat.add_left_cancel this
    exact Prod.ext h1 h2

lemma block_disjoint {t : ℕ} (ht : 0 < t) {y y' : P2} (hne : y ≠ y') :
    Disjoint (block t y) (block t y') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  rw [block_mem_iff_div ht] at hz hz'
  exact hne (Prod.ext (hz.1.symm.trans hz'.1) (hz.2.symm.trans hz'.2))

/-- The `t × t` dilation `D_t(Y)`: points whose quotient by `t` lies in `Y`. -/
def Dt (t : ℕ) (Y : Finset P2) : Finset P2 :=
  Y.biUnion (block t)

lemma mem_Dt_iff {t : ℕ} (ht : 0 < t) {Y : Finset P2} {z : P2} :
    z ∈ Dt t Y ↔ (z.1 / t, z.2 / t) ∈ Y := by
  constructor
  · intro hz
    rw [Dt, Finset.mem_biUnion] at hz
    rcases hz with ⟨y, hyY, hzy⟩
    rw [block_mem_iff_div ht] at hzy
    have hq : (z.1 / t, z.2 / t) = y := Prod.ext hzy.1 hzy.2
    rwa [hq]
  · intro hq
    rw [Dt, Finset.mem_biUnion]
    refine ⟨(z.1 / t, z.2 / t), hq, ?_⟩
    rw [block_mem_iff_div ht]
    exact ⟨rfl, rfl⟩

lemma card_Dt (Y : Finset P2) {t : ℕ} (ht : 0 < t) :
    (Dt t Y).card = Y.card * (t * t) := by
  unfold Dt
  have hpair : ((Y : Finset P2) : Set P2).PairwiseDisjoint (block t) := by
    intro y hy y' hy' hne
    rw [Function.onFun]
    exact block_disjoint ht hne
  rw [Finset.card_biUnion hpair]
  calc ∑ y ∈ Y, (block t y).card = ∑ _y ∈ Y, (t * t) := by
        apply Finset.sum_congr rfl
        intro y hy
        exact block_card t y
    _ = Y.card * (t * t) := by simp [Finset.sum_const, mul_comm]

lemma isDown2_Dt {Y : Finset P2} (hY : IsDown2 Y) {t : ℕ} (ht : 0 < t) :
    IsDown2 (Dt t Y) := by
  constructor
  · rw [mem_Dt_iff ht]
    simpa [z2] using hY.1
  · intro u hu v hv1 hv2
    rw [mem_Dt_iff ht] at hu ⊢
    exact hY.2 (u.1 / t, u.2 / t) hu (v.1 / t, v.2 / t)
      (Nat.div_le_div_right hv1) (Nat.div_le_div_right hv2)

/-! ## Row prefixes -/

/-- The first `m` points of row `i`. -/
def rowPrefix (i m : ℕ) : Finset P2 :=
  (Finset.range m).image (fun j => (i, j))

lemma mem_rowPrefix {i m : ℕ} {u : P2} :
    u ∈ rowPrefix i m ↔ u.1 = i ∧ u.2 < m := by
  constructor
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨j, hj, hju⟩
    rw [Finset.mem_range] at hj
    rw [← hju]
    exact ⟨rfl, hj⟩
  · rintro ⟨h1, h2⟩
    refine Finset.mem_image.mpr ⟨u.2, ?_, ?_⟩
    · rw [Finset.mem_range]; exact h2
    · apply Prod.ext
      · exact h1.symm
      · rfl

lemma card_rowPrefix (i m : ℕ) : (rowPrefix i m).card = m := by
  unfold rowPrefix
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have := congrArg Prod.snd hab
    simpa using this

lemma mem_rowPrefix_biUnion {t : ℕ} {m : ℕ → ℕ} {u : P2} :
    u ∈ (Finset.range t).biUnion (fun i => rowPrefix i (m i)) ↔
      u.1 < t ∧ u.2 < m u.1 := by
  constructor
  · intro hu
    rw [Finset.mem_biUnion] at hu
    rcases hu with ⟨i, hi, hui⟩
    rw [mem_rowPrefix] at hui
    rw [Finset.mem_range] at hi
    rw [hui.1]
    exact ⟨hi, hui.2⟩
  · rintro ⟨h1, h2⟩
    rw [Finset.mem_biUnion]
    refine ⟨u.1, Finset.mem_range.mpr h1, ?_⟩
    rw [mem_rowPrefix]
    exact ⟨rfl, h2⟩

end

end NumericalSemigroup.Paper33
