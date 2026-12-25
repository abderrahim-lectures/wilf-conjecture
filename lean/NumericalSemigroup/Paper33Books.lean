import NumericalSemigroup.Paper33Base

/-!
# Paper 33, workstream `books`

This module formalizes the book families of Section 2 of
`papers/wilf-etame-rit-n3.tex` (v4):

* `thm_books`: the five assertions for the triangular book `B_r = bookP r`,
  including the exact matching number `vm (bookP r)` in both parities and the
  exact RIT margin `0` (even `r`) or `2` (odd `r`);
* `cor_books_consequences`: the number of maximal monomials of a
  residue-injective downset is unbounded, and strict RIT fails at even books;
* `thm_rectbooks`: cardinality, degree-one points, `Dcount`, residue injectivity,
  matching lower bound and positive margin for the rectangular book
  `R_{r_1,r_2,c}`.

The base module `NumericalSemigroup.Paper33Base` supplies `bookP`, its
cardinality, divisor-closedness, degree-one count, `Dcount`, corner count and
the residue injection of `thm_books`.  Here we add the degree stratification,
the degree-complement mate involution, the exact matching numbers, the
rectangular book and its matching.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

/-! ## Degree bookkeeping for the triangular book -/

/-- Total degree of a monomial in `P3 = ℕ³`. -/
def bdeg (u : P3) : ℕ := u.x + u.y + u.z

lemma bdeg_padd (u v : P3) : bdeg (padd u v) = bdeg u + bdeg v := by
  simp [bdeg, padd]; omega

lemma bdeg_eq_zero_iff (u : P3) : bdeg u = 0 ↔ u = pzero := by
  constructor
  · intro h
    apply P3.ext' <;> simp [pzero] <;> unfold bdeg at h <;> omega
  · intro h; subst h; simp [bdeg, pzero]

lemma bookP_pos {r : ℕ} {u : P3} (hu : u ∈ bookP r) : 1 ≤ r := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
    omega
  · obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
    omega

lemma bookP_ne_zero_bdeg_pos {r : ℕ} {u : P3} (hu : u ∈ bookP r) (hu0 : u ≠ pzero) :
    1 ≤ bdeg u := by
  by_contra h
  have h0 : bdeg u = 0 := by omega
  exact hu0 ((bdeg_eq_zero_iff u).mp h0)

lemma bksBookPXEqZeroOfYNe {r : ℕ} {u : P3} (hu : u ∈ bookP r) (hy : u.y ≠ 0) :
    u.x = 0 := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
    simp at hy
  · obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
    rfl

lemma bksBookPYEqZeroOfXNe {r : ℕ} {u : P3} (hu : u ∈ bookP r) (hx : u.x ≠ 0) :
    u.y = 0 := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
    rfl
  · obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
    simp at hx

/-- Canonical private index of a point of `B_r`: the `x`-coordinate when it
lies on the first page (`y = 0`), and the `y`-coordinate otherwise (then
`x = 0`).  On the shared axis this index is `0`. -/
def canonIdx (u : P3) : ℕ := if u.y = 0 then u.x else u.y

lemma canonIdx_le_bdeg {r : ℕ} {u : P3} (hu : u ∈ bookP r) : canonIdx u ≤ bdeg u := by
  unfold canonIdx bdeg
  by_cases hy : u.y = 0
  · rw [if_pos hy]; omega
  · rw [if_neg hy]
    have hx : u.x = 0 := bksBookPXEqZeroOfYNe hu hy
    omega

lemma bdeg_eq_canonIdx_add_z {r : ℕ} {u : P3} (hu : u ∈ bookP r) :
    bdeg u = canonIdx u + u.z := by
  unfold canonIdx bdeg
  by_cases hy : u.y = 0
  · rw [if_pos hy]; simp [hy]
  · rw [if_neg hy]
    have hx : u.x = 0 := bksBookPXEqZeroOfYNe hu hy
    omega

/-- Points of `B_r` of a fixed degree `t < r`: there are `2t+1` of them
(`t` private to each page and one on the shared axis). -/
lemma bookP_deg_filter_card {r t : ℕ} (ht : t < r) :
    ((bookP r).filter (fun u => bdeg u = t)).card = 2 * t + 1 := by
  classical
  let A : Finset P3 := (Finset.range (t + 1)).image (fun i => (⟨i, 0, t - i⟩ : P3))
  let B : Finset P3 := (Finset.range (t + 1)).image (fun j => (⟨0, j, t - j⟩ : P3))
  have hAcard : A.card = t + 1 := by
    dsimp [A]
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      have := congrArg P3.x hab
      simpa using this
  have hBcard : B.card = t + 1 := by
    dsimp [B]
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      have := congrArg P3.y hab
      simpa using this
  have hInter : A ∩ B = {(⟨0, 0, t⟩ : P3)} := by
    ext u
    constructor
    · intro hu
      rw [Finset.mem_inter] at hu
      obtain ⟨huA, huB⟩ := hu
      rw [Finset.mem_image] at huA huB
      obtain ⟨i, hi, rfl⟩ := huA
      obtain ⟨j, hj, hji⟩ := huB
      have hi0 : i = 0 := by
        have := congrArg P3.x hji
        simpa using this.symm
      have hj0 : j = 0 := by
        have := congrArg P3.y hji
        simpa using this
      subst hi0
      subst hj0
      rw [Finset.mem_singleton]
      apply P3.ext' <;> simp
    · intro hu
      rw [Finset.mem_singleton] at hu
      subst hu
      rw [Finset.mem_inter]
      constructor
      · rw [Finset.mem_image]
        exact ⟨0, Finset.mem_range.mpr (by omega), by apply P3.ext' <;> simp⟩
      · rw [Finset.mem_image]
        exact ⟨0, Finset.mem_range.mpr (by omega), by apply P3.ext' <;> simp⟩
  have hcover : (bookP r).filter (fun u => bdeg u = t) = A ∪ B := by
    ext u
    constructor
    · intro hu
      obtain ⟨huX, hdeg⟩ := Finset.mem_filter.mp hu
      rcases Finset.mem_union.mp huX with h1 | h2
      · rw [Finset.mem_union]
        left
        obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
        rw [Finset.mem_image]
        have hik : i + k = t := by simpa [bdeg] using hdeg
        refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
        apply P3.ext' <;> simp <;> omega
      · rw [Finset.mem_union]
        right
        obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
        rw [Finset.mem_image]
        have hjk : j + k = t := by simpa [bdeg] using hdeg
        refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
        apply P3.ext' <;> simp <;> omega
    · intro hu
      rcases Finset.mem_union.mp hu with huA | huB
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huA
        have hi' : i < t + 1 := Finset.mem_range.mp hi
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact Finset.mem_union_left _ (mem_page1P.mpr ⟨i, t - i, by omega, by omega, rfl⟩)
        · simp [bdeg]; omega
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huB
        have hj' : j < t + 1 := Finset.mem_range.mp hj
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact Finset.mem_union_right _ (mem_page2P.mpr ⟨j, t - j, by omega, by omega, rfl⟩)
        · simp [bdeg]; omega
  have hunion := Finset.card_union_add_card_inter A B
  rw [← hcover, hInter, Finset.card_singleton, hAcard, hBcard] at hunion
  omega

/-- Number of nonzero points of `B_r` of degree at most `q`:
`sum_{t=1}^q (2t+1) = q(q+2)`. -/
lemma bksBookPLowCard (r q : ℕ) (hq : q < r) :
    ((bookP r).filter (fun u => 1 ≤ bdeg u ∧ bdeg u ≤ q)).card = q * (q + 2) := by
  classical
  induction q with
  | zero =>
      have hempty : (bookP r).filter (fun u => 1 ≤ bdeg u ∧ bdeg u ≤ 0) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        omega
      rw [hempty, Finset.card_empty]
  | succ q ih =>
      have hq' : q < r := by omega
      have hih := ih hq'
      let S : Finset P3 := (bookP r).filter (fun u => 1 ≤ bdeg u ∧ bdeg u ≤ q)
      let D : Finset P3 := (bookP r).filter (fun u => bdeg u = q + 1)
      have hdecomp : (bookP r).filter (fun u => 1 ≤ bdeg u ∧ bdeg u ≤ q + 1) = S ∪ D := by
        ext u
        simp only [S, D, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hu, h1, h2⟩
          by_cases hle : bdeg u ≤ q
          · exact Or.inl ⟨hu, h1, hle⟩
          · exact Or.inr ⟨hu, by omega⟩
        · rintro (⟨hu, h1, h2⟩ | ⟨hu, hd⟩)
          · exact ⟨hu, h1, by omega⟩
          · exact ⟨hu, by omega, by omega⟩
      have hdisj : Disjoint S D := by
        rw [Finset.disjoint_left]
        intro u huS huD
        simp only [S, D, Finset.mem_filter] at huS huD
        omega
      rw [hdecomp, Finset.card_union_of_disjoint hdisj, hih,
        show D = (bookP r).filter (fun u => bdeg u = q + 1) from rfl,
        bookP_deg_filter_card (r := r) (t := q + 1) hq]
      ring

/-- Looped vertices of `B_r` (nonzero points of degree at most `q`). -/
def bookLoopy (r q : ℕ) : Finset P3 :=
  (bookP r).filter (fun u => 1 ≤ bdeg u ∧ bdeg u ≤ q)

lemma mem_bookLoopy {r q : ℕ} {u : P3} :
    u ∈ bookLoopy r q ↔ u ∈ bookP r ∧ 1 ≤ bdeg u ∧ bdeg u ≤ q := by
  simp [bookLoopy]

/-! ## The degree-complement mate involution -/

/-- For a book of maximal degree `d = r-1`, send a point of degree `b` to the
point of the same page, same canonical private index, and complementary degree
`d-b`.  On the pairing ranges this is an involution. -/
def bookMate (d : ℕ) (u : P3) : P3 :=
  if u.y = 0 then ⟨u.x, 0, d - bdeg u - u.x⟩
  else ⟨0, u.y, d - bdeg u - u.y⟩

lemma bookMate_eq_left {d : ℕ} {u : P3} (hy : u.y = 0) :
    bookMate d u = ⟨u.x, 0, d - bdeg u - u.x⟩ := by
  simp [bookMate, hy]

lemma bookMate_eq_right {d : ℕ} {u : P3} (hy : u.y ≠ 0) :
    bookMate d u = ⟨0, u.y, d - bdeg u - u.y⟩ := by
  simp [bookMate, hy]

lemma bookMate_mem_bookP {r d : ℕ} (hd : d = r - 1) {u : P3}
    (hu : u ∈ bookP r) (hcond : bdeg u + canonIdx u ≤ d) :
    bookMate d u ∈ bookP r := by
  have hr : 1 ≤ r := bookP_pos hu
  have hb_le_d : bdeg u ≤ d := by
    have := bookP_deg_le hu
    omega
  by_cases hy : u.y = 0
  · have hx_can : u.x = canonIdx u := by simp [canonIdx, hy]
    have hux_le_b : u.x ≤ bdeg u := by unfold bdeg; omega
    have hbx : bdeg u + u.x ≤ d := by omega
    have h1 : u.x < r := by omega
    have h2 : d - bdeg u - u.x < r - u.x := by omega
    rw [bookMate_eq_left hy]
    exact Finset.mem_union_left _
      (mem_page1P.mpr ⟨u.x, d - bdeg u - u.x, h1, h2, rfl⟩)
  · have hx0 : u.x = 0 := bksBookPXEqZeroOfYNe hu hy
    have hy_can : u.y = canonIdx u := by simp [canonIdx, hy]
    have huy_le_b : u.y ≤ bdeg u := by unfold bdeg; omega
    have hby : bdeg u + u.y ≤ d := by omega
    have h1 : u.y < r := by omega
    have h2 : d - bdeg u - u.y < r - u.y := by omega
    rw [bookMate_eq_right hy]
    exact Finset.mem_union_right _
      (mem_page2P.mpr ⟨u.y, d - bdeg u - u.y, h1, h2, rfl⟩)

lemma bookMate_bdeg {r d : ℕ} (hd : d = r - 1) {u : P3}
    (hu : u ∈ bookP r) (hcond : bdeg u + canonIdx u ≤ d) :
    bdeg (bookMate d u) = d - bdeg u := by
  have hr : 1 ≤ r := bookP_pos hu
  have hb_le_d : bdeg u ≤ d := by
    have := bookP_deg_le hu
    omega
  by_cases hy : u.y = 0
  · have hx_can : u.x = canonIdx u := by simp [canonIdx, hy]
    have hux_le_b : u.x ≤ bdeg u := by unfold bdeg; omega
    have hbx : bdeg u + u.x ≤ d := by omega
    rw [bookMate_eq_left hy]
    simp [bdeg, canonIdx, hy] at hcond ⊢
    omega
  · have hx0 : u.x = 0 := bksBookPXEqZeroOfYNe hu hy
    have hy_can : u.y = canonIdx u := by simp [canonIdx, hy]
    have huy_le_b : u.y ≤ bdeg u := by unfold bdeg; omega
    have hby : bdeg u + u.y ≤ d := by omega
    rw [bookMate_eq_right hy]
    simp [bdeg, canonIdx, hy, hx0] at hcond ⊢
    omega

lemma bookMate_canonIdx {r d : ℕ} (hd : d = r - 1) {u : P3}
    (hu : u ∈ bookP r) (hcond : bdeg u + canonIdx u ≤ d) :
    canonIdx (bookMate d u) = canonIdx u := by
  by_cases hy : u.y = 0
  · rw [bookMate_eq_left hy]
    simp [canonIdx, hy]
  · rw [bookMate_eq_right hy]
    simp [canonIdx, hy]

lemma bookMate_invol {r d : ℕ} (hd : d = r - 1) {u : P3}
    (hu : u ∈ bookP r) (hcond : bdeg u + canonIdx u ≤ d) :
    bookMate d (bookMate d u) = u := by
  have hr : 1 ≤ r := bookP_pos hu
  have hb_le_d : bdeg u ≤ d := by
    have := bookP_deg_le hu
    omega
  have hidx_le : canonIdx u ≤ bdeg u := canonIdx_le_bdeg hu
  have hdeg := bookMate_bdeg hd hu hcond
  have hidx := bookMate_canonIdx hd hu hcond
  set v : P3 := bookMate d u with hv
  have hv_deg : bdeg v = d - bdeg u := by simpa [v] using hdeg
  have hv_idx : canonIdx v = canonIdx u := by simpa [v] using hidx
  change bookMate d v = u
  by_cases hy : u.y = 0
  · have hv_y : v.y = 0 := by
      have hv_eq : v = ⟨u.x, 0, d - bdeg u - u.x⟩ := by
        rw [show v = bookMate d u from rfl, bookMate_eq_left hy]
      rw [hv_eq]
    have hv_x : v.x = u.x := by
      have hv_eq : v = ⟨u.x, 0, d - bdeg u - u.x⟩ := by
        rw [show v = bookMate d u from rfl, bookMate_eq_left hy]
      rw [hv_eq]
    have hbase : bdeg u = u.x + u.z := by unfold bdeg; simp [hy]
    rw [bookMate_eq_left hv_y]
    apply P3.ext'
    · exact hv_x
    · simp [hy]
    · have hcalc : d - bdeg v - v.x = u.z := by
        rw [hv_deg, hv_x]
        omega
      exact hcalc
  · have hux0 : u.x = 0 := bksBookPXEqZeroOfYNe hu hy
    have hv_y : v.y = u.y := by
      have hv_eq : v = ⟨0, u.y, d - bdeg u - u.y⟩ := by
        rw [show v = bookMate d u from rfl, bookMate_eq_right hy]
      rw [hv_eq]
    have hv_yn : v.y ≠ 0 := by rw [hv_y]; exact hy
    have hv_x : v.x = 0 := by
      have hv_eq : v = ⟨0, u.y, d - bdeg u - u.y⟩ := by
        rw [show v = bookMate d u from rfl, bookMate_eq_right hy]
      rw [hv_eq]
    have hbase : bdeg u = u.y + u.z := by unfold bdeg; rw [hux0]; omega
    rw [bookMate_eq_right hv_yn]
    apply P3.ext'
    · simp [hux0, hv_x]
    · exact hv_y
    · have hcalc : d - bdeg v - v.y = u.z := by
        rw [hv_deg, hv_y]
        omega
      exact hcalc

/-- The sum of a book point and its mate (when `bdeg u ≤ d/2`) lies in the
book: both points lie on the same page or on the axis, and total degree is
`d = r-1`. -/
lemma bookMate_sum_mem_bookP {r d : ℕ} (hd : d = r - 1) {u : P3}
    (hu : u ∈ bookP r) (hcond : bdeg u + canonIdx u ≤ d)
    (hhalf : 2 * bdeg u ≤ d) :
    padd u (bookMate d u) ∈ bookP r := by
  have hr : 1 ≤ r := bookP_pos hu
  have hb_le_d : bdeg u ≤ d := by
    have := bookP_deg_le hu
    omega
  by_cases hy : u.y = 0
  · have hx_can : canonIdx u = u.x := by simp [canonIdx, hy]
    have hux_le_b : u.x ≤ bdeg u := by unfold bdeg; omega
    have hbx : bdeg u + u.x ≤ d := by omega
    have hbase : bdeg u = u.x + u.z := by unfold bdeg; simp [hy]
    have h1 : u.x + u.x < r := by omega
    have h2 : d - u.x - u.x < r - (u.x + u.x) := by omega
    rw [bookMate_eq_left hy]
    refine Finset.mem_union_left _ ?_
    refine mem_page1P.mpr ⟨u.x + u.x, d - u.x - u.x, h1, h2, ?_⟩
    apply P3.ext' <;> simp [padd, hy] <;> omega
  · have hx0 : u.x = 0 := bksBookPXEqZeroOfYNe hu hy
    have hy_can : canonIdx u = u.y := by simp [canonIdx, hy]
    have huy_le_b : u.y ≤ bdeg u := by unfold bdeg; omega
    have hby : bdeg u + u.y ≤ d := by omega
    have hbase : bdeg u = u.y + u.z := by unfold bdeg; rw [hx0]; omega
    have h1 : u.y + u.y < r := by omega
    have h2 : d - u.y - u.y < r - (u.y + u.y) := by omega
    rw [bookMate_eq_right hy]
    refine Finset.mem_union_right _ ?_
    refine mem_page2P.mpr ⟨u.y + u.y, d - u.y - u.y, h1, h2, ?_⟩
    apply P3.ext' <;> simp [padd, hy, hx0] <;> omega

/-! ## Upper bounds on `vm (G (B_r))` -/

lemma loopyMatching_bdeg_le {r : ℕ} (M : LoopyMatching (bookP r))
    {u : P3} (hu : u ∈ M.S) : bdeg u ≤ r - 2 := by
  have huX : u ∈ bookP r := M.hS u hu
  have hpartnerS : M.partner u ∈ M.S := M.hpartner u hu
  have hvX : M.partner u ∈ bookP r := M.hS _ hpartnerS
  have hvpos : 1 ≤ bdeg (M.partner u) :=
    bookP_ne_zero_bdeg_pos hvX (M.hS0 _ hpartnerS)
  have hsumX : padd u (M.partner u) ∈ bookP r := M.hsum u hu
  have hsumle : bdeg (padd u (M.partner u)) ≤ r - 1 := bookP_deg_le hsumX
  rw [bdeg_padd] at hsumle
  omega

lemma even_matching_arith (k : ℕ) (hk : 1 ≤ k) :
    2 * ((k - 1) * ((k - 1) + 2)) = 2 * k * k - 2 := by
  set t := k - 1 with ht
  have hk_eq : k = t + 1 := by omega
  rw [hk_eq]
  have hpoly : 2 * (t + 1) * (t + 1) = 2 * t * (t + 2) + 2 := by ring
  rw [hpoly, Nat.add_sub_cancel]
  ring

lemma odd_matching_arith (k : ℕ) (hk : 1 ≤ k) :
    k * (k + 2) + (k - 1) * ((k - 1) + 2) = 2 * k * k + 2 * k - 1 := by
  set t := k - 1 with ht
  have hk_eq : k = t + 1 := by omega
  rw [hk_eq]
  have hpoly : (t + 1) * ((t + 1) + 2) + t * (t + 2) + 1 =
      2 * (t + 1) * (t + 1) + 2 * (t + 1) := by ring
  rw [← hpoly, Nat.add_sub_cancel]

lemma bookP_upper_even (k : ℕ) (hk : 1 ≤ k)
    (M : LoopyMatching (bookP (2 * k))) :
    M.S.card ≤ 2 * k * k - 2 := by
  classical
  let q : ℕ := k - 1
  let SL : Finset P3 := M.S.filter (fun u => bdeg u ≤ q)
  let SU : Finset P3 := M.S.filter (fun u => ¬ bdeg u ≤ q)
  have hsplit : SL.card + SU.card = M.S.card := by
    dsimp [SL, SU]
    rw [Finset.card_filter_add_card_filter_not]
  have hSLsub : SL ⊆ bookLoopy (2 * k) q := by
    intro u hu
    obtain ⟨huS, hle⟩ := Finset.mem_filter.mp hu
    have huX : u ∈ bookP (2 * k) := M.hS u huS
    have hpos : 1 ≤ bdeg u := bookP_ne_zero_bdeg_pos huX (M.hS0 u huS)
    exact Finset.mem_filter.mpr ⟨huX, hpos, hle⟩
  have hq_lt : q < 2 * k := by dsimp [q]; omega
  have hSLcard : SL.card ≤ q * (q + 2) := by
    calc SL.card ≤ (bookLoopy (2 * k) q).card := Finset.card_le_card hSLsub
      _ = q * (q + 2) := by
          dsimp [bookLoopy]
          exact bksBookPLowCard (2 * k) q hq_lt
  have hmaps : Set.MapsTo M.partner (SU : Set P3) (SL : Set P3) := by
    intro u hu
    have huSU : u ∈ SU := Finset.mem_coe.mp hu
    obtain ⟨huS, hnot⟩ := Finset.mem_filter.mp huSU
    have hdeg_ge : q + 1 ≤ bdeg u := by omega
    have hvS : M.partner u ∈ M.S := M.hpartner u huS
    have hvX : M.partner u ∈ bookP (2 * k) := M.hS _ hvS
    have hvpos : 1 ≤ bdeg (M.partner u) :=
      bookP_ne_zero_bdeg_pos hvX (M.hS0 _ hvS)
    have hsumX : padd u (M.partner u) ∈ bookP (2 * k) := M.hsum u huS
    have hsumle : bdeg (padd u (M.partner u)) ≤ 2 * k - 1 := bookP_deg_le hsumX
    rw [bdeg_padd] at hsumle
    have hvle : bdeg (M.partner u) ≤ q := by dsimp [q] at *; omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hvS, hvle⟩)
  have hinj : Set.InjOn M.partner (SU : Set P3) := by
    intro u hu v hv huv
    have huS : u ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    have hvS : v ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    calc u = M.partner (M.partner u) := (M.hinvol u huS).symm
      _ = M.partner (M.partner v) := by rw [huv]
      _ = v := M.hinvol v hvS
  have hSUle : SU.card ≤ SL.card :=
    Finset.card_le_card_of_injOn M.partner hmaps hinj
  have hMle : M.S.card ≤ 2 * (q * (q + 2)) := by omega
  have harith : 2 * (q * (q + 2)) = 2 * k * k - 2 := by
    dsimp [q]
    set t := k - 1 with ht
    have hk_eq : k = t + 1 := by omega
    rw [hk_eq]
    have hpoly : 2 * (t + 1) * (t + 1) = 2 * t * (t + 2) + 2 := by ring
    rw [hpoly, Nat.add_sub_cancel]
    ring
  omega

lemma bookP_upper_odd (k : ℕ) (hk : 1 ≤ k)
    (M : LoopyMatching (bookP (2 * k + 1))) :
    M.S.card ≤ 2 * k * k + 2 * k - 1 := by
  classical
  let SL : Finset P3 := M.S.filter (fun u => bdeg u ≤ k)
  let SU : Finset P3 := M.S.filter (fun u => ¬ bdeg u ≤ k)
  have hsplit : SL.card + SU.card = M.S.card := by
    dsimp [SL, SU]
    rw [Finset.card_filter_add_card_filter_not]
  have hSLsub : SL ⊆ bookLoopy (2 * k + 1) k := by
    intro u hu
    obtain ⟨huS, hle⟩ := Finset.mem_filter.mp hu
    have huX : u ∈ bookP (2 * k + 1) := M.hS u huS
    have hpos : 1 ≤ bdeg u := bookP_ne_zero_bdeg_pos huX (M.hS0 u huS)
    exact Finset.mem_filter.mpr ⟨huX, hpos, hle⟩
  have hk_lt : k < 2 * k + 1 := by omega
  have hSLcard : SL.card ≤ k * (k + 2) := by
    calc SL.card ≤ (bookLoopy (2 * k + 1) k).card := Finset.card_le_card hSLsub
      _ = k * (k + 2) := by
          dsimp [bookLoopy]
          exact bksBookPLowCard (2 * k + 1) k hk_lt
  have hmaps : Set.MapsTo M.partner (SU : Set P3)
      ((M.S.filter (fun u => bdeg u ≤ k - 1)) : Set P3) := by
    intro u hu
    have huSU : u ∈ SU := Finset.mem_coe.mp hu
    obtain ⟨huS, hnot⟩ := Finset.mem_filter.mp huSU
    have hdeg_ge : k + 1 ≤ bdeg u := by omega
    have hvS : M.partner u ∈ M.S := M.hpartner u huS
    have hvX : M.partner u ∈ bookP (2 * k + 1) := M.hS _ hvS
    have hvpos : 1 ≤ bdeg (M.partner u) :=
      bookP_ne_zero_bdeg_pos hvX (M.hS0 _ hvS)
    have hsumX : padd u (M.partner u) ∈ bookP (2 * k + 1) := M.hsum u huS
    have hsumle : bdeg (padd u (M.partner u)) ≤ 2 * k := bookP_deg_le hsumX
    rw [bdeg_padd] at hsumle
    have hvle : bdeg (M.partner u) ≤ k - 1 := by omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hvS, hvle⟩)
  have hinj : Set.InjOn M.partner (SU : Set P3) := by
    intro u hu v hv huv
    have huS : u ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    have hvS : v ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    calc u = M.partner (M.partner u) := (M.hinvol u huS).symm
      _ = M.partner (M.partner v) := by rw [huv]
      _ = v := M.hinvol v hvS
  have hSUle : SU.card ≤ (M.S.filter (fun u => bdeg u ≤ k - 1)).card :=
    Finset.card_le_card_of_injOn M.partner hmaps hinj
  have hlowSub : (M.S.filter (fun u => bdeg u ≤ k - 1)) ⊆ bookLoopy (2 * k + 1) (k - 1) := by
    intro u hu
    obtain ⟨huS, hle⟩ := Finset.mem_filter.mp hu
    have huX : u ∈ bookP (2 * k + 1) := M.hS u huS
    have hpos : 1 ≤ bdeg u := bookP_ne_zero_bdeg_pos huX (M.hS0 u huS)
    exact Finset.mem_filter.mpr ⟨huX, hpos, hle⟩
  have hkm1_lt : k - 1 < 2 * k + 1 := by omega
  have hSUcard : SU.card ≤ (k - 1) * ((k - 1) + 2) := by
    calc SU.card ≤ (bookLoopy (2 * k + 1) (k - 1)).card :=
          hSUle.trans (Finset.card_le_card hlowSub)
      _ = (k - 1) * ((k - 1) + 2) := by
          dsimp [bookLoopy]
          exact bksBookPLowCard (2 * k + 1) (k - 1) hkm1_lt
  have hMle : M.S.card ≤ k * (k + 2) + (k - 1) * ((k - 1) + 2) := by omega
  have harith : k * (k + 2) + (k - 1) * ((k - 1) + 2) = 2 * k * k + 2 * k - 1 := by
    set t := k - 1 with ht
    have hk_eq : k = t + 1 := by omega
    rw [hk_eq]
    have hpoly : (t + 1) * ((t + 1) + 2) + t * (t + 2) + 1 =
        2 * (t + 1) * (t + 1) + 2 * (t + 1) := by ring
    rw [← hpoly, Nat.add_sub_cancel]
  omega

/-! ## Lower bounds and exact matching numbers for `B_r` -/

lemma bookLoopy_cond {r q : ℕ} (h2q : 2 * q ≤ r - 1) {u : P3}
    (hu : u ∈ bookLoopy r q) :
    bdeg u + canonIdx u ≤ r - 1 ∧ 2 * bdeg u ≤ r - 1 := by
  obtain ⟨huX, _, hle⟩ := (mem_bookLoopy).mp hu
  have hidx := canonIdx_le_bdeg huX
  constructor <;> omega

lemma bookP_lower_even (k : ℕ) (hk : 1 ≤ k) :
    ∃ M : LoopyMatching (bookP (2 * k)), M.S.card = 2 * k * k - 2 := by
  classical
  let r : ℕ := 2 * k
  let d : ℕ := r - 1
  let q : ℕ := k - 1
  let L : Finset P3 := bookLoopy r q
  let T : Finset P3 := L.image (bookMate d)
  let S : Finset P3 := L ∪ T
  have hdr : d = r - 1 := rfl
  have hr2 : 2 ≤ r := by dsimp [r]; omega
  have h2q : 2 * q ≤ r - 1 := by dsimp [r, q]; omega
  have hq_lt : q < r := by dsimp [r, q]; omega
  have hLcard : L.card = q * (q + 2) := by
    dsimp [L]
    exact bksBookPLowCard r q hq_lt
  have hmemL : ∀ u ∈ L, u ∈ bookP r ∧ 1 ≤ bdeg u ∧ bdeg u ≤ q := by
    intro u hu; exact (mem_bookLoopy).mp hu
  have hcondL : ∀ u ∈ L, bdeg u + canonIdx u ≤ d := by
    intro u hu
    have h := (bookLoopy_cond (r := r) (q := q) h2q hu).1
    exact h
  have hhalfL : ∀ u ∈ L, 2 * bdeg u ≤ d := by
    intro u hu
    have h := (bookLoopy_cond (r := r) (q := q) h2q hu).2
    exact h
  have hmate_mem : ∀ u ∈ L, bookMate d u ∈ bookP r := by
    intro u hu
    exact bookMate_mem_bookP hdr (hmemL u hu).1 (hcondL u hu)
  have hmate_bdeg : ∀ u ∈ L, bdeg (bookMate d u) = d - bdeg u := by
    intro u hu
    exact bookMate_bdeg hdr (hmemL u hu).1 (hcondL u hu)
  have hmate_invol : ∀ u ∈ L, bookMate d (bookMate d u) = u := by
    intro u hu
    exact bookMate_invol hdr (hmemL u hu).1 (hcondL u hu)
  have hinj : Set.InjOn (bookMate d) (L : Set P3) := by
    intro u hu v hv huv
    have huL : u ∈ L := Finset.mem_coe.mp hu
    have hvL : v ∈ L := Finset.mem_coe.mp hv
    calc u = bookMate d (bookMate d u) := (hmate_invol u huL).symm
      _ = bookMate d (bookMate d v) := by rw [huv]
      _ = v := hmate_invol v hvL
  have hTcard : T.card = L.card := by
    dsimp [T]
    exact Finset.card_image_of_injOn hinj
  have hdisj : Disjoint L T := by
    rw [Finset.disjoint_left]
    intro u huL huT
    rw [Finset.mem_image] at huT
    obtain ⟨v, hvL, hvu⟩ := huT
    have hvdeg := (hmemL v hvL).2.2
    have hule := (hmemL u huL).2.2
    have hb : bdeg u = d - bdeg v := by
      rw [← hvu]
      exact hmate_bdeg v hvL
    dsimp [d, r, q] at hb hule hvdeg
    omega
  have hScard : S.card = 2 * k * k - 2 := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisj, hTcard, hLcard]
    dsimp [q]
    rw [← even_matching_arith k hk]
    ring
  have hSbook : ∀ w ∈ S, w ∈ bookP r := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · exact (hmemL w hwL).1
    · rw [Finset.mem_image] at hwT
      obtain ⟨v, hvL, hvw⟩ := hwT
      rw [← hvw]
      exact hmate_mem v hvL
  have hSpos : ∀ w ∈ S, 1 ≤ bdeg w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · exact (hmemL w hwL).2.1
    · rw [Finset.mem_image] at hwT
      obtain ⟨v, hvL, hvw⟩ := hwT
      have hvdeg := (hmemL v hvL).2.2
      have hb := hmate_bdeg v hvL
      rw [← hvw]
      dsimp [d, r, q] at hb hvdeg ⊢
      omega
  have hScond : ∀ w ∈ S, bdeg w + canonIdx w ≤ d := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · exact hcondL w hwL
    · rw [Finset.mem_image] at hwT
      obtain ⟨v, hvL, hvw⟩ := hwT
      have hvX := (hmemL v hvL).1
      have hvcond := hcondL v hvL
      have hdegw : bdeg w = d - bdeg v := by rw [← hvw]; exact hmate_bdeg v hvL
      have hidxw : canonIdx w = canonIdx v := by
        rw [← hvw]; exact bookMate_canonIdx hdr hvX hvcond
      have hidxle := canonIdx_le_bdeg hvX
      omega
  have hS0 : ∀ w ∈ S, w ≠ pzero := by
    intro w hw hz
    have hpos := hSpos w hw
    rw [hz] at hpos
    simp [bdeg, pzero] at hpos
  have hpartner : ∀ w ∈ S, bookMate d w ∈ S := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · apply Finset.mem_union_right
      dsimp [T]
      exact Finset.mem_image.mpr ⟨w, hwL, rfl⟩
    · rw [Finset.mem_image] at hwT
      obtain ⟨v, hvL, hvw⟩ := hwT
      apply Finset.mem_union_left
      rw [← hvw]
      have hinv := hmate_invol v hvL
      rw [hinv]
      exact hvL
  have hinvolS : ∀ w ∈ S, bookMate d (bookMate d w) = w := by
    intro w hw
    exact bookMate_invol hdr (hSbook w hw) (hScond w hw)
  have hsumS : ∀ w ∈ S, padd w (bookMate d w) ∈ bookP r := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · exact bookMate_sum_mem_bookP hdr (hmemL w hwL).1 (hcondL w hwL) (hhalfL w hwL)
    · rw [Finset.mem_image] at hwT
      obtain ⟨v, hvL, hvw⟩ := hwT
      have hinv := hmate_invol v hvL
      have hmate_w : bookMate d w = v := by
        rw [← hvw]
        exact hinv
      rw [hmate_w, ← hvw, padd_comm]
      exact bookMate_sum_mem_bookP hdr (hmemL v hvL).1 (hcondL v hvL) (hhalfL v hvL)
  let M : LoopyMatching (bookP r) := {
    S := S
    partner := fun w => bookMate d w
    hS := hSbook
    hS0 := hS0
    hpartner := hpartner
    hinvol := hinvolS
    hsum := hsumS }
  refine ⟨M, ?_⟩
  exact hScard

lemma bookP_lower_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ M : LoopyMatching (bookP (2 * k + 1)), M.S.card = 2 * k * k + 2 * k - 1 := by
  classical
  let r : ℕ := 2 * k + 1
  let d : ℕ := r - 1
  let Lall : Finset P3 := bookLoopy r k
  let Lsrc : Finset P3 := bookLoopy r (k - 1)
  let T : Finset P3 := Lsrc.image (bookMate d)
  let S : Finset P3 := Lall ∪ T
  have hdr : d = r - 1 := rfl
  have h2k : 2 * k ≤ r - 1 := by dsimp [r]; omega
  have hk_lt : k < r := by dsimp [r]; omega
  have hkm1_lt : k - 1 < r := by dsimp [r]; omega
  have h2km1 : 2 * (k - 1) ≤ r - 1 := by dsimp [r]; omega
  have hLallcard : Lall.card = k * (k + 2) := by
    dsimp [Lall]
    exact bksBookPLowCard r k hk_lt
  have hLsirccard : Lsrc.card = (k - 1) * ((k - 1) + 2) := by
    dsimp [Lsrc]
    exact bksBookPLowCard r (k - 1) hkm1_lt
  have hmemLall : ∀ u ∈ Lall, u ∈ bookP r ∧ 1 ≤ bdeg u ∧ bdeg u ≤ k := by
    intro u hu; exact (mem_bookLoopy).mp hu
  have hmemLsrc : ∀ u ∈ Lsrc, u ∈ bookP r ∧ 1 ≤ bdeg u ∧ bdeg u ≤ k - 1 := by
    intro u hu; exact (mem_bookLoopy).mp hu
  have hLsrc_sub : Lsrc ⊆ Lall := by
    intro u hu
    obtain ⟨hX, h1, h2⟩ := hmemLsrc u hu
    exact (mem_bookLoopy).mpr ⟨hX, h1, by omega⟩
  have hcondLall : ∀ u ∈ Lall, bdeg u + canonIdx u ≤ d := by
    intro u hu
    exact (bookLoopy_cond (r := r) (q := k) h2k hu).1
  have hhalfLall : ∀ u ∈ Lall, 2 * bdeg u ≤ d := by
    intro u hu
    exact (bookLoopy_cond (r := r) (q := k) h2k hu).2
  have hcondLsrc : ∀ u ∈ Lsrc, bdeg u + canonIdx u ≤ d := by
    intro u hu
    exact (bookLoopy_cond (r := r) (q := k - 1) h2km1 hu).1
  have hhalfLsrc : ∀ u ∈ Lsrc, 2 * bdeg u ≤ d := by
    intro u hu
    exact (bookLoopy_cond (r := r) (q := k - 1) h2km1 hu).2
  have hmate_mem_src : ∀ u ∈ Lsrc, bookMate d u ∈ bookP r := by
    intro u hu
    exact bookMate_mem_bookP hdr (hmemLsrc u hu).1 (hcondLsrc u hu)
  have hmate_bdeg_src : ∀ u ∈ Lsrc, bdeg (bookMate d u) = d - bdeg u := by
    intro u hu
    exact bookMate_bdeg hdr (hmemLsrc u hu).1 (hcondLsrc u hu)
  have hmate_invol_src : ∀ u ∈ Lsrc, bookMate d (bookMate d u) = u := by
    intro u hu
    exact bookMate_invol hdr (hmemLsrc u hu).1 (hcondLsrc u hu)
  have hinj : Set.InjOn (bookMate d) (Lsrc : Set P3) := by
    intro u hu v hv huv
    have huL : u ∈ Lsrc := Finset.mem_coe.mp hu
    have hvL : v ∈ Lsrc := Finset.mem_coe.mp hv
    calc u = bookMate d (bookMate d u) := (hmate_invol_src u huL).symm
      _ = bookMate d (bookMate d v) := by rw [huv]
      _ = v := hmate_invol_src v hvL
  have hTcard : T.card = Lsrc.card := by
    dsimp [T]
    exact Finset.card_image_of_injOn hinj
  have hdisj : Disjoint Lall T := by
    rw [Finset.disjoint_left]
    intro u huAll huT
    rw [Finset.mem_image] at huT
    obtain ⟨v, hvSrc, hvu⟩ := huT
    have hvdeg := (hmemLsrc v hvSrc).2.2
    have hule := (hmemLall u huAll).2.2
    have hb : bdeg u = d - bdeg v := by
      rw [← hvu]
      exact hmate_bdeg_src v hvSrc
    dsimp [d, r] at hb hule hvdeg
    omega
  have hScard : S.card = 2 * k * k + 2 * k - 1 := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisj, hTcard, hLallcard, hLsirccard]
    exact odd_matching_arith k hk
  have hSbook : ∀ w ∈ S, w ∈ bookP r := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwAll | hwT
    · exact (hmemLall w hwAll).1
    · rw [Finset.mem_image] at hwT
      obtain ⟨v, hvSrc, hvw⟩ := hwT
      rw [← hvw]
      exact hmate_mem_src v hvSrc
  have hSpos : ∀ w ∈ S, 1 ≤ bdeg w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwAll | hwT
    · exact (hmemLall w hwAll).2.1
    · rw [Finset.mem_image] at hwT
      obtain ⟨v, hvSrc, hvw⟩ := hwT
      have hvdeg := (hmemLsrc v hvSrc).2.2
      have hb := hmate_bdeg_src v hvSrc
      rw [← hvw]
      dsimp [d, r] at hb hvdeg ⊢
      omega
  have hScond : ∀ w ∈ S, bdeg w + canonIdx w ≤ d := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwAll | hwT
    · exact hcondLall w hwAll
    · rw [Finset.mem_image] at hwT
      obtain ⟨v, hvSrc, hvw⟩ := hwT
      have hvX := (hmemLsrc v hvSrc).1
      have hvcond := hcondLsrc v hvSrc
      have hdegw : bdeg w = d - bdeg v := by rw [← hvw]; exact hmate_bdeg_src v hvSrc
      have hidxw : canonIdx w = canonIdx v := by
        rw [← hvw]; exact bookMate_canonIdx hdr hvX hvcond
      have hidxle := canonIdx_le_bdeg hvX
      omega
  have hS0 : ∀ w ∈ S, w ≠ pzero := by
    intro w hw hz
    have hpos := hSpos w hw
    rw [hz] at hpos
    simp [bdeg, pzero] at hpos
  have hpartner : ∀ w ∈ S, bookMate d w ∈ S := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwAll | hwT
    · obtain ⟨hwX, hw1, hwle⟩ := hmemLall w hwAll
      have hcondw := hcondLall w hwAll
      have hmateX : bookMate d w ∈ bookP r :=
        bookMate_mem_bookP hdr hwX hcondw
      have hmate_deg : bdeg (bookMate d w) = d - bdeg w :=
        bookMate_bdeg hdr hwX hcondw
      by_cases hsmall : bdeg w ≤ k - 1
      · apply Finset.mem_union_right
        dsimp [T]
        refine Finset.mem_image.mpr ⟨w, ?_, rfl⟩
        exact (mem_bookLoopy).mpr ⟨hwX, hw1, hsmall⟩
      · apply Finset.mem_union_left
        have hdegeq : bdeg w = k := by omega
        refine (mem_bookLoopy).mpr ⟨hmateX, ?_, ?_⟩
        · rw [hmate_deg, hdegeq]; dsimp [d, r]; omega
        · rw [hmate_deg, hdegeq]; dsimp [d, r]; omega
    · rw [Finset.mem_image] at hwT
      obtain ⟨v, hvSrc, hvw⟩ := hwT
      apply Finset.mem_union_left
      rw [← hvw]
      have hinv := hmate_invol_src v hvSrc
      rw [hinv]
      exact hLsrc_sub hvSrc
  have hinvolS : ∀ w ∈ S, bookMate d (bookMate d w) = w := by
    intro w hw
    exact bookMate_invol hdr (hSbook w hw) (hScond w hw)
  have hsumS : ∀ w ∈ S, padd w (bookMate d w) ∈ bookP r := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwAll | hwT
    · exact bookMate_sum_mem_bookP hdr (hmemLall w hwAll).1
        (hcondLall w hwAll) (hhalfLall w hwAll)
    · rw [Finset.mem_image] at hwT
      obtain ⟨v, hvSrc, hvw⟩ := hwT
      have hinv := hmate_invol_src v hvSrc
      have hmate_w : bookMate d w = v := by
        rw [← hvw]
        exact hinv
      rw [hmate_w, ← hvw, padd_comm]
      exact bookMate_sum_mem_bookP hdr (hmemLsrc v hvSrc).1
        (hcondLsrc v hvSrc) (hhalfLsrc v hvSrc)
  let M : LoopyMatching (bookP r) := {
    S := S
    partner := fun w => bookMate d w
    hS := hSbook
    hS0 := hS0
    hpartner := hpartner
    hinvol := hinvolS
    hsum := hsumS }
  refine ⟨M, ?_⟩
  exact hScard

/-! ## Rectangular books `R_{r_1,r_2,c}` -/

/-- First page of the rectangular book: `{(i,0,k) : 0 ≤ i < r1, 0 ≤ k < c}`. -/
def rectPage1 (r1 c : ℕ) : Finset P3 :=
  ((Finset.range r1).product (Finset.range c)).image
    (fun p => (⟨p.1, 0, p.2⟩ : P3))

/-- Second page of the rectangular book:
`{(0,j,k) : 1 ≤ j < r2, 0 ≤ k < c}`. -/
def rectPage2 (r2 c : ℕ) : Finset P3 :=
  ((Finset.Ico 1 r2).product (Finset.range c)).image
    (fun p => (⟨0, p.1, p.2⟩ : P3))

/-- The rectangular book `R_{r_1,r_2,c}`. -/
def rectBook (r1 r2 c : ℕ) : Finset P3 :=
  rectPage1 r1 c ∪ rectPage2 r2 c

/-- The block size `q = r1 + r2 - 1`. -/
def rectQ (r1 r2 : ℕ) : ℕ := r1 + r2 - 1

/-- The cardinality parameter `m = c q`. -/
def rectM (r1 r2 c : ℕ) : ℕ := c * rectQ r1 r2

lemma mem_rectPage1 {r1 c : ℕ} {u : P3} :
    u ∈ rectPage1 r1 c ↔ ∃ i k, i < r1 ∧ k < c ∧ u = (⟨i, 0, k⟩ : P3) := by
  unfold rectPage1
  constructor
  · intro hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hi, hk⟩ := Finset.mem_product.mp hp
    exact ⟨p.1, p.2, Finset.mem_range.mp hi, Finset.mem_range.mp hk, rfl⟩
  · rintro ⟨i, k, hi, hk, rfl⟩
    refine Finset.mem_image.mpr ⟨(i, k), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hk⟩

lemma mem_rectPage2 {r2 c : ℕ} {u : P3} :
    u ∈ rectPage2 r2 c ↔ ∃ j k, 1 ≤ j ∧ j < r2 ∧ k < c ∧ u = (⟨0, j, k⟩ : P3) := by
  unfold rectPage2
  constructor
  · intro hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hj, hk⟩ := Finset.mem_product.mp hp
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    exact ⟨p.1, p.2, hj1, hj2, Finset.mem_range.mp hk, rfl⟩
  · rintro ⟨j, k, h1, h2, hk, rfl⟩
    refine Finset.mem_image.mpr ⟨(j, k), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, Finset.mem_range.mpr hk⟩

lemma rectPage1_card (r1 c : ℕ) : (rectPage1 r1 c).card = r1 * c := by
  unfold rectPage1
  rw [Finset.card_image_of_injOn]
  · simp [Finset.card_product]
  · intro p hp q hq hpq
    have hx : p.1 = q.1 := congrArg P3.x hpq
    have hz : p.2 = q.2 := congrArg P3.z hpq
    exact Prod.ext hx hz

lemma rectPage2_card (r2 c : ℕ) (hr2 : 1 ≤ r2) :
    (rectPage2 r2 c).card = (r2 - 1) * c := by
  unfold rectPage2
  rw [Finset.card_image_of_injOn]
  · simp [Finset.card_product]
  · intro p hp q hq hpq
    have hy : p.1 = q.1 := congrArg P3.y hpq
    have hz : p.2 = q.2 := congrArg P3.z hpq
    exact Prod.ext hy hz

lemma rectPage_disjoint (r1 r2 c : ℕ) :
    Disjoint (rectPage1 r1 c) (rectPage2 r2 c) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  obtain ⟨i, k1, hi, hk1, rfl⟩ := mem_rectPage1.mp h1
  obtain ⟨j, k2, hj1, hj2, hk2, hju⟩ := mem_rectPage2.mp h2
  have hy := congrArg P3.y hju
  simp at hy
  omega

lemma rectBook_card (r1 r2 c : ℕ) (hr2 : 2 ≤ r2) :
    (rectBook r1 r2 c).card = rectM r1 r2 c := by
  unfold rectBook rectM rectQ
  rw [Finset.card_union_of_disjoint (rectPage_disjoint r1 r2 c),
    rectPage1_card, rectPage2_card r2 c (by omega)]
  have hsplit : r1 + r2 - 1 = r1 + (r2 - 1) := by omega
  rw [hsplit]
  ring

lemma rectBook_isDivset (r1 r2 c : ℕ) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) (hc : 1 ≤ c) :
    IsDivset (rectBook r1 r2 c) := by
  constructor
  · unfold rectBook
    apply Finset.mem_union_left
    exact mem_rectPage1.mpr ⟨0, 0, by omega, by omega, rfl⟩
  · intro u hu v hvle
    unfold rectBook at hu ⊢
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨i, k, hi, hk, rfl⟩ := mem_rectPage1.mp h1
      simp only [ple] at hvle
      rcases hvle with ⟨hx, hy, hz⟩
      have hvy : v.y = 0 := by omega
      have hveq : v = (⟨v.x, 0, v.z⟩ : P3) := by
        apply P3.ext' <;> simp [hvy]
      apply Finset.mem_union_left
      rw [mem_rectPage1]
      exact ⟨v.x, v.z, by omega, by omega, hveq⟩
    · obtain ⟨j, k, hj1, hj2, hk, rfl⟩ := mem_rectPage2.mp h2
      simp only [ple] at hvle
      rcases hvle with ⟨hx, hy, hz⟩
      have hvx : v.x = 0 := by omega
      by_cases hvy0 : v.y = 0
      · apply Finset.mem_union_left
        rw [mem_rectPage1]
        exact ⟨v.x, v.z, by omega, by omega, by
          apply P3.ext' <;> simp [hvx, hvy0]⟩
      · apply Finset.mem_union_right
        rw [mem_rectPage2]
        exact ⟨v.y, v.z, by omega, by omega, by omega, by
          apply P3.ext' <;> simp [hvx]⟩

lemma rectBook_n1 (r1 r2 c : ℕ) (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hc : 2 ≤ c) :
    n1 (rectBook r1 r2 c) = 3 := by
  classical
  let e1 : P3 := ⟨1, 0, 0⟩
  let e2 : P3 := ⟨0, 1, 0⟩
  let e3 : P3 := ⟨0, 0, 1⟩
  have he1 : e1 ∈ rectBook r1 r2 c := by
    unfold rectBook
    apply Finset.mem_union_left
    exact mem_rectPage1.mpr ⟨1, 0, by omega, by omega, rfl⟩
  have he2 : e2 ∈ rectBook r1 r2 c := by
    unfold rectBook
    apply Finset.mem_union_right
    exact mem_rectPage2.mpr ⟨1, 0, by omega, by omega, by omega, rfl⟩
  have he3 : e3 ∈ rectBook r1 r2 c := by
    unfold rectBook
    apply Finset.mem_union_left
    exact mem_rectPage1.mpr ⟨0, 1, by omega, by omega, rfl⟩
  have hset : (rectBook r1 r2 c).filter (fun u => u.x + u.y + u.z = 1) = {e1, e2, e3} := by
    ext u
    constructor
    · intro hu
      obtain ⟨huX, hdeg⟩ := Finset.mem_filter.mp hu
      unfold rectBook at huX
      rcases Finset.mem_union.mp huX with h1 | h2
      · obtain ⟨i, k, hi, hk, rfl⟩ := mem_rectPage1.mp h1
        simp only [P3.x, P3.y, P3.z] at hdeg
        have hcases : (i = 1 ∧ k = 0) ∨ (i = 0 ∧ k = 1) := by omega
        rcases hcases with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have : (⟨i, 0, k⟩ : P3) = e1 := by apply P3.ext' <;> simp [e1, h1', h2']
          simpa [this]
        · have : (⟨i, 0, k⟩ : P3) = e3 := by apply P3.ext' <;> simp [e3, h1', h2']
          simpa [this]
      · obtain ⟨j, k, hj1, hj2, hk, rfl⟩ := mem_rectPage2.mp h2
        simp only [P3.x, P3.y, P3.z] at hdeg
        have hjeq : j = 1 := by omega
        have hkeq : k = 0 := by omega
        have : (⟨0, j, k⟩ : P3) = e2 := by apply P3.ext' <;> simp [e2, hjeq, hkeq]
        simpa [this]
    · intro hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he1, by simp [e1]⟩
      · exact Finset.mem_filter.mpr ⟨he2, by simp [e2]⟩
      · exact Finset.mem_filter.mpr ⟨he3, by simp [e3]⟩
  have hcard : ((rectBook r1 r2 c).filter (fun u => u.x + u.y + u.z = 1)).card = 3 := by
    rw [hset]
    simp [e1, e2, e3]
  simpa [n1] using hcard

lemma rectBook_Dcount (r1 r2 c : ℕ) (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hc : 2 ≤ c) :
    Dcount (rectBook r1 r2 c) = rectM r1 r2 c - 4 := by
  have hdiv := rectBook_isDivset r1 r2 c (by omega) (by omega) (by omega)
  have hpart := card_degree_partition hdiv
  have hcard := rectBook_card r1 r2 c hr2
  have hn1 := rectBook_n1 r1 r2 c hr1 hr2 hc
  omega

/-! ### The complementary matching for rectangular books -/

/-- Upper corner of the first page rectangle. -/
def rectM1 (r1 c : ℕ) : P3 := ⟨r1 - 1, 0, c - 1⟩

/-- Upper corner of the extended second page rectangle. -/
def rectM2 (r2 c : ℕ) : P3 := ⟨0, r2 - 1, c - 1⟩

lemma rectM1_mem_rectBook (r1 r2 c : ℕ) (hr1 : 1 ≤ r1) (hc : 1 ≤ c) :
    rectM1 r1 c ∈ rectBook r1 r2 c := by
  unfold rectBook
  apply Finset.mem_union_left
  exact mem_rectPage1.mpr ⟨r1 - 1, c - 1, by omega, by omega, rfl⟩

lemma rectM2_mem_rectBook (r1 r2 c : ℕ) (hr2 : 2 ≤ r2) (hc : 1 ≤ c) :
    rectM2 r2 c ∈ rectBook r1 r2 c := by
  unfold rectBook
  apply Finset.mem_union_right
  exact mem_rectPage2.mpr ⟨r2 - 1, c - 1, by omega, by omega, by omega, rfl⟩

/-- First-page matched set: all first-page points except `0` and `m_1`. -/
def rectS1 (r1 c : ℕ) : Finset P3 :=
  rectPage1 r1 c \ ({pzero, rectM1 r1 c} : Finset P3)

/-- Second-page matched set: the interior rows `1 ≤ j < r2-1` and all `0 ≤ k < c`. -/
def rectS2 (r2 c : ℕ) : Finset P3 :=
  ((Finset.Ico 1 (r2 - 1)).product (Finset.range c)).image
    (fun p => (⟨0, p.1, p.2⟩ : P3))

lemma mem_rectS1 {r1 c : ℕ} {u : P3} :
    u ∈ rectS1 r1 c ↔ u ∈ rectPage1 r1 c ∧ u ≠ pzero ∧ u ≠ rectM1 r1 c := by
  simp [rectS1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, and_assoc]

lemma mem_rectS2 {r2 c : ℕ} {u : P3} :
    u ∈ rectS2 r2 c ↔ ∃ j k, 1 ≤ j ∧ j < r2 - 1 ∧ k < c ∧ u = (⟨0, j, k⟩ : P3) := by
  unfold rectS2
  constructor
  · intro hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hj, hk⟩ := Finset.mem_product.mp hp
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    exact ⟨p.1, p.2, hj1, hj2, Finset.mem_range.mp hk, rfl⟩
  · rintro ⟨j, k, h1, h2, hk, rfl⟩
    refine Finset.mem_image.mpr ⟨(j, k), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, Finset.mem_range.mpr hk⟩

lemma rectS1_card (r1 c : ℕ) (hr1 : 2 ≤ r1) (hc : 2 ≤ c) :
    (rectS1 r1 c).card = r1 * c - 2 := by
  classical
  have hsub : ({pzero, rectM1 r1 c} : Finset P3) ⊆ rectPage1 r1 c := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_rectPage1.mpr ⟨0, 0, by omega, by omega, rfl⟩
    · exact mem_rectPage1.mpr ⟨r1 - 1, c - 1, by omega, by omega, rfl⟩
  have hpaircard : ({pzero, rectM1 r1 c} : Finset P3).card = 2 := by
    rw [Finset.card_insert_of_notMem]
    · simp
    · simp only [Finset.mem_singleton]
      intro h
      have hx := congrArg P3.x h
      simp [pzero, rectM1] at hx
      omega
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [show rectPage1 r1 c \ ({pzero, rectM1 r1 c} : Finset P3) = rectS1 r1 c from rfl,
    hpaircard, rectPage1_card] at h
  omega

lemma rectS2_card (r2 c : ℕ) (hr2 : 2 ≤ r2) :
    (rectS2 r2 c).card = (r2 - 2) * c := by
  unfold rectS2
  rw [Finset.card_image_of_injOn]
  · simp [Finset.card_product]
    omega
  · intro p hp q hq hpq
    have hy : p.1 = q.1 := congrArg P3.y hpq
    have hz : p.2 = q.2 := congrArg P3.z hpq
    exact Prod.ext hy hz

lemma rectS_disjoint (r1 r2 c : ℕ) :
    Disjoint (rectS1 r1 c) (rectS2 r2 c) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  obtain ⟨hpage1, _, _⟩ := mem_rectS1.mp h1
  obtain ⟨i, k, hi, hk, rfl⟩ := mem_rectPage1.mp hpage1
  obtain ⟨j, k', hj1, hj2, hk', hju⟩ := mem_rectS2.mp h2
  have hy := congrArg P3.y hju
  simp at hy
  omega

/-- The complement reflection on the two pages of `R_{r1,r2,c}`. -/
def rectPartner (r1 r2 c : ℕ) (u : P3) : P3 :=
  if u.y = 0 then ⟨r1 - 1 - u.x, 0, c - 1 - u.z⟩
  else ⟨0, r2 - 1 - u.y, c - 1 - u.z⟩

lemma rectPartner_mem_S1 {r1 r2 c : ℕ} (hr1 : 2 ≤ r1) (hc : 2 ≤ c)
    {u : P3} (hu : u ∈ rectS1 r1 c) :
    rectPartner r1 r2 c u ∈ rectS1 r1 c := by
  obtain ⟨hpage, h0, h1⟩ := mem_rectS1.mp hu
  obtain ⟨i, k, hi, hk, rfl⟩ := mem_rectPage1.mp hpage
  have hy : (⟨i, 0, k⟩ : P3).y = 0 := rfl
  unfold rectPartner
  rw [if_pos hy]
  refine mem_rectS1.mpr ⟨?_, ?_, ?_⟩
  · exact mem_rectPage1.mpr ⟨r1 - 1 - i, c - 1 - k, by omega, by omega, rfl⟩
  · intro hz
    apply h1
    have hx := congrArg P3.x hz
    have hz' := congrArg P3.z hz
    simp [pzero] at hx hz'
    apply P3.ext' <;> simp [rectM1] <;> omega
  · intro hm
    apply h0
    have hx := congrArg P3.x hm
    have hz' := congrArg P3.z hm
    simp [rectM1] at hx hz'
    apply P3.ext' <;> simp [pzero] <;> omega

lemma rectPartner_mem_S2 {r2 c : ℕ} (hr2 : 2 ≤ r2) (hc : 2 ≤ c)
    {u : P3} (hu : u ∈ rectS2 r2 c) :
    rectPartner r1 r2 c u ∈ rectS2 r2 c := by
  obtain ⟨j, k, hj1, hj2, hk, rfl⟩ := mem_rectS2.mp hu
  have hy : (⟨0, j, k⟩ : P3).y ≠ 0 := by simp; omega
  unfold rectPartner
  rw [if_neg hy]
  exact mem_rectS2.mpr ⟨r2 - 1 - j, c - 1 - k, by omega, by omega, by omega, rfl⟩

lemma rectPartner_mem_S {r1 r2 c : ℕ} (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hc : 2 ≤ c)
    {u : P3} (hu : u ∈ rectS1 r1 c ∪ rectS2 r2 c) :
    rectPartner r1 r2 c u ∈ rectS1 r1 c ∪ rectS2 r2 c := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · exact Finset.mem_union_left _ (rectPartner_mem_S1 hr1 hc h1)
  · exact Finset.mem_union_right _ (rectPartner_mem_S2 hr2 hc h2)

lemma rectPartner_invol {r1 r2 c : ℕ} (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hc : 2 ≤ c)
    {u : P3} (hu : u ∈ rectS1 r1 c ∪ rectS2 r2 c) :
    rectPartner r1 r2 c (rectPartner r1 r2 c u) = u := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨hpage, _, _⟩ := mem_rectS1.mp h1
    obtain ⟨i, k, hi, hk, rfl⟩ := mem_rectPage1.mp hpage
    have hy : (⟨i, 0, k⟩ : P3).y = 0 := rfl
    have hp : rectPartner r1 r2 c (⟨i, 0, k⟩ : P3) = ⟨r1 - 1 - i, 0, c - 1 - k⟩ := by
      unfold rectPartner; rw [if_pos hy]
    rw [hp]
    have hy2 : (⟨r1 - 1 - i, 0, c - 1 - k⟩ : P3).y = 0 := rfl
    unfold rectPartner
    rw [if_pos hy2]
    apply P3.ext' <;> simp <;> omega
  · obtain ⟨j, k, hj1, hj2, hk, rfl⟩ := mem_rectS2.mp h2
    have hy : (⟨0, j, k⟩ : P3).y ≠ 0 := by simp; omega
    have hp : rectPartner r1 r2 c (⟨0, j, k⟩ : P3) = ⟨0, r2 - 1 - j, c - 1 - k⟩ := by
      unfold rectPartner; rw [if_neg hy]
    rw [hp]
    have hy2 : (⟨0, r2 - 1 - j, c - 1 - k⟩ : P3).y ≠ 0 := by simp; omega
    unfold rectPartner
    rw [if_neg hy2]
    apply P3.ext' <;> simp <;> omega

lemma rectPartner_sum_mem {r1 r2 c : ℕ} (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hc : 2 ≤ c)
    {u : P3} (hu : u ∈ rectS1 r1 c ∪ rectS2 r2 c) :
    padd u (rectPartner r1 r2 c u) ∈ rectBook r1 r2 c := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨hpage, _, _⟩ := mem_rectS1.mp h1
    obtain ⟨i, k, hi, hk, rfl⟩ := mem_rectPage1.mp hpage
    have hy : (⟨i, 0, k⟩ : P3).y = 0 := rfl
    have hp : rectPartner r1 r2 c (⟨i, 0, k⟩ : P3) = ⟨r1 - 1 - i, 0, c - 1 - k⟩ := by
      unfold rectPartner; rw [if_pos hy]
    have hsum : padd (⟨i, 0, k⟩ : P3) (rectPartner r1 r2 c (⟨i, 0, k⟩ : P3)) =
        rectM1 r1 c := by
      rw [hp]
      apply P3.ext' <;> simp [padd, rectM1] <;> omega
    rw [hsum]
    exact rectM1_mem_rectBook r1 r2 c (by omega) (by omega)
  · obtain ⟨j, k, hj1, hj2, hk, rfl⟩ := mem_rectS2.mp h2
    have hy : (⟨0, j, k⟩ : P3).y ≠ 0 := by simp; omega
    have hp : rectPartner r1 r2 c (⟨0, j, k⟩ : P3) = ⟨0, r2 - 1 - j, c - 1 - k⟩ := by
      unfold rectPartner; rw [if_neg hy]
    have hsum : padd (⟨0, j, k⟩ : P3) (rectPartner r1 r2 c (⟨0, j, k⟩ : P3)) =
        rectM2 r2 c := by
      rw [hp]
      apply P3.ext' <;> simp [padd, rectM2] <;> omega
    rw [hsum]
    exact rectM2_mem_rectBook r1 r2 c hr2 (by omega)

lemma rectS_subset_rectBook (r1 r2 c : ℕ) (hr2 : 2 ≤ r2) :
    rectS1 r1 c ∪ rectS2 r2 c ⊆ rectBook r1 r2 c := by
  intro u hu
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨hpage, _, _⟩ := mem_rectS1.mp h1
    unfold rectBook
    exact Finset.mem_union_left _ hpage
  · obtain ⟨j, k, hj1, hj2, hk, rfl⟩ := mem_rectS2.mp h2
    unfold rectBook
    apply Finset.mem_union_right
    exact mem_rectPage2.mpr ⟨j, k, hj1, by omega, hk, rfl⟩

lemma rectS_nonzero (r1 r2 c : ℕ) {u : P3} (hu : u ∈ rectS1 r1 c ∪ rectS2 r2 c) :
    u ≠ pzero := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · exact (mem_rectS1.mp h1).2.1
  · obtain ⟨j, k, hj1, hj2, hk, rfl⟩ := mem_rectS2.mp h2
    intro h
    have hy := congrArg P3.y h
    simp [pzero] at hy
    omega

lemma exists_rectMatching (r1 r2 c : ℕ) (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hc : 2 ≤ c) :
    ∃ M : LoopyMatching (rectBook r1 r2 c),
      M.S.card = (r1 + r2 - 2) * c - 2 := by
  classical
  let S : Finset P3 := rectS1 r1 c ∪ rectS2 r2 c
  have hdisj := rectS_disjoint r1 r2 c
  have hScard : S.card = (r1 + r2 - 2) * c - 2 := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisj, rectS1_card r1 c hr1 hc,
      rectS2_card r2 c hr2]
    have hsplit : r1 + r2 - 2 = r1 + (r2 - 2) := by omega
    rw [hsplit, Nat.add_mul]
    have ha : 2 ≤ r1 * c := by nlinarith
    omega
  have hSbook : ∀ u ∈ S, u ∈ rectBook r1 r2 c := by
    intro u hu
    exact rectS_subset_rectBook r1 r2 c hr2 hu
  have hS0 : ∀ u ∈ S, u ≠ pzero := by
    intro u hu
    exact rectS_nonzero r1 r2 c hu
  let M : LoopyMatching (rectBook r1 r2 c) := {
    S := S
    partner := fun u => rectPartner r1 r2 c u
    hS := hSbook
    hS0 := hS0
    hpartner := by
      intro u hu
      exact rectPartner_mem_S hr1 hr2 hc hu
    hinvol := by
      intro u hu
      exact rectPartner_invol hr1 hr2 hc hu
    hsum := by
      intro u hu
      exact rectPartner_sum_mem hr1 hr2 hc hu }
  exact ⟨M, hScard⟩

/-! ### The linear residue injection for rectangular books -/

/-- The integer lift of `φ(i,j,k) = i - j + q k`. -/
def rectLinZ (q : ℕ) (u : P3) : ℤ :=
  (u.x : ℤ) - (u.y : ℤ) + (q : ℤ) * (u.z : ℤ)

/-- The residue map `φ(i,j,k) = i - j + q k mod m`. -/
def rectPhi (q m : ℕ) (u : P3) : ZMod m :=
  (rectLinZ q u : ZMod m)

lemma rectLinZ_page1 (q i k : ℕ) :
    rectLinZ q (⟨i, 0, k⟩ : P3) = (i : ℤ) + (q : ℤ) * (k : ℤ) := by
  simp [rectLinZ]

lemma rectLinZ_page2 (q j k : ℕ) :
    rectLinZ q (⟨0, j, k⟩ : P3) = (q : ℤ) * (k : ℤ) - (j : ℤ) := by
  simp [rectLinZ]
  ring

lemma nat_modEq_of_int_modEq {n a b : ℕ}
    (h : (a : ℤ) ≡ (b : ℤ) [ZMOD (n : ℤ)]) : a ≡ b [MOD n] := by
  have hZ : (a : ZMod n) = (b : ZMod n) := by
    have h' : ((a : ℤ) : ZMod n) = ((b : ℤ) : ZMod n) :=
      (ZMod.intCast_eq_intCast_iff (a : ℤ) (b : ℤ) n).mpr h
    simpa using h'
  exact (ZMod.natCast_eq_natCast_iff a b n).mp hZ

/-- Digit uniqueness for the first page: `i + q k` with `i < q`, `k < c`
determines `(i,k)` modulo `c q`. -/
lemma rect_digits_eq (q c i k i' k' : ℕ) (hq : 0 < q) (hc : 0 < c)
    (hi : i < q) (hi' : i' < q) (hk : k < c) (hk' : k' < c)
    (h : ((i : ℤ) + (q : ℤ) * (k : ℤ)) ≡
      ((i' : ℤ) + (q : ℤ) * (k' : ℤ)) [ZMOD ((c * q : ℕ) : ℤ)]) :
    i = i' ∧ k = k' := by
  have hq_dvd_nat : q ∣ c * q := ⟨c, by ring⟩
  have hq_dvd : (q : ℤ) ∣ ((c * q : ℕ) : ℤ) := by exact_mod_cast hq_dvd_nat
  have hqmod : ((i : ℤ) + (q : ℤ) * (k : ℤ)) ≡
      ((i' : ℤ) + (q : ℤ) * (k' : ℤ)) [ZMOD (q : ℤ)] :=
    Int.ModEq.of_dvd hq_dvd h
  have hqk0 : ((q : ℤ) * (k : ℤ)) ≡ 0 [ZMOD (q : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr ⟨(k : ℤ), by ring⟩
  have hqk0' : ((q : ℤ) * (k' : ℤ)) ≡ 0 [ZMOD (q : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr ⟨(k' : ℤ), by ring⟩
  have hleft : ((i : ℤ) + (q : ℤ) * (k : ℤ)) ≡ (i : ℤ) [ZMOD (q : ℤ)] := by
    have h1 := (Int.ModEq.refl (i : ℤ)).add hqk0
    simpa using h1
  have hright : ((i' : ℤ) + (q : ℤ) * (k' : ℤ)) ≡ (i' : ℤ) [ZMOD (q : ℤ)] := by
    have h1 := (Int.ModEq.refl (i' : ℤ)).add hqk0'
    simpa using h1
  have hiModZ : (i : ℤ) ≡ (i' : ℤ) [ZMOD (q : ℤ)] :=
    hleft.symm.trans (hqmod.trans hright)
  have hiMod : i ≡ i' [MOD q] := nat_modEq_of_int_modEq hiModZ
  have hieq : i = i' := hiMod.eq_of_lt_of_lt hi hi'
  refine ⟨hieq, ?_⟩
  have h' := h
  rw [← hieq] at h'
  have hqleft : (q : ℤ) * (k : ℤ) ≡ (q : ℤ) * (k' : ℤ) [ZMOD ((c * q : ℕ) : ℤ)] := by
    have hcancel : ((i' : ℤ) + (q : ℤ) * (k : ℤ)) ≡
        ((i' : ℤ) + (q : ℤ) * (k' : ℤ)) [ZMOD ((c * q : ℕ) : ℤ)] := by
      simpa [hieq] using h'
    exact Int.ModEq.add_left_cancel' (i' : ℤ) hcancel
  have hmod_eq : ((c * q : ℕ) : ℤ) = (q : ℤ) * (c : ℤ) := by
    push_cast; ring
  rw [hmod_eq] at hqleft
  have hkModZ : (k : ℤ) ≡ (k' : ℤ) [ZMOD (c : ℤ)] :=
    Int.ModEq.mul_left_cancel' (by exact_mod_cast hq.ne') hqleft
  have hkMod : k ≡ k' [MOD c] := nat_modEq_of_int_modEq hkModZ
  exact hkMod.eq_of_lt_of_lt hk hk'

lemma rect_digits_eq_page2 (q c j k j' k' : ℕ) (hq : 0 < q) (hc : 0 < c)
    (hj : j < q) (hj' : j' < q) (hk : k < c) (hk' : k' < c)
    (h : ((q : ℤ) * (k : ℤ) - (j : ℤ)) ≡
      ((q : ℤ) * (k' : ℤ) - (j' : ℤ)) [ZMOD ((c * q : ℕ) : ℤ)]) :
    j = j' ∧ k = k' := by
  have hq_dvd_nat : q ∣ c * q := ⟨c, by ring⟩
  have hq_dvd : (q : ℤ) ∣ ((c * q : ℕ) : ℤ) := by exact_mod_cast hq_dvd_nat
  have hqmod : ((q : ℤ) * (k : ℤ) - (j : ℤ)) ≡
      ((q : ℤ) * (k' : ℤ) - (j' : ℤ)) [ZMOD (q : ℤ)] :=
    Int.ModEq.of_dvd hq_dvd h
  have hqk0 : ((q : ℤ) * (k : ℤ)) ≡ 0 [ZMOD (q : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr ⟨(k : ℤ), by ring⟩
  have hqk0' : ((q : ℤ) * (k' : ℤ)) ≡ 0 [ZMOD (q : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr ⟨(k' : ℤ), by ring⟩
  have hleft : ((q : ℤ) * (k : ℤ) - (j : ℤ)) ≡ -(j : ℤ) [ZMOD (q : ℤ)] := by
    have h1 := (Int.ModEq.refl (-(j : ℤ))).add hqk0
    simpa [sub_eq_add_neg, add_comm] using h1
  have hright : ((q : ℤ) * (k' : ℤ) - (j' : ℤ)) ≡ -(j' : ℤ) [ZMOD (q : ℤ)] := by
    have h1 := (Int.ModEq.refl (-(j' : ℤ))).add hqk0'
    simpa [sub_eq_add_neg, add_comm] using h1
  have hneg : -(j : ℤ) ≡ -(j' : ℤ) [ZMOD (q : ℤ)] :=
    hleft.symm.trans (hqmod.trans hright)
  have hjModZ : (j : ℤ) ≡ (j' : ℤ) [ZMOD (q : ℤ)] := by
    have := hneg.neg
    simpa using this
  have hjMod : j ≡ j' [MOD q] := nat_modEq_of_int_modEq hjModZ
  have hjeq : j = j' := hjMod.eq_of_lt_of_lt hj hj'
  refine ⟨hjeq, ?_⟩
  have h' := h
  rw [← hjeq] at h'
  have hqleft : (q : ℤ) * (k : ℤ) ≡ (q : ℤ) * (k' : ℤ) [ZMOD ((c * q : ℕ) : ℤ)] := by
    have h1 := h'.add_right (j : ℤ)
    simpa using h1
  have hmod_eq : ((c * q : ℕ) : ℤ) = (q : ℤ) * (c : ℤ) := by
    push_cast; ring
  rw [hmod_eq] at hqleft
  have hkModZ : (k : ℤ) ≡ (k' : ℤ) [ZMOD (c : ℤ)] :=
    Int.ModEq.mul_left_cancel' (by exact_mod_cast hq.ne') hqleft
  have hkMod : k ≡ k' [MOD c] := nat_modEq_of_int_modEq hkModZ
  exact hkMod.eq_of_lt_of_lt hk hk'

/-- A first-page value `i + q k` and a second-page value `q k' - j` cannot
agree modulo `c q` when `1 ≤ j` and `i + j < q`. -/
lemma rect_page1_page2_mod_ne (q c i j k k' : ℕ) (hq : 0 < q)
    (hi : i < q) (hj : j < q) (hjpos : 1 ≤ j) (hsum : i + j < q)
    (h : ((i : ℤ) + (q : ℤ) * (k : ℤ)) ≡
      ((q : ℤ) * (k' : ℤ) - (j : ℤ)) [ZMOD ((c * q : ℕ) : ℤ)]) : False := by
  have hq_dvd_nat : q ∣ c * q := ⟨c, by ring⟩
  have hq_dvd : (q : ℤ) ∣ ((c * q : ℕ) : ℤ) := by exact_mod_cast hq_dvd_nat
  have hqmod : ((i : ℤ) + (q : ℤ) * (k : ℤ)) ≡
      ((q : ℤ) * (k' : ℤ) - (j : ℤ)) [ZMOD (q : ℤ)] :=
    Int.ModEq.of_dvd hq_dvd h
  have hqk0 : ((q : ℤ) * (k : ℤ)) ≡ 0 [ZMOD (q : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr ⟨(k : ℤ), by ring⟩
  have hqk0' : ((q : ℤ) * (k' : ℤ)) ≡ 0 [ZMOD (q : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr ⟨(k' : ℤ), by ring⟩
  have hleft : ((i : ℤ) + (q : ℤ) * (k : ℤ)) ≡ (i : ℤ) [ZMOD (q : ℤ)] := by
    have h1 := (Int.ModEq.refl (i : ℤ)).add hqk0
    simpa using h1
  have hright : ((q : ℤ) * (k' : ℤ) - (j : ℤ)) ≡ -(j : ℤ) [ZMOD (q : ℤ)] := by
    have h1 := (Int.ModEq.refl (-(j : ℤ))).add hqk0'
    simpa [sub_eq_add_neg, add_comm] using h1
  have hijZ : (i : ℤ) ≡ -(j : ℤ) [ZMOD (q : ℤ)] :=
    hleft.symm.trans (hqmod.trans hright)
  have hijSumZ : ((i + j : ℕ) : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
    have h1 := hijZ.add (Int.ModEq.refl (j : ℤ))
    have h2 : (i : ℤ) + (j : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
      simpa using h1
    simpa using h2
  have hijMod : i + j ≡ 0 [MOD q] := nat_modEq_of_int_modEq hijSumZ
  have hzero : (i + j) % q = 0 := by
    simpa [Nat.ModEq] using hijMod
  rw [Nat.mod_eq_of_lt hsum] at hzero
  omega

lemma rectBook_injective (r1 r2 c : ℕ) (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hc : 2 ≤ c) :
    Set.InjOn (fun u => rectPhi (rectQ r1 r2) (rectM r1 r2 c) u)
      (rectBook r1 r2 c : Set P3) := by
  classical
  intro u hu v hv heq
  let q : ℕ := rectQ r1 r2
  let m : ℕ := rectM r1 r2 c
  have hq : 0 < q := by dsimp [q, rectQ]; omega
  have hc0 : 0 < c := by omega
  have hm' : m = c * q := rfl
  have huX : u ∈ rectBook r1 r2 c := Finset.mem_coe.mp hu
  have hvX : v ∈ rectBook r1 r2 c := Finset.mem_coe.mp hv
  change (rectLinZ q u : ZMod m) = (rectLinZ q v : ZMod m) at heq
  have hmod : rectLinZ q u ≡ rectLinZ q v [ZMOD (m : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff (rectLinZ q u) (rectLinZ q v) m).mp heq
  rw [hm'] at hmod
  rcases Finset.mem_union.mp huX with hu1 | hu2 <;>
    rcases Finset.mem_union.mp hvX with hv1 | hv2
  · obtain ⟨i, k, hi, hk, rfl⟩ := mem_rectPage1.mp hu1
    obtain ⟨i2, k2, hi2, hk2, rfl⟩ := mem_rectPage1.mp hv1
    rw [rectLinZ_page1 q i k, rectLinZ_page1 q i2 k2] at hmod
    have hiq : i < q := by dsimp [q, rectQ]; omega
    have hi2q : i2 < q := by dsimp [q, rectQ]; omega
    obtain ⟨hieq, hkeq⟩ := rect_digits_eq q c i k i2 k2 hq hc0 hiq hi2q hk hk2 hmod
    rw [hieq, hkeq]
  · obtain ⟨i, k, hi, hk, rfl⟩ := mem_rectPage1.mp hu1
    obtain ⟨j, k2, hj1, hj2, hk2, rfl⟩ := mem_rectPage2.mp hv2
    rw [rectLinZ_page1 q i k, rectLinZ_page2 q j k2] at hmod
    have hiq : i < q := by dsimp [q, rectQ]; omega
    have hjq : j < q := by dsimp [q, rectQ]; omega
    have hsum : i + j < q := by dsimp [q, rectQ]; omega
    exact False.elim (rect_page1_page2_mod_ne q c i j k k2 hq hiq hjq hj1 hsum hmod)
  · obtain ⟨j, k, hj1, hj2, hk, rfl⟩ := mem_rectPage2.mp hu2
    obtain ⟨i, k2, hi, hk2, rfl⟩ := mem_rectPage1.mp hv1
    rw [rectLinZ_page2 q j k, rectLinZ_page1 q i k2] at hmod
    have hiq : i < q := by dsimp [q, rectQ]; omega
    have hjq : j < q := by dsimp [q, rectQ]; omega
    have hsum : i + j < q := by dsimp [q, rectQ]; omega
    exact False.elim (rect_page1_page2_mod_ne q c i j k2 k hq hiq hjq hj1 hsum hmod.symm)
  · obtain ⟨j, k, hj1, hj2, hk, rfl⟩ := mem_rectPage2.mp hu2
    obtain ⟨j2, k2, hj21, hj22, hk2, rfl⟩ := mem_rectPage2.mp hv2
    rw [rectLinZ_page2 q j k, rectLinZ_page2 q j2 k2] at hmod
    have hjq : j < q := by dsimp [q, rectQ]; omega
    have hj2q : j2 < q := by dsimp [q, rectQ]; omega
    obtain ⟨hjeq, hkeq⟩ := rect_digits_eq_page2 q c j k j2 k2 hq hc0 hjq hj2q hk hk2 hmod
    rw [hjeq, hkeq]

/-! ## Exact matching numbers and margins for `B_r` -/

theorem bookP_vm_even_k (k : ℕ) (hk : 1 ≤ k) :
    vm (bookP (2 * k)) = 2 * k * k - 2 := by
  obtain ⟨M, hM⟩ := bookP_lower_even k hk
  have hge : 2 * k * k - 2 ≤ vm (bookP (2 * k)) := by
    rw [← hM]
    exact le_vm M
  have hle : vm (bookP (2 * k)) ≤ 2 * k * k - 2 := by
    apply vm_le_of_forall
    intro M'
    exact bookP_upper_even k hk M'
  omega

theorem bookP_vm_odd_k (k : ℕ) (hk : 1 ≤ k) :
    vm (bookP (2 * k + 1)) = 2 * k * k + 2 * k - 1 := by
  obtain ⟨M, hM⟩ := bookP_lower_odd k hk
  have hge : 2 * k * k + 2 * k - 1 ≤ vm (bookP (2 * k + 1)) := by
    rw [← hM]
    exact le_vm M
  have hle : vm (bookP (2 * k + 1)) ≤ 2 * k * k + 2 * k - 1 := by
    apply vm_le_of_forall
    intro M'
    exact bookP_upper_odd k hk M'
  omega

lemma bookP_vm_even_r (r : ℕ) (hr : 2 ≤ r) (he : Even r) :
    vm (bookP r) = r * r / 2 - 2 := by
  obtain ⟨k, hk⟩ := he
  rw [hk]
  have hk1 : 1 ≤ k := by omega
  have h2k : k + k = 2 * k := by omega
  rw [h2k, bookP_vm_even_k k hk1]
  have harith : (2 * k) * (2 * k) / 2 - 2 = 2 * k * k - 2 := by
    have h1 : (2 * k) * (2 * k) = 2 * (2 * k * k) := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  exact harith.symm

lemma bookP_vm_odd_r (r : ℕ) (hr : 2 ≤ r) (ho : Odd r) :
    vm (bookP r) = (r * r - 3) / 2 := by
  obtain ⟨k, hk⟩ := ho
  rw [hk]
  have hk1 : 1 ≤ k := by omega
  rw [bookP_vm_odd_k k hk1]
  have harith : (((2 * k + 1) * (2 * k + 1) - 3) / 2) = 2 * k * k + 2 * k - 1 := by
    let A : ℕ := 2 * k * k + 2 * k
    have hA : 1 ≤ A := by dsimp [A]; nlinarith
    have hsq : (2 * k + 1) * (2 * k + 1) = 2 * A + 1 := by dsimp [A]; ring
    have hsub : (2 * k + 1) * (2 * k + 1) - 3 = 2 * (A - 1) := by omega
    rw [hsub, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  exact harith.symm

lemma bookP_margin_even_k (k : ℕ) (hk : 1 ≤ k) :
    margin (bookP (2 * k)) = 0 := by
  have hr : 2 ≤ 2 * k := by omega
  have hvm := bookP_vm_even_k k hk
  have h1 := bookP_n1 (2 * k) hr
  have h2 := bookP_Dcount (2 * k) hr
  unfold margin
  rw [h1, h2, hvm]
  have hvmZ : ((2 * k * k - 2 : ℕ) : ℤ) = 2 * (k : ℤ) ^ 2 - 2 := by
    have hge : 2 ≤ 2 * k * k := by nlinarith
    rw [Nat.cast_sub hge]
    push_cast
    ring
  have hDZ : (((2 * k) * (2 * k) - 4 : ℕ) : ℤ) = 4 * (k : ℤ) ^ 2 - 4 := by
    have hge : 4 ≤ (2 * k) * (2 * k) := by nlinarith
    rw [Nat.cast_sub hge]
    push_cast
    ring
  rw [hvmZ, hDZ]
  norm_num
  ring

lemma bookP_margin_odd_k (k : ℕ) (hk : 1 ≤ k) :
    margin (bookP (2 * k + 1)) = 2 := by
  have hr : 2 ≤ 2 * k + 1 := by omega
  have hvm := bookP_vm_odd_k k hk
  have h1 := bookP_n1 (2 * k + 1) hr
  have h2 := bookP_Dcount (2 * k + 1) hr
  unfold margin
  rw [h1, h2, hvm]
  have hvmZ : ((2 * k * k + 2 * k - 1 : ℕ) : ℤ) =
      2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) - 1 := by
    have hge : 1 ≤ 2 * k * k + 2 * k := by nlinarith
    rw [Nat.cast_sub hge]
    push_cast
    ring
  have hDZ : (((2 * k + 1) * (2 * k + 1) - 4 : ℕ) : ℤ) =
      4 * (k : ℤ) ^ 2 + 4 * (k : ℤ) - 3 := by
    have hge : 4 ≤ (2 * k + 1) * (2 * k + 1) := by nlinarith
    rw [Nat.cast_sub hge]
    push_cast
    ring
  rw [hvmZ, hDZ]
  norm_num
  ring

lemma bookP_margin_even_r (r : ℕ) (hr : 2 ≤ r) (he : Even r) :
    margin (bookP r) = 0 := by
  obtain ⟨k, hk⟩ := he
  rw [hk]
  have hk1 : 1 ≤ k := by omega
  have h2k : k + k = 2 * k := by omega
  rw [h2k]
  exact bookP_margin_even_k k hk1

lemma bookP_margin_odd_r (r : ℕ) (hr : 2 ≤ r) (ho : Odd r) :
    margin (bookP r) = 2 := by
  obtain ⟨k, hk⟩ := ho
  rw [hk]
  have hk1 : 1 ≤ k := by omega
  exact bookP_margin_odd_k k hk1

/-! ## The main paper theorems -/

lemma bookP_bij (r : ℕ) (hr : 2 ≤ r) :
    Function.Bijective
      (fun u : bookP r => linModP (r * r) ⟨1, r, r + 1⟩ u.val) := by
  have hinj : Function.Injective
      (fun u : bookP r => linModP (r * r) ⟨1, r, r + 1⟩ u.val) := by
    intro u v huv
    apply Subtype.ext
    exact bookP_injective r hr u.property v.property huv
  haveI : NeZero (r * r) := ⟨by nlinarith⟩
  have hcard : Fintype.card (bookP r) = Fintype.card (ZMod (r * r)) := by
    rw [Fintype.card_coe, bookP_card, ZMod.card]
  exact (Fintype.bijective_iff_injective_and_card
    (fun u : bookP r => linModP (r * r) ⟨1, r, r + 1⟩ u.val)).mpr ⟨hinj, hcard⟩

/-- `thm:books` of the paper: the five assertions for the triangular book `B_r`. -/
theorem thm_books (r : ℕ) (hr : 2 ≤ r) :
    (bookP r).card = r * r ∧
    n1 (bookP r) = 3 ∧
    Dcount (bookP r) = r * r - 4 ∧
    (corners (bookP r)).card = 2 * r - 1 ∧
    Function.Bijective
      (fun u : bookP r => linModP (r * r) ⟨1, r, r + 1⟩ u.val) ∧
    (Even r → vm (bookP r) = r * r / 2 - 2) ∧
    (Odd r → vm (bookP r) = (r * r - 3) / 2) ∧
    (Even r → margin (bookP r) = 0) ∧
    (Odd r → margin (bookP r) = 2) := by
  refine ⟨bookP_card r, bookP_n1 r hr, bookP_Dcount r hr, bookP_corners r hr,
    bookP_bij r hr, ?_, ?_, ?_, ?_⟩
  · intro he
    exact bookP_vm_even_r r hr he
  · intro ho
    exact bookP_vm_odd_r r hr ho
  · intro he
    exact bookP_margin_even_r r hr he
  · intro ho
    exact bookP_margin_odd_r r hr ho

lemma bookP_even_rit_eq (r : ℕ) (hr : 2 ≤ r) (he : Even r) :
    4 * vm (bookP r) = 2 * Dcount (bookP r) := by
  have hm := bookP_margin_even_r r hr he
  have h1 := bookP_n1 r hr
  unfold margin at hm
  rw [h1] at hm
  norm_num at hm
  have hZ : ((4 * vm (bookP r) : ℕ) : ℤ) =
      ((2 * Dcount (bookP r) : ℕ) : ℤ) := by
    push_cast
    omega
  exact_mod_cast hZ

/-- `cor:books-consequences` of the paper: unbounded maximal monomials among
residue-injective downsets, and equality (hence failure of strict RIT) at every
even book. -/
theorem cor_books_consequences :
    (∀ N : ℕ, ∃ r : ℕ, 2 ≤ r ∧ N ≤ (corners (bookP r)).card ∧
        IsDivset (bookP r) ∧
        Function.Bijective
          (fun u : bookP r => linModP (r * r) ⟨1, r, r + 1⟩ u.val)) ∧
    (∀ r : ℕ, 2 ≤ r → Even r → margin (bookP r) = 0) ∧
    (∀ r : ℕ, 2 ≤ r → Even r → 4 * vm (bookP r) = 2 * Dcount (bookP r)) ∧
    (∀ r : ℕ, 2 ≤ r → Even r →
      ¬ (2 * Dcount (bookP r) < 4 * vm (bookP r))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N
    refine ⟨N + 2, by omega, ?_, ?_, ?_⟩
    · rw [bookP_corners (N + 2) (by omega)]
      omega
    · exact bookP_isDivset (N + 2) (by omega)
    · exact bookP_bij (N + 2) (by omega)
  · intro r hr he
    exact bookP_margin_even_r r hr he
  · intro r hr he
    exact bookP_even_rit_eq r hr he
  · intro r hr he
    have hnat := bookP_even_rit_eq r hr he
    omega

/-- `thm:rectbooks` of the paper: the rectangular book `R_{r_1,r_2,c}` has
`card = m = c q`, `n1 = 3`, `Dcount = m - 4`, an injective residue map
`i - j + q k mod m`, matching number at least `(r_1+r_2-2)c - 2`, and margin
at least `2c(r_1+r_2-3) > 0`. -/
theorem thm_rectbooks (r1 r2 c : ℕ) (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hc : 2 ≤ c) :
    let R : Finset P3 := rectBook r1 r2 c
    R.card = rectM r1 r2 c ∧
    n1 R = 3 ∧
    Dcount R = rectM r1 r2 c - 4 ∧
    Set.InjOn (fun u => rectPhi (rectQ r1 r2) (rectM r1 r2 c) u) (R : Set P3) ∧
    (r1 + r2 - 2) * c - 2 ≤ vm R ∧
    (2 : ℤ) * (c : ℤ) * ((r1 + r2 - 3 : ℕ) : ℤ) ≤
      4 * (vm R : ℤ) - 2 * (Dcount R : ℤ) ∧
    (0 : ℤ) < 2 * (c : ℤ) * ((r1 + r2 - 3 : ℕ) : ℤ) := by
  intro R
  have hcard := rectBook_card r1 r2 c hr2
  have hn1 := rectBook_n1 r1 r2 c hr1 hr2 hc
  have hD := rectBook_Dcount r1 r2 c hr1 hr2 hc
  have hinj := rectBook_injective r1 r2 c hr1 hr2 hc
  obtain ⟨M, hM⟩ := exists_rectMatching r1 r2 c hr1 hr2 hc
  have hvm : (r1 + r2 - 2) * c - 2 ≤ vm R := by
    rw [← hM]
    exact le_vm M
  -- Cast the lower bound on `vm` to `ℤ`.
  have hvmZ : (((r1 + r2 - 2) * c - 2 : ℕ) : ℤ) ≤ (vm R : ℤ) := by
    exact_mod_cast hvm
  have hAcast : (((r1 + r2 - 2) * c - 2 : ℕ) : ℤ) =
      ((r1 : ℤ) + (r2 : ℤ) - 2) * (c : ℤ) - 2 := by
    have hge1 : 2 ≤ (r1 + r2 - 2) * c := by
      have h1 : 2 ≤ r1 + r2 - 2 := by omega
      nlinarith
    have hcast1 : ((r1 + r2 - 2 : ℕ) : ℤ) = (r1 : ℤ) + (r2 : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ r1 + r2)]
      push_cast
      ring
    rw [Nat.cast_sub hge1]
    push_cast
    rw [hcast1]
  have hDcast : (Dcount R : ℤ) = (c : ℤ) * ((r1 : ℤ) + (r2 : ℤ) - 1) - 4 := by
    rw [hD]
    have hmge : 4 ≤ rectM r1 r2 c := by
      have hq : 3 ≤ r1 + r2 - 1 := by omega
      have hprod := Nat.mul_le_mul hc hq
      dsimp [rectM, rectQ]
      omega
    rw [Nat.cast_sub hmge]
    have hcast2 : ((rectM r1 r2 c : ℕ) : ℤ) =
        (c : ℤ) * ((r1 : ℤ) + (r2 : ℤ) - 1) := by
      dsimp [rectM, rectQ]
      rw [Nat.cast_sub (by omega : 1 ≤ r1 + r2)]
      push_cast
      ring
    rw [hcast2]
    norm_num
  have hcast3 : ((r1 + r2 - 3 : ℕ) : ℤ) = (r1 : ℤ) + (r2 : ℤ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ r1 + r2)]
    push_cast
    ring
  have hmargin : (2 : ℤ) * (c : ℤ) * ((r1 + r2 - 3 : ℕ) : ℤ) ≤
      4 * (vm R : ℤ) - 2 * (Dcount R : ℤ) := by
    rw [hAcast] at hvmZ
    rw [hDcast, hcast3]
    nlinarith
  have hpos : (0 : ℤ) < 2 * (c : ℤ) * ((r1 + r2 - 3 : ℕ) : ℤ) := by
    rw [hcast3]
    have hcZ : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
    have hqZ : (1 : ℤ) ≤ (r1 : ℤ) + (r2 : ℤ) - 3 := by
      have : 4 ≤ r1 + r2 := by omega
      have : (4 : ℤ) ≤ (r1 : ℤ) + (r2 : ℤ) := by exact_mod_cast this
      omega
    nlinarith
  exact ⟨hcard, hn1, hD, hinj, hvm, hmargin, hpos⟩

end

end NumericalSemigroup.Paper33

/-! ## Axiom audit (the module itself prints the axioms of all headline results) -/

#print axioms NumericalSemigroup.Paper33.bookP_vm_even_r
#print axioms NumericalSemigroup.Paper33.bookP_vm_odd_r
#print axioms NumericalSemigroup.Paper33.bookP_margin_even_r
#print axioms NumericalSemigroup.Paper33.bookP_margin_odd_r
#print axioms NumericalSemigroup.Paper33.bookP_even_rit_eq
#print axioms NumericalSemigroup.Paper33.thm_books
#print axioms NumericalSemigroup.Paper33.cor_books_consequences
#print axioms NumericalSemigroup.Paper33.rectBook_injective
#print axioms NumericalSemigroup.Paper33.exists_rectMatching
#print axioms NumericalSemigroup.Paper33.thm_rectbooks
