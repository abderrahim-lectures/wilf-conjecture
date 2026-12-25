import NumericalSemigroup.Paper33Base

/-!
# Two-page corner bound: 2D downset combinatorics

Helper module for `Paper33Corner.lean`, formalizing the column-height
combinatorics of the two-page corner bound (Paper 33, `thm:cornerbound2page`).
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

/-- A finite 2D downset in `ℕ × ℕ`. -/
def C2IsDown2 (Y : Finset (ℕ × ℕ)) : Prop :=
  (0, 0) ∈ Y ∧ ∀ p ∈ Y, ∀ q : ℕ × ℕ, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ Y

/-- The height of column `j` (number of points with first coordinate `j`). -/
def colH (Y : Finset (ℕ × ℕ)) (j : ℕ) : ℕ :=
  (Y.filter (fun p => p.1 = j)).card

/-- The set of nonempty column indices. -/
def cols (Y : Finset (ℕ × ℕ)) : Finset ℕ :=
  Y.image Prod.fst

/-- The number of distinct positive column heights. -/
def q2 (Y : Finset (ℕ × ℕ)) : ℕ :=
  ((cols Y).image (colH Y)).card

/-- The height of the `0`-th column. -/
def a2 (Y : Finset (ℕ × ℕ)) : ℕ :=
  colH Y 0

/-- The top-height indicator `ε_Y = 1` iff `a_0 > a_1`. -/
def eps2 (Y : Finset (ℕ × ℕ)) : ℕ :=
  if colH Y 0 > colH Y 1 then 1 else 0

/-- Coordinatewise order on `ℕ × ℕ`. -/
def C2Ple2 (p q : ℕ × ℕ) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2

/-- Maximal elements of a 2D downset other than the origin. -/
def corner2 (Y : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := by
  classical
  exact Y.filter (fun p => p ≠ (0, 0) ∧ ∀ q ∈ Y, C2Ple2 p q → q = p)

lemma mem_corner2 {Y : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ corner2 Y ↔ p ∈ Y ∧ p ≠ (0, 0) ∧ ∀ q ∈ Y, C2Ple2 p q → q = p := by
  simp [corner2]

/-- Column `j` of a 2D downset is an initial segment `{0, ..., c-1}`. -/
lemma fiber_eq_image_range {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y) (j : ℕ) :
    Y.filter (fun p => p.1 = j) =
      (Finset.range (colH Y j)).image (fun k => (j, k)) := by
  classical
  set F : Finset (ℕ × ℕ) := Y.filter (fun p => p.1 = j) with hF
  have hcardF : F.card = colH Y j := rfl
  have hlt : ∀ p ∈ F, p.2 < colH Y j := by
    intro p hp
    rw [hF] at hp
    have hpj : p.1 = j := (Finset.mem_filter.mp hp).2
    have hpY : p ∈ Y := (Finset.mem_filter.mp hp).1
    have hsub : (Finset.range (p.2 + 1)).image (fun k => (j, k)) ⊆ F := by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨k, hk, rfl⟩ := hq
      rw [Finset.mem_range] at hk
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      exact hY.2 p hpY (j, k) (by omega) (by omega)
    have hle : ((Finset.range (p.2 + 1)).image (fun k => (j, k))).card ≤ F.card :=
      Finset.card_le_card hsub
    have himg : ((Finset.range (p.2 + 1)).image (fun k => (j, k))).card = p.2 + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact congrArg Prod.snd hab
    omega
  ext p
  constructor
  · intro hp
    rw [Finset.mem_image]
    refine ⟨p.2, Finset.mem_range.mpr (hlt p hp), ?_⟩
    have hpj : p.1 = j := (Finset.mem_filter.mp hp).2
    exact Prod.ext hpj.symm rfl
  · intro hp
    rw [Finset.mem_image] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    rw [Finset.mem_range] at hk
    by_contra hnot
    have hsub : F ⊆ (Finset.range k).image (fun t => (j, t)) := by
      intro q hq
      rw [hF] at hq
      have hqj : q.1 = j := (Finset.mem_filter.mp hq).2
      have hqY : q ∈ Y := (Finset.mem_filter.mp hq).1
      have hltq : q.2 < colH Y j := hlt q hq
      by_cases hqk : q.2 < k
      · rw [Finset.mem_image]
        exact ⟨q.2, Finset.mem_range.mpr hqk, Prod.ext hqj.symm rfl⟩
      · exfalso
        apply hnot
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        exact hY.2 q hqY (j, k) (by omega) (by omega)
    have hle : F.card ≤ ((Finset.range k).image (fun t => (j, t))).card :=
      Finset.card_le_card hsub
    have himg : ((Finset.range k).image (fun t => (j, t))).card = k := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact congrArg Prod.snd hab
    omega

lemma colH_pos_iff_mem_cols {Y : Finset (ℕ × ℕ)} {j : ℕ} :
    0 < colH Y j ↔ j ∈ cols Y := by
  classical
  constructor
  · intro h
    rw [colH] at h
    obtain ⟨p, hp⟩ := Finset.card_pos.mp h
    rw [Finset.mem_filter] at hp
    exact Finset.mem_image.mpr ⟨p, hp.1, hp.2⟩
  · intro hj
    rw [cols, Finset.mem_image] at hj
    obtain ⟨p, hpY, hpj⟩ := hj
    rw [colH]
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpY, hpj⟩⟩

lemma colH_anti {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y) {j j' : ℕ} (hle : j ≤ j') :
    colH Y j' ≤ colH Y j := by
  classical
  have hsub : (Y.filter (fun p => p.1 = j')).image (fun p => (j, p.2)) ⊆
      Y.filter (fun p => p.1 = j) := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨?_, rfl⟩
    exact hY.2 p hp.1 (j, p.2) (by omega) (le_refl _)
  have hcard := Finset.card_le_card hsub
  have himg : ((Y.filter (fun p => p.1 = j')).image (fun p => (j, p.2))).card =
      (Y.filter (fun p => p.1 = j')).card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    have ha' : a.1 = j' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' : b.1 = j' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    have h2 := (Prod.ext_iff.mp hab).2
    exact Prod.ext (by omega) h2
  rw [himg] at hcard
  exact hcard

lemma colH_pos_of_mem_cols {Y : Finset (ℕ × ℕ)} {j : ℕ} (hj : j ∈ cols Y) :
    0 < colH Y j := (colH_pos_iff_mem_cols).mpr hj

lemma colH_eq_zero_of_not_mem_cols {Y : Finset (ℕ × ℕ)} {j : ℕ} (hj : j ∉ cols Y) :
    colH Y j = 0 := by
  by_contra h
  exact hj ((colH_pos_iff_mem_cols).mp (Nat.pos_of_ne_zero h))

lemma mem_col_top {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y) {j : ℕ} (hj : 0 < colH Y j) :
    (j, colH Y j - 1) ∈ Y := by
  have hrange := fiber_eq_image_range hY j
  have hlt : colH Y j - 1 < colH Y j := Nat.sub_one_lt (Nat.ne_of_gt hj)
  have hmem_img : (j, colH Y j - 1) ∈
      (Finset.range (colH Y j)).image (fun k => (j, k)) := by
    rw [Finset.mem_image]
    exact ⟨colH Y j - 1, Finset.mem_range.mpr hlt, rfl⟩
  rw [← hrange] at hmem_img
  exact (Finset.mem_filter.mp hmem_img).1

lemma col_second_lt {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y) {j k : ℕ}
    (hk : (j, k) ∈ Y) : k < colH Y j := by
  have hrange := fiber_eq_image_range hY j
  have hmem : (j, k) ∈ Y.filter (fun p => p.1 = j) :=
    Finset.mem_filter.mpr ⟨hk, rfl⟩
  rw [hrange, Finset.mem_image] at hmem
  obtain ⟨k', hk', hEq⟩ := hmem
  rw [Finset.mem_range] at hk'
  have : k' = k := (Prod.ext_iff.mp hEq).2
  omega

/-- Strict drops of the column-height sequence. -/
def strictDrops (Y : Finset (ℕ × ℕ)) : Finset ℕ :=
  (cols Y).filter (fun j => colH Y (j + 1) < colH Y j)

lemma mem_strictDrops {Y : Finset (ℕ × ℕ)} {j : ℕ} :
    j ∈ strictDrops Y ↔ j ∈ cols Y ∧ colH Y (j + 1) < colH Y j := by
  simp [strictDrops]

lemma strictDrop_top_ne_zero {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y)
    (hne : Y ≠ {(0, 0)}) {j : ℕ} (hj : j ∈ strictDrops Y) :
    (j, colH Y j - 1) ≠ (0, 0) := by
  classical
  rw [mem_strictDrops] at hj
  obtain ⟨hjcols, hdrop⟩ := hj
  have hcpos : 0 < colH Y j := colH_pos_of_mem_cols hjcols
  intro h0
  have hjx : j = 0 := by simpa using congrArg Prod.fst h0
  have hky : colH Y j - 1 = 0 := by simpa using congrArg Prod.snd h0
  subst hjx
  have hc0 : colH Y 0 = 1 := by omega
  have hdrop' : colH Y 1 < colH Y 0 := by simpa using hdrop
  have hc1 : colH Y 1 = 0 := by omega
  -- Then Y is contained in the singleton {(0,0)}.
  have hsub : Y ⊆ {(0, 0)} := by
    intro p hp
    have hp0 : p.1 = 0 := by
      by_contra hne1
      have hpos1 : 0 < p.1 := Nat.pos_of_ne_zero hne1
      have hmem1 : 1 ∈ cols Y := by
        rw [cols, Finset.mem_image]
        refine ⟨(1, p.2), ?_, rfl⟩
        exact hY.2 p hp (1, p.2) (by omega) (le_refl _)
      have := colH_pos_of_mem_cols hmem1
      omega
    have hp2 : p.2 < 1 := by
      have hlt := col_second_lt hY hp
      rw [hp0] at hlt
      omega
    have hp20 : p.2 = 0 := by omega
    rw [Finset.mem_singleton]
    exact Prod.ext hp0 hp20
  apply hne
  apply Finset.Subset.antisymm
  · exact hsub
  · intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact hY.1

/-- 2D corners are parametrised by strict drops of the column heights. -/
lemma corner2_eq_image_strictDrops {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y)
    (hne : Y ≠ {(0, 0)}) :
    corner2 Y = (strictDrops Y).image (fun j => (j, colH Y j - 1)) := by
  classical
  ext p
  constructor
  · intro hp
    rw [mem_corner2] at hp
    obtain ⟨hpY, hp0, hmax⟩ := hp
    set j := p.1 with hj
    set k := p.2 with hk
    have hmem_range : k < colH Y j := col_second_lt hY hpY
    have hcpos : 0 < colH Y j := by omega
    have hkeq : k = colH Y j - 1 := by
      by_contra hne
      have hlt : k + 1 < colH Y j := by omega
      have hdom : (j, k + 1) ∈ Y := by
        have hrange := fiber_eq_image_range hY j
        have hmem : (j, k + 1) ∈
            (Finset.range (colH Y j)).image (fun t => (j, t)) := by
          rw [Finset.mem_image]
          exact ⟨k + 1, Finset.mem_range.mpr hlt, rfl⟩
        rw [← hrange] at hmem
        exact (Finset.mem_filter.mp hmem).1
      have hle : C2Ple2 p (j, k + 1) := by
        simp only [C2Ple2, hj, hk]
        omega
      have heq := hmax (j, k + 1) hdom hle
      have h2 := congrArg Prod.snd heq
      simp at h2
      omega
    have hdrop : colH Y (j + 1) < colH Y j := by
      by_contra hnot
      have hge : colH Y j ≤ colH Y (j + 1) := by omega
      have hpoint : (j + 1, colH Y j - 1) ∈ Y := by
        have hlt : colH Y j - 1 < colH Y (j + 1) := by omega
        have hrange := fiber_eq_image_range hY (j + 1)
        have hmem : (j + 1, colH Y j - 1) ∈
            (Finset.range (colH Y (j + 1))).image (fun t => (j + 1, t)) := by
          rw [Finset.mem_image]
          exact ⟨colH Y j - 1, Finset.mem_range.mpr hlt, rfl⟩
        rw [← hrange] at hmem
        exact (Finset.mem_filter.mp hmem).1
      have hle : C2Ple2 p (j + 1, colH Y j - 1) := by
        simp only [C2Ple2]
        omega
      have heq := hmax (j + 1, colH Y j - 1) hpoint hle
      have h1 := congrArg Prod.fst heq
      simp at h1
      omega
    rw [Finset.mem_image]
    refine ⟨j, mem_strictDrops.mpr ⟨?_, hdrop⟩, ?_⟩
    · exact (colH_pos_iff_mem_cols).mp hcpos
    · exact Prod.ext (show j = p.1 from hj) (show colH Y j - 1 = p.2 from hkeq.symm)
  · intro hp
    rw [Finset.mem_image] at hp
    obtain ⟨j, hjD, rfl⟩ := hp
    rw [mem_strictDrops] at hjD
    obtain ⟨hjcols, hdrop⟩ := hjD
    have hcpos : 0 < colH Y j := colH_pos_of_mem_cols hjcols
    rw [mem_corner2]
    refine ⟨mem_col_top hY hcpos, strictDrop_top_ne_zero hY hne (mem_strictDrops.mpr ⟨hjcols, hdrop⟩), ?_⟩
    intro q hq hle
    simp only [C2Ple2] at hle
    by_contra hne''
    by_cases hqj : q.1 = j
    · have hqY : (j, q.2) ∈ Y := by rwa [← hqj]
      have hq2lt : q.2 < colH Y j := col_second_lt hY hqY
      have hge : colH Y j - 1 ≤ q.2 := hle.2
      have hq2 : q.2 = colH Y j - 1 := by omega
      exact hne'' (Prod.ext hqj hq2)
    · have hltj : j < q.1 := by omega
      have hmono : colH Y q.1 ≤ colH Y (j + 1) := colH_anti hY hltj
      have hq2 := col_second_lt hY (j := q.1) (k := q.2) (by simpa using hq)
      have hge : colH Y j - 1 ≤ q.2 := hle.2
      omega

lemma corner2_card_eq_q2 {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y)
    (hne : Y ≠ {(0, 0)}) :
    (corner2 Y).card = q2 Y := by
  classical
  rw [corner2_eq_image_strictDrops hY hne]
  have hinj : Set.InjOn (fun j => (j, colH Y j - 1)) (strictDrops Y : Set ℕ) := by
    intro a ha b hb hab
    exact congrArg Prod.fst hab
  rw [Finset.card_image_of_injOn hinj]
  let H : Finset ℕ := (cols Y).image (colH Y)
  have hcardH : H.card = q2 Y := rfl
  rw [← hcardH]
  have himg : (strictDrops Y).image (colH Y) = H := by
    ext h
    constructor
    · intro hh
      rw [Finset.mem_image] at hh
      obtain ⟨j, hj, rfl⟩ := hh
      rw [mem_strictDrops] at hj
      exact Finset.mem_image.mpr ⟨j, hj.1, rfl⟩
    · intro hh
      rw [Finset.mem_image] at hh
      obtain ⟨j0, hj0, rfl⟩ := hh
      let S : Finset ℕ := (cols Y).filter (fun j => colH Y j = colH Y j0)
      have hSne : S.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨hj0, rfl⟩⟩
      let j := S.max' hSne
      have hjS : j ∈ S := Finset.max'_mem S hSne
      have hjcols : j ∈ cols Y := (Finset.mem_filter.mp hjS).1
      have hjheight : colH Y j = colH Y j0 := (Finset.mem_filter.mp hjS).2
      have hdrop : colH Y (j + 1) < colH Y j := by
        by_contra hnot
        have hle : colH Y (j + 1) ≤ colH Y j := colH_anti hY (Nat.le_succ j)
        have heq : colH Y (j + 1) = colH Y j := by omega
        have hpos1 : 0 < colH Y (j + 1) := by
          have hposj := colH_pos_of_mem_cols hjcols
          omega
        have hj1cols : j + 1 ∈ cols Y := (colH_pos_iff_mem_cols).mp hpos1
        have hj1S : j + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨hj1cols, by rw [heq, hjheight]⟩
        have hle_max := Finset.le_max' S (j + 1) hj1S
        omega
      have hjD : j ∈ strictDrops Y := mem_strictDrops.mpr ⟨hjcols, hdrop⟩
      rw [Finset.mem_image]
      exact ⟨j, hjD, hjheight⟩
  have hinj2 : Set.InjOn (colH Y) (strictDrops Y : Set ℕ) := by
    intro a ha b hb hEq
    have ha' : a ∈ strictDrops Y := Finset.mem_coe.mp ha
    have hb' : b ∈ strictDrops Y := Finset.mem_coe.mp hb
    rw [mem_strictDrops] at ha' hb'
    obtain ⟨_, hda⟩ := ha'
    obtain ⟨_, hdb⟩ := hb'
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hmono : colH Y b ≤ colH Y (a + 1) := colH_anti hY (by omega)
      omega
    · have hmono : colH Y a ≤ colH Y (b + 1) := colH_anti hY (by omega)
      omega
  rw [← himg]
  exact (Finset.card_image_of_injOn hinj2).symm

/-- Doubled form of `sum_pos_finset_ge_tri`: any `k` distinct positive
integers have sum at least `k(k+1)/2`. -/
lemma two_mul_sum_pos_ge (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) :
    2 * (∑ x ∈ S, x) ≥ S.card * (S.card + 1) := by
  classical
  have main : ∀ k (S : Finset ℕ), S.card = k → (∀ x ∈ S, 0 < x) →
      2 * (∑ x ∈ S, x) ≥ k * (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hcard hposS
      by_cases hk0 : k = 0
      · subst hk0
        have hS : S = ∅ := Finset.card_eq_zero.mp hcard
        subst hS
        simp
      · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        let M := S.max' hne
        have hMS : M ∈ S := Finset.max'_mem S hne
        let S' := S.erase M
        have hS'card : S'.card = k - 1 := by
          rw [Finset.card_erase_of_mem hMS]
          omega
        have hposS' : ∀ x ∈ S', 0 < x := by
          intro x hx
          exact hposS x (Finset.mem_of_mem_erase hx)
        have hih := ih (k - 1) (by omega) S' hS'card hposS'
        have hsumS : ∑ x ∈ S, x = M + ∑ x ∈ S', x := by
          have h := Finset.add_sum_erase S (fun x => x) hMS
          simpa [S'] using h.symm
        have hsubIco : S ⊆ Finset.Ico 1 (M + 1) := by
          intro x hx
          rw [Finset.mem_Ico]
          refine ⟨hposS x hx, ?_⟩
          have := Finset.le_max' S x hx
          omega
        have hcardIco := Finset.card_le_card hsubIco
        have hIco : (Finset.Ico 1 (M + 1)).card = M := by
          simp
        have hMge : k ≤ M := by
          rw [hcard] at hcardIco
          omega
        have hk1 : k = (k - 1) + 1 := by omega
        have hsum2 : 2 * (∑ x ∈ S, x) = 2 * M + 2 * (∑ x ∈ S', x) := by
          rw [hsumS]; ring
        have hstep : 2 * M + 2 * (∑ x ∈ S', x) ≥ k * (k + 1) := by
          have h2M : 2 * M ≥ 2 * k := by omega
          have hprod : (k - 1) * ((k - 1) + 1) + 2 * k = k * (k + 1) := by
            have hk : k = (k - 1) + 1 := by omega
            nlinarith
          omega
        rw [hsum2]
        exact hstep

  exact main S.card S rfl hpos

/-- Any finite set of `k` distinct positive integers has sum at least
`k(k+1)/2`. -/
lemma sum_pos_finset_ge_tri (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) :
    ∑ x ∈ S, x ≥ S.card * (S.card + 1) / 2 := by
  have h2 := two_mul_sum_pos_ge S hpos
  have hev : Even (S.card * (S.card + 1)) := Nat.even_mul_succ_self _
  have htri : 2 * (S.card * (S.card + 1) / 2) = S.card * (S.card + 1) :=
    Nat.two_mul_div_two_of_even hev
  have h2' : 2 * (S.card * (S.card + 1) / 2) ≤ 2 * (∑ x ∈ S, x) := by omega
  exact Nat.le_of_mul_le_mul_left h2' (by norm_num)

/-- A finite set of distinct positive integers containing `a` has sum at
least `a + q(q-1)/2`, where `q` is its cardinality. -/
lemma sum_heights_ge_tri {H : Finset ℕ} {a : ℕ} (ha : a ∈ H)
    (hpos : ∀ h ∈ H, 0 < h) :
    ∑ h ∈ H, h ≥ a + H.card * (H.card - 1) / 2 := by
  classical
  have hcard : H.card = (H.erase a).card + 1 := by
    have hcpos : 0 < H.card := Finset.card_pos.mpr ⟨a, ha⟩
    rw [Finset.card_erase_of_mem ha]
    omega
  have hsum : ∑ h ∈ H, h = a + ∑ h ∈ H.erase a, h := by
    have h := Finset.add_sum_erase H (fun x => x) ha
    simpa using h.symm
  have hpos' : ∀ h ∈ H.erase a, 0 < h := by
    intro h hh
    exact hpos h (Finset.mem_of_mem_erase hh)
  have htri := sum_pos_finset_ge_tri (H.erase a) hpos'
  have htri' : (H.erase a).card * ((H.erase a).card + 1) / 2 =
      H.card * (H.card - 1) / 2 := by
    have hcpos : 0 < H.card := Finset.card_pos.mpr ⟨a, ha⟩
    have he : (H.erase a).card + 1 = H.card := hcard.symm
    have hm1 : H.card - 1 = (H.erase a).card := by omega
    rw [hm1, ← he, Nat.mul_comm]
  rw [hsum]
  omega

/-- The partition of a 2D downset into its columns. -/
lemma card_eq_sum_colH {Y : Finset (ℕ × ℕ)} :
    Y.card = ∑ j ∈ cols Y, colH Y j := by
  classical
  have hmaps : (Y : Set (ℕ × ℕ)).MapsTo Prod.fst (cols Y : Set ℕ) := by
    intro p hp
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, Finset.mem_coe.mp hp, rfl⟩)
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Y) (t := cols Y) hmaps
  simpa [colH] using h

/-- Lower bound `|Y| ≥ a + q(q-1)/2`. -/
lemma card_ge_a_add_tri {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y) :
    Y.card ≥ colH Y 0 + q2 Y * (q2 Y - 1) / 2 := by
  classical
  let H : Finset ℕ := (cols Y).image (colH Y)
  have hHcard : H.card = q2 Y := rfl
  have h0cols : 0 ∈ cols Y := by
    rw [cols, Finset.mem_image]
    exact ⟨(0, 0), hY.1, rfl⟩
  have haH : colH Y 0 ∈ H := Finset.mem_image.mpr ⟨0, h0cols, rfl⟩
  have hposH : ∀ h ∈ H, 0 < h := by
    intro h hh
    rw [Finset.mem_image] at hh
    obtain ⟨j, hj, rfl⟩ := hh
    exact colH_pos_of_mem_cols hj
  have hsumH := sum_heights_ge_tri haH hposH
  -- choose a representative column for every distinct height
  have hspec : ∀ h ∈ H, ∃ j ∈ cols Y, colH Y j = h := by
    intro h hh
    rw [Finset.mem_image] at hh
    obtain ⟨j, hj, rfl⟩ := hh
    exact ⟨j, hj, rfl⟩
  let f : ℕ → ℕ := fun h => if hh : h ∈ H then Classical.choose (hspec h hh) else 0
  have hf_mem : ∀ h ∈ H, f h ∈ cols Y := by
    intro h hh
    simp only [f, dif_pos hh]
    exact (Classical.choose_spec (hspec h hh)).1
  have hf_val : ∀ h ∈ H, colH Y (f h) = h := by
    intro h hh
    simp only [f, dif_pos hh]
    exact (Classical.choose_spec (hspec h hh)).2
  have hf_inj : Set.InjOn f (H : Set ℕ) := by
    intro h1 h1H h2 h2H heq
    have h1' : h1 ∈ H := Finset.mem_coe.mp h1H
    have h2' : h2 ∈ H := Finset.mem_coe.mp h2H
    calc h1 = colH Y (f h1) := (hf_val h1 h1').symm
      _ = colH Y (f h2) := by rw [heq]
      _ = h2 := hf_val h2 h2'
  let R : Finset ℕ := H.image f
  have hRcard : R.card = H.card := Finset.card_image_of_injOn hf_inj
  have hRsub : R ⊆ cols Y := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨h, hh, rfl⟩ := hj
    exact hf_mem h hh
  have hsumR : ∑ j ∈ R, colH Y j = ∑ h ∈ H, h := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro h hh
      exact hf_val h hh
    · intro x hx y hy hxy
      exact hf_inj hx hy hxy
  have hle : ∑ j ∈ R, colH Y j ≤ ∑ j ∈ cols Y, colH Y j :=
    Finset.sum_le_sum_of_subset_of_nonneg hRsub (by intro x hx hxnot; exact Nat.zero_le _)
  have hYcard := card_eq_sum_colH (Y := Y)
  rw [hYcard]
  have hsumH' : ∑ h ∈ H, h ≥ colH Y 0 + H.card * (H.card - 1) / 2 := hsumH
  rw [hHcard] at hsumH'
  rw [← hsumR] at hsumH'
  omega

/-- Lower bound `|Y| ≥ 2a + q(q-1)/2` when the top column height repeats
(`eps2 Y = 0`). -/
lemma card_ge_two_a_add_tri {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y)
    (heps : eps2 Y = 0) :
    Y.card ≥ 2 * colH Y 0 + q2 Y * (q2 Y - 1) / 2 := by
  classical
  let H : Finset ℕ := (cols Y).image (colH Y)
  have hHcard : H.card = q2 Y := rfl
  have h0cols : 0 ∈ cols Y := by
    rw [cols, Finset.mem_image]
    exact ⟨(0, 0), hY.1, rfl⟩
  have haH : colH Y 0 ∈ H := Finset.mem_image.mpr ⟨0, h0cols, rfl⟩
  have hposH : ∀ h ∈ H, 0 < h := by
    intro h hh
    rw [Finset.mem_image] at hh
    obtain ⟨j, hj, rfl⟩ := hh
    exact colH_pos_of_mem_cols hj
  have hsumH := sum_heights_ge_tri haH hposH
  have heq01 : colH Y 1 = colH Y 0 := by
    have hle := colH_anti hY (Nat.zero_le 1)
    by_cases hgt : colH Y 0 > colH Y 1
    · simp [eps2, hgt] at heps
    · omega
  have h1pos : 0 < colH Y 1 := by
    rw [heq01]
    exact colH_pos_of_mem_cols h0cols
  have h1cols : 1 ∈ cols Y := (colH_pos_iff_mem_cols).mp h1pos
  -- choose representatives, with height `colH Y 0` represented by column 0
  have hspec : ∀ h ∈ H, ∃ j ∈ cols Y, colH Y j = h := by
    intro h hh
    rw [Finset.mem_image] at hh
    obtain ⟨j, hj, rfl⟩ := hh
    exact ⟨j, hj, rfl⟩
  let f : ℕ → ℕ := fun h =>
    if h = colH Y 0 then 0
    else if hh : h ∈ H then Classical.choose (hspec h hh) else 0
  have hf_mem : ∀ h ∈ H, f h ∈ cols Y := by
    intro h hh
    by_cases hha : h = colH Y 0
    · simp only [f, if_pos hha]
      exact h0cols
    · simp only [f, if_neg hha, dif_pos hh]
      exact (Classical.choose_spec (hspec h hh)).1
  have hf_val : ∀ h ∈ H, colH Y (f h) = h := by
    intro h hh
    by_cases hha : h = colH Y 0
    · simp only [f, if_pos hha]
      exact hha.symm
    · simp only [f, if_neg hha, dif_pos hh]
      exact (Classical.choose_spec (hspec h hh)).2
  have hf_inj : Set.InjOn f (H : Set ℕ) := by
    intro h1 h1H h2 h2H heq
    have h1' : h1 ∈ H := Finset.mem_coe.mp h1H
    have h2' : h2 ∈ H := Finset.mem_coe.mp h2H
    calc h1 = colH Y (f h1) := (hf_val h1 h1').symm
      _ = colH Y (f h2) := by rw [heq]
      _ = h2 := hf_val h2 h2'
  let R : Finset ℕ := H.image f
  have hRsub : R ⊆ cols Y := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨h, hh, rfl⟩ := hj
    exact hf_mem h hh
  have hsumR : ∑ j ∈ R, colH Y j = ∑ h ∈ H, h := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro h hh
      exact hf_val h hh
    · intro x hx y hy hxy
      exact hf_inj hx hy hxy
  have h1notR : 1 ∉ R := by
    intro h1R
    rw [Finset.mem_image] at h1R
    obtain ⟨h, hh, hfh⟩ := h1R
    have hval := hf_val h hh
    rw [hfh] at hval
    have hha : h = colH Y 0 := by
      rw [← hval, heq01]
    have hfzero : f h = 0 := by
      simp only [f, if_pos hha]
    rw [hfh] at hfzero
    norm_num at hfzero
  let R' : Finset ℕ := insert 1 R
  have hR'card : R'.card = R.card + 1 := by
    rw [Finset.card_insert_of_notMem h1notR]
  have hR'cardH : R'.card = H.card + 1 := by
    rw [hR'card, Finset.card_image_of_injOn hf_inj]
  have hR'sub : R' ⊆ cols Y := by
    intro j hj
    rw [Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · exact h1cols
    · exact hRsub hj
  have hsumR' : ∑ j ∈ R', colH Y j = colH Y 1 + ∑ h ∈ H, h := by
    rw [Finset.sum_insert h1notR, hsumR]
  have hle : ∑ j ∈ R', colH Y j ≤ ∑ j ∈ cols Y, colH Y j :=
    Finset.sum_le_sum_of_subset_of_nonneg hR'sub (by intro x hx hxnot; exact Nat.zero_le _)
  have hYcard := card_eq_sum_colH (Y := Y)
  rw [hYcard]
  have hsumH' : ∑ h ∈ H, h ≥ colH Y 0 + H.card * (H.card - 1) / 2 := hsumH
  rw [hHcard] at hsumH'
  rw [hsumR', heq01] at hle
  omega

lemma q2_le_colH_zero {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y) :
    q2 Y ≤ colH Y 0 := by
  classical
  let H : Finset ℕ := (cols Y).image (colH Y)
  have hsub : H ⊆ Finset.Ico 1 (colH Y 0 + 1) := by
    intro h hh
    rw [Finset.mem_image] at hh
    obtain ⟨j, hj, rfl⟩ := hh
    rw [Finset.mem_Ico]
    refine ⟨colH_pos_of_mem_cols hj, ?_⟩
    have hle := colH_anti hY (Nat.zero_le j)
    omega
  have hcard := Finset.card_le_card hsub
  have hIco : (Finset.Ico 1 (colH Y 0 + 1)).card = colH Y 0 := by
    simp
  change H.card ≤ colH Y 0
  omega

lemma eps2_eq_one_iff_zero_mem_strictDrops {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y) :
    eps2 Y = 1 ↔ 0 ∈ strictDrops Y := by
  have h0cols : 0 ∈ cols Y := by
    rw [cols, Finset.mem_image]
    exact ⟨(0, 0), hY.1, rfl⟩
  simp only [eps2]
  by_cases h : colH Y 0 > colH Y 1
  · simp [h, mem_strictDrops, h0cols]
  · have hle : colH Y 1 ≤ colH Y 0 := colH_anti hY (Nat.zero_le 1)
    have hnot : ¬ colH Y 1 < colH Y 0 := by omega
    simp [h, mem_strictDrops, h0cols, hnot]

/-- Number of off-axis 2D corners equals `q - ε`. -/
lemma offcorner2_card {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y)
    (hne : Y ≠ {(0, 0)}) :
    ((corner2 Y).filter (fun p => 0 < p.1)).card = q2 Y - eps2 Y := by
  classical
  rw [corner2_eq_image_strictDrops hY hne]
  have hinj : Set.InjOn (fun j => (j, colH Y j - 1)) (strictDrops Y : Set ℕ) := by
    intro a ha b hb hab
    exact congrArg Prod.fst hab
  have himg :
      ((strictDrops Y).image (fun j => (j, colH Y j - 1))).filter (fun p => 0 < p.1)
      = ((strictDrops Y).filter (fun j => 0 < j)).image (fun j => (j, colH Y j - 1)) := by
    ext p
    constructor
    · intro hp
      rw [Finset.mem_filter, Finset.mem_image] at hp
      obtain ⟨⟨j, hj, rfl⟩, hpos⟩ := hp
      rw [Finset.mem_image]
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hpos⟩, rfl⟩
    · intro hp
      rw [Finset.mem_image] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨j, hj.1, rfl⟩, hj.2⟩
  rw [himg]
  have hinj2 : Set.InjOn (fun j => (j, colH Y j - 1))
      ((strictDrops Y).filter (fun j => 0 < j) : Set ℕ) := by
    intro a ha b hb hab
    exact congrArg Prod.fst hab
  rw [Finset.card_image_of_injOn hinj2]
  have hDcard : (strictDrops Y).card = q2 Y := by
    rw [← corner2_card_eq_q2 hY hne]
    rw [corner2_eq_image_strictDrops hY hne]
    exact (Finset.card_image_of_injOn hinj).symm
  have h0iff := eps2_eq_one_iff_zero_mem_strictDrops hY
  by_cases h0 : 0 ∈ strictDrops Y
  · have heps : eps2 Y = 1 := h0iff.mpr h0
    have hfilter : (strictDrops Y).filter (fun j => 0 < j) = (strictDrops Y).erase 0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hj, hjpos⟩
        exact ⟨by omega, hj⟩
      · rintro ⟨hjne, hj⟩
        exact ⟨hj, by omega⟩
    rw [hfilter, Finset.card_erase_of_mem h0, hDcard, heps]
  · have heps : eps2 Y = 0 := by
      by_contra h1
      have h01 : eps2 Y = 0 ∨ eps2 Y = 1 := by
        unfold eps2
        split_ifs <;> simp
      have : eps2 Y = 1 := by omega
      exact h0 (h0iff.mp this)
    have hfilter : (strictDrops Y).filter (fun j => 0 < j) = strictDrops Y := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact h.1
      · intro hj
        refine ⟨hj, ?_⟩
        by_contra hpos
        have hj0 : j = 0 := by omega
        exact h0 (hj0 ▸ hj)
    rw [hfilter, hDcard, heps]
    omega

/-- When `ε = 1`, the top of the axis column is a 2D corner. -/
lemma axis_top_mem_corner2 {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y)
    (hne : Y ≠ {(0, 0)}) (heps : eps2 Y = 1) :
    (0, colH Y 0 - 1) ∈ corner2 Y := by
  classical
  have h0 : 0 ∈ strictDrops Y := (eps2_eq_one_iff_zero_mem_strictDrops hY).mp heps
  rw [corner2_eq_image_strictDrops hY hne]
  rw [Finset.mem_image]
  exact ⟨0, h0, rfl⟩

/-- When `ε = 0`, column `1` is nonempty and has height `a_0`. -/
lemma colH_one_eq_zero_eps {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y)
    (heps : eps2 Y = 0) :
    colH Y 1 = colH Y 0 := by
  have hle := colH_anti hY (Nat.zero_le 1)
  simp only [eps2] at heps
  by_cases hgt : colH Y 0 > colH Y 1
  · simp [hgt] at heps
  · omega

/-! ## Two-page 3D slices -/

/-- The page `x = 0` slice `A = {(y,z) : (0,y,z) ∈ X}`. -/
def sliceA (X : Finset P3) : Finset (ℕ × ℕ) :=
  (X.filter (fun u => u.x = 0)).image (fun u => (u.y, u.z))

/-- The page `y = 0` slice `B = {(x,z) : (x,0,z) ∈ X}`. -/
def sliceB (X : Finset P3) : Finset (ℕ × ℕ) :=
  (X.filter (fun u => u.y = 0)).image (fun u => (u.x, u.z))

/-- The common `z`-axis points of `X`. -/
def axisFilt (X : Finset P3) : Finset P3 :=
  X.filter (fun u => u.x = 0 ∧ u.y = 0)

lemma mem_sliceA {X : Finset P3} {j k : ℕ} :
    (j, k) ∈ sliceA X ↔ (⟨0, j, k⟩ : P3) ∈ X := by
  classical
  constructor
  · intro h
    rw [sliceA, Finset.mem_image] at h
    obtain ⟨u, hu, hEq⟩ := h
    rw [Finset.mem_filter] at hu
    have h1 := (Prod.ext_iff.mp hEq).1
    have h2 := (Prod.ext_iff.mp hEq).2
    have huEq : u = (⟨0, j, k⟩ : P3) := by
      apply P3.ext'
      · simp [hu.2]
      · simpa using h1
      · simpa using h2
    have hmem : (⟨0, j, k⟩ : P3) ∈ X := by
      have h := hu.1
      rwa [huEq] at h
    exact hmem
  · intro h
    rw [sliceA, Finset.mem_image]
    exact ⟨⟨0, j, k⟩, Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

lemma mem_sliceB {X : Finset P3} {i k : ℕ} :
    (i, k) ∈ sliceB X ↔ (⟨i, 0, k⟩ : P3) ∈ X := by
  classical
  constructor
  · intro h
    rw [sliceB, Finset.mem_image] at h
    obtain ⟨u, hu, hEq⟩ := h
    rw [Finset.mem_filter] at hu
    have h1 := (Prod.ext_iff.mp hEq).1
    have h2 := (Prod.ext_iff.mp hEq).2
    have huEq : u = (⟨i, 0, k⟩ : P3) := by
      apply P3.ext'
      · simpa using h1
      · simp [hu.2]
      · simpa using h2
    have hmem : (⟨i, 0, k⟩ : P3) ∈ X := by
      have h := hu.1
      rwa [huEq] at h
    exact hmem
  · intro h
    rw [sliceB, Finset.mem_image]
    exact ⟨⟨i, 0, k⟩, Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

lemma isDown2_sliceA {X : Finset P3} (hX : IsDivset X) : C2IsDown2 (sliceA X) := by
  constructor
  · rw [mem_sliceA]; simpa [pzero] using hX.1
  · intro p hp q hq1 hq2
    rw [mem_sliceA] at hp ⊢
    have hp' : (⟨0, p.1, p.2⟩ : P3) ∈ X := hp
    have hle : ple (⟨0, q.1, q.2⟩ : P3) (⟨0, p.1, p.2⟩ : P3) := by
      simp only [ple]; exact ⟨le_refl _, hq1, hq2⟩
    exact hX.2 _ hp' _ hle

lemma isDown2_sliceB {X : Finset P3} (hX : IsDivset X) : C2IsDown2 (sliceB X) := by
  constructor
  · rw [mem_sliceB]; simpa [pzero] using hX.1
  · intro p hp q hq1 hq2
    rw [mem_sliceB] at hp ⊢
    have hp' : (⟨p.1, 0, p.2⟩ : P3) ∈ X := hp
    have hle : ple (⟨q.1, 0, q.2⟩ : P3) (⟨p.1, 0, p.2⟩ : P3) := by
      simp only [ple]; exact ⟨hq1, le_refl _, hq2⟩
    exact hX.2 _ hp' _ hle

lemma card_sliceA_filter (X : Finset P3) :
    (sliceA X).card = (X.filter (fun u => u.x = 0)).card := by
  classical
  rw [sliceA]
  apply Finset.card_image_of_injOn
  intro u hu v hv hEq
  rw [Finset.mem_coe, Finset.mem_filter] at hu hv
  have h1 := (Prod.ext_iff.mp hEq).1
  have h2 := (Prod.ext_iff.mp hEq).2
  apply P3.ext'
  · simp [hu.2, hv.2]
  · simpa using h1
  · simpa using h2

lemma card_sliceB_filter (X : Finset P3) :
    (sliceB X).card = (X.filter (fun u => u.y = 0)).card := by
  classical
  rw [sliceB]
  apply Finset.card_image_of_injOn
  intro u hu v hv hEq
  rw [Finset.mem_coe, Finset.mem_filter] at hu hv
  have h1 := (Prod.ext_iff.mp hEq).1
  have h2 := (Prod.ext_iff.mp hEq).2
  apply P3.ext'
  · simpa using h1
  · simp [hu.2, hv.2]
  · simpa using h2

lemma fiber_sliceA_zero (X : Finset P3) :
    (sliceA X).filter (fun p => p.1 = 0) =
      (axisFilt X).image (fun u => ((0 : ℕ), u.z)) := by
  classical
  ext p
  constructor
  · intro hp
    rw [Finset.mem_filter] at hp
    have hmem : p ∈ sliceA X := hp.1
    have hp1 : p.1 = 0 := hp.2
    rw [mem_sliceA] at hmem
    rw [hp1] at hmem
    have hpEq : p = (0, p.2) := Prod.ext hp1 rfl
    rw [hpEq]
    rw [Finset.mem_image]
    refine ⟨⟨0, 0, p.2⟩, ?_, rfl⟩
    rw [axisFilt, Finset.mem_filter]
    exact ⟨hmem, by simp, by simp⟩
  · intro hp
    rw [Finset.mem_image] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    rw [axisFilt, Finset.mem_filter] at hu
    rw [Finset.mem_filter]
    refine ⟨?_, rfl⟩
    rw [mem_sliceA]
    have huEq : u = (⟨0, 0, u.z⟩ : P3) := by
      apply P3.ext' <;> simp [hu.2.1, hu.2.2]
    rw [← huEq]
    exact hu.1

lemma fiber_sliceB_zero (X : Finset P3) :
    (sliceB X).filter (fun p => p.1 = 0) =
      (axisFilt X).image (fun u => ((0 : ℕ), u.z)) := by
  classical
  ext p
  constructor
  · intro hp
    rw [Finset.mem_filter] at hp
    have hmem : p ∈ sliceB X := hp.1
    have hp1 : p.1 = 0 := hp.2
    rw [mem_sliceB] at hmem
    rw [hp1] at hmem
    have hpEq : p = (0, p.2) := Prod.ext hp1 rfl
    rw [hpEq]
    rw [Finset.mem_image]
    refine ⟨⟨0, 0, p.2⟩, ?_, rfl⟩
    rw [axisFilt, Finset.mem_filter]
    exact ⟨hmem, by simp, by simp⟩
  · intro hp
    rw [Finset.mem_image] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    rw [axisFilt, Finset.mem_filter] at hu
    rw [Finset.mem_filter]
    refine ⟨?_, rfl⟩
    rw [mem_sliceB]
    have huEq : u = (⟨0, 0, u.z⟩ : P3) := by
      apply P3.ext' <;> simp [hu.2.1, hu.2.2]
    rw [← huEq]
    exact hu.1

lemma colH_sliceA_zero (X : Finset P3) :
    colH (sliceA X) 0 = (axisFilt X).card := by
  classical
  unfold colH
  rw [fiber_sliceA_zero]
  rw [Finset.card_image_of_injOn]
  intro u hu v hv hEq
  rw [Finset.mem_coe, axisFilt, Finset.mem_filter] at hu hv
  have hz := (Prod.ext_iff.mp hEq).2
  apply P3.ext'
  · simp [hu.2.1, hv.2.1]
  · simp [hu.2.2, hv.2.2]
  · simpa using hz

lemma colH_sliceB_zero (X : Finset P3) :
    colH (sliceB X) 0 = (axisFilt X).card := by
  classical
  unfold colH
  rw [fiber_sliceB_zero]
  rw [Finset.card_image_of_injOn]
  intro u hu v hv hEq
  rw [Finset.mem_coe, axisFilt, Finset.mem_filter] at hu hv
  have hz := (Prod.ext_iff.mp hEq).2
  apply P3.ext'
  · simp [hu.2.1, hv.2.1]
  · simp [hu.2.2, hv.2.2]
  · simpa using hz

lemma colH_sliceA_zero_eq_B (X : Finset P3) :
    colH (sliceA X) 0 = colH (sliceB X) 0 := by
  rw [colH_sliceA_zero, colH_sliceB_zero]

/-- For a two-page-supported `X` (contained in `{x=0} ∪ {y=0}`):
`|X| = |A| + |B| - a`, written additively. -/
lemma card_add_of_twoPage (X : Finset P3) (hsupp : ∀ u ∈ X, u.x = 0 ∨ u.y = 0) :
    (sliceA X).card + (sliceB X).card = X.card + colH (sliceA X) 0 := by
  classical
  let XA : Finset P3 := X.filter (fun u => u.x = 0)
  let XB : Finset P3 := X.filter (fun u => u.y = 0)
  have hcover : XA ∪ XB = X := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro hu
      rcases hsupp u hu with hx | hy
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hy⟩)
  have hinter : XA ∩ XB = axisFilt X := by
    ext u
    simp [XA, XB, axisFilt, Finset.mem_inter, and_assoc, and_left_comm, and_comm]
  have hcardunion := Finset.card_union_add_card_inter XA XB
  have hA : (sliceA X).card = XA.card := card_sliceA_filter X
  have hB : (sliceB X).card = XB.card := card_sliceB_filter X
  have ha : colH (sliceA X) 0 = (axisFilt X).card := colH_sliceA_zero X
  rw [hcover, hinter] at hcardunion
  omega

/-- From `n1 X = 3` and divisor closure, the three degree-one points are all
in `X`. -/
lemma contains_three_degree_one {X : Finset P3} (hX : IsDivset X) (hn1 : n1 X = 3) :
    (⟨1, 0, 0⟩ : P3) ∈ X ∧ (⟨0, 1, 0⟩ : P3) ∈ X ∧ (⟨0, 0, 1⟩ : P3) ∈ X := by
  classical
  let e1 : P3 := ⟨1, 0, 0⟩
  let e2 : P3 := ⟨0, 1, 0⟩
  let e3 : P3 := ⟨0, 0, 1⟩
  have hsub : X.filter (fun u => u.x + u.y + u.z = 1) ⊆ ({e1, e2, e3} : Finset P3) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨huX, hdeg⟩ := hu
    have hcases : (u.x = 1 ∧ u.y = 0 ∧ u.z = 0) ∨
        (u.x = 0 ∧ u.y = 1 ∧ u.z = 0) ∨
        (u.x = 0 ∧ u.y = 0 ∧ u.z = 1) := by omega
    rcases hcases with h | h | h
    · have : u = e1 := by apply P3.ext' <;> simp [e1, h.1, h.2.1, h.2.2]
      rw [this]; simp
    · have : u = e2 := by apply P3.ext' <;> simp [e2, h.1, h.2.1, h.2.2]
      rw [this]; simp
    · have : u = e3 := by apply P3.ext' <;> simp [e3, h.1, h.2.1, h.2.2]
      rw [this]; simp
  have hcard_sub := Finset.card_le_card hsub
  have hcard_set : ({e1, e2, e3} : Finset P3).card = 3 := by
    simp [e1, e2, e3]
  have hcomp : X.filter (fun u => u.x + u.y + u.z = 1) = {e1, e2, e3} := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard_set]
    have h := hn1
    unfold n1 at h
    exact le_of_eq h.symm
  have he1 : e1 ∈ X.filter (fun u => u.x + u.y + u.z = 1) := by
    rw [hcomp]; simp
  have he2 : e2 ∈ X.filter (fun u => u.x + u.y + u.z = 1) := by
    rw [hcomp]; simp
  have he3 : e3 ∈ X.filter (fun u => u.x + u.y + u.z = 1) := by
    rw [hcomp]; simp
  exact ⟨(Finset.mem_filter.mp he1).1, (Finset.mem_filter.mp he2).1, (Finset.mem_filter.mp he3).1⟩

lemma mem_axis_pt_iff {X : Finset P3} (hX : IsDivset X) {k : ℕ} :
    (⟨0, 0, k⟩ : P3) ∈ X ↔ k < colH (sliceA X) 0 := by
  classical
  have hA : C2IsDown2 (sliceA X) := isDown2_sliceA hX
  constructor
  · intro h
    have hmem : (0, k) ∈ sliceA X := mem_sliceA.mpr h
    have hf : (0, k) ∈ (sliceA X).filter (fun p => p.1 = 0) :=
      Finset.mem_filter.mpr ⟨hmem, rfl⟩
    rw [fiber_eq_image_range hA 0] at hf
    rw [Finset.mem_image] at hf
    obtain ⟨t, ht, hEq⟩ := hf
    rw [Finset.mem_range] at ht
    have : t = k := (Prod.ext_iff.mp hEq).2
    omega
  · intro hk
    have hf : (0, k) ∈ (sliceA X).filter (fun p => p.1 = 0) := by
      rw [fiber_eq_image_range hA 0, Finset.mem_image]
      exact ⟨k, Finset.mem_range.mpr hk, rfl⟩
    exact mem_sliceA.mp (Finset.mem_filter.mp hf).1

lemma mem_axis_pt_iff_B {X : Finset P3} (hX : IsDivset X) {k : ℕ} :
    (⟨0, 0, k⟩ : P3) ∈ X ↔ k < colH (sliceB X) 0 := by
  rw [← colH_sliceA_zero_eq_B X]
  exact mem_axis_pt_iff hX

lemma colH_sliceA_zero_pos {X : Finset P3} (hX : IsDivset X) :
    0 < colH (sliceA X) 0 := by
  have h0 : (⟨0, 0, 0⟩ : P3) ∈ X := by simpa [pzero] using hX.1
  exact (mem_axis_pt_iff hX).mp h0

lemma axis_corner_z_eq {X : Finset P3} (hX : IsDivset X) {u : P3}
    (hu : u ∈ (corners X).filter (fun u => u.x = 0 ∧ u.y = 0)) :
    u = (⟨0, 0, colH (sliceA X) 0 - 1⟩ : P3) := by
  classical
  rw [Finset.mem_filter] at hu
  obtain ⟨hc, hx, hy⟩ := hu
  have hc' := mem_corners.mp hc
  obtain ⟨huX, hu0, hmax⟩ := hc'
  have huEq : u = (⟨0, 0, u.z⟩ : P3) := by
    apply P3.ext' <;> simp [hx, hy]
  have hlt : u.z < colH (sliceA X) 0 := by
    have := (mem_axis_pt_iff hX).mp (by rw [← huEq]; exact huX)
    simpa using this
  have hpos := colH_sliceA_zero_pos hX
  have hzval : u.z = colH (sliceA X) 0 - 1 := by
    by_contra hne
    have hk : u.z + 1 < colH (sliceA X) 0 := by omega
    let v : P3 := ⟨0, 0, u.z + 1⟩
    have hvX : v ∈ X := (mem_axis_pt_iff hX).mpr hk
    have hle : ple u v := by
      rw [huEq]; simp [ple, v]
    have hne' : u ≠ v := by
      intro hEq
      have := congrArg P3.z hEq
      simp [v] at this
    exact hne' (hmax v hvX hle).symm
  rw [huEq, hzval]

lemma axis_corners_card_le_one (X : Finset P3) (hX : IsDivset X) :
    ((corners X).filter (fun u => u.x = 0 ∧ u.y = 0)).card ≤ 1 := by
  classical
  have hsub : (corners X).filter (fun u => u.x = 0 ∧ u.y = 0) ⊆
      {(⟨0, 0, colH (sliceA X) 0 - 1⟩ : P3)} := by
    intro u hu
    rw [Finset.mem_singleton]
    exact axis_corner_z_eq hX hu
  calc ((corners X).filter (fun u => u.x = 0 ∧ u.y = 0)).card
      ≤ ({(⟨0, 0, colH (sliceA X) 0 - 1⟩ : P3)} : Finset P3).card :=
        Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton _

lemma axis_corners_eq_empty_of_epsA_zero (X : Finset P3) (hX : IsDivset X)
    (heps : eps2 (sliceA X) = 0) :
    (corners X).filter (fun u => u.x = 0 ∧ u.y = 0) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have huEq := axis_corner_z_eq hX hu
  rw [Finset.mem_filter] at hu
  obtain ⟨hc, hx, hy⟩ := hu
  have hc' := mem_corners.mp hc
  obtain ⟨huX, hu0, hmax⟩ := hc'
  have hA : C2IsDown2 (sliceA X) := isDown2_sliceA hX
  have ha : colH (sliceA X) 1 = colH (sliceA X) 0 := colH_one_eq_zero_eps hA heps
  have hpos := colH_sliceA_zero_pos hX
  have h1pos : 0 < colH (sliceA X) 1 := by rw [ha]; exact hpos
  have htop : (1, colH (sliceA X) 1 - 1) ∈ sliceA X := mem_col_top hA h1pos
  have hpt : (⟨0, 1, colH (sliceA X) 1 - 1⟩ : P3) ∈ X := by
    apply mem_sliceA.mp
    exact htop
  have hptEq : (⟨0, 1, colH (sliceA X) 1 - 1⟩ : P3) = ⟨0, 1, colH (sliceA X) 0 - 1⟩ := by
    rw [ha]
  rw [hptEq] at hpt
  let v : P3 := ⟨0, 1, colH (sliceA X) 0 - 1⟩
  have huV : u = (⟨0, 0, colH (sliceA X) 0 - 1⟩ : P3) := huEq
  have hle : ple u v := by
    rw [huV]; simp [ple, v]
  have hne : u ≠ v := by
    rw [huV]; intro h
    have := congrArg P3.y h
    simp [v] at this
  exact hne (hmax v hpt hle).symm

lemma axis_corners_eq_empty_of_epsB_zero (X : Finset P3) (hX : IsDivset X)
    (heps : eps2 (sliceB X) = 0) :
    (corners X).filter (fun u => u.x = 0 ∧ u.y = 0) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have huEq := axis_corner_z_eq hX hu
  rw [Finset.mem_filter] at hu
  obtain ⟨hc, hx, hy⟩ := hu
  have hc' := mem_corners.mp hc
  obtain ⟨huX, hu0, hmax⟩ := hc'
  have hB : C2IsDown2 (sliceB X) := isDown2_sliceB hX
  have hba : colH (sliceB X) 0 = colH (sliceA X) 0 := (colH_sliceA_zero_eq_B X).symm
  have ha : colH (sliceB X) 1 = colH (sliceB X) 0 := colH_one_eq_zero_eps hB heps
  have hpos0 := colH_sliceA_zero_pos hX
  have hpos : 0 < colH (sliceB X) 1 := by rw [ha, hba]; exact hpos0
  have htop : (1, colH (sliceB X) 1 - 1) ∈ sliceB X := mem_col_top hB hpos
  have hpt : (⟨1, 0, colH (sliceB X) 1 - 1⟩ : P3) ∈ X := by
    apply mem_sliceB.mp
    exact htop
  have hptEq : (⟨1, 0, colH (sliceB X) 1 - 1⟩ : P3) =
      ⟨1, 0, colH (sliceA X) 0 - 1⟩ := by
    rw [ha, hba]
  rw [hptEq] at hpt
  let v : P3 := ⟨1, 0, colH (sliceA X) 0 - 1⟩
  have huV : u = (⟨0, 0, colH (sliceA X) 0 - 1⟩ : P3) := huEq
  have hle : ple u v := by
    rw [huV]; simp [ple, v]
  have hne : u ≠ v := by
    rw [huV]; intro h
    have := congrArg P3.x h
    simp [v] at this
  exact hne (hmax v hpt hle).symm

/-- Off-axis corners on page `x=0` inject into off-axis 2D corners of `A`. -/
lemma corners_pageA_card_le_offcorner (X : Finset P3) :
    ((corners X).filter (fun u => u.x = 0 ∧ 0 < u.y)).card ≤
      ((corner2 (sliceA X)).filter (fun p => 0 < p.1)).card := by
  classical
  let CA := (corners X).filter (fun u => u.x = 0 ∧ 0 < u.y)
  let OA := (corner2 (sliceA X)).filter (fun p => 0 < p.1)
  let f : P3 → ℕ × ℕ := fun u => (u.y, u.z)
  have himg : CA.image f ⊆ OA := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    rw [Finset.mem_filter] at hu
    obtain ⟨hc, hx, hypos⟩ := hu
    have hc' := mem_corners.mp hc
    obtain ⟨huX, hu0, hmax⟩ := hc'
    have huEq : u = (⟨0, u.y, u.z⟩ : P3) := by
      apply P3.ext' <;> simp [hx]
    have hmemA : (u.y, u.z) ∈ sliceA X := by
      rw [mem_sliceA, ← huEq]
      exact huX
    have hne0 : (u.y, u.z) ≠ ((0 : ℕ), 0) := by
      intro h
      have := (Prod.ext_iff.mp h).1
      omega
    have hmax2 : ∀ q ∈ sliceA X, C2Ple2 (u.y, u.z) q → q = (u.y, u.z) := by
      intro q hq hle
      have hqPt : (⟨0, q.1, q.2⟩ : P3) ∈ X := mem_sliceA.mp hq
      have hle3 : ple u (⟨0, q.1, q.2⟩ : P3) := by
        rw [huEq]
        simp only [ple, P3.x, P3.y, P3.z]
        exact ⟨le_refl _, hle.1, hle.2⟩
      have hEq := hmax (⟨0, q.1, q.2⟩ : P3) hqPt hle3
      have h1 := congrArg P3.y hEq
      have h2 := congrArg P3.z hEq
      simp at h1 h2
      exact Prod.ext h1 h2
    rw [Finset.mem_filter, mem_corner2]
    exact ⟨⟨hmemA, hne0, hmax2⟩, hypos⟩
  have hinj : Set.InjOn f (CA : Set P3) := by
    intro u hu v hv hEq
    have hu' := Finset.mem_coe.mp hu
    have hv' := Finset.mem_coe.mp hv
    simp only [CA, Finset.mem_filter] at hu' hv'
    have h1 := (Prod.ext_iff.mp hEq).1
    have h2 := (Prod.ext_iff.mp hEq).2
    apply P3.ext'
    · simp [hu'.2.1, hv'.2.1]
    · simpa using h1
    · simpa using h2
  calc CA.card = (CA.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ OA.card := Finset.card_le_card himg

/-- Off-axis corners on page `y=0` inject into off-axis 2D corners of `B`. -/
lemma corners_pageB_card_le_offcorner (X : Finset P3) :
    ((corners X).filter (fun u => u.y = 0 ∧ 0 < u.x)).card ≤
      ((corner2 (sliceB X)).filter (fun p => 0 < p.1)).card := by
  classical
  let CB := (corners X).filter (fun u => u.y = 0 ∧ 0 < u.x)
  let OB := (corner2 (sliceB X)).filter (fun p => 0 < p.1)
  let f : P3 → ℕ × ℕ := fun u => (u.x, u.z)
  have himg : CB.image f ⊆ OB := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    rw [Finset.mem_filter] at hu
    obtain ⟨hc, hy, hxpos⟩ := hu
    have hc' := mem_corners.mp hc
    obtain ⟨huX, hu0, hmax⟩ := hc'
    have huEq : u = (⟨u.x, 0, u.z⟩ : P3) := by
      apply P3.ext' <;> simp [hy]
    have hmemB : (u.x, u.z) ∈ sliceB X := by
      rw [mem_sliceB, ← huEq]
      exact huX
    have hne0 : (u.x, u.z) ≠ ((0 : ℕ), 0) := by
      intro h
      have := (Prod.ext_iff.mp h).1
      omega
    have hmax2 : ∀ q ∈ sliceB X, C2Ple2 (u.x, u.z) q → q = (u.x, u.z) := by
      intro q hq hle
      have hqPt : (⟨q.1, 0, q.2⟩ : P3) ∈ X := mem_sliceB.mp hq
      have hle3 : ple u (⟨q.1, 0, q.2⟩ : P3) := by
        rw [huEq]
        simp only [ple, P3.x, P3.y, P3.z]
        exact ⟨hle.1, le_refl _, hle.2⟩
      have hEq := hmax (⟨q.1, 0, q.2⟩ : P3) hqPt hle3
      have h1 := congrArg P3.x hEq
      have h2 := congrArg P3.z hEq
      simp at h1 h2
      exact Prod.ext h1 h2
    rw [Finset.mem_filter, mem_corner2]
    exact ⟨⟨hmemB, hne0, hmax2⟩, hxpos⟩
  have hinj : Set.InjOn f (CB : Set P3) := by
    intro u hu v hv hEq
    have hu' := Finset.mem_coe.mp hu
    have hv' := Finset.mem_coe.mp hv
    simp only [CB, Finset.mem_filter] at hu' hv'
    have h1 := (Prod.ext_iff.mp hEq).1
    have h2 := (Prod.ext_iff.mp hEq).2
    apply P3.ext'
    · simpa using h1
    · simp [hu'.2.1, hv'.2.1]
    · simpa using h2
  calc CB.card = (CB.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ OB.card := Finset.card_le_card himg

lemma strictDrops_card_eq_q2 {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y)
    (hne : Y ≠ {(0, 0)}) :
    (strictDrops Y).card = q2 Y := by
  classical
  have hinj : Set.InjOn (fun j => (j, colH Y j - 1)) (strictDrops Y : Set ℕ) := by
    intro a ha b hb hab
    exact congrArg Prod.fst hab
  have h1 : (corner2 Y).card = (strictDrops Y).card := by
    rw [corner2_eq_image_strictDrops hY hne]
    exact Finset.card_image_of_injOn hinj
  rw [← h1, corner2_card_eq_q2 hY hne]

lemma one_le_q2_of_eps2_eq_one {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y)
    (hne : Y ≠ {(0, 0)}) (heps : eps2 Y = 1) : 1 ≤ q2 Y := by
  have h0 : 0 ∈ strictDrops Y := (eps2_eq_one_iff_zero_mem_strictDrops hY).mp heps
  have hpos : 0 < (strictDrops Y).card := Finset.card_pos.mpr ⟨0, h0⟩
  rw [strictDrops_card_eq_q2 hY hne] at hpos
  omega

/-- The 3D corner dichotomy for a two-page-supported divset: the corner count
is at most `q + r`, and if it reaches `q + r`, both pages must have repeated
top column height (`ε_A = ε_B = 0`). -/
lemma twoPage_corner_dichotomy (X : Finset P3) (hX : IsDivset X)
    (hsupp : ∀ u ∈ X, u.x = 0 ∨ u.y = 0)
    (hAne : sliceA X ≠ {(0, 0)}) (hBne : sliceB X ≠ {(0, 0)}) :
    (corners X).card ≤ q2 (sliceA X) + q2 (sliceB X) ∧
    (¬ (eps2 (sliceA X) = 0 ∧ eps2 (sliceB X) = 0) →
      (corners X).card + 1 ≤ q2 (sliceA X) + q2 (sliceB X)) := by
  classical
  let A := sliceA X
  let B := sliceB X
  have hA : C2IsDown2 A := isDown2_sliceA hX
  have hB : C2IsDown2 B := isDown2_sliceB hX
  let CA := (corners X).filter (fun u => u.x = 0 ∧ 0 < u.y)
  let CB := (corners X).filter (fun u => u.y = 0 ∧ 0 < u.x)
  let CX := (corners X).filter (fun u => u.x = 0 ∧ u.y = 0)
  have hcover : CA ∪ CB ∪ CX = corners X := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hAB | hCX
      · rcases Finset.mem_union.mp hAB with hCA | hCB
        · exact (Finset.mem_filter.mp hCA).1
        · exact (Finset.mem_filter.mp hCB).1
      · exact (Finset.mem_filter.mp hCX).1
    · intro hu
      have huX : u ∈ X := (mem_corners.mp hu).1
      rcases hsupp u huX with hx | hy
      · by_cases hy0 : u.y = 0
        · apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨hu, hx, hy0⟩
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨hu, hx, by omega⟩
      · by_cases hx0 : u.x = 0
        · apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨hu, hx0, hy⟩
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨hu, hy, by omega⟩
  have hdisjAB : Disjoint CA CB := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [CA, CB, Finset.mem_filter] at h1 h2
    omega
  have hdisjC : Disjoint (CA ∪ CB) CX := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases Finset.mem_union.mp h1 with hCA | hCB
    · simp only [CA, Finset.mem_filter] at hCA
      simp only [CX, Finset.mem_filter] at h2
      omega
    · simp only [CB, Finset.mem_filter] at hCB
      simp only [CX, Finset.mem_filter] at h2
      omega
  have hcardC : (corners X).card = CA.card + CB.card + CX.card := by
    rw [← hcover, Finset.card_union_of_disjoint hdisjC, Finset.card_union_of_disjoint hdisjAB]
  have hCAle : CA.card ≤ q2 A - eps2 A := by
    have h1 : CA.card ≤ ((corner2 A).filter (fun p => 0 < p.1)).card :=
      corners_pageA_card_le_offcorner X
    rwa [offcorner2_card hA hAne] at h1
  have hCBle : CB.card ≤ q2 B - eps2 B := by
    have h1 : CB.card ≤ ((corner2 B).filter (fun p => 0 < p.1)).card :=
      corners_pageB_card_le_offcorner X
    rwa [offcorner2_card hB hBne] at h1
  have hCXle : CX.card ≤ 1 := axis_corners_card_le_one X hX
  have hCX0A : eps2 A = 0 → CX = ∅ := by
    intro he
    have := axis_corners_eq_empty_of_epsA_zero X hX he
    simpa [CX, A] using this
  have hCX0B : eps2 B = 0 → CX = ∅ := by
    intro he
    have := axis_corners_eq_empty_of_epsB_zero X hX he
    simpa [CX, B] using this
  have heA01 : eps2 A = 0 ∨ eps2 A = 1 := by
    unfold eps2; split_ifs <;> simp
  have heB01 : eps2 B = 0 ∨ eps2 B = 1 := by
    unfold eps2; split_ifs <;> simp
  have hqApos : 1 ≤ q2 A := by
    rcases heA01 with h0 | h1
    · have hD : 0 < q2 A := by
        -- q2 A ≥ 1 since H nonempty
        have hH : (cols A).Nonempty := by
          refine ⟨0, ?_⟩
          rw [cols, Finset.mem_image]
          exact ⟨(0, 0), hA.1, rfl⟩
        have hHimg : ((cols A).image (colH A)).Nonempty := hH.image _
        exact Finset.card_pos.mpr hHimg
      omega
    · exact one_le_q2_of_eps2_eq_one hA hAne h1
  have hqBpos : 1 ≤ q2 B := by
    rcases heB01 with h0 | h1
    · have hH : (cols B).Nonempty := by
        refine ⟨0, ?_⟩
        rw [cols, Finset.mem_image]
        exact ⟨(0, 0), hB.1, rfl⟩
      have hHimg : ((cols B).image (colH B)).Nonempty := hH.image _
      have hpos : 0 < q2 B := Finset.card_pos.mpr hHimg
      omega
    · exact one_le_q2_of_eps2_eq_one hB hBne h1
  have hbound : (corners X).card ≤ q2 A + q2 B := by
    rcases heA01 with heA | heA <;> rcases heB01 with heB | heB
    · have hcx0 : CX.card = 0 := by rw [hCX0A heA]; simp
      have := hCAle; have := hCBle
      omega
    · have hcx0 : CX.card = 0 := by rw [hCX0A heA]; simp
      have hq : 1 ≤ q2 A := by omega
      have := hCAle; have := hCBle
      omega
    · have hcx0 : CX.card = 0 := by rw [hCX0B heB]; simp
      have hq : 1 ≤ q2 B := by omega
      have := hCAle; have := hCBle
      omega
    · have hq : 1 ≤ q2 A := by omega
      have hq' : 1 ≤ q2 B := by omega
      have := hCAle; have := hCBle; have := hCXle
      omega
  have hsharp : ¬ (eps2 A = 0 ∧ eps2 B = 0) →
      (corners X).card + 1 ≤ q2 A + q2 B := by
    intro hnot
    rcases heA01 with heA | heA <;> rcases heB01 with heB | heB
    · exfalso; exact hnot ⟨heA, heB⟩
    · have hcx0 : CX.card = 0 := by rw [hCX0A heA]; simp
      have hq : 1 ≤ q2 A := by
        have hqApos' := hqApos
        -- hqApos needs consistent; already have hqApos :1≤q2 A? yes for A; but here q2 A
        exact hqApos
      have := hCAle; have := hCBle
      omega
    · have hcx0 : CX.card = 0 := by rw [hCX0B heB]; simp
      have hq : 1 ≤ q2 B := by
        exact hqBpos
      have := hCAle; have := hCBle
      omega
    · have hq : 1 ≤ q2 A := by exact hqApos
      have hq' : 1 ≤ q2 B := by exact hqBpos
      have := hCAle; have := hCBle; have := hCXle
      omega
  exact ⟨hbound, hsharp⟩

lemma one_le_q2 {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y) : 1 ≤ q2 Y := by
  have hH : ((cols Y).image (colH Y)).Nonempty := by
    refine ⟨colH Y 0, ?_⟩
    rw [Finset.mem_image]
    refine ⟨0, ?_, rfl⟩
    rw [cols, Finset.mem_image]
    exact ⟨(0, 0), hY.1, rfl⟩
  exact Finset.card_pos.mpr hH

lemma two_mul_tri_pred (q : ℕ) : 2 * (q * (q - 1) / 2) = q * (q - 1) := by
  have hev : Even (q * (q - 1)) := by
    by_cases hq : q = 0
    · subst hq; simp
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
      have hq' : q - 1 + 1 = q := by omega
      have h : q * (q - 1) = (q - 1) * ((q - 1) + 1) := by
        rw [hq', Nat.mul_comm]
      rw [h]
      exact Nat.even_mul_succ_self (q - 1)
  exact Nat.two_mul_div_two_of_even hev

lemma two_mul_card_ge_a_tri {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y) :
    2 * Y.card ≥ 2 * colH Y 0 + q2 Y * (q2 Y - 1) := by
  have h := card_ge_a_add_tri hY
  have h2 := Nat.mul_le_mul_left 2 h
  rw [Nat.mul_add, two_mul_tri_pred] at h2
  exact h2

lemma two_mul_card_ge_two_a_tri {Y : Finset (ℕ × ℕ)} (hY : C2IsDown2 Y)
    (heps : eps2 Y = 0) :
    2 * Y.card ≥ 4 * colH Y 0 + q2 Y * (q2 Y - 1) := by
  have h := card_ge_two_a_add_tri hY heps
  have h2 := Nat.mul_le_mul_left 2 h
  rw [Nat.mul_add, two_mul_tri_pred] at h2
  -- h2 : 2 * (2 * a + tri) = 4a + ... ≤ 2Y? push_cast
  nlinarith

lemma case1_arith {a q r m : ℕ} (hq1 : 1 ≤ q) (hr1 : 1 ≤ r)
    (hq : q ≤ a) (hr : r ≤ a)
    (hm : 2 * m ≥ 2 * a + q * (q - 1) + r * (r - 1)) :
    4 * m ≥ (q + r) ^ 2 := by
  have hqZ : ((q : ℤ) - 1) = ((q - 1 : ℕ) : ℤ) := by omega
  have hrZ : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by omega
  have hmZ_nat : ((2 * m : ℕ) : ℤ) ≥ ((2 * a + q * (q - 1) + r * (r - 1) : ℕ) : ℤ) := by
    exact_mod_cast hm
  push_cast at hmZ_nat
  rw [← hqZ, ← hrZ] at hmZ_nat
  have hmZ : (2 * (m : ℤ)) ≥ 2 * (a : ℤ) + (q : ℤ) * ((q : ℤ) - 1) + (r : ℤ) * ((r : ℤ) - 1) := by
    simpa using hmZ_nat
  have hqZa : (q : ℤ) ≤ (a : ℤ) := by exact_mod_cast hq
  have hrZa : (r : ℤ) ≤ (a : ℤ) := by exact_mod_cast hr
  have hq1Z : (1 : ℤ) ≤ q := by exact_mod_cast hq1
  have hr1Z : (1 : ℤ) ≤ r := by exact_mod_cast hr1
  have hgoalZ : 4 * (m : ℤ) ≥ ((q : ℤ) + (r : ℤ)) ^ 2 := by
    rcases le_total q r with hle | hle
    · have hleZ : (q : ℤ) ≤ r := by exact_mod_cast hle
      nlinarith
    · have hleZ : (r : ℤ) ≤ q := by exact_mod_cast hle
      nlinarith
  have := hgoalZ
  exact_mod_cast this

lemma case2_arith {a q r m : ℕ} (hq1 : 1 ≤ q) (hr1 : 1 ≤ r)
    (hq : q ≤ a) (hr : r ≤ a)
    (hm : 2 * m ≥ 6 * a + q * (q - 1) + r * (r - 1)) :
    4 * m ≥ (q + r + 1) ^ 2 := by
  have hqZ : ((q : ℤ) - 1) = ((q - 1 : ℕ) : ℤ) := by omega
  have hrZ : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by omega
  have hmZ_nat : ((2 * m : ℕ) : ℤ) ≥ ((6 * a + q * (q - 1) + r * (r - 1) : ℕ) : ℤ) := by
    exact_mod_cast hm
  push_cast at hmZ_nat
  rw [← hqZ, ← hrZ] at hmZ_nat
  have hmZ : (2 * (m : ℤ)) ≥ 6 * (a : ℤ) + (q : ℤ) * ((q : ℤ) - 1) + (r : ℤ) * ((r : ℤ) - 1) := by
    simpa using hmZ_nat
  have hqZa : (q : ℤ) ≤ (a : ℤ) := by exact_mod_cast hq
  have hrZa : (r : ℤ) ≤ (a : ℤ) := by exact_mod_cast hr
  have hq1Z : (1 : ℤ) ≤ q := by exact_mod_cast hq1
  have hr1Z : (1 : ℤ) ≤ r := by exact_mod_cast hr1
  have hgoalZ : 4 * (m : ℤ) ≥ ((q : ℤ) + (r : ℤ) + 1) ^ 2 := by
    rcases le_total q r with hle | hle
    · have hleZ : (q : ℤ) ≤ r := by exact_mod_cast hle
      nlinarith
    · have hleZ : (r : ℤ) ≤ q := by exact_mod_cast hle
      nlinarith
  have := hgoalZ
  exact_mod_cast this

lemma le_floor_two_sqrt_sub_one_of_sq {m C : ℕ} (hm0 : 0 < m)
    (h : (C + 1) ^ 2 ≤ 4 * m) :
    C ≤ ⌊2 * Real.sqrt (m : ℝ) - 1⌋₊ := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hmR)]
    exact_mod_cast hm0
  have ha : 0 ≤ 2 * Real.sqrt (m : ℝ) - 1 := by linarith
  apply Nat.le_floor
  have hhalf : (((C + 1 : ℕ) : ℝ) / 2) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by positivity) (le_of_lt hmR)]
    have h4 : (((C + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (m : ℝ) := by exact_mod_cast h
    nlinarith
  have hcR : (((C + 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) := by linarith
  push_cast at hcR
  linarith

/-- The squared two-page corner bound for two-page-supported divsets with
`|X_1| = 3`: `4|X| ≥ (C(X)+1)^2`. -/
theorem cornerbound2page_XY_sq (X : Finset P3) (hX : IsDivset X)
    (hn1 : n1 X = 3) (hsupp : ∀ u ∈ X, u.x = 0 ∨ u.y = 0) :
    4 * X.card ≥ ((corners X).card + 1) ^ 2 := by
  classical
  let A := sliceA X
  let B := sliceB X
  have hA : C2IsDown2 A := isDown2_sliceA hX
  have hB : C2IsDown2 B := isDown2_sliceB hX
  have hE := contains_three_degree_one hX hn1
  have hAne : A ≠ {(0, 0)} := by
    intro h
    have hmem : (1, 0) ∈ sliceA X := mem_sliceA.mpr hE.2.1
    have hmemA : (1, 0) ∈ A := hmem
    rw [h] at hmemA
    simp at hmemA
  have hBne : B ≠ {(0, 0)} := by
    intro h
    have hmem : (1, 0) ∈ sliceB X := mem_sliceB.mpr hE.1
    have hmemB : (1, 0) ∈ B := hmem
    rw [h] at hmemB
    simp at hmemB
  have hqA1 : 1 ≤ q2 A := one_le_q2 hA
  have hqB1 : 1 ≤ q2 B := one_le_q2 hB
  have ha_eq : colH A 0 = colH B 0 := colH_sliceA_zero_eq_B X
  have hqAle0 : q2 A ≤ colH A 0 := q2_le_colH_zero hA
  have hqBle0 : q2 B ≤ colH B 0 := q2_le_colH_zero hB
  have hcard := card_add_of_twoPage X hsupp
  set a : ℕ := colH A 0 with ha_def
  have hb_eq : colH B 0 = a := by rw [ha_def]; exact ha_eq.symm
  have hqAle : q2 A ≤ a := by rw [ha_def]; exact hqAle0
  have hqBle : q2 B ≤ a := by
    calc q2 B ≤ colH B 0 := hqBle0
      _ = a := hb_eq
  have hcard' : A.card + B.card = X.card + a := by simpa [A, B, a] using hcard
  have hAsize : 2 * A.card ≥ 2 * a + q2 A * (q2 A - 1) := by
    simpa [a, A] using two_mul_card_ge_a_tri (Y := A) hA
  have hBSize : 2 * B.card ≥ 2 * a + q2 B * (q2 B - 1) := by
    have h := two_mul_card_ge_a_tri (Y := B) hB
    rw [hb_eq] at h
    simpa [B] using h
  set QA : ℕ := q2 A * (q2 A - 1) with hQA_def
  set QB : ℕ := q2 B * (q2 B - 1) with hQB_def
  have hAsize' : 2 * A.card ≥ 2 * a + QA := by simpa [QA] using hAsize
  have hBSize' : 2 * B.card ≥ 2 * a + QB := by simpa [QB] using hBSize
  have hm1 : 2 * X.card ≥ 2 * a + QA + QB := by
    have h2 : 2 * (A.card + B.card) = 2 * (X.card + a) := by rw [hcard']
    omega
  have hm1' : 2 * X.card ≥ 2 * a + q2 A * (q2 A - 1) + q2 B * (q2 B - 1) := by
    simpa [QA, QB] using hm1
  have hsq1 : 4 * X.card ≥ (q2 A + q2 B) ^ 2 :=
    case1_arith hqA1 hqB1 hqAle hqBle hm1'
  have hdich := twoPage_corner_dichotomy X hX hsupp (by simpa [A] using hAne)
    (by simpa [B] using hBne)
  have hboundC : (corners X).card ≤ q2 A + q2 B := by simpa [A, B] using hdich.1
  have hsharp : ¬ (eps2 A = 0 ∧ eps2 B = 0) →
      (corners X).card + 1 ≤ q2 A + q2 B := by simpa [A, B] using hdich.2
  have hCeq : (corners X).card = q2 A + q2 B ∨
      (corners X).card + 1 ≤ q2 A + q2 B := by
    by_cases hle : (corners X).card + 1 ≤ q2 A + q2 B
    · exact Or.inr hle
    · left
      have : q2 A + q2 B ≤ (corners X).card := by omega
      have := hboundC
      omega
  rcases hCeq with hCeq | hle
  · -- equality case: both epsilons vanish
    have hboth0 : eps2 A = 0 ∧ eps2 B = 0 := by
      by_contra hnot
      have hs := hsharp hnot
      omega
    have heA : eps2 A = 0 := hboth0.1
    have heB : eps2 B = 0 := hboth0.2
    have hAsize2 : 2 * A.card ≥ 4 * a + q2 A * (q2 A - 1) := by
      have h := two_mul_card_ge_two_a_tri (Y := A) hA heA
      rw [← ha_def] at h
      simpa [A] using h
    have hBSize2 : 2 * B.card ≥ 4 * a + q2 B * (q2 B - 1) := by
      have h := two_mul_card_ge_two_a_tri (Y := B) hB heB
      rw [hb_eq] at h
      simpa [B] using h
    have hAsize2' : 2 * A.card ≥ 4 * a + QA := by simpa [QA] using hAsize2
    have hBSize2' : 2 * B.card ≥ 4 * a + QB := by simpa [QB] using hBSize2
    have hm2 : 2 * X.card ≥ 6 * a + QA + QB := by
      have h2 : 2 * (A.card + B.card) = 2 * (X.card + a) := by rw [hcard']
      omega
    have hm2' : 2 * X.card ≥ 6 * a + q2 A * (q2 A - 1) + q2 B * (q2 B - 1) := by
      simpa [QA, QB] using hm2
    have hsq2 : 4 * X.card ≥ (q2 A + q2 B + 1) ^ 2 :=
      case2_arith hqA1 hqB1 hqAle hqBle hm2'
    have hCeq' : (corners X).card = q2 A + q2 B := hCeq
    rw [hCeq']
    exact hsq2
  · -- subcritical case
    have hpow : ((corners X).card + 1) ^ 2 ≤ (q2 A + q2 B) ^ 2 :=
      Nat.pow_le_pow_left hle 2
    exact hpow.trans hsq1

/-- Paper 33, Theorem `thm:cornerbound2page` for the coordinate pair `(x,y)`:
if `X` is contained in `{x=0} ∪ {y=0}`, then
`C(X) ≤ floor(2*sqrt(|X|) - 1)`. -/
theorem cornerbound2page_XY (X : Finset P3) (hX : IsDivset X)
    (hn1 : n1 X = 3) (hsupp : ∀ u ∈ X, u.x = 0 ∨ u.y = 0) :
    (corners X).card ≤ ⌊2 * Real.sqrt (X.card : ℝ) - 1⌋₊ := by
  have hm0 : 0 < X.card := Finset.card_pos.mpr ⟨pzero, hX.1⟩
  have hsq := cornerbound2page_XY_sq X hX hn1 hsupp
  exact le_floor_two_sqrt_sub_one_of_sq hm0 hsq

/-! ## Coordinate permutations for the two-page theorem -/

/-- Swap coordinates `y` and `z`. -/
def swapYZ (u : P3) : P3 := ⟨u.x, u.z, u.y⟩

/-- Swap coordinates `x` and `z`. -/
def swapXZ (u : P3) : P3 := ⟨u.z, u.y, u.x⟩

lemma ple_swapYZ (u v : P3) : ple (swapYZ u) (swapYZ v) ↔ ple u v := by
  constructor
  · intro h; rcases h with ⟨hx, hy, hz⟩; exact ⟨hx, hz, hy⟩
  · intro h; rcases h with ⟨hx, hy, hz⟩; exact ⟨hx, hz, hy⟩

lemma ple_swapXZ (u v : P3) : ple (swapXZ u) (swapXZ v) ↔ ple u v := by
  constructor
  · intro h; rcases h with ⟨hx, hy, hz⟩; exact ⟨hz, hy, hx⟩
  · intro h; rcases h with ⟨hx, hy, hz⟩; exact ⟨hz, hy, hx⟩

lemma swapYZ_invol (u : P3) : swapYZ (swapYZ u) = u := by
  apply P3.ext' <;> rfl

lemma swapXZ_invol (u : P3) : swapXZ (swapXZ u) = u := by
  apply P3.ext' <;> rfl

lemma swapYZ_injective : Function.Injective swapYZ := by
  intro u v h
  rw [← swapYZ_invol u, ← swapYZ_invol v, h]

lemma swapXZ_injective : Function.Injective swapXZ := by
  intro u v h
  rw [← swapXZ_invol u, ← swapXZ_invol v, h]

lemma swapYZ_pzero : swapYZ pzero = pzero := by
  apply P3.ext' <;> rfl

lemma swapXZ_pzero : swapXZ pzero = pzero := by
  apply P3.ext' <;> rfl

lemma deg_swapYZ (u : P3) :
    (swapYZ u).x + (swapYZ u).y + (swapYZ u).z = u.x + u.y + u.z := by
  simp [swapYZ]; omega

lemma deg_swapXZ (u : P3) :
    (swapXZ u).x + (swapXZ u).y + (swapXZ u).z = u.x + u.y + u.z := by
  simp [swapXZ]; omega

/-- Transport of divisor-closedness along an involutive coordinate permutation. -/
lemma isDivset_image_perm (τ : P3 → P3) (hinv : ∀ u, τ (τ u) = u)
    (hinj : Function.Injective τ) (hz : τ pzero = pzero)
    (hple : ∀ u v, ple (τ u) (τ v) ↔ ple u v)
    {X : Finset P3} (hX : IsDivset X) :
    IsDivset (X.image τ) := by
  constructor
  · exact Finset.mem_image.mpr ⟨pzero, hX.1, hz⟩
  · intro u hu v hvle
    rw [Finset.mem_image] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    have hv : ple (τ (τ v)) (τ a) := by
      rw [hinv v]
      exact hvle
    have hτv_le : ple (τ v) a := (hple (τ v) a).mp hv
    have hmem : τ v ∈ X := hX.2 a ha (τ v) hτv_le
    exact Finset.mem_image.mpr ⟨τ v, hmem, hinv v⟩

/-- The degree-one count is invariant under coordinate permutations. -/
lemma n1_image_perm (τ : P3 → P3) (hinj : Function.Injective τ)
    (hdeg : ∀ u, (τ u).x + (τ u).y + (τ u).z = u.x + u.y + u.z) (X : Finset P3) :
    n1 (X.image τ) = n1 X := by
  classical
  unfold n1
  have hfilter : (X.image τ).filter (fun u => u.x + u.y + u.z = 1) =
      (X.filter (fun u => u.x + u.y + u.z = 1)).image τ := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_filter] at hv
      obtain ⟨hvimg, hdegv⟩ := hv
      rw [Finset.mem_image] at hvimg
      obtain ⟨u, hu, rfl⟩ := hvimg
      rw [hdeg u] at hdegv
      rw [Finset.mem_image]
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hdegv⟩, rfl⟩
    · intro hv
      rw [Finset.mem_image] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_image.mpr ⟨u, hu.1, rfl⟩, by rw [hdeg u]; exact hu.2⟩
  rw [hfilter]
  exact Finset.card_image_of_injective _ hinj

/-- The corner set is transported along an involutive coordinate permutation. -/
lemma corners_image_perm (τ : P3 → P3) (hinv : ∀ u, τ (τ u) = u)
    (hinj : Function.Injective τ) (hz : τ pzero = pzero)
    (hple : ∀ u v, ple (τ u) (τ v) ↔ ple u v) (X : Finset P3) :
    corners (X.image τ) = (corners X).image τ := by
  classical
  ext p
  constructor
  · intro hp
    rw [mem_corners] at hp
    obtain ⟨hpX, hp0, hmax⟩ := hp
    rw [Finset.mem_image] at hpX
    obtain ⟨u, huX, rfl⟩ := hpX
    rw [Finset.mem_image]
    refine ⟨u, ?_, rfl⟩
    rw [mem_corners]
    refine ⟨huX, ?_, ?_⟩
    · intro hu0
      apply hp0
      rw [hu0, hz]
    · intro v hvX hle
      have hτle : ple (τ u) (τ v) := (hple u v).mpr hle
      have hEq := hmax (τ v) (Finset.mem_image.mpr ⟨v, hvX, rfl⟩) hτle
      exact hinj hEq
  · intro hp
    rw [Finset.mem_image] at hp
    obtain ⟨u, huC, rfl⟩ := hp
    rw [mem_corners] at huC
    obtain ⟨huX, hu0, hmax⟩ := huC
    rw [mem_corners]
    refine ⟨Finset.mem_image.mpr ⟨u, huX, rfl⟩, ?_, ?_⟩
    · intro h0
      apply hu0
      apply hinj
      rw [hz]
      exact h0
    · intro v hvX hle
      rw [Finset.mem_image] at hvX
      obtain ⟨w, hwX, rfl⟩ := hvX
      have hle' : ple u w := (hple u w).mp hle
      have hEq := hmax w hwX hle'
      rw [hEq]

lemma corners_card_image_perm (τ : P3 → P3) (hinv : ∀ u, τ (τ u) = u)
    (hinj : Function.Injective τ) (hz : τ pzero = pzero)
    (hple : ∀ u v, ple (τ u) (τ v) ↔ ple u v) (X : Finset P3) :
    (corners (X.image τ)).card = (corners X).card := by
  rw [corners_image_perm τ hinv hinj hz hple X]
  exact Finset.card_image_of_injective _ hinj

/-- Paper 33, Theorem `thm:cornerbound2page`: unconditional two-page corner
bound after any coordinate permutation.  The hypothesis `hsupp` says that `X`
is contained in the union of two coordinate planes. -/
theorem cornerbound2page (X : Finset P3) (hX : IsDivset X)
    (hn1 : n1 X = 3)
    (hsupp : (∀ u ∈ X, u.x = 0 ∨ u.y = 0) ∨
              (∀ u ∈ X, u.x = 0 ∨ u.z = 0) ∨
              (∀ u ∈ X, u.y = 0 ∨ u.z = 0)) :
    (corners X).card ≤ ⌊2 * Real.sqrt (X.card : ℝ) - 1⌋₊ := by
  classical
  rcases hsupp with hxy | hxz | hyz
  · exact cornerbound2page_XY X hX hn1 hxy
  · let τ := swapYZ
    let Y := X.image τ
    have hX' : IsDivset Y :=
      isDivset_image_perm τ swapYZ_invol swapYZ_injective swapYZ_pzero ple_swapYZ hX
    have hn1' : n1 Y = 3 := by
      have h : n1 Y = n1 X := by
        simpa [Y] using n1_image_perm τ swapYZ_injective deg_swapYZ X
      omega
    have hsupp' : ∀ v ∈ Y, v.x = 0 ∨ v.y = 0 := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      rcases hxz u hu with hx | hz
      · left; simpa [τ, swapYZ] using hx
      · right; simpa [τ, swapYZ] using hz
    have h := cornerbound2page_XY Y hX' hn1' hsupp'
    have hcard : Y.card = X.card := Finset.card_image_of_injective _ swapYZ_injective
    have hcorner := corners_card_image_perm τ swapYZ_invol swapYZ_injective swapYZ_pzero
      ple_swapYZ X
    have h' : (corners Y).card ≤ ⌊2 * Real.sqrt (X.card : ℝ) - 1⌋₊ := by
      simpa [Y, hcard] using h
    rwa [show Y = X.image τ from rfl, hcorner] at h'
  · let τ := swapXZ
    let Y := X.image τ
    have hX' : IsDivset Y :=
      isDivset_image_perm τ swapXZ_invol swapXZ_injective swapXZ_pzero ple_swapXZ hX
    have hn1' : n1 Y = 3 := by
      have h : n1 Y = n1 X := by
        simpa [Y] using n1_image_perm τ swapXZ_injective deg_swapXZ X
      omega
    have hsupp' : ∀ v ∈ Y, v.x = 0 ∨ v.y = 0 := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      rcases hyz u hu with hy | hz
      · right; simpa [τ, swapXZ] using hy
      · left; simpa [τ, swapXZ] using hz
    have h := cornerbound2page_XY Y hX' hn1' hsupp'
    have hcard : Y.card = X.card := Finset.card_image_of_injective _ swapXZ_injective
    have hcorner := corners_card_image_perm τ swapXZ_invol swapXZ_injective swapXZ_pzero
      ple_swapXZ X
    have h' : (corners Y).card ≤ ⌊2 * Real.sqrt (X.card : ℝ) - 1⌋₊ := by
      simpa [Y, hcard] using h
    rwa [show Y = X.image τ from rfl, hcorner] at h'

end

end NumericalSemigroup.Paper33
