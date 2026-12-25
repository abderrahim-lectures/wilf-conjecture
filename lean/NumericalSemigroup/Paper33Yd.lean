import NumericalSemigroup.Paper33Base

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

/-! ## Infinite wild family Y_d = B_q ∪ {(1,1,0)} -/

def extraP : P3 := ⟨1, 1, 0⟩

def Yd (q : ℕ) : Finset P3 := bookP q ∪ {extraP}

lemma extraP_not_mem_bookP (q : ℕ) : extraP ∉ bookP q := by
  intro h
  rcases Finset.mem_union.mp h with h1 | h2
  · obtain ⟨i, k, hi, hk, heq⟩ := mem_page1P.mp h1
    have hy := congrArg P3.y heq
    simp [extraP] at hy
  · obtain ⟨j, k, hj, hk, heq⟩ := mem_page2P.mp h2
    have hx := congrArg P3.x heq
    simp [extraP] at hx

lemma Yd_card (q : ℕ) : (Yd q).card = q * q + 1 := by
  have hdisj : Disjoint (bookP q) ({extraP} : Finset P3) := by
    rw [Finset.disjoint_singleton_right]
    exact extraP_not_mem_bookP q
  rw [Yd, Finset.card_union_of_disjoint hdisj, bookP_card, Finset.card_singleton]

lemma pzero_mem_bookP (q : ℕ) (hq : 1 ≤ q) : pzero ∈ bookP q :=
  (bookP_isDivset q hq).1

lemma e1_mem_bookP (q : ℕ) (hq : 2 ≤ q) : (⟨1,0,0⟩ : P3) ∈ bookP q := by
  apply Finset.mem_union_left
  refine mem_page1P.mpr ⟨1, 0, by omega, ?_, rfl⟩
  omega

lemma e2_mem_bookP (q : ℕ) (hq : 2 ≤ q) : (⟨0,1,0⟩ : P3) ∈ bookP q := by
  apply Finset.mem_union_right
  refine mem_page2P.mpr ⟨1, 0, by omega, ?_, rfl⟩
  omega

lemma e3_mem_bookP (q : ℕ) (hq : 2 ≤ q) : (⟨0,0,1⟩ : P3) ∈ bookP q := by
  apply Finset.mem_union_left
  refine mem_page1P.mpr ⟨0, 1, by omega, ?_, rfl⟩
  omega

lemma Yd_isDivset (q : ℕ) (hq : 2 ≤ q) : IsDivset (Yd q) := by
  have hb : IsDivset (bookP q) := bookP_isDivset q (by omega)
  constructor
  · exact Finset.mem_union_left _ hb.1
  · intro u hu v hv
    rcases Finset.mem_union.mp hu with huB | huE
    · exact Finset.mem_union_left _ (hb.2 u huB v hv)
    · have hu_eq : u = extraP := Finset.mem_singleton.mp huE
      subst hu_eq
      simp only [extraP, ple] at hv
      rcases hv with ⟨hvx, hvy, hvz⟩
      have hvz0 : v.z = 0 := by omega
      by_cases hvx0 : v.x = 0
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        refine mem_page2P.mpr ⟨v.y, 0, by omega, ?_, ?_⟩
        · simp; omega
        · apply P3.ext' <;> simp [hvx0, hvz0]
      · have hvx1 : v.x = 1 := by omega
        by_cases hvy0 : v.y = 0
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          refine mem_page1P.mpr ⟨1, 0, by omega, ?_, ?_⟩
          · simp; omega
          · apply P3.ext' <;> simp [hvx1, hvy0, hvz0]
        · have hvy1 : v.y = 1 := by omega
          apply Finset.mem_union_right
          apply Finset.mem_singleton.mpr
          apply P3.ext' <;> simp [extraP, hvx1, hvy1, hvz0]

lemma Yd_n1 (q : ℕ) (hq : 2 ≤ q) : n1 (Yd q) = 3 := by
  have hset : (Yd q).filter (fun u => u.x + u.y + u.z = 1) =
      (bookP q).filter (fun u => u.x + u.y + u.z = 1) := by
    ext u
    constructor
    · intro hu
      obtain ⟨huY, hdeg⟩ := Finset.mem_filter.mp hu
      rcases Finset.mem_union.mp huY with hB | hE
      · exact Finset.mem_filter.mpr ⟨hB, hdeg⟩
      · have hEq : u = extraP := Finset.mem_singleton.mp hE
        rw [hEq] at hdeg
        simp [extraP] at hdeg
    · intro hu
      obtain ⟨hB, hdeg⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hB, hdeg⟩
  unfold n1
  rw [hset]
  exact bookP_n1 q hq

lemma Yd_Dcount (q : ℕ) (hq : 2 ≤ q) : Dcount (Yd q) = q * q - 3 := by
  have hdiv := Yd_isDivset q hq
  have hpart := card_degree_partition hdiv
  have hcard := Yd_card q
  have hn1 := Yd_n1 q hq
  omega

end

noncomputable section

/-! ### Degree bookkeeping and the low-degree set -/

lemma bookP_mono {r s : ℕ} (h : r ≤ s) : bookP r ⊆ bookP s := by
  intro u hu
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
    exact Finset.mem_union_left _ (mem_page1P.mpr ⟨i, k, by omega, by omega, rfl⟩)
  · obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
    exact Finset.mem_union_right _ (mem_page2P.mpr ⟨j, k, by omega, by omega, rfl⟩)

lemma bookP_filter_deg_le (q r : ℕ) (hqr : r ≤ q) (hr : 1 ≤ r) :
    (bookP q).filter (fun u => u.x + u.y + u.z ≤ r - 1) = bookP r := by
  ext u
  constructor
  · intro hu
    obtain ⟨huB, hdeg⟩ := Finset.mem_filter.mp hu
    rcases Finset.mem_union.mp huB with h1 | h2
    · obtain ⟨i, kz, hi, hkz, rfl⟩ := mem_page1P.mp h1
      have hdeg' : i + kz ≤ r - 1 := by simpa using hdeg
      apply Finset.mem_union_left
      refine mem_page1P.mpr ⟨i, kz, by omega, by omega, rfl⟩
    · obtain ⟨j, kz, hj, hkz, rfl⟩ := mem_page2P.mp h2
      have hdeg' : j + kz ≤ r - 1 := by simpa using hdeg
      apply Finset.mem_union_right
      refine mem_page2P.mpr ⟨j, kz, by omega, by omega, rfl⟩
  · intro hu
    refine Finset.mem_filter.mpr ⟨bookP_mono hqr hu, ?_⟩
    exact bookP_deg_le hu

lemma bookP_ne_zero_deg_pos {q : ℕ} {u : P3} (hu : u ∈ bookP q) (hu0 : u ≠ pzero) :
    1 ≤ u.x + u.y + u.z := by
  by_contra h
  have hsum : u.x + u.y + u.z = 0 := by omega
  apply hu0
  apply P3.ext' <;> simp [pzero] <;> omega

lemma bookP_low_card (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) :
    ((bookP q).filter (fun u => 1 ≤ u.x + u.y + u.z ∧ u.x + u.y + u.z ≤ k - 1)).card
      = k * k - 1 := by
  have hkq : k ≤ q := by omega
  let A : Finset P3 := (bookP q).filter (fun u => u.x + u.y + u.z ≤ k - 1)
  have hA : A = bookP k := bookP_filter_deg_le q k hkq (by omega)
  have hset : (bookP q).filter (fun u => 1 ≤ u.x + u.y + u.z ∧ u.x + u.y + u.z ≤ k - 1)
      = A.erase pzero := by
    ext u
    constructor
    · intro hu
      obtain ⟨huB, h1, h2⟩ := Finset.mem_filter.mp hu
      have huA : u ∈ A := Finset.mem_filter.mpr ⟨huB, h2⟩
      have hu0 : u ≠ pzero := by
        intro h; rw [h] at h1; simp [pzero] at h1
      exact Finset.mem_erase.mpr ⟨hu0, huA⟩
    · intro hu
      obtain ⟨hu0, huA⟩ := Finset.mem_erase.mp hu
      obtain ⟨huB, h2⟩ := Finset.mem_filter.mp huA
      exact Finset.mem_filter.mpr ⟨huB, bookP_ne_zero_deg_pos huB hu0, h2⟩
  have hp0A : pzero ∈ A := by
    rw [hA]
    exact pzero_mem_bookP k (by omega)
  rw [hset, Finset.card_erase_of_mem hp0A, hA, bookP_card]

end

noncomputable section

/-! ### The mate involution on the low-degree vertices -/

def mateP (q : ℕ) (u : P3) : P3 :=
  if u.y = 0 then ⟨u.x, 0, q - 1 - (u.x + u.y + u.z) - u.x⟩
  else ⟨0, u.y, q - 1 - (u.x + u.y + u.z) - u.y⟩

def lowP (q k : ℕ) : Finset P3 :=
  (bookP q).filter (fun u => 1 ≤ u.x + u.y + u.z ∧ u.x + u.y + u.z ≤ k - 1)

lemma bookP_x_eq_zero_of_y_ne {q : ℕ} {u : P3} (hu : u ∈ bookP q) (hy : u.y ≠ 0) : u.x = 0 := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, kz, hi, hk, rfl⟩ := mem_page1P.mp h1
    simp at hy
  · obtain ⟨j, kz, hj, hk, rfl⟩ := mem_page2P.mp h2
    rfl

lemma bookP_y_eq_zero_of_x_ne {q : ℕ} {u : P3} (hu : u ∈ bookP q) (hx : u.x ≠ 0) : u.y = 0 := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, kz, hi, hk, rfl⟩ := mem_page1P.mp h1
    rfl
  · obtain ⟨j, kz, hj, hk, rfl⟩ := mem_page2P.mp h2
    simp at hx

lemma mateP_mem_bookP (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ bookP q) (h2 : u.x + u.y + u.z ≤ k - 1) :
    mateP q u ∈ bookP q := by
  have hbq : u.x + u.y + u.z ≤ q - 1 := by
    have := bookP_deg_le hu; omega
  by_cases hy : u.y = 0
  · unfold mateP
    rw [if_pos hy]
    apply Finset.mem_union_left
    refine mem_page1P.mpr ⟨u.x, q - 1 - (u.x + u.y + u.z) - u.x, ?_, ?_, ?_⟩
    · omega
    · omega
    · apply P3.ext' <;> simp [hy]
  · have hxu0 : u.x = 0 := bookP_x_eq_zero_of_y_ne hu hy
    unfold mateP
    rw [if_neg hy]
    apply Finset.mem_union_right
    refine mem_page2P.mpr ⟨u.y, q - 1 - (u.x + u.y + u.z) - u.y, ?_, ?_, ?_⟩
    · omega
    · omega
    · apply P3.ext' <;> simp [hxu0]

lemma mateP_deg (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ bookP q) (h2 : u.x + u.y + u.z ≤ k - 1) :
    (mateP q u).x + (mateP q u).y + (mateP q u).z
      = q - 1 - (u.x + u.y + u.z) := by
  have hbq : u.x + u.y + u.z ≤ q - 1 := by
    have := bookP_deg_le hu; omega
  by_cases hy : u.y = 0
  · unfold mateP
    rw [if_pos hy]
    simp only [hy] at *
    omega
  · have hxu0 : u.x = 0 := bookP_x_eq_zero_of_y_ne hu hy
    unfold mateP
    rw [if_neg hy]
    simp only [hxu0] at *
    omega

lemma mateP_invol (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ bookP q) (h2 : u.x + u.y + u.z ≤ k - 1) :
    mateP q (mateP q u) = u := by
  have hbmem := mateP_mem_bookP q k hq hk hu h2
  have hbdeg := mateP_deg q k hq hk hu h2
  have hbq : u.x + u.y + u.z ≤ q - 1 := by
    have := bookP_deg_le hu; omega
  set v : P3 := mateP q u with hv
  have hvdeg : v.x + v.y + v.z = q - 1 - (u.x + u.y + u.z) := by
    rw [hv]; exact hbdeg
  change mateP q v = u
  by_cases hy : u.y = 0
  · have hvy : v.y = 0 := by rw [hv]; unfold mateP; rw [if_pos hy]
    have hvx : v.x = u.x := by rw [hv]; unfold mateP; rw [if_pos hy]
    have hz2 : (mateP q v).z = q - 1 - (v.x + v.y + v.z) - v.x := by
      unfold mateP; rw [if_pos hvy]
    apply P3.ext'
    · unfold mateP; rw [if_pos hvy, hvx]
    · unfold mateP; rw [if_pos hvy]; simp [hy]
    · rw [hz2, hvdeg, hvx]
      simp only [hy] at *
      omega
  · have hxu0 : u.x = 0 := bookP_x_eq_zero_of_y_ne hu hy
    have hvy : v.y = u.y := by rw [hv]; unfold mateP; rw [if_neg hy]
    have hvyn : v.y ≠ 0 := by rw [hvy]; exact hy
    have hvx : v.x = 0 := by rw [hv]; unfold mateP; rw [if_neg hy]
    have hz2 : (mateP q v).z = q - 1 - (v.x + v.y + v.z) - v.y := by
      unfold mateP; rw [if_neg hvyn]
    apply P3.ext'
    · unfold mateP; rw [if_neg hvyn, hvx]
      simp [hxu0]
    · unfold mateP; rw [if_neg hvyn]
      exact hvy
    · rw [hz2, hvdeg, hvy]
      simp only [hxu0] at *
      omega

lemma mateP_not_low (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ bookP q) (h2 : u.x + u.y + u.z ≤ k - 1) :
    mateP q u ∉ lowP q k := by
  intro hmem
  obtain ⟨_, hdeg⟩ := Finset.mem_filter.mp hmem
  have hbd := mateP_deg q k hq hk hu h2
  omega

lemma mateP_sum_mem_bookP (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ bookP q) (h1 : 1 ≤ u.x + u.y + u.z) (h2 : u.x + u.y + u.z ≤ k - 1) :
    padd u (mateP q u) ∈ bookP q := by
  have hbq : u.x + u.y + u.z ≤ q - 1 := by
    have := bookP_deg_le hu; omega
  by_cases hy : u.y = 0
  · apply Finset.mem_union_left
    unfold mateP
    rw [if_pos hy]
    refine mem_page1P.mpr ⟨u.x + u.x, q - 1 - (u.x + u.x), ?_, ?_, ?_⟩
    · omega
    · omega
    · apply P3.ext' <;> simp [padd, hy] <;> omega
  · have hxu0 : u.x = 0 := bookP_x_eq_zero_of_y_ne hu hy
    apply Finset.mem_union_right
    unfold mateP
    rw [if_neg hy]
    refine mem_page2P.mpr ⟨u.y + u.y, q - 1 - (u.y + u.y), ?_, ?_, ?_⟩
    · omega
    · omega
    · apply P3.ext' <;> simp [padd, hy, hxu0] <;> omega

end

noncomputable section

lemma lowP_props {q k : ℕ} {u : P3} (hu : u ∈ lowP q k) :
    u ∈ bookP q ∧ 1 ≤ u.x + u.y + u.z ∧ u.x + u.y + u.z ≤ k - 1 := by
  obtain ⟨hb, h1, h2⟩ := Finset.mem_filter.mp hu
  exact ⟨hb, h1, h2⟩

lemma mateP_mem_bookP_of_low (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ lowP q k) : mateP q u ∈ bookP q := by
  obtain ⟨hb, h1, h2⟩ := lowP_props hu
  exact mateP_mem_bookP q k hq hk hb h2

lemma mateP_deg_ge_of_low (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) {u : P3}
    (hu : u ∈ lowP q k) : k ≤ (mateP q u).x + (mateP q u).y + (mateP q u).z := by
  obtain ⟨hb, h1, h2⟩ := lowP_props hu
  have hd := mateP_deg q k hq hk hb h2
  omega

lemma Yd_lower_matching (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) :
    ∃ M : LoopyMatching (Yd q), M.S.card = 2 * (k * k - 1) := by
  classical
  let L : Finset P3 := lowP q k
  let T : Finset P3 := L.image (mateP q)
  have hLcard : L.card = k * k - 1 := bookP_low_card q k hq hk
  have hinj : Set.InjOn (mateP q) (L : Set P3) := by
    intro u hu v hv huv
    have huL : u ∈ lowP q k := Finset.mem_coe.mp hu
    have hvL : v ∈ lowP q k := Finset.mem_coe.mp hv
    obtain ⟨hub, _, h2u⟩ := lowP_props huL
    obtain ⟨hvb, _, h2v⟩ := lowP_props hvL
    have hiu := mateP_invol q k hq hk hub h2u
    have hiv := mateP_invol q k hq hk hvb h2v
    rw [← hiu, ← hiv, huv]
  have hTcard : T.card = L.card := Finset.card_image_of_injOn hinj
  have hdisj : Disjoint L T := by
    rw [Finset.disjoint_left]
    intro u huL huT
    obtain ⟨v, hvL, hvu⟩ := Finset.mem_image.mp huT
    obtain ⟨hvb, _, h2v⟩ := lowP_props hvL
    have hnot := mateP_not_low q k hq hk hvb h2v
    rw [hvu] at hnot
    exact hnot huL
  let S : Finset P3 := L ∪ T
  have hScard : S.card = 2 * (k * k - 1) := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisj, hTcard, hLcard]
    omega
  have hSbook : ∀ w ∈ S, w ∈ bookP q := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · exact (lowP_props hwL).1
    · obtain ⟨v, hvL, hvw⟩ := Finset.mem_image.mp hwT
      rw [← hvw]
      exact mateP_mem_bookP_of_low q k hq hk hvL
  have hSpos : ∀ w ∈ S, 1 ≤ w.x + w.y + w.z := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · exact (lowP_props hwL).2.1
    · obtain ⟨v, hvL, hvw⟩ := Finset.mem_image.mp hwT
      have hge := mateP_deg_ge_of_low q k hq hk hvL
      rw [← hvw]
      omega
  have hS0 : ∀ w ∈ S, w ≠ pzero := by
    intro w hw hzero
    have hdeg := hSpos w hw
    rw [hzero] at hdeg
    simp [pzero] at hdeg
  have hpartner_mem : ∀ w ∈ S, mateP q w ∈ S := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨w, hwL, rfl⟩
    · obtain ⟨v, hvL, hvw⟩ := Finset.mem_image.mp hwT
      have hinv := mateP_invol q k hq hk (lowP_props hvL).1 (lowP_props hvL).2.2
      apply Finset.mem_union_left
      rw [← hvw]
      rw [hinv]
      exact hvL
  have hinvol : ∀ w ∈ S, mateP q (mateP q w) = w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · exact mateP_invol q k hq hk (lowP_props hwL).1 (lowP_props hwL).2.2
    · obtain ⟨v, hvL, hvw⟩ := Finset.mem_image.mp hwT
      have hinv := mateP_invol q k hq hk (lowP_props hvL).1 (lowP_props hvL).2.2
      rw [← hvw]
      rw [hinv]
  have hsum : ∀ w ∈ S, padd w (mateP q w) ∈ Yd q := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwT
    · have hwb := hSbook w hw
      have h1 := (lowP_props hwL).2.1
      have h2 := (lowP_props hwL).2.2
      have hsm := mateP_sum_mem_bookP q k hq hk hwb h1 h2
      exact Finset.mem_union_left _ hsm
    · obtain ⟨v, hvL, hvw⟩ := Finset.mem_image.mp hwT
      have hinv := mateP_invol q k hq hk (lowP_props hvL).1 (lowP_props hvL).2.2
      have hmate : mateP q w = v := by
        rw [← hvw]
        exact hinv
      have hsm := mateP_sum_mem_bookP q k hq hk (lowP_props hvL).1
        (lowP_props hvL).2.1 (lowP_props hvL).2.2
      have heq : padd w (mateP q w) = padd v (mateP q v) := by
        rw [hmate]
        rw [← hvw]
        exact (padd_comm v (mateP q v)).symm
      rw [heq]
      exact Finset.mem_union_left _ hsm
  let M : LoopyMatching (Yd q) := {
    S := S
    partner := fun w => mateP q w
    hS := by
      intro w hw
      exact Finset.mem_union_left _ (hSbook w hw)
    hS0 := hS0
    hpartner := hpartner_mem
    hinvol := hinvol
    hsum := hsum }
  exact ⟨M, hScard⟩

end

noncomputable section

lemma bookP_add_eq_extraP {q : ℕ} {u v : P3}
    (hu : u ∈ bookP q) (hv : v ∈ bookP q) (h : padd u v = extraP) :
    (u = ⟨1,0,0⟩ ∧ v = ⟨0,1,0⟩) ∨ (u = ⟨0,1,0⟩ ∧ v = ⟨1,0,0⟩) := by
  have hx : u.x + v.x = 1 := by simpa [padd, extraP] using congrArg P3.x h
  have hy : u.y + v.y = 1 := by simpa [padd, extraP] using congrArg P3.y h
  have hz : u.z + v.z = 0 := by simpa [padd, extraP] using congrArg P3.z h
  have huz : u.z = 0 := by omega
  have hvz : v.z = 0 := by omega
  rcases Finset.mem_union.mp hu with hu1 | hu2
  · obtain ⟨i, kz, hi, hk, rfl⟩ := mem_page1P.mp hu1
    simp only [P3.x, P3.y, P3.z] at hx hy hz
    have hvy : v.y = 1 := by omega
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨i', kz', hi', hk', rfl⟩ := mem_page1P.mp hv1
      simp at hvy
    · obtain ⟨j', kz', hj', hk', rfl⟩ := mem_page2P.mp hv2
      simp only [P3.x, P3.y, P3.z] at hx hy hz
      left
      apply And.intro
      · apply P3.ext' <;> simp <;> omega
      · apply P3.ext' <;> simp <;> omega
  · obtain ⟨j, kz, hj, hk, rfl⟩ := mem_page2P.mp hu2
    simp only [P3.x, P3.y, P3.z] at hx hy hz
    have hvx : v.x = 1 := by omega
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨i', kz', hi', hk', rfl⟩ := mem_page1P.mp hv1
      simp only [P3.x, P3.y, P3.z] at hx hy hz
      right
      apply And.intro
      · apply P3.ext' <;> simp <;> omega
      · apply P3.ext' <;> simp <;> omega
    · obtain ⟨j', kz', hj', hk', rfl⟩ := mem_page2P.mp hv2
      simp at hvx

lemma LoopyMatching.mem_bookP_of_Yd {q : ℕ} (M : LoopyMatching (Yd q)) {u : P3}
    (hu : u ∈ M.S) : u ∈ bookP q := by
  rcases Finset.mem_union.mp (M.hS u hu) with hB | hE
  · exact hB
  · exfalso
    have hu_eq : u = extraP := Finset.mem_singleton.mp hE
    subst hu_eq
    set v : P3 := M.partner extraP with hv
    have hvS : v ∈ M.S := M.hpartner extraP hu
    have hv0 : v ≠ pzero := M.hS0 v hvS
    have hsumY : padd extraP v ∈ Yd q := M.hsum extraP hu
    rcases Finset.mem_union.mp hsumY with hsumB | hsumE
    · rcases Finset.mem_union.mp hsumB with h1 | h2
      · obtain ⟨i, kz, hi, hk, heq⟩ := mem_page1P.mp h1
        have hy := congrArg P3.y heq
        simp [padd, extraP] at hy
      · obtain ⟨j, kz, hj, hk, heq⟩ := mem_page2P.mp h2
        have hx := congrArg P3.x heq
        simp [padd, extraP] at hx
    · have heq : padd extraP v = extraP := Finset.mem_singleton.mp hsumE
      apply hv0
      apply P3.ext' <;> simp [pzero]
      · have := congrArg P3.x heq; simp [padd, extraP] at this; omega
      · have := congrArg P3.y heq; simp [padd, extraP] at this; omega
      · have := congrArg P3.z heq; simp [padd, extraP] at this; omega

lemma Yd_upper_bound (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k)
    (M : LoopyMatching (Yd q)) : M.S.card ≤ 2 * (k * k - 1) := by
  classical
  let SL : Finset P3 := M.S.filter (fun u => u.x + u.y + u.z ≤ k - 1)
  let SH : Finset P3 := M.S.filter (fun u => ¬ u.x + u.y + u.z ≤ k - 1)
  have hsplit : SL.card + SH.card = M.S.card := by
    dsimp [SL, SH]
    rw [Finset.card_filter_add_card_filter_not]
  have hSLlow : SL ⊆ lowP q k := by
    intro u hu
    obtain ⟨huS, hle⟩ := Finset.mem_filter.mp hu
    have hb := M.mem_bookP_of_Yd huS
    have hne0 : u ≠ pzero := M.hS0 u huS
    have hpos := bookP_ne_zero_deg_pos hb hne0
    exact Finset.mem_filter.mpr ⟨hb, hpos, hle⟩
  have hSLcard : SL.card ≤ k * k - 1 := by
    have h1 := Finset.card_le_card hSLlow
    have h2 : (lowP q k).card = k * k - 1 := bookP_low_card q k hq hk
    omega
  have hSH : ∀ u ∈ SH, k ≤ u.x + u.y + u.z := by
    intro u hu
    obtain ⟨huS, hnot⟩ := Finset.mem_filter.mp hu
    omega
  have hmaps : Set.MapsTo M.partner (SH : Set P3) (SL : Set P3) := by
    intro u hu
    have huS : u ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    have huk : k ≤ u.x + u.y + u.z := hSH u (Finset.mem_coe.mp hu)
    have hub := M.mem_bookP_of_Yd huS
    have hvb : M.partner u ∈ bookP q :=
      M.mem_bookP_of_Yd (M.hpartner u huS)
    have hvS : M.partner u ∈ M.S := M.hpartner u huS
    have hv0 : M.partner u ≠ pzero := M.hS0 _ hvS
    have hvpos := bookP_ne_zero_deg_pos hvb hv0
    have hsumY := M.hsum u huS
    have hdegadd : (padd u (M.partner u)).x + (padd u (M.partner u)).y
        + (padd u (M.partner u)).z
        = (u.x + u.y + u.z) + (M.partner u).x + (M.partner u).y + (M.partner u).z := by
      simp [padd]; omega
    have hvle : (M.partner u).x + (M.partner u).y + (M.partner u).z ≤ k - 1 := by
      rcases Finset.mem_union.mp hsumY with hsumB | hsumE
      · have hble := bookP_deg_le hsumB
        omega
      · have heq : padd u (M.partner u) = extraP := Finset.mem_singleton.mp hsumE
        rcases bookP_add_eq_extraP hub hvb heq with ⟨hu1, _⟩ | ⟨hu2, _⟩
        · rw [hu1] at huk; simp at huk; omega
        · rw [hu2] at huk; simp at huk; omega
    have hmem : M.partner u ∈ SL :=
      Finset.mem_filter.mpr ⟨hvS, hvle⟩
    exact Finset.mem_coe.mpr hmem
  have hinj : Set.InjOn M.partner (SH : Set P3) := by
    intro u hu v hv huv
    have huS : u ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    have hvS : v ∈ M.S := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    rw [← M.hinvol u huS, ← M.hinvol v hvS, huv]
  have hSHle : SH.card ≤ SL.card :=
    Finset.card_le_card_of_injOn M.partner hmaps hinj
  omega

end

noncomputable section

lemma two_k_sq_sub_four_div (k : ℕ) (hk : 1 ≤ k) :
    ((2 * k) * (2 * k) - 4) / 2 = 2 * (k * k - 1) := by
  have hkk : 1 ≤ k * k := by nlinarith
  have hdiv : (2 * k) * (2 * k) - 4 = 2 * (2 * (k * k - 1)) := by
    have h4 : (2 * k) * (2 * k) = 4 * (k * k) := by ring
    omega
  rw [hdiv]
  exact Nat.mul_div_cancel_left (2 * (k * k - 1)) (by norm_num : 0 < 2)

theorem Yd_vm (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) :
    vm (Yd q) = (q * q - 4) / 2 := by
  have hlow := Yd_lower_matching q k hq hk
  obtain ⟨M, hM⟩ := hlow
  have hvm_ge : 2 * (k * k - 1) ≤ vm (Yd q) := by
    rw [← hM]
    exact le_vm M
  have hvm_le : vm (Yd q) ≤ 2 * (k * k - 1) := by
    apply vm_le_of_forall
    intro M
    exact Yd_upper_bound q k hq hk M
  have hvm_eq : vm (Yd q) = 2 * (k * k - 1) := le_antisymm hvm_le hvm_ge
  rw [hvm_eq]
  subst q
  exact (two_k_sq_sub_four_div k (by omega)).symm

theorem Yd_margin (q k : ℕ) (hq : q = 2 * k) (hk : 2 ≤ k) :
    margin (Yd q) = -2 := by
  subst q
  have hk1 : 2 ≤ 2 * k := by omega
  have hvm := Yd_vm (2 * k) k rfl hk
  unfold margin
  rw [Yd_n1 (2 * k) hk1, Yd_Dcount (2 * k) hk1, hvm]
  have hdiv : ((2 * k) * (2 * k) - 4) / 2 = 2 * (k * k - 1) :=
    two_k_sq_sub_four_div k (by omega)
  rw [hdiv]
  have h3 : 3 ≤ (2 * k) * (2 * k) := by nlinarith
  have hcastD : (((2 * k) * (2 * k) - 3 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) ^ 2 - 3 := by
    rw [Nat.cast_sub h3]
    push_cast
    ring
  rw [hcastD]
  have hkk : 1 ≤ k * k := by nlinarith
  have hcastV : ((2 * (k * k - 1) : ℕ) : ℤ) = 2 * ((k : ℤ) ^ 2 - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hkk]
    push_cast
    ring
  rw [hcastV]
  push_cast
  ring

end


noncomputable section

/-! ### Power sums and triangular sums over ℤ -/

lemma int_sum_range_id (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, (i : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

lemma int_sum_range_sq (n : ℕ) :
    6 * (∑ i ∈ Finset.range n, (i : ℤ) ^ 2)
      = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

lemma int_sum_range_cube (n : ℕ) :
    4 * (∑ i ∈ Finset.range n, (i : ℤ) ^ 3)
      = ((n : ℤ) * ((n : ℤ) - 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

def triSum (n q : ℕ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range q,
    ∑ k ∈ Finset.range (q - i), (x * (i : ℤ) + y * (k : ℤ)) ^ n

lemma triSum_succ (n q : ℕ) (x y : ℤ) :
    triSum n (q + 1) x y
      = triSum n q x y
        + ∑ i ∈ Finset.range (q + 1),
            (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ n := by
  unfold triSum
  have hsplit :
      (∑ i ∈ Finset.range (q + 1),
          ∑ k ∈ Finset.range (q + 1 - i), (x * (i : ℤ) + y * (k : ℤ)) ^ n)
        = (∑ i ∈ Finset.range q,
              ∑ k ∈ Finset.range (q - i), (x * (i : ℤ) + y * (k : ℤ)) ^ n)
          + (∑ i ∈ Finset.range q,
              (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ n)
          + (x * (q : ℤ)) ^ n := by
    rw [Finset.sum_range_succ]
    have hlast : (∑ k ∈ Finset.range (q + 1 - q), (x * (q : ℤ) + y * (k : ℤ)) ^ n)
        = (x * (q : ℤ)) ^ n := by
      rw [show q + 1 - q = 1 by omega, Finset.sum_range_one]
      simp
    rw [hlast]
    rw [← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hiq : i < q := Finset.mem_range.mp hi
    rw [show q + 1 - i = (q - i) + 1 by omega, Finset.sum_range_succ]
    congr 1
    rw [Nat.cast_sub (le_of_lt hiq)]
  have hdiag :
      (∑ i ∈ Finset.range (q + 1),
          (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ n)
        = (∑ i ∈ Finset.range q,
              (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ n)
          + (x * (q : ℤ)) ^ n := by
    rw [Finset.sum_range_succ]
    simp
  rw [hsplit, hdiag]
  ring

end


noncomputable section

lemma sum_range_affine_one (N : ℕ) (A B : ℤ) :
    (∑ i ∈ Finset.range N, (A * (i : ℤ) + B))
      = A * (∑ i ∈ Finset.range N, (i : ℤ)) + B * (N : ℤ) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

lemma sum_range_affine_sq (N : ℕ) (A B : ℤ) :
    (∑ i ∈ Finset.range N, (A * (i : ℤ) + B) ^ 2)
      = A ^ 2 * (∑ i ∈ Finset.range N, (i : ℤ) ^ 2)
        + (2 * A * B) * (∑ i ∈ Finset.range N, (i : ℤ))
        + B ^ 2 * (N : ℤ) := by
  calc
    (∑ i ∈ Finset.range N, (A * (i : ℤ) + B) ^ 2)
        = ∑ i ∈ Finset.range N,
            (A ^ 2 * (i : ℤ) ^ 2 + (2 * A * B) * (i : ℤ) + B ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i ∈ Finset.range N, A ^ 2 * (i : ℤ) ^ 2)
          + (∑ i ∈ Finset.range N, (2 * A * B) * (i : ℤ))
          + (∑ i ∈ Finset.range N, B ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          ring

lemma sum_range_affine_cube (N : ℕ) (A B : ℤ) :
    (∑ i ∈ Finset.range N, (A * (i : ℤ) + B) ^ 3)
      = A ^ 3 * (∑ i ∈ Finset.range N, (i : ℤ) ^ 3)
        + (3 * A ^ 2 * B) * (∑ i ∈ Finset.range N, (i : ℤ) ^ 2)
        + (3 * A * B ^ 2) * (∑ i ∈ Finset.range N, (i : ℤ))
        + B ^ 3 * (N : ℤ) := by
  calc
    (∑ i ∈ Finset.range N, (A * (i : ℤ) + B) ^ 3)
        = ∑ i ∈ Finset.range N,
            (A ^ 3 * (i : ℤ) ^ 3 + (3 * A ^ 2 * B) * (i : ℤ) ^ 2
              + (3 * A * B ^ 2) * (i : ℤ) + B ^ 3) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i ∈ Finset.range N, A ^ 3 * (i : ℤ) ^ 3)
          + (∑ i ∈ Finset.range N, (3 * A ^ 2 * B) * (i : ℤ) ^ 2)
          + (∑ i ∈ Finset.range N, (3 * A * B ^ 2) * (i : ℤ))
          + (∑ i ∈ Finset.range N, B ^ 3) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          ring

lemma diag_sum_one (q : ℕ) (x y : ℤ) :
    2 * (∑ i ∈ Finset.range (q + 1),
        (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ 1)
      = (q : ℤ) * ((q : ℤ) + 1) * (x + y) := by
  have hterm : ∀ i : ℕ,
      (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ 1
        = (x - y) * (i : ℤ) + (y * (q : ℤ)) := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i hi => hterm i)]
  rw [sum_range_affine_one]
  have hS := int_sum_range_id (q + 1)
  push_cast at hS ⊢
  linear_combination (x - y) * hS

lemma diag_sum_sq (q : ℕ) (x y : ℤ) :
    6 * (∑ i ∈ Finset.range (q + 1),
        (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ 2)
      = (q : ℤ) * ((q : ℤ) + 1) *
          (2 * (q : ℤ) * x ^ 2 + 2 * (q : ℤ) * x * y + 2 * (q : ℤ) * y ^ 2
            + x ^ 2 - 2 * x * y + y ^ 2) := by
  have hterm : ∀ i : ℕ,
      (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ 2
        = ((x - y) * (i : ℤ) + (y * (q : ℤ))) ^ 2 := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i hi => hterm i)]
  rw [sum_range_affine_sq]
  have hS1 := int_sum_range_id (q + 1)
  have hS2 := int_sum_range_sq (q + 1)
  push_cast at hS1 hS2 ⊢
  linear_combination
    ((x - y) ^ 2) * hS2 + (6 * (x - y) * (y * (q : ℤ))) * hS1

lemma diag_sum_cube (q : ℕ) (x y : ℤ) :
    4 * (∑ i ∈ Finset.range (q + 1),
        (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ 3)
      = (q : ℤ) ^ 2 * ((q : ℤ) + 1) * (x + y) *
          ((q : ℤ) * x ^ 2 + (q : ℤ) * y ^ 2 + x ^ 2 - 2 * x * y + y ^ 2) := by
  have hterm : ∀ i : ℕ,
      (x * (i : ℤ) + y * ((q : ℤ) - (i : ℤ))) ^ 3
        = ((x - y) * (i : ℤ) + (y * (q : ℤ))) ^ 3 := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i hi => hterm i)]
  rw [sum_range_affine_cube]
  have hS1 := int_sum_range_id (q + 1)
  have hS2 := int_sum_range_sq (q + 1)
  have hS3 := int_sum_range_cube (q + 1)
  push_cast at hS1 hS2 hS3 ⊢
  linear_combination
    ((x - y) ^ 3) * hS3
    + (2 * (x - y) ^ 2 * (y * (q : ℤ))) * hS2
    + (6 * (x - y) * (y * (q : ℤ)) ^ 2) * hS1

end

noncomputable section

lemma triSum_one (q : ℕ) (x y : ℤ) :
    6 * triSum 1 q x y = (q : ℤ) * ((q : ℤ) ^ 2 - 1) * (x + y) := by
  induction q with
  | zero => simp [triSum]
  | succ q ih =>
      rw [triSum_succ, mul_add, ih]
      have hd := diag_sum_one q x y
      push_cast at hd ⊢
      linear_combination 3 * hd

lemma triSum_two (q : ℕ) (x y : ℤ) :
    12 * triSum 2 q x y
      = (q : ℤ) * ((q : ℤ) ^ 2 - 1)
          * ((q : ℤ) * (x ^ 2 + x * y + y ^ 2) - 2 * x * y) := by
  induction q with
  | zero => simp [triSum]
  | succ q ih =>
      rw [triSum_succ, mul_add, ih]
      have hd := diag_sum_sq q x y
      push_cast at hd ⊢
      linear_combination 2 * hd

lemma triSum_three (q : ℕ) (x y : ℤ) :
    120 * triSum 3 q x y
      = (q : ℤ) * ((q : ℤ) ^ 2 - 1) * (x + y)
          * (6 * (q : ℤ) ^ 2 * (x ^ 2 + y ^ 2) - 4 * (x ^ 2 + y ^ 2)
            - 15 * (q : ℤ) * x * y + 10 * x * y) := by
  induction q with
  | zero => simp [triSum]
  | succ q ih =>
      rw [triSum_succ, mul_add, ih]
      have hd := diag_sum_cube q x y
      push_cast at hd ⊢
      linear_combination 30 * hd

end
end NumericalSemigroup.Paper33
