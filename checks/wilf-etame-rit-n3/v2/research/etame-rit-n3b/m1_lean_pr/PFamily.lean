import RITBase

/-!
# Unbalanced two-page sharp family P_r

Formalization on top of `RITBase` (copied from m6 `RITAnalytic.lean`) of the
unbalanced two-page family from `results/etame-rit-n3.md` / `smy29v7ul/m1`:

  P_r = {(i,0,k) : i+k ≤ r} ∪ {(0,j,k) : j+k ≤ r-1}   (r ≥ 2).

Proved here: cardinality r²+r+1, divisor-closedness, |X₁|=3, Dcount=r²+r-3,
corner count 2r, and injectivity of i-(r+1)j-rk mod r²+r+1.
-/

set_option linter.all false

noncomputable section

/-- First page of P_r: page1P (r+1), i.e. `{(i,0,k) : i+k ≤ r}`. -/
def pagePa (r : ℕ) : Finset P3 := page1P (r + 1)

/-- Second page of P_r: page2P r, i.e. `{(0,j,k) : j+k ≤ r-1}`. -/
def pagePb (r : ℕ) : Finset P3 := page2P r

/-- The unbalanced two-page family P_r. -/
def PFam (r : ℕ) : Finset P3 := pagePa r ∪ pagePb r

lemma mem_pagePa {r : ℕ} {u : P3} :
    u ∈ pagePa r ↔ ∃ i k, i < r + 1 ∧ k < r + 1 - i ∧ u = ⟨i, 0, k⟩ := by
  unfold pagePa
  exact mem_page1P

lemma mem_pagePb {r : ℕ} {u : P3} :
    u ∈ pagePb r ↔ ∃ j k, j < r ∧ k < r - j ∧ u = ⟨0, j, k⟩ := by
  unfold pagePb
  exact mem_page2P

lemma mem_pagePa_iff {r : ℕ} {u : P3} :
    u ∈ pagePa r ↔ u.y = 0 ∧ u.x + u.z ≤ r := by
  rw [mem_pagePa]
  constructor
  · rintro ⟨i, k, hi, hk, rfl⟩
    constructor
    · rfl
    · simp
      omega
  · rintro ⟨hy, hxz⟩
    refine ⟨u.x, u.z, ?_, ?_, ?_⟩
    · omega
    · omega
    · apply P3.ext' <;> simp [hy]

lemma mem_pagePb_iff {r : ℕ} (hr : 1 ≤ r) {u : P3} :
    u ∈ pagePb r ↔ u.x = 0 ∧ u.y + u.z ≤ r - 1 := by
  rw [mem_pagePb]
  constructor
  · rintro ⟨j, k, hj, hk, rfl⟩
    constructor
    · rfl
    · simp
      omega
  · rintro ⟨hx, hyz⟩
    refine ⟨u.y, u.z, ?_, ?_, ?_⟩
    · omega
    · omega
    · apply P3.ext' <;> simp [hx]

/-- The new diagonal `{(i,0,r-i) : 0 ≤ i ≤ r}` of the enlarged first page. -/
def roofD (r : ℕ) : Finset P3 :=
  (Finset.range (r + 1)).image (fun i => (⟨i, 0, r - i⟩ : P3))

lemma page1P_succ_eq (r : ℕ) : page1P (r + 1) = page1P r ∪ roofD r := by
  ext u
  rw [mem_page1P, Finset.mem_union, mem_page1P]
  constructor
  · rintro ⟨i, k, hi, hk, rfl⟩
    by_cases hkr : k < r - i
    · left
      exact ⟨i, k, by omega, hkr, rfl⟩
    · right
      rw [roofD, Finset.mem_image]
      refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
      have hki : k = r - i := by omega
      apply P3.ext' <;> simp [hki]
  · intro hu
    rcases hu with ⟨i, k, hi, hk, rfl⟩ | huD
    · exact ⟨i, k, by omega, by omega, rfl⟩
    · rw [roofD, Finset.mem_image] at huD
      obtain ⟨i, hi, rfl⟩ := huD
      refine ⟨i, r - i, ?_, ?_, ?_⟩
      · simp at hi; omega
      · have hir : i ≤ r := by simp at hi; omega
        omega
      · apply P3.ext' <;> simp

lemma roofD_card (r : ℕ) : (roofD r).card = r + 1 := by
  rw [roofD]
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg P3.x h

lemma deg_lt_of_mem_bookP {r : ℕ} {u : P3} (hu : u ∈ bookP r) :
    u.x + u.y + u.z < r := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · obtain ⟨i, k, hi, hk, rfl⟩ := mem_page1P.mp h1
    simp; omega
  · obtain ⟨j, k, hj, hk, rfl⟩ := mem_page2P.mp h2
    simp; omega

lemma roofD_deg (r : ℕ) {u : P3} (hu : u ∈ roofD r) :
    u.x + u.y + u.z = r := by
  rw [roofD, Finset.mem_image] at hu
  obtain ⟨i, hi, rfl⟩ := hu
  simp
  have : i ≤ r := by simpa using Finset.mem_range.mp hi
  omega

lemma bookP_disjoint_roofD (r : ℕ) : Disjoint (bookP r) (roofD r) := by
  rw [Finset.disjoint_left]
  intro u huB huD
  have h1 := deg_lt_of_mem_bookP huB
  have h2 := roofD_deg r huD
  omega

theorem PFam_card (r : ℕ) : (PFam r).card = r * r + r + 1 := by
  have hEq : PFam r = bookP r ∪ roofD r := by
    unfold PFam pagePa pagePb bookP
    rw [page1P_succ_eq r]
    ext u
    simp only [Finset.mem_union]
    tauto
  have hdisj := bookP_disjoint_roofD r
  rw [hEq, Finset.card_union_of_disjoint hdisj, bookP_card, roofD_card]
  ring

lemma PFam_isDivset (r : ℕ) (hr : 1 ≤ r) : IsDivset (PFam r) := by
  constructor
  · apply Finset.mem_union_left
    rw [mem_pagePa_iff]
    simp [pzero]
  · intro u hu v hvle
    rcases Finset.mem_union.mp hu with huA | huB
    · rw [mem_pagePa_iff] at huA
      rcases huA with ⟨hy, hdeg⟩
      rcases hvle with ⟨hx, hy', hz⟩
      have hvy : v.y = 0 := by omega
      have hdegv : v.x + v.z ≤ r := by omega
      exact Finset.mem_union_left _ ((mem_pagePa_iff).mpr ⟨hvy, hdegv⟩)
    · rw [mem_pagePb_iff hr] at huB
      rcases huB with ⟨hx0, hdeg⟩
      rcases hvle with ⟨hx, hy', hz⟩
      have hvx : v.x = 0 := by omega
      have hdegv : v.y + v.z ≤ r - 1 := by omega
      exact Finset.mem_union_right _ ((mem_pagePb_iff hr).mpr ⟨hvx, hdegv⟩)


lemma PFam_n1 (r : ℕ) (hr : 2 ≤ r) : n1 (PFam r) = 3 := by
  classical
  let e1 : P3 := ⟨1, 0, 0⟩
  let e2 : P3 := ⟨0, 1, 0⟩
  let e3 : P3 := ⟨0, 0, 1⟩
  have he1 : e1 ∈ PFam r := by
    apply Finset.mem_union_left
    rw [mem_pagePa_iff]
    simp [e1]; omega
  have he2 : e2 ∈ PFam r := by
    apply Finset.mem_union_right
    rw [mem_pagePb_iff (by omega : 1 ≤ r)]
    simp [e2]; omega
  have he3 : e3 ∈ PFam r := by
    apply Finset.mem_union_left
    rw [mem_pagePa_iff]
    simp [e3]; omega
  have hset : (PFam r).filter (fun u => u.x + u.y + u.z = 1) = {e1, e2, e3} := by
    ext u
    constructor
    · intro hu
      obtain ⟨huX, hdeg⟩ := Finset.mem_filter.mp hu
      have hcases : (u.x = 1 ∧ u.y = 0 ∧ u.z = 0) ∨ (u.x = 0 ∧ u.y = 1 ∧ u.z = 0) ∨
          (u.x = 0 ∧ u.y = 0 ∧ u.z = 1) := by omega
      rcases hcases with h | h | h
      · have hu' : u = e1 := by apply P3.ext' <;> simp [e1, h.1, h.2.1, h.2.2]
        simp [hu']
      · have hu' : u = e2 := by apply P3.ext' <;> simp [e2, h.1, h.2.1, h.2.2]
        simp [hu']
      · have hu' : u = e3 := by apply P3.ext' <;> simp [e3, h.1, h.2.1, h.2.2]
        simp [hu']
    · intro hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he1, by simp [e1]⟩
      · exact Finset.mem_filter.mpr ⟨he2, by simp [e2]⟩
      · exact Finset.mem_filter.mpr ⟨he3, by simp [e3]⟩
  have hcard : ((PFam r).filter (fun u => u.x + u.y + u.z = 1)).card = 3 := by
    rw [hset]; simp [e1, e2, e3]
  simpa [n1] using hcard

lemma PFam_Dcount (r : ℕ) (hr : 2 ≤ r) : Dcount (PFam r) = r * r + r - 3 := by
  have hdiv := PFam_isDivset r (by omega)
  have hpart := card_degree_partition hdiv
  have hcard := PFam_card r
  have hn1 := PFam_n1 r hr
  omega

lemma PFam_deg_le {r : ℕ} {u : P3} (hu : u ∈ PFam r) :
    u.x + u.y + u.z ≤ r := by
  rcases Finset.mem_union.mp hu with huA | huB
  · rw [mem_pagePa_iff] at huA
    rcases huA with ⟨hy, hxz⟩
    omega
  · obtain ⟨j, k, hj, hk, rfl⟩ := mem_pagePb.mp huB
    simp; omega

lemma PFam_corners_iff {r : ℕ} (hr : 2 ≤ r) {u : P3} :
    u ∈ corners (PFam r) ↔
      (u.y = 0 ∧ u.x + u.z = r) ∨ (u.x = 0 ∧ 1 ≤ u.y ∧ u.y + u.z = r - 1) := by
  have hr1 : 1 ≤ r := by omega
  constructor
  · intro hc
    rw [mem_corners] at hc
    obtain ⟨huX, hu0, hmax⟩ := hc
    rcases Finset.mem_union.mp huX with huA | huB
    · rw [mem_pagePa_iff] at huA
      rcases huA with ⟨hy, hdeg⟩
      left
      refine ⟨hy, ?_⟩
      by_contra hne
      have hlt : u.x + u.z < r := by omega
      let v : P3 := ⟨u.x + 1, 0, u.z⟩
      have hv : v ∈ PFam r := by
        apply Finset.mem_union_left
        rw [mem_pagePa_iff]
        simp only [v, P3.y, P3.x, P3.z]
        exact ⟨trivial, by omega⟩
      have hle : ple u v := by
        simp only [ple, v, P3.y, P3.x, P3.z]
        omega
      have heq := hmax v hv hle
      have hxeq : u.x + 1 = u.x := by simpa [v] using congrArg P3.x heq
      omega
    · rw [mem_pagePb_iff hr1] at huB
      rcases huB with ⟨hx, hdeg⟩
      by_cases hy0 : u.y = 0
      · exfalso
        have hu_eq : u = ⟨0, 0, u.z⟩ := by apply P3.ext' <;> simp [hx, hy0]
        let v : P3 := ⟨0, 0, u.z + 1⟩
        have hv : v ∈ PFam r := by
          apply Finset.mem_union_left
          rw [mem_pagePa_iff]
          simp only [v, P3.y, P3.x, P3.z]
          exact ⟨trivial, by omega⟩
        have hle : ple u v := by
          rw [hu_eq]
          simp only [ple, v, P3.y, P3.x, P3.z]
          omega
        have heq := hmax v hv hle
        have hzeq : u.z + 1 = u.z := by
          have := congrArg P3.z heq
          simpa [v] using this
        omega
      · right
        refine ⟨hx, by omega, ?_⟩
        by_contra hne
        have hlt : u.y + u.z < r - 1 := by omega
        let v : P3 := ⟨0, u.y + 1, u.z⟩
        have hv : v ∈ PFam r := by
          apply Finset.mem_union_right
          rw [mem_pagePb_iff hr1]
          simp only [v, P3.y, P3.x, P3.z]
          exact ⟨trivial, by omega⟩
        have hle : ple u v := by
          simp only [ple, v, P3.y, P3.x, P3.z]
          omega
        have heq := hmax v hv hle
        have hyeq : u.y + 1 = u.y := by
          have := congrArg P3.y heq
          simpa [v] using this
        omega
  · intro hcases
    rw [mem_corners]
    rcases hcases with ⟨hy, hdeg⟩ | ⟨hx, hy1, hdeg⟩
    · refine ⟨?_, ?_, ?_⟩
      · apply Finset.mem_union_left
        rw [mem_pagePa_iff]
        exact ⟨hy, by omega⟩
      · intro hzero
        rw [hzero] at hdeg
        simp [pzero] at hdeg
        omega
      · intro v hvX huv
        by_contra hne
        have hlt := pdeg_lt_of_ple_ne huv (Ne.symm hne)
        have hvle := PFam_deg_le hvX
        omega
    · refine ⟨?_, ?_, ?_⟩
      · apply Finset.mem_union_right
        rw [mem_pagePb_iff hr1]
        exact ⟨hx, by omega⟩
      · intro hzero
        rw [hzero] at hy1
        simp [pzero] at hy1
      · intro v hvX huv
        by_contra hne
        have hlt := pdeg_lt_of_ple_ne huv (Ne.symm hne)
        have hu_deg : u.x + u.y + u.z = r - 1 := by omega
        have hv_deg : r - 1 < v.x + v.y + v.z := by omega
        rcases Finset.mem_union.mp hvX with hvA | hvB
        · rw [mem_pagePa_iff] at hvA
          rcases hvA with ⟨hvy, _⟩
          rcases huv with ⟨hux, huy, huz⟩
          omega
        · rw [mem_pagePb_iff hr1] at hvB
          rcases hvB with ⟨hvx, hvdeg⟩
          omega

/-- The `r-1` non-axis corners on the second page. -/
def BCorner (r : ℕ) : Finset P3 :=
  (Finset.Ico 1 r).image (fun j => (⟨0, j, r - 1 - j⟩ : P3))

lemma PFam_corners (r : ℕ) (hr : 2 ≤ r) : (corners (PFam r)).card = 2 * r := by
  classical
  let Bcorn : Finset P3 := BCorner r
  have hEq : corners (PFam r) = roofD r ∪ Bcorn := by
    ext u
    rw [PFam_corners_iff hr, Finset.mem_union]
    constructor
    · rintro (⟨hy, hdeg⟩ | ⟨hx, hy1, hdeg⟩)
      · left
        simp only [roofD]
        rw [Finset.mem_image]
        refine ⟨u.x, Finset.mem_range.mpr (by omega), ?_⟩
        apply P3.ext' <;> simp [hy] <;> omega
      · right
        simp only [Bcorn, BCorner]
        rw [Finset.mem_image]
        refine ⟨u.y, Finset.mem_Ico.mpr ⟨hy1, by omega⟩, ?_⟩
        apply P3.ext' <;> simp [hx] <;> omega
    · intro h
      rcases h with hD | hB
      · left
        simp only [roofD] at hD
        rw [Finset.mem_image] at hD
        obtain ⟨i, hi, rfl⟩ := hD
        have hir : i ≤ r := by simpa using Finset.mem_range.mp hi
        simp
        omega
      · right
        simp only [Bcorn, BCorner] at hB ⊢
        rw [Finset.mem_image] at hB
        obtain ⟨j, hj, rfl⟩ := hB
        rw [Finset.mem_Ico] at hj
        simp
        omega
  have hDisj : Disjoint (roofD r) Bcorn := by
    rw [Finset.disjoint_left]
    intro u huD huB
    simp only [roofD] at huD
    rw [Finset.mem_image] at huD
    obtain ⟨i, hi, rfl⟩ := huD
    simp only [Bcorn, BCorner] at huB
    rw [Finset.mem_image] at huB
    obtain ⟨j, hj, hjEq⟩ := huB
    have h := congrArg P3.y hjEq
    simp at h
    rw [Finset.mem_Ico] at hj
    omega
  have hBcard : Bcorn.card = r - 1 := by
    simp only [Bcorn, BCorner]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact congrArg P3.y hab
  rw [hEq, Finset.card_union_of_disjoint hDisj, roofD_card, hBcard]
  omega


/-- The integer linear form `i - (r+1)j - r k` defining the P_r injection. -/
def pphiInt (r : ℕ) (u : P3) : ℤ :=
  (u.x : ℤ) - ((r : ℤ) + 1) * (u.y : ℤ) - (r : ℤ) * (u.z : ℤ)

def pphiMod (r : ℕ) (u : P3) : ZMod (r * r + r + 1) :=
  (pphiInt r u : ZMod (r * r + r + 1))

/-- Value on page A: `x - r z` (when `y = 0`). -/
def valA (r : ℕ) (u : P3) : ℤ :=
  (u.x : ℤ) - (r : ℤ) * (u.z : ℤ)

/-- Value on page B: `-r(y+z) - y` (when `x = 0`). -/
def valB (r : ℕ) (u : P3) : ℤ :=
  -((r : ℤ) * ((u.y + u.z : ℕ) : ℤ) + (u.y : ℤ))

lemma pphiInt_eq_valA {r : ℕ} {u : P3} (hy : u.y = 0) :
    pphiInt r u = valA r u := by
  unfold pphiInt valA
  rw [hy]
  simp

lemma pphiInt_eq_valB {r : ℕ} {u : P3} (hx : u.x = 0) :
    pphiInt r u = valB r u := by
  unfold pphiInt valB
  rw [hx]
  have hcast : ((u.y + u.z : ℕ) : ℤ) = (u.y : ℤ) + (u.z : ℤ) := by push_cast; ring
  rw [hcast]
  ring

lemma zmod_int_eq_of_bounds {m : ℕ} (hm : 0 < m) {a b : ℤ}
    (h : (a : ZMod m) = (b : ZMod m))
    (hlo : -((m : ℤ)) < a - b) (hhi : a - b < (m : ℤ)) : a = b := by
  have hmod : a ≡ b [ZMOD (m : ℤ)] := (ZMod.intCast_eq_intCast_iff a b m).mp h
  have hdvd : (m : ℤ) ∣ b - a := Int.modEq_iff_dvd.mp hmod
  rcases hdvd with ⟨k, hk⟩
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hk_lt : k < 1 := by
    have hb : b - a < (m : ℤ) := by linarith
    have h1 : (m : ℤ) * k < (m : ℤ) * 1 := by
      rw [← hk]; simpa using hb
    have := (mul_lt_mul_iff_right₀ hmZ).mp h1
    simpa using this
  have hk_gt : -1 < k := by
    have hb : -((m : ℤ)) < b - a := by linarith
    have h1 : (m : ℤ) * (-1) < (m : ℤ) * k := by
      rw [← hk]; simpa using hb
    have := (mul_lt_mul_iff_right₀ hmZ).mp h1
    simpa using this
  have hk0 : k = 0 := by omega
  rw [hk0] at hk
  linarith

lemma valA_bounds {r : ℕ} {u : P3} (hy : u.y = 0) (hxz : u.x + u.z ≤ r) :
    -((r : ℤ) * (r : ℤ)) ≤ valA r u ∧ valA r u ≤ (r : ℤ) := by
  have hyZ : (u.y : ℤ) = 0 := by simp [hy]
  have hx0 : (0 : ℤ) ≤ (u.x : ℤ) := by exact_mod_cast Nat.zero_le u.x
  have hz0 : (0 : ℤ) ≤ (u.z : ℤ) := by exact_mod_cast Nat.zero_le u.z
  have hr0 : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
  have hxzZ : (u.x : ℤ) + (u.z : ℤ) ≤ (r : ℤ) := by exact_mod_cast hxz
  have hxr : (u.x : ℤ) ≤ (r : ℤ) := by omega
  have hzr : (u.z : ℤ) ≤ (r : ℤ) := by omega
  have hprod_le : (r : ℤ) * (u.z : ℤ) ≤ (r : ℤ) * (r : ℤ) :=
    mul_le_mul_of_nonneg_left hzr hr0
  have hprod0 : (0 : ℤ) ≤ (r : ℤ) * (u.z : ℤ) := mul_nonneg hr0 hz0
  unfold valA
  constructor <;> nlinarith

lemma valB_bounds {r : ℕ} (hr : 1 ≤ r) {u : P3} (hx : u.x = 0)
    (hyz : u.y + u.z ≤ r - 1) :
    -((r : ℤ) * (r : ℤ) - 1) ≤ valB r u ∧ valB r u ≤ 0 := by
  have hxZ : (u.x : ℤ) = 0 := by simp [hx]
  have hy0 : (0 : ℤ) ≤ (u.y : ℤ) := by exact_mod_cast Nat.zero_le u.y
  have hz0 : (0 : ℤ) ≤ (u.z : ℤ) := by exact_mod_cast Nat.zero_le u.z
  have hr0 : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
  have hyzZ : (u.y : ℤ) + (u.z : ℤ) ≤ (r : ℤ) - 1 := by
    have h1 : ((u.y + u.z : ℕ) : ℤ) ≤ ((r - 1 : ℕ) : ℤ) := by exact_mod_cast hyz
    have h2 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
      rw [Nat.cast_sub hr]
      norm_num
    have h3 : ((u.y + u.z : ℕ) : ℤ) = (u.y : ℤ) + (u.z : ℤ) := by push_cast; ring
    omega
  have hy_le : (u.y : ℤ) ≤ (r : ℤ) - 1 := by omega
  have hsum_nonneg : 0 ≤ (u.y : ℤ) + (u.z : ℤ) := by omega
  have hsum_le : (u.y : ℤ) + (u.z : ℤ) ≤ (r : ℤ) - 1 := hyzZ
  have hmul : (r : ℤ) * ((u.y : ℤ) + (u.z : ℤ)) ≤ (r : ℤ) * ((r : ℤ) - 1) :=
    mul_le_mul_of_nonneg_left hsum_le hr0
  have hcast : ((u.y + u.z : ℕ) : ℤ) = (u.y : ℤ) + (u.z : ℤ) := by push_cast; ring
  unfold valB
  rw [hcast]
  constructor <;> nlinarith


lemma valA_inj_on_pagePa {r : ℕ} (hr : 1 ≤ r) {u v : P3}
    (hyu : u.y = 0) (hxu : u.x + u.z ≤ r)
    (hyv : v.y = 0) (hxv : v.x + v.z ≤ r)
    (h : valA r u = valA r v) : u = v := by
  have hZ : (u.x : ℤ) - (r : ℤ) * (u.z : ℤ) = (v.x : ℤ) - (r : ℤ) * (v.z : ℤ) := by
    unfold valA at h; exact h
  have hEqNat : u.x + r * v.z = v.x + r * u.z := by
    have hZ2 : ((u.x + r * v.z : ℕ) : ℤ) = ((v.x + r * u.z : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hZ2
  have hzu : u.z = v.z := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : 1 ≤ v.z - u.z := by omega
      have hru : r * v.z = r * u.z + r * (v.z - u.z) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have hvx : v.x = u.x + r * (v.z - u.z) := by
        rw [hru] at hEqNat
        omega
      have hrd : r ≤ r * (v.z - u.z) := by
        simpa using Nat.mul_le_mul_left r hd
      have hvx_ge : r ≤ v.x := by omega
      have hvz1 : 1 ≤ v.z := by omega
      omega
    · have hd : 1 ≤ u.z - v.z := by omega
      have hru : r * u.z = r * v.z + r * (u.z - v.z) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have hux : u.x = v.x + r * (u.z - v.z) := by
        rw [hru] at hEqNat
        omega
      have hrd : r ≤ r * (u.z - v.z) := by
        simpa using Nat.mul_le_mul_left r hd
      have hux_ge : r ≤ u.x := by omega
      have huz1 : 1 ≤ u.z := by omega
      omega
  have hxu_eq : u.x = v.x := by
    rw [hzu] at hEqNat
    omega
  apply P3.ext'
  · exact hxu_eq
  · exact hyu.trans hyv.symm
  · exact hzu

lemma valB_inj_on_pagePb {r : ℕ} (hr : 1 ≤ r) {u v : P3}
    (hxu : u.x = 0) (hyzu : u.y + u.z ≤ r - 1)
    (hxv : v.x = 0) (hyzv : v.y + v.z ≤ r - 1)
    (h : valB r u = valB r v) : u = v := by
  have hrpos : 0 < r := by omega
  have hEqNat : r * (u.y + u.z) + u.y = r * (v.y + v.z) + v.y := by
    have hZ : ((r * (u.y + u.z) + u.y : ℕ) : ℤ) =
        ((r * (v.y + v.z) + v.y : ℕ) : ℤ) := by
      unfold valB at h
      push_cast at h ⊢
      linarith
    exact_mod_cast hZ
  have hy : u.y = v.y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- v.y > u.y  =>  v.y + v.z < u.y + u.z, then v.y >= r
      have hltm : r * (v.y + v.z) < r * (u.y + u.z) := by omega
      have htlt : v.y + v.z < u.y + u.z := Nat.lt_of_mul_lt_mul_left hltm
      have hd : 1 ≤ (u.y + u.z) - (v.y + v.z) := by omega
      have hru : r * (u.y + u.z) =
          r * (v.y + v.z) + r * ((u.y + u.z) - (v.y + v.z)) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have hvy : v.y = u.y + r * ((u.y + u.z) - (v.y + v.z)) := by
        rw [hru] at hEqNat
        omega
      have hrd : r ≤ r * ((u.y + u.z) - (v.y + v.z)) := by
        simpa using Nat.mul_le_mul_left r hd
      have hvy_ge : r ≤ v.y := by omega
      have hvy_le : v.y ≤ r - 1 := by omega
      omega
    · -- u.y > v.y  =>  u.y + u.z < v.y + v.z, then u.y >= r
      have hltm : r * (u.y + u.z) < r * (v.y + v.z) := by omega
      have htlt : u.y + u.z < v.y + v.z := Nat.lt_of_mul_lt_mul_left hltm
      have hd : 1 ≤ (v.y + v.z) - (u.y + u.z) := by omega
      have hru : r * (v.y + v.z) =
          r * (u.y + u.z) + r * ((v.y + v.z) - (u.y + u.z)) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have huy : u.y = v.y + r * ((v.y + v.z) - (u.y + u.z)) := by
        rw [hru] at hEqNat
        omega
      have hrd : r ≤ r * ((v.y + v.z) - (u.y + u.z)) := by
        simpa using Nat.mul_le_mul_left r hd
      have huy_ge : r ≤ u.y := by omega
      have huy_le : u.y ≤ r - 1 := by omega
      omega
  have ht : u.y + u.z = v.y + v.z := by
    have h' := hEqNat
    rw [hy] at h'
    have hmul : r * (u.y + u.z) = r * (v.y + v.z) := by omega
    exact Nat.mul_left_cancel hrpos hmul
  have hz : u.z = v.z := by omega
  apply P3.ext'
  · exact hxu.trans hxv.symm
  · exact hy
  · exact hz

lemma cross_page_eq {r : ℕ} (hr : 1 ≤ r) {u v : P3}
    (hyu : u.y = 0) (hxu : u.x + u.z ≤ r)
    (hxv : v.x = 0) (hyzv : v.y + v.z ≤ r - 1)
    (h : valA r u = valB r v) : u = v := by
  have hrpos : 0 < r := by omega
  have hEqNat : u.x + v.y + r * (v.y + v.z) = r * u.z := by
    have hZ : ((u.x + v.y + r * (v.y + v.z) : ℕ) : ℤ) = ((r * u.z : ℕ) : ℤ) := by
      unfold valA valB at h
      push_cast at h ⊢
      linarith
    exact_mod_cast hZ
  set t : ℕ := v.y + v.z with htdef
  have hEqNat' : u.x + v.y + r * t = r * u.z := hEqNat
  have hrt_le : r * t ≤ r * u.z := by omega
  have ht_le : t ≤ u.z := Nat.le_of_mul_le_mul_left hrt_le hrpos
  set d : ℕ := u.z - t with hddef
  have huz_eq : u.z = t + d := by omega
  have hru : r * u.z = r * t + r * d := by
    rw [huz_eq, Nat.mul_add]
  have hxy : u.x + v.y = r * d := by
    rw [hru] at hEqNat'
    omega
  have hd0 : d = 0 := by
    by_contra hne
    have hd1 : 1 ≤ d := by omega
    have hrd : r ≤ r * d := by
      simpa using Nat.mul_le_mul_left r hd1
    have hyt : v.y ≤ v.y + v.z := by omega
    have hxyd : u.x + v.y + d ≤ r := by omega
    omega
  rw [hd0] at hxy
  have hx0 : u.x = 0 := by omega
  have hy0 : v.y = 0 := by omega
  have hz_eq : u.z = v.z := by
    rw [hd0] at huz_eq
    omega
  apply P3.ext'
  · exact hx0.trans hxv.symm
  · exact hyu.trans hy0.symm
  · exact hz_eq


theorem PFam_injective (r : ℕ) (hr : 2 ≤ r) :
    Set.InjOn (fun u => pphiMod r u) (PFam r : Set P3) := by
  intro u hu v hv heq
  have huX := Finset.mem_coe.mp hu
  have hvX := Finset.mem_coe.mp hv
  have hr1 : 1 ≤ r := by omega
  have hm : 0 < r * r + r + 1 := by
    have h1 : 0 < r := by omega
    have h2 : 0 < r * r := Nat.mul_pos h1 h1
    omega
  have hmZ : ((r * r + r + 1 : ℕ) : ℤ) = (r : ℤ) * (r : ℤ) + (r : ℤ) + 1 := by
    push_cast; ring
  have heq' : (pphiInt r u : ZMod (r * r + r + 1)) = (pphiInt r v : ZMod (r * r + r + 1)) := heq
  rcases Finset.mem_union.mp huX with huA | huB
  · rw [mem_pagePa_iff] at huA
    rcases Finset.mem_union.mp hvX with hvA | hvB
    · -- A-A
      rw [mem_pagePa_iff] at hvA
      have hbu := valA_bounds huA.1 huA.2
      have hbv := valA_bounds hvA.1 hvA.2
      have hInt : pphiInt r u = pphiInt r v := by
        apply zmod_int_eq_of_bounds hm heq'
        · rw [pphiInt_eq_valA huA.1, pphiInt_eq_valA hvA.1, hmZ]
          nlinarith [hbu.1, hbu.2, hbv.1, hbv.2]
        · rw [pphiInt_eq_valA huA.1, pphiInt_eq_valA hvA.1, hmZ]
          nlinarith [hbu.1, hbu.2, hbv.1, hbv.2]
      have hval : valA r u = valA r v := by
        rw [← pphiInt_eq_valA huA.1, ← pphiInt_eq_valA hvA.1]
        exact hInt
      exact valA_inj_on_pagePa hr1 huA.1 huA.2 hvA.1 hvA.2 hval
    · -- A-B
      rw [mem_pagePb_iff hr1] at hvB
      have hbu := valA_bounds huA.1 huA.2
      have hbv := valB_bounds hr1 hvB.1 hvB.2
      have hInt : pphiInt r u = pphiInt r v := by
        apply zmod_int_eq_of_bounds hm heq'
        · rw [pphiInt_eq_valA huA.1, pphiInt_eq_valB hvB.1, hmZ]
          nlinarith [hbu.1, hbu.2, hbv.1, hbv.2]
        · rw [pphiInt_eq_valA huA.1, pphiInt_eq_valB hvB.1, hmZ]
          nlinarith [hbu.1, hbu.2, hbv.1, hbv.2]
      have hval : valA r u = valB r v := by
        rw [← pphiInt_eq_valA huA.1, ← pphiInt_eq_valB hvB.1]
        exact hInt
      exact cross_page_eq hr1 huA.1 huA.2 hvB.1 hvB.2 hval
  · rw [mem_pagePb_iff hr1] at huB
    rcases Finset.mem_union.mp hvX with hvA | hvB
    · -- B-A
      rw [mem_pagePa_iff] at hvA
      have hbu := valB_bounds hr1 huB.1 huB.2
      have hbv := valA_bounds hvA.1 hvA.2
      have hInt : pphiInt r u = pphiInt r v := by
        apply zmod_int_eq_of_bounds hm heq'
        · rw [pphiInt_eq_valB huB.1, pphiInt_eq_valA hvA.1, hmZ]
          nlinarith [hbu.1, hbu.2, hbv.1, hbv.2]
        · rw [pphiInt_eq_valB huB.1, pphiInt_eq_valA hvA.1, hmZ]
          nlinarith [hbu.1, hbu.2, hbv.1, hbv.2]
      have hval : valB r u = valA r v := by
        rw [← pphiInt_eq_valB huB.1, ← pphiInt_eq_valA hvA.1]
        exact hInt
      have hvu := cross_page_eq hr1 hvA.1 hvA.2 huB.1 huB.2 hval.symm
      exact hvu.symm
    · -- B-B
      rw [mem_pagePb_iff hr1] at hvB
      have hbu := valB_bounds hr1 huB.1 huB.2
      have hbv := valB_bounds hr1 hvB.1 hvB.2
      have hInt : pphiInt r u = pphiInt r v := by
        apply zmod_int_eq_of_bounds hm heq'
        · rw [pphiInt_eq_valB huB.1, pphiInt_eq_valB hvB.1, hmZ]
          nlinarith [hbu.1, hbu.2, hbv.1, hbv.2]
        · rw [pphiInt_eq_valB huB.1, pphiInt_eq_valB hvB.1, hmZ]
          nlinarith [hbu.1, hbu.2, hbv.1, hbv.2]
      have hval : valB r u = valB r v := by
        rw [← pphiInt_eq_valB huB.1, ← pphiInt_eq_valB hvB.1]
        exact hInt
      exact valB_inj_on_pagePb hr1 huB.1 huB.2 hvB.1 hvB.2 hval

end

#print axioms PFam_card
#print axioms PFam_isDivset
#print axioms PFam_n1
#print axioms PFam_Dcount
#print axioms PFam_corners
#print axioms PFam_injective
