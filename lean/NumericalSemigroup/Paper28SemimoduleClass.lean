import NumericalSemigroup.Paper28SemimoduleBase

namespace Paper28
open NumericalSemigroup
namespace Semimodule

attribute [local instance] Classical.propDecidable

lemma card_finset_pair_nat (a b : ℕ) (h : a ≠ b) : ({a, b} : Finset ℕ).card = 2 :=
  Finset.card_pair h

lemma Wmod_nonneg_of_mult3_frob2 (Γ : NS) (hm : Γ.mult = 3) (hF : Γ.frob = 2)
    (D : Semimodule Γ) (hproper : D.IsProper) : 0 ≤ D.Wmod := by
  classical
  have hΓmem : ∀ n : ℕ, n ∈ Γ ↔ n = 0 ∨ 3 ≤ n :=
    fun n => mem_of_mult3_frob2 Γ hm hF (n := n)
  have h0Γ : (0 : ℕ) ∈ Γ := by
    change 0 ∈ Γ.carrier
    exact Γ.zero_mem
  have h0irr : (0 : ℕ) ∈ D.irreducibles := by
    rw [D.mem_irreducibles]
    refine ⟨D.mem_zero, ?_⟩
    intro y hy γ hγ hpos hEq
    omega
  have hI_sub : D.irreducibles ⊆ ({0, 1, 2} : Finset ℕ) := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxgap : x ∉ Γ := D.irreducible_gap hx hx0
      have hxlt : x < 3 := by
        by_contra hge
        have hx3 : 3 ≤ x := by omega
        exact hxgap ((hΓmem x).2 (Or.inr hx3))
      have hx12 : x = 1 ∨ x = 2 := by omega
      rcases hx12 with rfl | rfl <;> simp
  have hSsub : (D.irreducibles.erase 0) ⊆ ({1, 2} : Finset ℕ) := by
    intro x hx
    have hx' := Finset.mem_of_mem_erase hx
    have hs := hI_sub hx'
    simp at hs ⊢
    rcases hs with rfl | rfl | rfl
    · exact absurd rfl (Finset.ne_of_mem_erase hx)
    · simp
    · simp
  have hSne : (D.irreducibles.erase 0).Nonempty := by
    rcases (proper_iff_nonzero_irreducible D).1 hproper with ⟨g, hg, hg0⟩
    exact ⟨g, Finset.mem_erase.mpr ⟨hg0, hg⟩⟩
  by_cases h1 : 1 ∈ D.irreducibles.erase 0
  · by_cases h2 : 2 ∈ D.irreducibles.erase 0
    · -- I = {0,1,2}
      have hirr : D.irreducibles = {0, 1, 2} := by
        ext x
        constructor
        · intro hx
          have := hI_sub hx
          simpa using this
        · intro hx
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact h0irr
          · exact Finset.mem_of_mem_erase h1
          · exact Finset.mem_of_mem_erase h2
      have hmemD : ∀ x, x ∈ D := by
        intro x
        rw [D.mem_iff_exists_irreducible_add, hirr]
        by_cases hx0 : x = 0
        · exact ⟨0, by simp, 0, h0Γ, by omega⟩
        by_cases hx1 : x = 1
        · exact ⟨1, by simp, 0, h0Γ, by omega⟩
        by_cases hx2 : x = 2
        · exact ⟨2, by simp, 0, h0Γ, by omega⟩
        have hx3 : 3 ≤ x := by omega
        have hxΓ : x ∈ Γ := (hΓmem x).2 (Or.inr hx3)
        exact ⟨0, by simp, x, hxΓ, by omega⟩
      have hDc : D.c = 0 := by
        have htail : ∀ n : ℕ, 0 ≤ n → n ∈ D := fun n _ => hmemD n
        have hc : D.c ≤ 0 := by
          unfold c
          exact Nat.find_min' D.exists_tail htail
        omega
      have hDdelta : D.delta = 0 := by
        unfold Semimodule.delta
        rw [hDc]
        simp
      have he : D.eMod = 3 := by
        unfold eMod
        rw [hirr]
        decide
      rw [Wmod, he, hDdelta, hDc]
      norm_num
    · -- I = {0,1}
      have hirr : D.irreducibles = {0, 1} := by
        ext x
        constructor
        · intro hx
          have hxsub := hI_sub hx
          simp at hxsub ⊢
          rcases hxsub with rfl | rfl | rfl
          · simp
          · simp
          · exfalso
            have hx2e : 2 ∈ D.irreducibles.erase 0 := Finset.mem_erase.mpr ⟨by norm_num, hx⟩
            exact h2 hx2e
        · intro hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h0irr
          · exact Finset.mem_of_mem_erase h1
      have hmemD : ∀ x, x ∈ D ↔ x ≠ 2 := by
        intro x
        rw [D.mem_iff_exists_irreducible_add, hirr]
        constructor
        · rintro ⟨i, hi, γ, hγ, rfl⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · have hγ' := (hΓmem γ).1 hγ
            rcases hγ' with rfl | hγ3 <;> omega
          · have hγ' := (hΓmem γ).1 hγ
            rcases hγ' with rfl | hγ3 <;> omega
        · intro hne
          by_cases hx0 : x = 0
          · exact ⟨0, by simp, 0, h0Γ, by omega⟩
          by_cases hx1 : x = 1
          · exact ⟨1, by simp, 0, h0Γ, by omega⟩
          have hx3 : 3 ≤ x := by omega
          have hxΓ : x ∈ Γ := (hΓmem x).2 (Or.inr hx3)
          exact ⟨0, by simp, x, hxΓ, by omega⟩
      have hDc : D.c = 3 := by
        have htail : ∀ n : ℕ, 3 ≤ n → n ∈ D := by
          intro n hn; rw [hmemD]; omega
        have hc_le : D.c ≤ 3 := by
          unfold c
          exact Nat.find_min' D.exists_tail htail
        have hc_ge : 3 ≤ D.c := by
          by_contra hnot
          have hcle : D.c ≤ 2 := by omega
          have h2mem := D.mem_of_c_le hcle
          rw [hmemD] at h2mem
          exact h2mem rfl
        omega
      have hDdelta : D.delta = 2 := by
        unfold Semimodule.delta
        rw [hDc]
        have hset : (Finset.range 3).filter (fun n => n ∈ D) = {0, 1} := by
          ext n
          rw [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, hmemD]
          omega
        rw [hset]
        decide
      have he : D.eMod = 2 := by
        unfold eMod
        rw [hirr]
        decide
      rw [Wmod, he, hDdelta, hDc]
      norm_num
  · by_cases h2 : 2 ∈ D.irreducibles.erase 0
    · -- I = {0,2}
      have hirr : D.irreducibles = {0, 2} := by
        ext x
        constructor
        · intro hx
          have hxsub := hI_sub hx
          simp at hxsub ⊢
          rcases hxsub with rfl | rfl | rfl
          · simp
          · exfalso
            have hx1e : 1 ∈ D.irreducibles.erase 0 := Finset.mem_erase.mpr ⟨by norm_num, hx⟩
            exact h1 hx1e
          · simp
        · intro hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h0irr
          · exact Finset.mem_of_mem_erase h2
      have hmemD : ∀ x, x ∈ D ↔ x ≠ 1 := by
        intro x
        rw [D.mem_iff_exists_irreducible_add, hirr]
        constructor
        · rintro ⟨i, hi, γ, hγ, rfl⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · have hγ' := (hΓmem γ).1 hγ
            rcases hγ' with rfl | hγ3 <;> omega
          · have hγ' := (hΓmem γ).1 hγ
            rcases hγ' with rfl | hγ3 <;> omega
        · intro hne
          by_cases hx0 : x = 0
          · exact ⟨0, by simp, 0, h0Γ, by omega⟩
          by_cases hx2 : x = 2
          · exact ⟨2, by simp, 0, h0Γ, by omega⟩
          have hx3 : 3 ≤ x := by omega
          have hxΓ : x ∈ Γ := (hΓmem x).2 (Or.inr hx3)
          exact ⟨0, by simp, x, hxΓ, by omega⟩
      have hDc : D.c = 2 := by
        have htail : ∀ n : ℕ, 2 ≤ n → n ∈ D := by
          intro n hn; rw [hmemD]; omega
        have hc_le : D.c ≤ 2 := by
          unfold c
          exact Nat.find_min' D.exists_tail htail
        have hc_ge : 2 ≤ D.c := by
          by_contra hnot
          have hcle : D.c ≤ 1 := by omega
          have h1mem := D.mem_of_c_le hcle
          rw [hmemD] at h1mem
          exact h1mem rfl
        omega
      have hDdelta : D.delta = 1 := by
        unfold Semimodule.delta
        rw [hDc]
        have hset : (Finset.range 2).filter (fun n => n ∈ D) = {0} := by
          ext n
          rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hmemD]
          omega
        rw [hset]
        decide
      have he : D.eMod = 2 := by
        unfold eMod
        rw [hirr]
        decide
      rw [Wmod, he, hDdelta, hDc]
      norm_num
    · exfalso
      apply Finset.not_nonempty_iff_eq_empty.mpr ?_ hSne
      ext x
      constructor
      · intro hx
        have hx' := hSsub hx
        simp at hx' ⊢
        rcases hx' with rfl | rfl
        · exact absurd hx h1
        · exact absurd hx h2
      · simp



lemma div_two_eq_of_mod_two_eq_one {n : ℕ} (h : n % 2 = 1) :
    n = 2 * (n / 2) + 1 := by
  have hd := Nat.div_add_mod n 2
  rw [h] at hd
  omega

lemma mult2_even_mem (Γ : NS) (hm : Γ.mult = 2) {n : ℕ} (heven : n % 2 = 0) :
    n ∈ Γ := by
  have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
  rcases hdvd with ⟨k, hk⟩
  have h := Γ.mul_mult_mem k
  rw [hm] at h
  rw [hk]
  simpa [Nat.mul_comm] using h

lemma mult2_gap_odd (Γ : NS) (hm : Γ.mult = 2) {n : ℕ} (hn : n ∉ Γ) :
    n % 2 = 1 := by
  have hlt := Nat.mod_lt n (by norm_num : 0 < 2)
  have hne : n % 2 ≠ 0 := by
    intro h0
    exact hn (mult2_even_mem Γ hm h0)
  omega

lemma mult2_odd_mem_ge_conductor (Γ : NS) (hm : Γ.mult = 2) {v : ℕ}
    (hvΓ : v ∈ Γ) (hvodd : v % 2 = 1) : Γ.conductor ≤ v := by
  have hvrep : v = 2 * (v / 2) + 1 := div_two_eq_of_mod_two_eq_one hvodd
  have htail : ∀ n : ℕ, v - 1 ≤ n → n ∈ Γ := by
    intro n hn
    by_cases heven : n % 2 = 0
    · exact mult2_even_mem Γ hm heven
    · have hlt2 := Nat.mod_lt n (by norm_num : 0 < 2)
      have hnodd : n % 2 = 1 := by omega
      have hnrep : n = 2 * (n / 2) + 1 := div_two_eq_of_mod_two_eq_one hnodd
      have hnge : v ≤ n := by
        by_contra hnot
        have hnlt : n < v := Nat.lt_of_not_ge hnot
        have hle : n + 2 ≤ v := by omega
        omega
      have hk : n = v + (n / 2 - v / 2) * 2 := by omega
      have hkΓ : (n / 2 - v / 2) * 2 ∈ Γ := by
        have h := Γ.mul_mult_mem (n / 2 - v / 2)
        rwa [hm] at h
      rw [hk]
      change v + (n / 2 - v / 2) * 2 ∈ Γ.carrier
      exact Γ.add_mem hvΓ hkΓ
  have hfl : Γ.frob < v - 1 := by
    by_contra hnot
    have hle : v - 1 ≤ Γ.frob := Nat.le_of_not_gt hnot
    exact Γ.frob_not_mem (htail Γ.frob hle)
  have hcdef : Γ.conductor = Γ.frob + 1 := rfl
  omega

lemma Wmod_nonneg_of_mult2 (Γ : NS) (hm : Γ.mult = 2)
    (D : Semimodule Γ) (hproper : D.IsProper) : 0 ≤ D.Wmod := by
  classical
  rcases (proper_iff_nonzero_irreducible D).1 hproper with ⟨g, hgirr, hg0⟩
  have hg_gap : g ∉ Γ := D.irreducible_gap hgirr hg0
  have hg_odd : g % 2 = 1 := mult2_gap_odd Γ hm hg_gap
  have hgrep : g = 2 * (g / 2) + 1 := div_two_eq_of_mod_two_eq_one hg_odd
  have hg_pos : 0 < g := by omega
  have hg_con : g < Γ.conductor := by
    have hle := Γ.le_frob hg_gap
    have hcdef : Γ.conductor = Γ.frob + 1 := rfl
    omega
  have huniq : ∀ h ∈ D.irreducibles, h ≠ 0 → h = g := by
    intro h hhirr hh0
    by_contra hne
    have hh_gap : h ∉ Γ := D.irreducible_gap hhirr hh0
    have hh_odd : h % 2 = 1 := mult2_gap_odd Γ hm hh_gap
    have hhrep : h = 2 * (h / 2) + 1 := div_two_eq_of_mod_two_eq_one hh_odd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff := D.irreducible_diff_not_mem hhirr hgirr hlt
      have hk : g - h = (g / 2 - h / 2) * 2 := by omega
      have hmemΓ : g - h ∈ Γ := by
        rw [hk]
        have h := Γ.mul_mult_mem (g / 2 - h / 2)
        rwa [hm] at h
      exact hdiff hmemΓ
    · have hdiff := D.irreducible_diff_not_mem hgirr hhirr hgt
      have hk : h - g = (h / 2 - g / 2) * 2 := by omega
      have hmemΓ : h - g ∈ Γ := by
        rw [hk]
        have h := Γ.mul_mult_mem (h / 2 - g / 2)
        rwa [hm] at h
      exact hdiff hmemΓ
  have h0irr : (0 : ℕ) ∈ D.irreducibles := by
    rw [D.mem_irreducibles]
    refine ⟨D.mem_zero, ?_⟩
    intro y hy γ hγ hpos hEq
    omega
  have hirr : D.irreducibles = {0, g} := by
    ext x
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · rw [Finset.mem_insert]
        exact Or.inl hx0
      · rw [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (huniq x hx hx0)
    · intro hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0irr
      · exact hgirr
  have he : D.eMod = 2 := by
    unfold eMod
    rw [hirr]
    exact Finset.card_pair (by omega : (0 : ℕ) ≠ g)
  have hmemD : ∀ x : ℕ, x ∈ D ↔ x ∈ Γ ∨ ∃ γ : ℕ, γ ∈ Γ ∧ x = g + γ := by
    intro x
    rw [D.mem_iff_exists_irreducible_add, hirr]
    constructor
    · rintro ⟨i, hi, γ, hγ, hEq⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · left
        have : x = γ := by omega
        rwa [this]
      · right
        exact ⟨γ, hγ, hEq⟩
    · rintro (hxΓ | ⟨γ, hγ, hEq⟩)
      · exact ⟨0, by simp, x, hxΓ, by omega⟩
      · exact ⟨g, by simp, γ, hγ, hEq⟩
  have hDc : D.c = g - 1 := by
    have htail : ∀ n : ℕ, g - 1 ≤ n → n ∈ D := by
      intro n hn
      rw [hmemD]
      by_cases heven : n % 2 = 0
      · left
        exact mult2_even_mem Γ hm heven
      · right
        have hlt2 := Nat.mod_lt n (by norm_num : 0 < 2)
        have hnodd : n % 2 = 1 := by omega
        have hnrep : n = 2 * (n / 2) + 1 := div_two_eq_of_mod_two_eq_one hnodd
        have hge : g ≤ n := by
          by_contra hnot
          have hnlt : n < g := Nat.lt_of_not_ge hnot
          have hle : n + 2 ≤ g := by omega
          omega
        have hk : n = g + (n / 2 - g / 2) * 2 := by omega
        refine ⟨(n / 2 - g / 2) * 2, ?_, hk⟩
        have h := Γ.mul_mult_mem (n / 2 - g / 2)
        rwa [hm] at h
    have hc_le : D.c ≤ g - 1 := by
      unfold c
      exact Nat.find_min' D.exists_tail htail
    by_cases hg1 : g = 1
    · have hc0 : D.c = 0 := by omega
      simpa [hg1] using hc0
    · have hg3 : 3 ≤ g := by
        have : g ≠ 1 := hg1
        omega
      have hgap_notD : g - 2 ∉ D := by
        intro hmem
        rw [hmemD] at hmem
        rcases hmem with hΓ | ⟨γ, hγ, hEq⟩
        · have hgm2rep : g - 2 = 2 * (g / 2 - 1) + 1 := by omega
          have hgm2_odd : (g - 2) % 2 = 1 := by
            rw [hgm2rep]
            have : (2 * (g / 2 - 1) + 1) % 2 = 1 := by
              have hd := Nat.div_add_mod (2 * (g / 2 - 1) + 1) 2
              have hmod : (2 * (g / 2 - 1) + 1) % 2 = 1 := by omega
              exact hmod
            exact this
          have hcon := mult2_odd_mem_ge_conductor Γ hm hΓ hgm2_odd
          omega
        · omega
      have hc_ge : g - 1 ≤ D.c := by
        by_contra hnot
        have hcle : D.c ≤ g - 2 := by omega
        exact hgap_notD (D.mem_of_c_le hcle)
      omega
  have hDdelta : D.delta = g / 2 := by
    unfold Semimodule.delta
    rw [hDc]
    have hgminus : g - 1 = 2 * (g / 2) := by omega
    have hset : (Finset.range (g - 1)).filter (fun n => n ∈ D) =
        (Finset.range (g / 2)).image (fun k => 2 * k) := by
      ext n
      constructor
      · intro hn
        rcases Finset.mem_filter.mp hn with ⟨hran, hmem⟩
        have hnlt : n < g - 1 := Finset.mem_range.mp hran
        have hneven : n % 2 = 0 := by
          by_contra hne
          have hlt2 := Nat.mod_lt n (by norm_num : 0 < 2)
          have hnodd : n % 2 = 1 := by omega
          rw [hmemD] at hmem
          rcases hmem with hΓ | ⟨γ, hγ, hEq⟩
          · have hcon := mult2_odd_mem_ge_conductor Γ hm hΓ hnodd
            omega
          · omega
        have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hneven
        rcases hdvd with ⟨k, hk⟩
        refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, ?_⟩
        · omega
        · omega
      · intro hn
        rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
        have hklt : k < g / 2 := Finset.mem_range.mp hk
        have hnlt : 2 * k < g - 1 := by omega
        have heven : (2 * k) % 2 = 0 := by simp
        have hmem : (2 * k) ∈ D := by
          rw [hmemD]
          exact Or.inl (mult2_even_mem Γ hm heven)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnlt, hmem⟩
    rw [hset]
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := by
      intro a b hab
      have hab' : a * 2 = b * 2 := by simpa [Nat.mul_comm] using hab
      exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) hab'
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hW : (1 : ℤ) * (g : ℤ) = 2 * (g / 2 : ℤ) + 1 := by
    have := hgrep
    omega
  have htwoδ : (2 : ℤ) * (D.delta : ℤ) = (g : ℤ) - 1 := by
    rw [hDdelta]
    have hgminus : (g : ℤ) - 1 = 2 * ((g / 2 : ℕ) : ℤ) := by
      have := hgrep
      omega
    rw [hgminus]
  have hcZ : (D.c : ℤ) = (g : ℤ) - 1 := by
    rw [hDc]
    exact Nat.cast_sub (by omega : 1 ≤ g)
  rw [Wmod, he]
  change (0 : ℤ) ≤ (2 : ℤ) * (D.delta : ℤ) - (D.c : ℤ)
  have hW0 : (2 : ℤ) * (D.delta : ℤ) - (D.c : ℤ) = 0 := by linarith
  rw [hW0]



/-! ## Corrected description of the minimal generators of `Δ_min` -/

/-- Under the standard (AMF) definition of a minimal generator as an element of `Δ`,
the minimal generators of `Δ_min = {0} ∪ [m,∞)` are
`{0} ∪ {g ∈ [m, 2m-1] : g ∉ Γ}`, not `{0,...,m-1}` as asserted in the
paper's Corollary `cor:semimodulethreshold`. -/
lemma mem_irreducibles_deltaMin (Γ : NS) {x : ℕ} :
    x ∈ (deltaMin Γ).irreducibles ↔
      x = 0 ∨ (Γ.mult ≤ x ∧ x ≤ 2 * Γ.mult - 1 ∧ x ∉ Γ) := by
  rw [Semimodule.mem_irreducibles]
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hxmem : x ∈ deltaMin Γ := hx.1
      rw [mem_deltaMin_iff] at hxmem
      rcases hxmem with h0 | hmle
      · exact absurd h0 hx0
      · have hxnotΓ : x ∉ Γ := by
          intro hxΓ
          have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
          exact hx.2 0 (deltaMin Γ).mem_zero x hxΓ hxpos (by omega)
        have hxle : x ≤ 2 * Γ.mult - 1 := by
          by_contra hnot
          have hge : 2 * Γ.mult ≤ x := by omega
          have hy : x - Γ.mult ∈ deltaMin Γ := by
            rw [mem_deltaMin_iff]
            right
            omega
          have hEq : x = (x - Γ.mult) + Γ.mult := by omega
          exact hx.2 (x - Γ.mult) hy Γ.mult Γ.mult_mem Γ.mult_pos hEq
        exact ⟨hmle, hxle, hxnotΓ⟩
  · rintro (rfl | ⟨hmle, hxle, hxnotΓ⟩)
    · refine ⟨?_, ?_⟩
      · exact Or.inl rfl
      · intro y hy γ hγ hpos hEq
        omega
    · refine ⟨?_, ?_⟩
      · rw [mem_deltaMin_iff]
        exact Or.inr hmle
      · intro y hy γ hγ hpos hEq
        rw [mem_deltaMin_iff] at hy
        rcases hy with hy0 | hym
        · rw [hy0, Nat.zero_add] at hEq
          exact hxnotΓ (hEq ▸ hγ)
        · have hγle : Γ.mult ≤ γ := Γ.mult_le hγ hpos
          omega

lemma irreducibles_deltaMin (Γ : NS) :
    (deltaMin Γ).irreducibles =
      insert 0 ((Finset.Icc Γ.mult (2 * Γ.mult - 1)).filter (fun x => x ∉ Γ)) := by
  ext x
  rw [mem_irreducibles_deltaMin]
  constructor
  · intro hx
    rcases hx with rfl | ⟨h1, h2, h3⟩
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_insert]
      right
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨h1, h2⟩, h3⟩
  · intro hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · rw [Finset.mem_filter, Finset.mem_Icc] at hx
      exact Or.inr ⟨hx.1.1, hx.1.2, hx.2⟩

/-! ## The four statements of the cluster -/

/-- Lemma `lem:aperymodule`: the conductor and length identities for a
`Γ`-semimodule containing `0`. The first identity is stated in `ℤ` to cover
`A = 0` (where `A - 1` cannot be truncated in `ℕ`). -/
theorem lem_aperymodule (D : Semimodule Γ) :
    (D.c : ℤ) = ((D.A : ℤ) - 1) * (Γ.mult : ℤ) + (D.s : ℤ) + 1 ∧
    (D.delta : ℤ) =
      (Γ.mult : ℤ) * (D.A : ℤ) -
        (∑ r : Fin Γ.mult, (D.a r : ℤ)) -
        ((Γ.mult - 1 - D.s : ℕ) : ℤ) :=
  ⟨D.conductor_formula_int, D.delta_formula_int⟩

/-- Theorem `thm:semimodulethreshold`. -/
theorem thm_semimodulethreshold (D : Semimodule Γ) :
    D.c ≤ Γ.mult * D.delta :=
  semimodule_threshold D

/-- Corollary `cor:semimodulethreshold`, with the minimal-generator clause
corrected as in `irreducibles_deltaMin`. -/
theorem cor_semimodulethreshold (Γ : NS) :
    (deltaMin Γ).c = Γ.mult ∧
    (deltaMin Γ).delta = 1 ∧
    (∀ k : ℕ,
      (k : ℤ) * ((deltaMin Γ).delta : ℤ) - ((deltaMin Γ).c : ℤ) =
        (k : ℤ) - (Γ.mult : ℤ)) ∧
    (deltaMin Γ).c = Γ.mult * (deltaMin Γ).delta ∧
    (deltaMin Γ).irreducibles =
      insert 0 ((Finset.Icc Γ.mult (2 * Γ.mult - 1)).filter (fun x => x ∉ Γ)) :=
  ⟨c_deltaMin Γ, delta_deltaMin Γ, wilf_deltaMin Γ,
    threshold_sharp Γ, irreducibles_deltaMin Γ⟩

/-- The exceptional numerical semigroups of Corollary `cor:semimoduleclass`. -/
def Exceptional (Γ : NS) : Prop :=
  Γ.mult = 2 ∨ (Γ.mult = 3 ∧ Γ.frob = 2)

/-- Corollary `cor:semimoduleclass`: the natural semimodule inequality holds
for every proper finitely generated `Γ`-semimodule iff `Γ = ⟨2, 2k+1⟩` or
`Γ = ⟨3,4,5⟩`. In our API every `Γ`-semimodule contained in `ℕ` containing `0`
is finitely generated (via `mem_irreducibles_add`). -/
theorem cor_semimoduleclass (Γ : NS) :
    (∀ D : Semimodule Γ, D.IsProper → 0 ≤ D.Wmod) ↔ Exceptional Γ := by
  constructor
  · intro h
    by_contra hnot
    have hneg := frobGapMod_Wmod_neg Γ hnot
    have hnonneg := h (frobGapMod Γ) (proper_frobGapMod Γ)
    linarith
  · intro hexc D hproper
    rcases hexc with hm | ⟨hm, hF⟩
    · exact Wmod_nonneg_of_mult2 Γ hm D hproper
    · exact Wmod_nonneg_of_mult3_frob2 Γ hm hF D hproper

end Semimodule

end Paper28
