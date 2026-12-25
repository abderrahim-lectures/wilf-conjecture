import NumericalSemigroup.Paper33TwoDMatching

/-!
# Theorem `thm:strongL2` of Paper 33

For every nonempty finite 2D downset `Y` of size `n`,

  `γ(Y) ≥ ⌊n/2⌋ + 1`.

For `n = 1`, the loop at `0` covers `0`. For `n ≥ 2`, take a matching of
`G(Y)` covering at least `⌊n/2⌋-1` vertices (Theorem `thm:2dmatching`),
take a corner `c` of `Y`, and add the edge `{0,c}` of `G₂(Y)`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

theorem thm_strongL2 (Y : Finset P2) (hY : IsDown2 Y) (hne : Y.Nonempty) :
    γ Y ≥ Y.card / 2 + 1 := by
  classical
  by_cases hcard1 : Y.card = 1
  · -- `Y = {0}` and the loop at `0` covers it.
    have hYeq : Y = {z2} := by
      have hsub : ({z2} : Finset P2) ⊆ Y := by
        intro p hp
        rw [Finset.mem_singleton] at hp
        rw [hp]
        exact hY.1
      have hle : Y.card ≤ ({z2} : Finset P2).card := by
        rw [hcard1, Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub hle).symm
    let M : LoopyMatch Y := {
      S := {z2}
      partner := fun _ => z2
      hS := by
        intro u hu
        rw [Finset.mem_singleton] at hu
        rw [hu]
        exact hY.1
      hpartner := by
        intro u hu
        exact Finset.mem_singleton.mpr rfl
      hinvol := by
        intro u hu
        rw [Finset.mem_singleton] at hu
        exact hu.symm
      hsum := by
        intro u hu
        rw [Finset.mem_singleton] at hu
        rw [hu]
        simpa [z2] using hY.1 }
    have hcardM : M.S.card = 1 := by
      simp [M]
    have hle := le_γ (M := M)
    rw [hcardM] at hle
    rw [hcard1]
    norm_num
    exact hle
  · -- `n ≥ 2`.
    have hcard2 : 2 ≤ Y.card := by
      have := isDown2_card_pos hY
      omega
    obtain ⟨M, hMG, hMc⟩ := exists_vmG_matching Y
    have h2dm := thm_2dmatching Y hY hne
    have hMS : Y.card / 2 - 1 ≤ M.S.card := by omega
    obtain ⟨c, hc⟩ := exists_corner2 Y hY hcard2
    have hc_ne : c ≠ z2 := hc.2.1
    have hc_notin : c ∉ M.S := corner_not_mem_match hMG hc
    have h0_notin : z2 ∉ M.S := fun h => hMG z2 h rfl
    let partner' : P2 → P2 := fun u =>
      if u = z2 then c else if u = c then z2 else M.partner u
    have hpart_z2 : partner' z2 = c := by simp [partner']
    have hpart_c : partner' c = z2 := by simp [partner', hc_ne]
    have hpart_other : ∀ u ∈ M.S, partner' u = M.partner u := by
      intro u hu
      have hu0 : u ≠ z2 := fun h => h0_notin (by rwa [← h])
      have huc : u ≠ c := fun h => hc_notin (by rwa [← h])
      simp [partner', hu0, huc]
    let M' : LoopyMatch Y := {
      S := insert z2 (insert c M.S)
      partner := partner'
      hS := by
        intro u hu
        rw [Finset.mem_insert, Finset.mem_insert] at hu
        rcases hu with rfl | rfl | hu
        · exact hY.1
        · exact hc.1
        · exact M.hS u hu
      hpartner := by
        intro u hu
        rw [Finset.mem_insert, Finset.mem_insert] at hu ⊢
        rcases hu with rfl | rfl | hu
        · simp [hpart_z2]
        · simp [hpart_c]
        · have hpS : M.partner u ∈ M.S := M.hpartner u hu
          have hpu := hpart_other u hu
          rw [hpu]
          exact Or.inr (Or.inr hpS)
      hinvol := by
        intro u hu
        rw [Finset.mem_insert, Finset.mem_insert] at hu
        rcases hu with rfl | rfl | hu
        · rw [hpart_z2, hpart_c]
        · rw [hpart_c, hpart_z2]
        · have hpS : M.partner u ∈ M.S := M.hpartner u hu
          have hpu := hpart_other u hu
          have hpp := hpart_other (M.partner u) hpS
          rw [hpu, hpp]
          exact M.hinvol u hu
      hsum := by
        intro u hu
        rw [Finset.mem_insert, Finset.mem_insert] at hu
        rcases hu with huz | huc | hu
        · subst u
          rw [hpart_z2]
          have hz2c : z2 + c = c := by ext <;> simp [z2]
          rw [hz2c]
          exact hc.1
        · subst u
          rw [hpart_c]
          have hcz2 : c + z2 = c := by ext <;> simp [z2]
          rw [hcz2]
          exact hc.1
        · have hpu := hpart_other u hu
          rw [hpu]
          exact M.hsum u hu }
    have hcardM' : M'.S.card = M.S.card + 2 := by
      change (insert z2 (insert c M.S)).card = M.S.card + 2
      have hz2_not_ins : z2 ∉ insert c M.S := by
        rw [Finset.mem_insert]
        push Not
        exact ⟨hc_ne.symm, h0_notin⟩
      rw [Finset.card_insert_of_notMem hz2_not_ins,
          Finset.card_insert_of_notMem hc_notin]
    have hle := le_γ (M := M')
    rw [hcardM'] at hle
    omega

end

end NumericalSemigroup.Paper33
