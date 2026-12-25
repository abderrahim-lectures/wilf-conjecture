import NumericalSemigroup.Paper33Wild
import NumericalSemigroup.Paper33Reduction
import NumericalSemigroup.Paper33FiniteDefs

/-!
# Paper 33: Lemma `lem:minimalwild` and Lemma `lem:ritmwindow`

Packages the minimal-wild deletion results (already proved in
`Paper33Wild`) into the exact statement of the paper, and proves the
`RIT_m` forbidden-window reduction.
No `sorry`, no axioms, no `native_decide`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

lemma pzero_eq_emb_zero (A : AxisModel) : pzero = A.emb 0 := A.emb_zero.symm

/-- A divset with `|X₁| ≤ 1` has nonnegative (in fact zero) margin. -/
lemma margin_nonneg_of_n1_le_one (X : Finset P3) (hX : IsDivset X)
    (hn1 : n1 X ≤ 1) : 0 ≤ margin X := by
  classical
  by_cases h0 : n1 X = 0
  · -- X = {0}
    have hXeq : X = {pzero} := by
      ext u
      constructor
      · intro huX
        by_contra hne
        rw [Finset.mem_singleton] at hne
        have hpos : 0 < u.x + u.y + u.z := by
          by_contra hle
          have hz : u.x = 0 ∧ u.y = 0 ∧ u.z = 0 := by omega
          exact hne (by apply P3.ext' <;> simp [pzero, hz.1, hz.2.1, hz.2.2])
        have hunit : ∃ v ∈ ({fe1, fe2, fe3} : Finset P3), v ∈ X := by
          have : 0 < u.x ∨ 0 < u.y ∨ 0 < u.z := by omega
          rcases this with hx | hy | hz
          · exact ⟨fe1, by simp [fe1], hX.2 u huX fe1 (by simp [ple, fe1]; omega)⟩
          · exact ⟨fe2, by simp [fe2], hX.2 u huX fe2 (by simp [ple, fe2]; omega)⟩
          · exact ⟨fe3, by simp [fe3], hX.2 u huX fe3 (by simp [ple, fe3]; omega)⟩
        obtain ⟨v, hvset, hvX⟩ := hunit
        have hvdeg : v.x + v.y + v.z = 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvset
          rcases hvset with rfl | rfl | rfl <;> simp [fe1, fe2, fe3]
        have hposn1 : 0 < n1 X := by
          unfold n1
          exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvX, hvdeg⟩⟩
        omega
      · intro hu
        rw [Finset.mem_singleton] at hu
        rw [hu]; exact hX.1
    have hD0 : Dcount X = 0 := by
      unfold Dcount
      have : X.filter (fun u => 2 ≤ u.x + u.y + u.z) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro h
        have h1 := h.1
        rw [hXeq] at h1
        rw [Finset.mem_singleton] at h1
        rw [h1] at h
        simp [pzero] at h
      rw [this]; simp
    have hvm0 : vm X = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply vm_le_of_forall
      intro M
      have hS : M.S = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro u hu
        have hmem : u ∈ X := M.hS u hu
        rw [hXeq] at hmem
        rw [Finset.mem_singleton] at hmem
        exact M.hS0 u hu hmem
      simp [hS]
    unfold margin
    rw [h0, hD0, hvm0]; norm_num
  · -- |X₁| = 1: univariate chain
    have h1 : n1 X = 1 := by omega
    rcases n1_eq_one_cases h1 with hpat | hpat | hpat
    · have hsupp : ∀ u ∈ X, u = axisX.emb (axisX.coord u) := by
        intro u huX
        have hy : u.y = 0 := by
          by_contra hy
          have : 1 ≤ u.y := by omega
          have he2 : fe2 ∈ X := by
            apply hX.2 u huX fe2; simp [ple, fe2]; omega
          exact hpat.2.1 he2
        have hz : u.z = 0 := by
          by_contra hz
          have : 1 ≤ u.z := by omega
          have he3 : fe3 ∈ X := by
            apply hX.2 u huX fe3; simp [ple, fe3]; omega
          exact hpat.2.2 he3
        apply P3.ext' <;> simp [axisX, hy, hz]
      have hchain := (axis_chain_rit axisX X hX hsupp h1).1
      unfold margin
      rw [h1, hchain]
      ring_nf
      norm_num
    · have hsupp : ∀ u ∈ X, u = axisY.emb (axisY.coord u) := by
        intro u huX
        have hx : u.x = 0 := by
          by_contra hx
          have : 1 ≤ u.x := by omega
          have he1 : fe1 ∈ X := by
            apply hX.2 u huX fe1; simp [ple, fe1]; omega
          exact hpat.2.1 he1
        have hz : u.z = 0 := by
          by_contra hz
          have : 1 ≤ u.z := by omega
          have he3 : fe3 ∈ X := by
            apply hX.2 u huX fe3; simp [ple, fe3]; omega
          exact hpat.2.2 he3
        apply P3.ext' <;> simp [axisY, hx, hz]
      have hchain := (axis_chain_rit axisY X hX hsupp h1).1
      unfold margin
      rw [h1, hchain]
      ring_nf
      norm_num
    · have hsupp : ∀ u ∈ X, u = axisZ.emb (axisZ.coord u) := by
        intro u huX
        have hx : u.x = 0 := by
          by_contra hx
          have : 1 ≤ u.x := by omega
          have he1 : fe1 ∈ X := by
            apply hX.2 u huX fe1; simp [ple, fe1]; omega
          exact hpat.2.1 he1
        have hy : u.y = 0 := by
          by_contra hy
          have : 1 ≤ u.y := by omega
          have he2 : fe2 ∈ X := by
            apply hX.2 u huX fe2; simp [ple, fe2]; omega
          exact hpat.2.2 he2
        apply P3.ext' <;> simp [axisZ, hx, hy]
      have hchain := (axis_chain_rit axisZ X hX hsupp h1).1
      unfold margin
      rw [h1, hchain]
      ring_nf
      norm_num

/-- `vm X ≥ 1` for a wild divset: a degree-`≥2` element yields a valid
edge or loop from a predecessor and a unit vector. -/
lemma wild_vm_ge_one (X : Finset P3) (hX : IsDivset X) (hW : Wild X) :
    1 ≤ vm X := by
  classical
  have hDpos := wild_Dcount_pos hX hW
  unfold Dcount at hDpos
  rcases Finset.card_pos.mp hDpos with ⟨u, hu⟩
  rw [Finset.mem_filter] at hu
  obtain ⟨huX, hdeg⟩ := hu
  have hnonzero : u ≠ pzero := by
    intro h; rw [h] at hdeg; simp [pzero] at hdeg
  have hex : 0 < u.x ∨ 0 < u.y ∨ 0 < u.z := by omega
  have hv_exists : ∃ (v e : P3), v ∈ X ∧ e ∈ X ∧ v ≠ pzero ∧ e ≠ pzero ∧
      padd v e = u := by
    rcases hex with hi | hi | hi
    · refine ⟨⟨u.x - 1, u.y, u.z⟩, fe1, ?_, ?_, ?_, ?_, ?_⟩
      · apply hX.2 u huX
        change u.x - 1 ≤ u.x ∧ u.y ≤ u.y ∧ u.z ≤ u.z
        omega
      · apply hX.2 u huX
        change 1 ≤ u.x ∧ 0 ≤ u.y ∧ 0 ≤ u.z
        omega
      · intro h
        have hx := congrArg P3.x h
        have hy := congrArg P3.y h
        have hz := congrArg P3.z h
        simp [pzero] at hx hy hz
        omega
      · intro h
        have hx := congrArg P3.x h
        simp [pzero, fe1] at hx
      · apply P3.ext' <;> simp [padd, fe1]; omega
    · refine ⟨⟨u.x, u.y - 1, u.z⟩, fe2, ?_, ?_, ?_, ?_, ?_⟩
      · apply hX.2 u huX
        change u.x ≤ u.x ∧ u.y - 1 ≤ u.y ∧ u.z ≤ u.z
        omega
      · apply hX.2 u huX
        change 0 ≤ u.x ∧ 1 ≤ u.y ∧ 0 ≤ u.z
        omega
      · intro h
        have hx := congrArg P3.x h
        have hy := congrArg P3.y h
        have hz := congrArg P3.z h
        simp [pzero] at hx hy hz
        omega
      · intro h
        have hy := congrArg P3.y h
        simp [pzero, fe2] at hy
      · apply P3.ext' <;> simp [padd, fe2]; omega
    · refine ⟨⟨u.x, u.y, u.z - 1⟩, fe3, ?_, ?_, ?_, ?_, ?_⟩
      · apply hX.2 u huX
        change u.x ≤ u.x ∧ u.y ≤ u.y ∧ u.z - 1 ≤ u.z
        omega
      · apply hX.2 u huX
        change 0 ≤ u.x ∧ 0 ≤ u.y ∧ 1 ≤ u.z
        omega
      · intro h
        have hx := congrArg P3.x h
        have hy := congrArg P3.y h
        have hz := congrArg P3.z h
        simp [pzero] at hx hy hz
        omega
      · intro h
        have hz := congrArg P3.z h
        simp [pzero, fe3] at hz
      · apply P3.ext' <;> simp [padd, fe3]; omega
  obtain ⟨v, e, hvX, heX, hv0, he0, hsum⟩ := hv_exists
  let M : LoopyMatching X :=
    if hve : v = e then
      { S := {v}
        partner := fun _ => v
        hS := by
          intro x hx
          rw [Finset.mem_singleton] at hx
          rw [hx]; exact hvX
        hS0 := by
          intro x hx
          rw [Finset.mem_singleton] at hx
          rw [hx]; exact hv0
        hpartner := by intro x hx; simp
        hinvol := by
          intro x hx
          rw [Finset.mem_singleton] at hx
          rw [hx]
        hsum := by
          intro x hx
          rw [Finset.mem_singleton] at hx
          rw [hx]
          have hsum' : padd v v = u := by
            rw [← hve] at hsum
            exact hsum
          rw [hsum']; exact huX }
    else
      { S := {v, e}
        partner := fun x => if x = v then e else v
        hS := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hvX
          · exact heX
        hS0 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hv0
          · exact he0
        hpartner := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          by_cases hxv : x = v
          · rw [if_pos hxv]; simp
          · have hxe : x = e := by
              rcases hx with rfl | rfl
              · exact absurd rfl hxv
              · rfl
            rw [if_neg hxv]; simp
        hinvol := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          by_cases hxv : x = v
          · rw [if_pos hxv]
            have hne' : e ≠ v := fun h => hve h.symm
            rw [if_neg hne']
            exact hxv.symm
          · have hxe : x = e := by
              rcases hx with rfl | rfl
              · exact absurd rfl hxv
              · rfl
            rw [if_neg hxv, hxe, if_pos rfl]
        hsum := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          by_cases hxv : x = v
          · rw [if_pos hxv, hxv]
            have hsum' : padd v e = u := hsum
            rw [hsum']; exact huX
          · have hxe : x = e := by
              rcases hx with rfl | rfl
              · exact absurd rfl hxv
              · rfl
            rw [if_neg hxv, hxe, padd_comm e v]
            have hsum' : padd v e = u := hsum
            rw [hsum']; exact huX }
  have hle := le_vm M
  have hpos : 1 ≤ M.S.card := by
    have hvM : v ∈ M.S := by
      dsimp only [M]
      split_ifs <;> simp
    exact Finset.card_pos.mpr ⟨v, hvM⟩
  omega

/-- Paper 33, Lemma `lem:minimalwild`. -/
theorem lem_minimalwild (X : Finset P3) (hmin : MinimalWild X) :
    Dcount X ≠ 0 ∧ 1 ≤ vm X ∧
    (∀ w ∈ corners X, 2 ≤ w.x + w.y + w.z ∧
      IsDivset (X.erase w) ∧ n1 (X.erase w) = n1 X ∧
      vm (X.erase w) = vm X ∧ margin (X.erase w) = margin X + 2) ∧
    -2 ≤ margin X ∧
    (n1 X = 3 → margin X = -2) ∧
    (n1 X = 2 → margin X = -2 ∨ margin X = -1) ∧
    (n1 X ≤ 1 → ¬ Wild X) := by
  obtain ⟨hX, hW, hmin'⟩ := hmin
  have hminAll : MinimalWild X := ⟨hX, hW, hmin'⟩
  refine ⟨?_, wild_vm_ge_one X hX hW, ?_, minimalWild_margin_ge_neg_two hminAll, ?_, ?_, ?_⟩
  · have hpos := wild_Dcount_pos hX hW
    omega
  · intro w hw
    have hdel := minimalWild_deletion hminAll hw
    have hn1 : n1 (X.erase w) = n1 X := by
      have hdeg2 := hdel.1
      unfold pdeg at hdeg2
      have hwdeg : w.x + w.y + w.z ≠ 1 := by omega
      exact n1_erase_of_ne_one hwdeg
    exact ⟨hdel.1, hdel.2.1, hn1, hdel.2.2.1, hdel.2.2.2⟩
  · intro h3; exact minimalWild_margin_eq_neg_two hminAll h3
  · intro h2
    have hge := minimalWild_margin_ge_neg_two hminAll
    have hlt : margin X < 0 := hW
    omega
  · intro hle hwild
    have hm := margin_nonneg_of_n1_le_one X hX hle
    exact not_lt_of_ge hm hwild

/-- `RIT_m` at modulus `M = |X| + s` is the inequality
`(n1 X + 1 + s) * vm X ≥ 2 * Dcount X`. -/
lemma ritmHolds_card_add (X : Finset P3) (s : ℕ) :
    faRITmHolds X (X.card + s) ↔
      (n1 X + 1 + s) * vm X ≥ 2 * Dcount X := by
  unfold faRITmHolds
  have hsub : X.card + s - X.card = s := Nat.add_sub_cancel_left _ _
  rw [hsub]

/-- The forbidden-window parameter `t = min {s : (c₀+s) vm ≥ 2D}`. -/
def IsWindowLength (X : Finset P3) (t : ℕ) : Prop :=
  (n1 X + 1 + t) * vm X ≥ 2 * Dcount X ∧
  ∀ s, s < t → (n1 X + 1 + s) * vm X < 2 * Dcount X

/-- Paper 33, Lemma `lem:ritmwindow`: if `RIT_m` fails at modulus
`M = |X| + s`, then `(c₀ + s) vm < 2D`; consequently only moduli
`M ∈ {|X|, …, |X|+t-1}` can fail and all `M ≥ |X|+t` hold automatically. -/
theorem lem_ritmwindow (X : Finset P3) (t : ℕ) (ht : IsWindowLength X t)
    (M : ℕ) (hM : X.card ≤ M) :
    (¬ faRITmHolds X M → (n1 X + 1 + (M - X.card)) * vm X < 2 * Dcount X) ∧
    (X.card + t ≤ M → faRITmHolds X M) := by
  constructor
  · intro hfail
    unfold faRITmHolds at hfail
    omega
  · intro hge
    have hsucc : ∃ s, M = X.card + s := ⟨M - X.card, by omega⟩
    rcases hsucc with ⟨s, rfl⟩
    have hst : t ≤ s := by omega
    rw [ritmHolds_card_add]
    have hmono : (n1 X + 1 + t) * vm X ≤ (n1 X + 1 + s) * vm X := by
      apply Nat.mul_le_mul_right
      omega
    exact le_trans ht.1 hmono

end NumericalSemigroup.Paper33
