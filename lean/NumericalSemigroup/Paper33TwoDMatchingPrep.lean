import NumericalSemigroup.Paper33TwoDRowMatch

/-!
# Preparation for `thm:2dmatching`: row/column inequality and common failure

This file proves:
* `rowMatching_arith`: the arithmetic inequality behind the row matching,
  with the exact common-failure alternative (`h = 2k`, `2R = m-4`, and
  `λ_{2i} = λ_{2i+1}`);
* `colWidth_eq_two_mul_count` and `all_even_rows_of_column_pairs`: column
  failure forces every even row width to be even;
* `dilation_two_of_even_pairs`: under those hypotheses, `X = D_2(Y)`;
* `two_d_non_dilation_bound`: if `X` is not a `2 × 2` dilation, then
  `2 vm(G(X)) ≥ |X| - 3`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

section RowArith

lemma E2_eq_rowWidth_zero_add_rest (Y : Finset P2) (hY : IsDown2 Y) :
    E2 Y = rowWidth Y 0 +
      ∑ i ∈ Finset.Ico 1 ((height Y + 1) / 2), rowWidth Y (2 * i) := by
  unfold E2
  have ht : 1 ≤ (height Y + 1) / 2 := by
    have := height_pos Y hY
    omega
  rw [sum_range_eq_zero_add_Ico (fun i => rowWidth Y (2 * i)) ht]

/-- Arithmetic analysis of the row matching `M_row`. -/
lemma rowMatching_arith (Y : Finset P2) (hY : IsDown2 Y)
    (hlam0 : 2 ≤ rowWidth Y 0) :
    ((Y.card : ℤ) - 3 ≤ 2 * ((rowMatching Y hY).S.card : ℤ)) ∨
      (∃ k : ℕ, height Y = 2 * k ∧
        2 * ((rowMatching Y hY).S.card : ℤ) = (Y.card : ℤ) - 4 ∧
        ∀ i < k, rowWidth Y (2 * i) = rowWidth Y (2 * i + 1)) := by
  classical
  let lam : ℕ → ℕ := fun i => rowWidth Y i
  let R : ℕ := (rowMatching Y hY).S.card
  have hRcard : R = E2 Y - 2 := rowMatching_card Y hY hlam0
  have hE2pos : 2 ≤ E2 Y := by
    have h := E2_eq_rowWidth_zero_add_rest Y hY
    omega
  have hR2 : R + 2 = E2 Y := by omega
  have hmono : ∀ i : ℕ, lam (2 * i + 1) ≤ lam (2 * i) := by
    intro i
    apply rowWidth_mono Y hY
    omega
  rcases Nat.even_or_odd (height Y) with ⟨k, hkEven⟩ | ⟨k, hkOdd⟩
  · -- Even height `h = 2k`.
    have hk : height Y = 2 * k := by omega
    have hE : E2 Y = ∑ i ∈ Finset.range k, lam (2 * i) :=
      E2_eq_even_sum_of_height Y hk
    have hcardEq : Y.card =
        (∑ i ∈ Finset.range k, lam (2 * i)) +
          (∑ i ∈ Finset.range k, lam (2 * i + 1)) := by
      rw [card_eq_sum_rowWidth Y hY, hk]
      exact sum_range_even_odd lam k
    set E : ℕ := ∑ i ∈ Finset.range k, lam (2 * i) with hEdef
    set O : ℕ := ∑ i ∈ Finset.range k, lam (2 * i + 1) with hOdef
    have hR2E : R + 2 = E := by
      rw [hR2, hE]
    have hRZ : (R : ℤ) + 2 = ∑ i ∈ Finset.range k, (lam (2 * i) : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hR2E
      push_cast at this
      rw [Nat.cast_sum] at this
      exact this
    have hcardZ : (Y.card : ℤ) =
        (∑ i ∈ Finset.range k, (lam (2 * i) : ℤ)) +
          (∑ i ∈ Finset.range k, (lam (2 * i + 1) : ℤ)) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hcardEq
      push_cast at this
      rw [Nat.cast_sum, Nat.cast_sum] at this
      exact this
    set sumDiff : ℤ :=
      ∑ i ∈ Finset.range k, ((lam (2 * i) : ℤ) - (lam (2 * i + 1) : ℤ))
    have hdiff : sumDiff =
        (∑ i ∈ Finset.range k, (lam (2 * i) : ℤ)) -
          (∑ i ∈ Finset.range k, (lam (2 * i + 1) : ℤ)) :=
      sum_diff_eq lam k
    have hnonneg : (0 : ℤ) ≤ sumDiff := sum_diff_nonneg lam hmono k
    have hrel : 2 * (R : ℤ) - ((Y.card : ℤ) - 3) = sumDiff - 1 := by
      nlinarith
    by_cases hzero : sumDiff = 0
    · right
      refine ⟨k, hk, ?_, ?_⟩
      · have : 2 * (R : ℤ) - ((Y.card : ℤ) - 3) = -1 := by
          rw [hrel, hzero]; norm_num
        omega
      · intro i hi
        exact eq_even_odd_of_sum_diff_eq_zero lam hmono k hzero i hi
    · left
      have hpos : 0 < sumDiff := lt_of_le_of_ne hnonneg (Ne.symm hzero)
      have hge1 : (1 : ℤ) ≤ sumDiff := by omega
      omega
  · -- Odd height `h = 2k+1`.
    have hk : height Y = 2 * k + 1 := by omega
    have hEfull : E2 Y = ∑ i ∈ Finset.range (k + 1), lam (2 * i) :=
      E2_eq_even_sum_of_height_odd Y hk
    have hcardEq : Y.card =
        (∑ i ∈ Finset.range (k + 1), lam (2 * i)) +
          (∑ i ∈ Finset.range k, lam (2 * i + 1)) := by
      rw [card_eq_sum_rowWidth Y hY, hk]
      exact sum_range_even_odd_succ lam k
    set Efull : ℕ := ∑ i ∈ Finset.range (k + 1), lam (2 * i) with hEfulldef
    set Ek : ℕ := ∑ i ∈ Finset.range k, lam (2 * i) with hEkdef
    set O : ℕ := ∑ i ∈ Finset.range k, lam (2 * i + 1) with hOdef
    have hR2E : R + 2 = Efull := by rw [hR2, hEfull]
    have hEstep : Efull = Ek + lam (2 * k) := by
      rw [hEfulldef, hEkdef]
      rw [Finset.sum_range_succ (fun i => lam (2 * i)) k]
    have hRZ : (R : ℤ) + 2 = ∑ i ∈ Finset.range (k + 1), (lam (2 * i) : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hR2E
      push_cast at this
      rw [Nat.cast_sum] at this
      exact this
    have hcardZ : (Y.card : ℤ) =
        (∑ i ∈ Finset.range (k + 1), (lam (2 * i) : ℤ)) +
          (∑ i ∈ Finset.range k, (lam (2 * i + 1) : ℤ)) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hcardEq
      push_cast at this
      rw [Nat.cast_sum, Nat.cast_sum] at this
      exact this
    have hEstepZ : (∑ i ∈ Finset.range (k + 1), (lam (2 * i) : ℤ)) =
        (∑ i ∈ Finset.range k, (lam (2 * i) : ℤ)) + (lam (2 * k) : ℤ) := by
      rw [Finset.sum_range_succ]
    set sumDiff : ℤ :=
      ∑ i ∈ Finset.range k, ((lam (2 * i) : ℤ) - (lam (2 * i + 1) : ℤ))
    have hdiff : sumDiff =
        (∑ i ∈ Finset.range k, (lam (2 * i) : ℤ)) -
          (∑ i ∈ Finset.range k, (lam (2 * i + 1) : ℤ)) :=
      sum_diff_eq lam k
    have hnonneg : (0 : ℤ) ≤ sumDiff := sum_diff_nonneg lam hmono k
    have hlam2k_pos : 0 < rowWidth Y (2 * k) := by
      apply (rowWidth_pos_iff_lt_height Y hY (2 * k)).mpr
      omega
    have hlam2kZ : (1 : ℤ) ≤ (lam (2 * k) : ℤ) := by
      have : 1 ≤ lam (2 * k) := hlam2k_pos
      exact_mod_cast this
    have hrel : 2 * (R : ℤ) - ((Y.card : ℤ) - 3) = sumDiff + (lam (2 * k) : ℤ) - 1 := by
      nlinarith
    left
    omega

end RowArith

section ColumnFailure

/-- With `h = 2k` and paired row widths, column widths count twice the
number of even rows exceeding a threshold. -/
lemma colWidth_eq_two_mul_count (Y : Finset P2) (hY : IsDown2 Y) {k : ℕ}
    (hk : height Y = 2 * k)
    (hpair : ∀ i < k, rowWidth Y (2 * i) = rowWidth Y (2 * i + 1)) (t : ℕ) :
    colWidth Y t =
      2 * ((Finset.range k).filter (fun i => t < rowWidth Y (2 * i))).card := by
  classical
  rw [colWidth_eq_card_lt Y hY t, hk, Finset.card_filter]
  rw [sum_range_even_odd (fun x => if t < rowWidth Y x then (1 : ℕ) else 0) k]
  have hodd :
      (∑ i ∈ Finset.range k,
          (if t < rowWidth Y (2 * i + 1) then (1 : ℕ) else 0)) =
        (∑ i ∈ Finset.range k,
          (if t < rowWidth Y (2 * i) then (1 : ℕ) else 0)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hpair i (Finset.mem_range.mp hi)]
  rw [hodd]
  rw [Finset.card_filter, two_mul]

/-- If row failure pairs `λ_{2i} = λ_{2i+1}` and column failure pairs
`μ_{2j} = μ_{2j+1}`, then every even row width `λ_{2i}` is even. -/
lemma all_even_rows_of_column_pairs (Y : Finset P2) (hY : IsDown2 Y)
    {k l : ℕ} (hk : height Y = 2 * k)
    (hrowpairs : ∀ i < k, rowWidth Y (2 * i) = rowWidth Y (2 * i + 1))
    (hlam0 : rowWidth Y 0 = 2 * l)
    (hcolpairs : ∀ j < l, colWidth Y (2 * j) = colWidth Y (2 * j + 1)) :
    ∀ i < k, ∃ ν : ℕ, rowWidth Y (2 * i) = 2 * ν := by
  intro i hi
  rcases Nat.even_or_odd (rowWidth Y (2 * i)) with heven | hodd
  · rcases heven with ⟨r, hr⟩
    exact ⟨r, by omega⟩
  · exfalso
    rcases hodd with ⟨j, hj⟩
    have hle0 : rowWidth Y (2 * i) ≤ rowWidth Y 0 :=
      rowWidth_mono Y hY (Nat.zero_le _)
    have hjlt : j < l := by omega
    have hcol := hcolpairs j hjlt
    rw [colWidth_eq_two_mul_count Y hY hk hrowpairs (2 * j),
        colWidth_eq_two_mul_count Y hY hk hrowpairs (2 * j + 1)] at hcol
    have hcount_eq :
        ((Finset.range k).filter (fun s => 2 * j < rowWidth Y (2 * s))).card =
          ((Finset.range k).filter (fun s => 2 * j + 1 < rowWidth Y (2 * s))).card := by
      exact Nat.mul_left_cancel (by norm_num : 0 < 2) hcol
    let A : Finset ℕ := (Finset.range k).filter (fun s => 2 * j + 1 < rowWidth Y (2 * s))
    let B : Finset ℕ := (Finset.range k).filter (fun s => 2 * j < rowWidth Y (2 * s))
    have hAB : A ⊆ B := by
      intro s hs
      simp only [A, B, Finset.mem_filter, Finset.mem_range] at hs ⊢
      exact ⟨hs.1, by omega⟩
    have hcardAB : B.card = A.card := hcount_eq
    have heqAB : A = B := Finset.eq_of_subset_of_card_le hAB (le_of_eq hcardAB)
    have hiB : i ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_range]
      exact ⟨hi, by omega⟩
    have hiA : i ∈ A := by
      rw [heqAB]
      exact hiB
    simp only [A, Finset.mem_filter, Finset.mem_range] at hiA
    omega

end ColumnFailure

section DilationTwo

/-- If `X` has even height `2k`, paired row widths, and all even row widths
are even, then `X = D_2(Y)` for a 2D downset `Y` with row widths
`ν_i = λ_{2i}/2`. -/
lemma dilation_two_of_even_pairs (X : Finset P2) (hX : IsDown2 X)
    {k : ℕ} (hk : height X = 2 * k)
    (hrowpairs : ∀ i < k, rowWidth X (2 * i) = rowWidth X (2 * i + 1))
    (heven : ∀ i < k, ∃ ν : ℕ, rowWidth X (2 * i) = 2 * ν) :
    ∃ Y : Finset P2, IsDown2 Y ∧ Dt 2 Y = X := by
  classical
  have hkpos : 0 < k := by
    have hpos := height_pos X hX
    omega
  let nu : ℕ → ℕ := fun i => rowWidth X (2 * i) / 2
  let Y : Finset P2 :=
    (Finset.range k).biUnion (fun i => rowPrefix i (nu i))
  have hmemY : ∀ p : P2, p ∈ Y ↔ p.1 < k ∧ p.2 < nu p.1 := by
    intro p
    exact mem_rowPrefix_biUnion (t := k) (m := nu) (u := p)
  have h2nu : ∀ i < k, 2 * nu i = rowWidth X (2 * i) := by
    intro i hi
    rcases heven i hi with ⟨r, hr⟩
    have hev : Even (rowWidth X (2 * i)) := ⟨r, by omega⟩
    have h := two_mul_div2 hev
    simpa [nu] using h
  have hlam0pos : 0 < rowWidth X 0 := by
    have hz : (0, 0) ∈ X := hX.1
    have := (mem_row_iff X hX 0 0).mp hz
    omega
  have hnu0pos : 0 < nu 0 := by
    have h0 : 0 < k := hkpos
    have h2 : 2 * nu 0 = rowWidth X 0 := by simpa using h2nu 0 h0
    omega
  have hYdown : IsDown2 Y := by
    constructor
    · rw [hmemY]
      exact ⟨hkpos, hnu0pos⟩
    · intro u hu v hv1 hv2
      rw [hmemY] at hu ⊢
      refine ⟨by omega, ?_⟩
      have hmono : rowWidth X (2 * v.1) ≥ rowWidth X (2 * u.1) := by
        apply rowWidth_mono X hX
        omega
      have hnuv : nu u.1 ≤ nu v.1 := by
        have := Nat.div_le_div_right (c := 2) hmono
        simpa [nu] using this
      omega
  have hheight_le : ∀ r < height X, rowWidth X r = rowWidth X (2 * (r / 2)) := by
    intro r hr
    have hmod := Nat.mod_lt r (by norm_num : 0 < 2)
    have hdecomp : 2 * (r / 2) + r % 2 = r := by
      have := Nat.div_add_mod' r 2
      omega
    have hdivlt : r / 2 < k := by
      rw [div2_lt_iff]
      omega
    by_cases hrem : r % 2 = 0
    · have hr_eq : r = 2 * (r / 2) := by omega
      conv_lhs => rw [hr_eq]
    · have hrem1 : r % 2 = 1 := by omega
      have hr_eq : r = 2 * (r / 2) + 1 := by omega
      conv_lhs => rw [hr_eq]
      exact (hrowpairs (r / 2) hdivlt).symm
  refine ⟨Y, hYdown, ?_⟩
  ext p
  rw [mem_Dt_iff (by norm_num : 0 < 2), hmemY, mem_row_iff X hX]
  constructor
  · rintro ⟨h1, h2⟩
    have hri : p.1 / 2 < k := by simpa using h1
    have hsi : p.2 / 2 < nu (p.1 / 2) := by simpa using h2
    have hr : p.1 < height X := by
      rw [hk, ← div2_lt_iff]
      exact hri
    have h2nu' := h2nu (p.1 / 2) hri
    have hlam := hheight_le p.1 hr
    have hs : p.2 < 2 * nu (p.1 / 2) := (div2_lt_iff).mp hsi
    rw [h2nu', ← hlam] at hs
    exact hs
  · intro hs
    have hrowpos : 0 < rowWidth X p.1 := Nat.zero_lt_of_lt hs
    have hr : p.1 < height X := (rowWidth_pos_iff_lt_height X hX p.1).mp hrowpos
    have hri : p.1 / 2 < k := by
      rw [div2_lt_iff, ← hk]
      exact hr
    refine ⟨hri, ?_⟩
    rw [div2_lt_iff]
    have h2nu' := h2nu (p.1 / 2) hri
    have hlam := hheight_le p.1 hr
    rw [h2nu', ← hlam]
    exact hs

end DilationTwo

section NonDilation

/-- If `X` contains both coordinate variables and is not a `2 × 2` dilation,
then `2 vm(G(X)) ≥ |X| - 3` (over `ℤ`). -/
lemma two_d_non_dilation_bound (X : Finset P2) (hX : IsDown2 X)
    (hx : ((1, 0) : P2) ∈ X) (hy : ((0, 1) : P2) ∈ X)
    (hnd : ∀ Y : Finset P2, IsDown2 Y → Dt 2 Y ≠ X) :
    (X.card : ℤ) - 3 ≤ 2 * (vmG X : ℤ) := by
  classical
  -- Both variables imply λ_0 ≥ 2 and height ≥ 2.
  have hlam0 : 2 ≤ rowWidth X 0 := by
    have h := (mem_row_iff X hX 0 1).mp hy
    omega
  have hheight2 : 2 ≤ height X := by
    have hp : 0 < rowWidth X 1 := by
      have := (mem_row_iff X hX 1 0).mp hx
      omega
    have := (rowWidth_pos_iff_lt_height X hX 1).mp hp
    omega
  have hcol0 : 2 ≤ rowWidth (transpose X) 0 := by
    rw [rowWidth_transpose, colWidth_eq_card_lt X hX 0]
    have hset : (Finset.range (height X)).filter (fun i => 0 < rowWidth X i) =
        Finset.range (height X) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, (rowWidth_pos_iff_lt_height X hX i).mpr h⟩
    rw [hset, Finset.card_range]
    exact hheight2
  by_contra hnot
  have hfail : 2 * (vmG X : ℤ) < (X.card : ℤ) - 3 := by omega
  -- Row matching fails.
  let R : ℕ := (rowMatching X hX).S.card
  have hRle : (R : ℤ) ≤ (vmG X : ℤ) := by
    have := le_vmG (M := rowMatching X hX) (rowMatching_isG X hX)
    exact_mod_cast this
  have hRfail : 2 * (R : ℤ) < (X.card : ℤ) - 3 := by omega
  have hrowarith := rowMatching_arith X hX hlam0
  have hrow_fail := hrowarith.resolve_left (by omega)
  rcases hrow_fail with ⟨k, hk, h2R, hrowpairs⟩
  -- Transpose row matching fails (column failure).
  let Rt : ℕ := (rowMatching (transpose X) (isDown2_transpose hX)).S.card
  have hRt_eq_C : Rt = (colMatching X hX).S.card := by
    unfold colMatching
    rw [LoopyMatch.card_unswapMatch]
  have hCle : ((colMatching X hX).S.card : ℤ) ≤ (vmG X : ℤ) := by
    have := le_vmG (M := colMatching X hX) (colMatching_isG X hX)
    exact_mod_cast this
  have hCfail : 2 * ((colMatching X hX).S.card : ℤ) < (X.card : ℤ) - 3 := by omega
  have hCfail' : 2 * (Rt : ℤ) < ((transpose X).card : ℤ) - 3 := by
    rw [card_transpose]
    omega
  have harithT := rowMatching_arith (transpose X) (isDown2_transpose hX) hcol0
  have hcol_fail := harithT.resolve_left (by omega)
  rcases hcol_fail with ⟨l, hl, h2Rt, hcolpairs⟩
  -- `height (transpose X) = rowWidth X 0`
  have hl0 : rowWidth X 0 = 2 * l := by
    rw [← height_transpose_eq_rowWidth_zero X hX]
    exact hl
  have hcolpairs' : ∀ j < l,
      colWidth X (2 * j) = colWidth X (2 * j + 1) := by
    intro j hj
    have := hcolpairs j hj
    rwa [rowWidth_transpose, rowWidth_transpose] at this
  have heven := all_even_rows_of_column_pairs X hX hk hrowpairs hl0 hcolpairs'
  have hdil := dilation_two_of_even_pairs X hX hk hrowpairs heven
  rcases hdil with ⟨Y, hY, hYX⟩
  exact hnd Y hY hYX

end NonDilation

end

end NumericalSemigroup.Paper33
