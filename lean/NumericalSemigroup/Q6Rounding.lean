import NumericalSemigroup.Q6Algebra

/-!
# Rounding and the LP objective bound

This file finishes the semigroup-to-LP inequality:
* cell facts for the open-cell rounding correction `extra = 1/ld` and
  `extra = 0` on point cells;
* the rounding bound `rho >= lambda (n + D) + extra`;
* the evaluation of `const + c^T lpX + extra` as at most
  `W_0(S) - Phi_6(n)`.
-/

open NumericalSemigroup
open scoped BigOperators

namespace Q6LP

noncomputable section

open Q6 GeneralProfilesQ6 Depth5Gen

attribute [local irreducible] richTypes rawRich

lemma cell_extra_spec :
    ∀ i : Fin 20,
      ((cellAt i.val).isOpen = true →
        (cellAt i.val).en = 1 ∧ (cellAt i.val).ed = (cellAt i.val).ld ∧
          0 < (cellAt i.val).ld)
      ∧ ((cellAt i.val).isOpen = false →
        (cellAt i.val).en = 0 ∧ 0 < (cellAt i.val).ed) := by
  decide

lemma rho_ge_lambda_rounding {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ))) :
    ((cellAt i).ln : ℚ) / ((cellAt i).ld : ℚ) *
        ((nOf (prof S) + Dtot S : Nat) : ℚ) + extra (cellAt i) ≤ (S.rho : ℚ) := by
  set c := cellAt i
  have hspec := cell_extra_spec ⟨i, hi⟩
  have hldpos_nat := goodPos_of_lt hi
  have hldpos : (0 : ℚ) < (c.ld : ℚ) := by exact_mod_cast hldpos_nat.1
  have hmdpos : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  have hmge : (((nOf (prof S) + Dtot S : Nat)) : ℚ) ≤ (S.mult : ℚ) := by
    have h := mult_ge_n_add_Dtrace S hq hp5
    rw [nOf_prof_eq_Pleft hq hp5]
    exact_mod_cast h
  have hlnnonneg : (0 : ℚ) ≤ (c.ln : ℚ) := Nat.cast_nonneg _
  by_cases hopen : c.isOpen = true
  · have hen : extra c = 1 / (c.ld : ℚ) := by
      rcases hspec.1 hopen with ⟨h1, h2, h3⟩
      unfold extra
      rw [h1, h2]
      rfl
    have hincell := hcell
    unfold InCellAt InCell at hincell
    rw [hopen] at hincell
    simp only [if_true] at hincell
    have hlt : (c.ln : ℚ) / (c.ld : ℚ) < (S.rho : ℚ) / (S.mult : ℚ) := hincell.1
    have h1 : (c.ln : ℚ) / (c.ld : ℚ) * (c.ld : ℚ) <
        ((S.rho : ℚ) / (S.mult : ℚ)) * (c.ld : ℚ) :=
      mul_lt_mul_of_pos_right hlt hldpos
    have h2 : (c.ln : ℚ) / (c.ld : ℚ) * (c.ld : ℚ) = (c.ln : ℚ) := by
      field_simp
    rw [h2] at h1
    have h3 : (c.ln : ℚ) * (S.mult : ℚ) <
        (((S.rho : ℚ) / (S.mult : ℚ)) * (c.ld : ℚ)) * (S.mult : ℚ) :=
      mul_lt_mul_of_pos_right h1 hmdpos
    have h4 : (((S.rho : ℚ) / (S.mult : ℚ)) * (c.ld : ℚ)) * (S.mult : ℚ) =
        (c.ld : ℚ) * (S.rho : ℚ) := by
      field_simp
    rw [h4] at h3
    have hcross2 : (c.ln : ℚ) * ((nOf (prof S) + Dtot S : Nat) : ℚ) <
        (c.ld : ℚ) * (S.rho : ℚ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmge hlnnonneg) h3
    have hnatlt : c.ln * (nOf (prof S) + Dtot S) < c.ld * S.rho := by
      have h := hcross2
      push_cast at h
      exact_mod_cast h
    have hnatle : c.ln * (nOf (prof S) + Dtot S) + 1 ≤ c.ld * S.rho := by omega
    rw [hen]
    have hsum : (c.ln : ℚ) / (c.ld : ℚ) * ((nOf (prof S) + Dtot S : Nat) : ℚ) +
        1 / (c.ld : ℚ) =
        (((c.ln * (nOf (prof S) + Dtot S) + 1 : Nat)) : ℚ) / (c.ld : ℚ) := by
      push_cast
      field_simp
    rw [hsum]
    rw [div_le_iff₀ hldpos]
    have hcast : (((c.ln * (nOf (prof S) + Dtot S) + 1 : Nat)) : ℚ) ≤
        ((c.ld * S.rho : Nat) : ℚ) := by exact_mod_cast hnatle
    push_cast at hcast
    push_cast
    rw [mul_comm (S.rho : ℚ) (c.ld : ℚ)]
    linarith [hcast]
  · have hclosed : c.isOpen = false := by
      cases hb : c.isOpen
      · rfl
      · exact absurd hb hopen
    rcases hspec.2 hclosed with ⟨hen0, h_edpos_nat⟩
    have hepar : extra c = 0 := by
      unfold extra
      rw [hen0]
      simp
    have hincell := hcell
    unfold InCellAt InCell at hincell
    simp only [InCellAt, InCell, c, hclosed, Bool.false_eq_true, ite_false] at hincell
    have hlam : (c.ln : ℚ) / (c.ld : ℚ) = (S.rho : ℚ) / (S.mult : ℚ) :=
      hincell.symm
    have haNonneg : (0 : ℚ) ≤ (S.rho : ℚ) / (S.mult : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hmdpos)
    have hle : (c.ln : ℚ) / (c.ld : ℚ) * ((nOf (prof S) + Dtot S : Nat) : ℚ) ≤
        (c.ln : ℚ) / (c.ld : ℚ) * (S.mult : ℚ) :=
      mul_le_mul_of_nonneg_left hmge (by rw [hlam]; exact haNonneg)
    have heq : (c.ln : ℚ) / (c.ld : ℚ) * (S.mult : ℚ) = (S.rho : ℚ) := by
      rw [hlam]
      field_simp
    rw [hepar, add_zero]
    linarith

/-! ## The objective evaluation -/

lemma dot_cvec_lpX_eq_W {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ))) :
    RationalLP.dot (cvec (prof S) (cellAt i)) (lpX S i)
      = ((S.W0 : ℚ) - (S.rho : ℚ) -
          5 * (nOf (prof S) : ℚ) * ((nOf (prof S) : ℚ) - 1) +
          (nOf (prof S) : ℚ) * (LpFun (prof S) : ℚ))
        + ((cellAt i).ln : ℚ) / ((cellAt i).ld : ℚ) * (Dtot S : ℚ) := by
  rw [dot_cvec_lpX_eq hq hp5 hi hcell]
  have hW := q6_W0_sub_rho_expansion S hq hp5
  have hW' : S.W0 - (S.rho : ℤ) =
      5 * (nOf (prof S) : ℤ) * ((nOf (prof S) : ℤ) - 1) -
        (nOf (prof S) : ℤ) * (LpFun (prof S) : ℤ) +
        ∑ j ∈ (Finset.Icc 2 6 : Finset Nat),
          ((nOf (prof S) : ℤ) * (6 - Int.ofNat j) - 6) *
            (Dlevel S j : ℤ) := by
    rw [hW, ← nOf_prof_eq_Pleft (S := S) hq hp5, ← Lp_prof_eq S]
  have hWq : ((S.W0 : ℚ) - (S.rho : ℚ)) =
      5 * (nOf (prof S) : ℚ) * ((nOf (prof S) : ℚ) - 1) -
        (nOf (prof S) : ℚ) * (LpFun (prof S) : ℚ) +
        ∑ j ∈ (Finset.Icc 2 6 : Finset Nat),
          ((nOf (prof S) : ℚ) * (6 - (j : ℚ)) - 6) *
            (Dlevel S j : ℚ) := by
    have hcast := congrArg (fun z : ℤ => (z : ℚ)) hW'
    push_cast at hcast
    exact hcast
  have hcoeff : ∀ j : Nat,
      (coeffInt (nOf (prof S)) j : ℚ) =
        (nOf (prof S) : ℚ) * (6 - (j : ℚ)) - 6 := by
    intro j
    unfold coeffInt
    push_cast
    ring
  have hsum : (∑ j ∈ (Finset.Icc 2 6 : Finset Nat),
        (coeffInt (nOf (prof S)) j : ℚ) * (Dlevel S j : ℚ))
      = ∑ j ∈ (Finset.Icc 2 6 : Finset Nat),
          ((nOf (prof S) : ℚ) * (6 - (j : ℚ)) - 6) *
            (Dlevel S j : ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hcoeff j]
  rw [hsum]
  linarith

/-- **Semigroup objective bound.**  The LP objective plus rounding
correction is at most `W_0(S) - Phi_6(n)`. -/
theorem lpX_objective_le {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i : Nat} (hi : i < 20)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ)))
    (hn2 : 2 ≤ nOf (prof S)) (hn6 : nOf (prof S) ≤ 6) :
    constQ (prof S) (cellAt i) +
        RationalLP.dot (cvec (prof S) (cellAt i)) (lpX S i) +
        extra (cellAt i)
      ≤ ((S.W0 - FinalConditional.Phi 6 (nOf (prof S)) : ℤ) : ℚ) := by
  set n := nOf (prof S)
  set lam : ℚ := ((cellAt i).ln : ℚ) / ((cellAt i).ld : ℚ)
  have hdot := dot_cvec_lpX_eq_W (S := S) hq hp5 hi hcell
  have hround := rho_ge_lambda_rounding (S := S) hq hp5 hi hcell
  have hK := KfunQ_eq_Phi (n := n) hn2 hn6
  have hLp := Lp_prof_eq S
  -- unfold constQ
  have hconst : constQ (prof S) (cellAt i) =
      KfunQ n - (n : ℚ) * (LpFun (prof S) : ℚ) + lam * (n : ℚ) := by
    unfold constQ
    ring
  rw [hconst, hdot]
  -- rewrite lam and substitute K
  have hround' : lam * ((nOf (prof S) + Dtot S : Nat) : ℚ) + extra (cellAt i) ≤
      (S.rho : ℚ) := by
    simpa [lam] using hround
  have hsplit : lam * (Dtot S : ℚ) = lam * ((nOf (prof S) + Dtot S : Nat) : ℚ) -
      lam * (n : ℚ) := by
    push_cast
    ring
  rw [hsplit]
  rw [hK]
  have hcastPhi : ((S.W0 - FinalConditional.Phi 6 n : ℤ) : ℚ) =
      (S.W0 : ℚ) - (FinalConditional.Phi 6 n : ℚ) := by push_cast; ring
  rw [hcastPhi]
  linarith

end
end Q6LP
