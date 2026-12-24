import NumericalSemigroup.Section5
import NumericalSemigroup.CondensedMacaulay

/-!
# Bridge from condensed Macaulay interfaces to concentrated Theorem C

`NumericalSemigroup.Section5` already proves all finite monomial-survivor counts
and the arithmetic deduction of Theorem C.  Its `MacaulayBoundsFor` structure,
however, assumes the three inequalities derived from Macaulay.  Here we prove
all three, leaving only `CondensedMacaulay` and `BinomialNormalForms` for the
three explicit standard-graded quotient Hilbert sequences as external inputs.
-/

namespace GeneralQ4Infrastructure

open NumericalSemigroup
open NumericalSemigroup.Section5

/-- `(1,k-1,α₂,v,z,0,...)`: quotient used by concentrated `lemma_one`. -/
noncomputable def lemmaOneH (S : NS) : ℕ → ℕ
  | 0 => 1
  | 1 => S.Pleft.card - 1
  | 2 => S.alpha 2
  | 3 => v S
  | 4 => z S
  | _ => 0

/-- `(1,k-1,α₂+u,v+w,z,0,...)`: quotient used by `lemma_two`. -/
noncomputable def lemmaTwoH (S : NS) : ℕ → ℕ
  | 0 => 1
  | 1 => S.Pleft.card - 1
  | 2 => S.alpha 2 + u S
  | 3 => v S + w S
  | 4 => z S
  | _ => 0

/-- `(1,k-1,α₂,v-ov₃,z-ov₄,0,...)`: cumulative quotient used by
`lemma_three`. -/
noncomputable def lemmaThreeH (S : NS) : ℕ → ℕ
  | 0 => 1
  | 1 => S.Pleft.card - 1
  | 2 => S.alpha 2
  | 3 => v S - ov3 S
  | 4 => z S - ov4 S
  | _ => 0

lemma cast_card_sub_one {k : ℕ} (hk : 4 ≤ k) :
    (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
  simpa using (Nat.cast_sub (R := ℝ) (n := k) (m := 1) (by omega))

/-- Prove the complete numerical Macaulay interface for a concentrated
semigroup.  Each pair `(M,N)` still has to be obtained from Theorem 5.10 and
Lemma 5.6 applied to the corresponding standard graded algebra. -/
theorem macaulayBoundsFor_of_condensed (S : NS) (hk : 4 ≤ S.Pleft.card)
    (M1 : CondensedMacaulay (fun r => (lemmaOneH S r : ℝ)))
    (N1 : BinomialNormalForms (fun r => (lemmaOneH S r : ℝ)))
    (M2 : CondensedMacaulay (fun r => (lemmaTwoH S r : ℝ)))
    (N2 : BinomialNormalForms (fun r => (lemmaTwoH S r : ℝ)))
    (M3 : CondensedMacaulay (fun r => (lemmaThreeH S r : ℝ)))
    (N3 : BinomialNormalForms (fun r => (lemmaThreeH S r : ℝ))) :
    NumericalSemigroup.Section5.MacaulayBoundsFor S := by
  have hk2 : 2 ≤ S.Pleft.card := by omega
  have hh1 : (((lemmaOneH S 1 : ℕ) : ℝ)) = (S.Pleft.card : ℝ) - 1 := by
    exact cast_card_sub_one hk
  have hh2 : (((lemmaTwoH S 1 : ℕ) : ℝ)) = (S.Pleft.card : ℝ) - 1 := by
    exact cast_card_sub_one hk
  have hh3 : (((lemmaThreeH S 1 : ℕ) : ℝ)) = (S.Pleft.card : ℝ) - 1 := by
    exact cast_card_sub_one hk
  refine ⟨hk, ?_, ?_, ?_⟩
  · simpa [lemmaOneH] using
      (four_mul_le_shifted_auto (lemmaOneH S) S.Pleft.card M1 N1 hk2 hh1)
  · simpa [NumericalSemigroup.Section5.R, lemmaTwoH] using
      (four_degree_three_le_wilfR_nat (lemmaTwoH S) S.Pleft.card M2 N2 hk hh2)
  · simpa [lemmaThreeH] using
      (four_mul_le_shifted_auto (lemmaThreeH S) S.Pleft.card M3 N3 hk2 hh3)

/-- Concentrated Theorem C with every numerical Macaulay inequality proved.
The assumptions are now exactly the missing general graded-algebra/normal-form
interfaces, rather than the three desired inequalities themselves. -/
theorem theorem_C_of_condensed (S : NS) (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hk : 4 ≤ S.Pleft.card)
    (M1 : CondensedMacaulay (fun r => (lemmaOneH S r : ℝ)))
    (N1 : BinomialNormalForms (fun r => (lemmaOneH S r : ℝ)))
    (M2 : CondensedMacaulay (fun r => (lemmaTwoH S r : ℝ)))
    (N2 : BinomialNormalForms (fun r => (lemmaTwoH S r : ℝ)))
    (M3 : CondensedMacaulay (fun r => (lemmaThreeH S r : ℝ)))
    (N3 : BinomialNormalForms (fun r => (lemmaThreeH S r : ℝ))) :
    (4 : ℤ) * (S.alpha 4 : ℤ) ≤ (R S.Pleft.card : ℤ) +
      (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
      ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ) :=
  NumericalSemigroup.Section5.theorem_C_concentrated hq hconc
    (macaulayBoundsFor_of_condensed S hk M1 N1 M2 N2 M3 N3)

end GeneralQ4Infrastructure
