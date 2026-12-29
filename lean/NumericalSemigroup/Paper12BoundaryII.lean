import NumericalSemigroup.Paper12Boundary
import NumericalSemigroup.Paper12BoundaryGapB
import NumericalSemigroup.Paper12RhoboundII

/-!
# Paper 12: proof of `RhoBoundIIBoundary` and unconditional boundary theorems

The paper evaluates the finite maximum in `lem:rhobound`(ii) at `b₃ = 1`.
This module formalizes that elementary maximum argument:

* `two_mul_choose_pred_le` is the doubling step for binomial coefficients;
* `choose_geometric_bound_aux` and `mul_choose_geometric_bound` give the
  paper's geometric decay `C(N-b-1,r-1) * 2^(b-1) ≤ C(N-2,r-1)`;
* `rhoIITerm_le_one` and `rhoIIMax_le_rhoIITerm_one` show that `b₃ = 1`
  maximizes the finite list in `lem:rhobound`(ii);
* `rhoIITerm_one_eq` evaluates the `b₃ = 1` term in closed form.

Consequently `rhoBoundIIBoundary_proved` discharges the explicit
`RhoBoundIIBoundary` predicate, and the boundary lemmas
`lem_boundarymeasure_unconditional`, `lem_boundaryclose_unconditional` and
the paper-faithful `thm_qboundary_unconditional` follow without that
hypothesis.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.Paper12

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12

noncomputable section

/-- Elementary doubling inequality for binomial coefficients:
if `k ≤ M - 1` and `M ≤ 2k`, then `2 C(M-1,k) ≤ C(M,k)`. -/
lemma two_mul_choose_pred_le {M k : ℕ} (hMpos : 1 ≤ M) (hk : k ≤ M - 1)
    (hM : M ≤ 2 * k) :
    2 * Nat.choose (M - 1) k ≤ Nat.choose M k := by
  -- `M - k > 0` in this range.
  have hkM : 0 < M - k := by omega
  -- `C(M-1,k) * M = C(M,k) * (M-k)`.
  have hmul := Nat.choose_mul_succ_eq (M - 1) k
  rw [show M - 1 + 1 = M by omega] at hmul
  -- `M ≤ 2k` gives `2(M-k) ≤ M`.
  have h2 : 2 * (M - k) ≤ M := by omega
  have hle : 2 * Nat.choose (M - 1) k * (M - k) ≤
      Nat.choose M k * (M - k) := by
    calc
      2 * Nat.choose (M - 1) k * (M - k) =
          Nat.choose (M - 1) k * (2 * (M - k)) := by ring
      _ ≤ Nat.choose (M - 1) k * M := Nat.mul_le_mul_left _ h2
      _ = Nat.choose M k * (M - k) := hmul
  exact Nat.le_of_mul_le_mul_right hle hkM

/-- The paper's geometric decay estimate for the second term of the finite
maximum: for `1 ≤ b`, `b ≤ N - r + 1` and `2 ≤ r`, `N ≤ 2r`,
`C(N-b-1,r-1) * 2^(b-1) ≤ C(N-2,r-1)`. -/
lemma choose_geometric_bound_aux {N r : ℕ} (hr : 2 ≤ r) (hN : N ≤ 2 * r) :
    ∀ b : ℕ, 1 ≤ b → b ≤ N - r + 1 →
      Nat.choose (N - b - 1) (r - 1) * 2 ^ (b - 1) ≤
        Nat.choose (N - 2) (r - 1) := by
  intro b
  refine Nat.le_induction (m := 1)
    (motive := fun t _ => t ≤ N - r + 1 →
      Nat.choose (N - t - 1) (r - 1) * 2 ^ (t - 1) ≤
        Nat.choose (N - 2) (r - 1))
    ?base ?step b
  · -- Base `b = 1`: both sides are `C(N-2,r-1)`.
    intro _
    have hidx : N - 1 - 1 = N - 2 := by omega
    rw [hidx]
    simp
  · intro t ht ih htb
    -- `t ≤ N - r` from `t+1 ≤ N-r+1`.
    have htb' : t ≤ N - r := by omega
    let M := N - t - 1
    have hMdef : M = N - t - 1 := rfl
    have hMle : M ≤ 2 * (r - 1) := by dsimp [M]; omega
    by_cases hlt : M - 1 < r - 1
    · -- The new binomial coefficient vanishes.
      have hzero : Nat.choose (M - 1) (r - 1) = 0 :=
        Nat.choose_eq_zero_of_lt hlt
      have hidx : N - (t + 1) - 1 = M - 1 := by dsimp [M]; omega
      rw [hidx, hzero]
      simp
    · -- Apply the doubling inequality at `M`.
      have hkM : r - 1 ≤ M - 1 := by omega
      have hMpos : 1 ≤ M := by dsimp [M]; omega
      have hstep := two_mul_choose_pred_le (M := M) (k := r - 1) hMpos hkM hMle
      have hidx : N - (t + 1) - 1 = M - 1 := by dsimp [M]; omega
      have hpow : (2 : ℕ) ^ (t + 1 - 1) = 2 * 2 ^ (t - 1) := by
        rw [show t + 1 - 1 = t by omega]
        conv_lhs => rw [show t = (t - 1) + 1 by omega]
        rw [pow_succ]
        ring
      calc
        Nat.choose (N - (t + 1) - 1) (r - 1) * 2 ^ (t + 1 - 1)
            = Nat.choose (M - 1) (r - 1) * (2 * 2 ^ (t - 1)) := by
              rw [hidx, hpow]
        _ = 2 * Nat.choose (M - 1) (r - 1) * 2 ^ (t - 1) := by ring
        _ ≤ Nat.choose M (r - 1) * 2 ^ (t - 1) :=
            Nat.mul_le_mul_right _ hstep
        _ = Nat.choose (N - t - 1) (r - 1) * 2 ^ (t - 1) := by rw [hMdef]
        _ ≤ Nat.choose (N - 2) (r - 1) := ih (by omega)

/-- `b ≤ 2^(b-1)` for `b ≥ 1`. -/
lemma le_two_pow_pred {b : ℕ} (hb : 1 ≤ b) : b ≤ 2 ^ (b - 1) := by
  refine Nat.le_induction (m := 1)
    (motive := fun t _ => t ≤ 2 ^ (t - 1)) (by norm_num) ?_ b hb
  intro t ht ih
  have ht1 : 1 ≤ t := ht
  have hpow : 2 ^ (t + 1 - 1) = 2 * 2 ^ (t - 1) := by
    rw [show t + 1 - 1 = t by omega]
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [hpow]
  omega

/-- The second numerator term is bounded by the `b = 1` second term. -/
lemma mul_choose_geometric_bound {N r b : ℕ} (hr : 2 ≤ r)
    (hN : N ≤ 2 * r) (hb1 : 1 ≤ b) (hb : b ≤ N - r + 1) :
    b * Nat.choose (N - b - 1) (r - 1) ≤ Nat.choose (N - 2) (r - 1) := by
  have hgeo := choose_geometric_bound_aux hr hN b hb1 hb
  have hpow := le_two_pow_pred hb1
  calc
    b * Nat.choose (N - b - 1) (r - 1)
        ≤ 2 ^ (b - 1) * Nat.choose (N - b - 1) (r - 1) :=
          Nat.mul_le_mul_right _ hpow
    _ = Nat.choose (N - b - 1) (r - 1) * 2 ^ (b - 1) := Nat.mul_comm _ _
    _ ≤ Nat.choose (N - 2) (r - 1) := hgeo

/-- Every term of the `lem:rhobound`(ii) maximum is at most the `b₃ = 1`
term. -/
lemma rhoIITerm_le_one {n r b : ℕ} (hr : 9 ≤ r)
    (hn : n = r + 1 ∨ n = r + 2) (hb1 : 1 ≤ b) (hbn : b ≤ n - 1) :
    rhoIITerm n r b ≤ rhoIITerm n r 1 := by
  by_cases hb : b = 1
  · subst b
    exact le_rfl
  have hb2 : 2 ≤ b := by omega
  let N := n + r - 2
  have hNb : n - 1 - b + r - 1 = N - b := by dsimp [N]; omega
  have hNb1 : n - 1 - b + r - 2 = N - b - 1 := by dsimp [N]; omega
  have hN1 : n - 1 - 1 + r - 1 = N - 1 := by dsimp [N]; omega
  have hN2 : n - 1 - 1 + r - 2 = N - 2 := by dsimp [N]; omega
  have hNle : N ≤ 2 * r := by dsimp [N]; rcases hn with h | h <;> omega
  have hbr : b ≤ N - r + 1 := by dsimp [N]; omega
  -- First numerator term is bounded by `C(N-2,r)`.
  have hchoose_r : Nat.choose (N - b) r ≤ Nat.choose (N - 2) r :=
    Nat.choose_le_choose r (by omega)
  -- Second numerator term is bounded by `C(N-2,r-1)`.
  have hchoose_second : b * Nat.choose (N - b - 1) (r - 1) ≤
      Nat.choose (N - 2) (r - 1) :=
    mul_choose_geometric_bound (hr := by omega) hNle hb1 hbr
  have hchoose_last : Nat.choose (N - 2) r ≤ Nat.choose (N - 1) r :=
    Nat.choose_le_choose r (by omega)
  have hnum : Nat.choose (N - b) r + b * Nat.choose (N - b - 1) (r - 1) ≤
      Nat.choose (N - 1) r + Nat.choose (N - 2) (r - 1) := by omega
  unfold rhoIITerm
  rw [hNb, hNb1, hN1, hN2]
  have hden : (0 : ℚ) < ((Nat.choose (n + r - 2) r : ℕ) : ℚ) := by
    have hpos : 0 < Nat.choose (n + r - 2) r := by
      apply Nat.choose_pos
      rcases hn with h | h <;> omega
    exact_mod_cast hpos
  apply div_le_div_of_nonneg_right _ (le_of_lt hden)
  have hnumQ : ((Nat.choose (N - b) r +
        b * Nat.choose (N - b - 1) (r - 1) : ℕ) : ℚ) ≤
      ((Nat.choose (N - 1) r + Nat.choose (N - 2) (r - 1) : ℕ) : ℚ) := by
    exact_mod_cast hnum
  simpa using hnumQ

/-- `rhoIIMax` is attained at `b₃ = 1`. -/
lemma rhoIIMax_le_rhoIITerm_one {n r : ℕ} (hr : 9 ≤ r)
    (hn : n = r + 1 ∨ n = r + 2) :
    rhoIIMax n r (by rcases hn with h | h <;> omega) ≤ rhoIITerm n r 1 := by
  unfold rhoIIMax
  apply Finset.max'_le
  intro x hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hb1, hbn⟩ := Finset.mem_Icc.mp hb
  exact rhoIITerm_le_one hr hn hb1 hbn

/-- Pure rational algebra behind the `b₃ = 1` evaluation. -/
lemma ratio_from_relations {A B C N r : ℚ} (hA : 0 < A) (hN : 0 < N)
    (hN1 : 0 < N - 1) (hNr : 0 < N - r)
    (hrel1 : A * N = C * (N - r)) (hrel2 : B * (N - 1) = A * r) :
    (A + B) / C = (N - 1 + r) / (N - 1) * ((N - r) / N) := by
  have hC : C = A * N / (N - r) := by
    rw [eq_div_iff (ne_of_gt hNr)]
    linarith [hrel1]
  have hB : B = A * r / (N - 1) := by
    rw [eq_div_iff (ne_of_gt hN1)]
    linarith [hrel2]
  rw [hC, hB]
  field_simp [ne_of_gt hA, ne_of_gt hN, ne_of_gt hN1, ne_of_gt hNr]

/-- Exact evaluation of the `b₃ = 1` term: the two displayed formulas of
`lem:boundarymeasure`. -/
lemma rhoIITerm_one_eq {n r : ℕ} (hr : 9 ≤ r)
    (hn : n = r + 1 ∨ n = r + 2) :
    rhoIITerm n r 1 =
      if n = r + 1 then
        ((r : ℚ) - 1) * (3 * (r : ℚ) - 2) /
          ((2 * (r : ℚ) - 1) * (2 * (r : ℚ) - 2))
      else (3 * (r : ℚ) - 1) / (2 * (2 * (r : ℚ) - 1)) := by
  let N := n + r - 2
  have hN1 : n - 1 - 1 + r - 1 = N - 1 := by dsimp [N]; omega
  have hN2 : n - 1 - 1 + r - 2 = N - 2 := by dsimp [N]; omega
  have hNpos : 0 < N := by dsimp [N]; rcases hn with h | h <;> omega
  have hN2pos : 0 < N - 1 := by dsimp [N]; rcases hn with h | h <;> omega
  have hNrpos : r ≤ N := by dsimp [N]; rcases hn with h | h <;> omega
  -- Two binomial relations from Pascal's rule and `choose_mul_succ_eq`.
  have hrel1 : Nat.choose (N - 1) r * N = Nat.choose N r * (N - r) := by
    have h := Nat.choose_mul_succ_eq (N - 1) r
    rw [show N - 1 + 1 = N by omega] at h
    exact h
  have hrel2 : Nat.choose (N - 2) (r - 1) * (N - 1) =
      Nat.choose (N - 1) r * r := by
    have hA := Nat.choose_succ_right_eq (N - 1) (r - 1)
    have hk : r - 1 + 1 = r := by omega
    have hsubA : N - 1 - (r - 1) = N - r := by omega
    rw [hk, hsubA] at hA
    have hB := Nat.choose_mul_succ_eq (N - 2) (r - 1)
    rw [show N - 2 + 1 = N - 1 by omega,
      show N - 1 - (r - 1) = N - r by omega] at hB
    exact hB.trans hA.symm
  have hrel1Q : (Nat.choose (N - 1) r : ℚ) * (N : ℚ) =
      (Nat.choose N r : ℚ) * ((N : ℚ) - (r : ℚ)) := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) hrel1
    push_cast at h
    rw [Nat.cast_sub hNrpos] at h
    exact h
  have hrel2Q : (Nat.choose (N - 2) (r - 1) : ℚ) * ((N : ℚ) - 1) =
      (Nat.choose (N - 1) r : ℚ) * (r : ℚ) := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) hrel2
    push_cast at h
    rw [Nat.cast_sub (by omega : 1 ≤ N)] at h
    exact h
  have hApos : (0 : ℚ) < (Nat.choose (N - 1) r : ℚ) := by
    have hpos : 0 < Nat.choose (N - 1) r := by
      apply Nat.choose_pos
      rcases hn with h | h <;> omega
    exact_mod_cast hpos
  have h1 : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hNpos
  have h2 : (0 : ℚ) < (N : ℚ) - 1 := by
    have hN2'' : 1 < N := by omega
    have : (1 : ℚ) < (N : ℚ) := by exact_mod_cast hN2''
    linarith
  have hNr : (0 : ℚ) < (N : ℚ) - (r : ℚ) := by
    have : (r : ℚ) < (N : ℚ) := by
      exact_mod_cast (show r < N by dsimp [N]; rcases hn with h | h <;> omega)
    linarith
  have hratio := ratio_from_relations (A := (Nat.choose (N - 1) r : ℚ))
    (B := (Nat.choose (N - 2) (r - 1) : ℚ)) (C := (Nat.choose N r : ℚ))
    (N := (N : ℚ)) (r := (r : ℚ)) hApos h1 h2 hNr hrel1Q hrel2Q
  unfold rhoIITerm
  rw [hN1, hN2]
  have hnumerator : ((Nat.choose (N - 1) r +
        1 * Nat.choose (N - 2) (r - 1) : ℕ) : ℚ) =
      (Nat.choose (N - 1) r : ℚ) + (Nat.choose (N - 2) (r - 1) : ℚ) := by
    push_cast
    ring
  have hden_eq : ((Nat.choose (n + r - 2) r : ℕ) : ℚ) =
      (Nat.choose N r : ℚ) := by
    dsimp [N]
  rw [hnumerator, hden_eq, hratio]
  have hrQ : (9 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  rcases hn with hnA | hnB
  · -- Case `n = r + 1`, so `N = 2r - 1`.
    have hNval : N = 2 * r - 1 := by dsimp [N]; omega
    have hNQ : (N : ℚ) = 2 * (r : ℚ) - 1 := by
      rw [hNval, Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]
    rw [ite_eq_left hnA, hNQ]
    field_simp [show (2 * (r : ℚ) - 1) ≠ 0 by linarith,
      show (2 * (r : ℚ) - 1 - 1) ≠ 0 by linarith,
      show (2 * (r : ℚ) - 1 - (r : ℚ)) ≠ 0 by linarith,
      show (2 * (r : ℚ) - 1 - 1 + (r : ℚ)) ≠ 0 by linarith,
      show ((r : ℚ) - 1) ≠ 0 by linarith,
      show (2 * ((r : ℚ) - 1)) ≠ 0 by linarith]
    ring
  · -- Case `n = r + 2`, so `N = 2r`.
    have hNval : N = 2 * r := by dsimp [N]; omega
    have hNQ : (N : ℚ) = 2 * (r : ℚ) := by
      rw [hNval, Nat.cast_mul, Nat.cast_ofNat]
    have hif : ¬ (n = r + 1) := by omega
    rw [ite_eq_right hif, hNQ]
    field_simp [show (2 * (r : ℚ) - 1) ≠ 0 by linarith,
      show (2 * (r : ℚ) - 1 + (r : ℚ)) ≠ 0 by linarith,
      show (2 * (r : ℚ) - (r : ℚ)) ≠ 0 by linarith,
      show (2 * (r : ℚ)) ≠ 0 by linarith,
      show ((r : ℚ) - 1) ≠ 0 by linarith,
      show (2 * ((r : ℚ) - 1)) ≠ 0 by linarith]
    ring

end

end NumericalSemigroup.Paper12

namespace NumericalSemigroup.Paper12GapB

open NumericalSemigroup.Paper12

/-- **`RhoBoundIIBoundary`** is a theorem: the finite maximum of
`lem:rhobound`(ii) is attained at `b₃ = 1`, yielding the two displayed
boundary formulas. -/
theorem rhoBoundIIBoundary_proved : RhoBoundIIBoundary := by
  intro S hq hp hn hP3 hp3
  have hr : 9 ≤ S.q - 2 := by omega
  have hn_cases : S.Pleft.card = (S.q - 2) + 1 ∨
      S.Pleft.card = (S.q - 2) + 2 := by
    rcases hn with h | h <;> omega
  have hn2 : 2 ≤ S.Pleft.card := by rcases hn with h | h <;> omega
  have hii := lem_rhobound_ii S (by omega) hp hP3 hp3
  have hmax := rhoIIMax_le_rhoIITerm_one (n := S.Pleft.card) (r := S.q - 2) hr hn_cases
  have hterm := rhoIITerm_one_eq (n := S.Pleft.card) (r := S.q - 2) hr hn_cases
  refine hii.trans ?_
  refine hmax.trans ?_
  rw [hterm]
  -- Match the two numerator formulas with the `S.q` expressions.
  have hrQ : ((S.q - 2 : ℕ) : ℚ) = (S.q : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ S.q), Nat.cast_ofNat]
  by_cases hc : S.Pleft.card = S.q - 1
  · have hc' : S.Pleft.card = S.q - 2 + 1 := by omega
    rw [ite_eq_left hc', ite_eq_left hc]
    rw [hrQ]
    apply le_of_eq
    ring
  · have hc' : ¬ (S.Pleft.card = S.q - 2 + 1) := by omega
    rw [ite_eq_right hc', ite_eq_right hc]
    rw [hrQ]
    apply le_of_eq
    ring

end NumericalSemigroup.Paper12GapB

namespace NumericalSemigroup.Paper12GapB

open scoped BigOperators
open Finset NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper12
open NumericalSemigroup.Paper6Corrected

/-- At depths at least five, `Slack` agrees with the closed-form
`profileSlackClosed` slack used by the boundary modules. -/
lemma slack_eq_profileSlackClosed_of_ge {q n : ℕ} (hq : 5 ≤ q) :
    Slack q n = profileSlackClosed q n := by
  unfold Slack profileSlackClosed Delta
  rw [Paper12Recalled.PhiClosed_eq_Phi q n (by omega),
    Paper12Recalled.PhiClosed_eq_Phi (q - 1) n (by omega)]

/-- **`lem:boundarymeasure`** unconditionally: the `lem:rhobound`(ii)
profile case is supplied by `rhoBoundIIBoundary_proved`. -/
theorem lem_boundarymeasure_unconditional
    {q : ℕ} (hq : 11 ≤ q) (S : NS) (hqS : S.q = q)
    (hp : S.p (S.q - 1) = 0)
    (hn : S.Pleft.card = q - 1 ∨ S.Pleft.card = q) :
    defectF q S.Pleft.card (gLam S) ≤
        boundaryM q S.Pleft.card * (1 - gLam S (q - 2) 3) +
          (catalan (q - 2) : ℚ) * gLam S (q - 2) 3 ∧
      (S.p 1 + S.p 2 + S.p 3 < S.Pleft.card →
        gLam S (q - 2) 3 ≤ ((S.Pleft.card : ℚ) - 2) /
          ((S.Pleft.card : ℚ) + (q : ℚ) - 4)) ∧
      (S.p 1 + S.p 2 + S.p 3 = S.Pleft.card → 1 ≤ S.p 3 →
        gLam S (q - 2) 3 ≤
          if S.Pleft.card = q - 1 then
            ((q : ℚ) - 3) * (3 * (q : ℚ) - 8) /
              ((2 * (q : ℚ) - 5) * (2 * (q : ℚ) - 6))
          else (3 * (q : ℚ) - 7) / (2 * (2 * (q : ℚ) - 5))) :=
  lem_boundarymeasure rhoBoundIIBoundary_proved hq S hqS hp hn

/-- **`lem:boundaryclose`** unconditionally. -/
theorem lem_boundaryclose_unconditional
    {q : ℕ} (hq : 11 ≤ q) (S : NS) (hqS : S.q = q)
    (hp : S.p (S.q - 1) = 0)
    (hn : S.Pleft.card = q - 1 ∨ S.Pleft.card = q)
    (hcase : S.p 1 + S.p 2 + S.p 3 < S.Pleft.card ∨
      (S.p 1 + S.p 2 + S.p 3 = S.Pleft.card ∧ 1 ≤ S.p 3)) :
    defectF q S.Pleft.card (gLam S) ≤ (Slack q S.Pleft.card : ℚ) :=
  lem_boundaryclose rhoBoundIIBoundary_proved hq S hqS hp hn hcase

/-- From `p₁ + p₂ = |P ∩ L|`, all profile entries in levels at least three
vanish. -/
lemma profile_eq_zero_of_p1_p2_eq_card {S : NS} (hq : 2 ≤ S.q)
    (hp12 : S.p 1 + S.p 2 = S.Pleft.card) :
    ∀ j, 3 ≤ j → j < S.q → S.p j = 0 := by
  intro j hj3 hjq
  have hsum := GeneralProfileBands.Pleft_card_eq_sum_p S hq
  -- Split `Icc 1 (q-1)` into `{1,2}` and its complement.
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (S.q - 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]
    omega
  have hpair : (∑ i ∈ ({1, 2} : Finset ℕ), S.p i) = S.p 1 + S.p 2 := by
    rw [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
  have hsplit := Finset.sum_sdiff hsub (f := fun i => S.p i)
  have htail : (∑ i ∈ Finset.Icc 1 (S.q - 1) \ {1, 2}, S.p i) = 0 := by
    rw [hpair, hp12] at hsplit
    omega
  have hjmem : j ∈ Finset.Icc 1 (S.q - 1) \ {1, 2} := by
    rw [Finset.mem_sdiff, Finset.mem_Icc]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have hle : S.p j ≤ ∑ i ∈ Finset.Icc 1 (S.q - 1) \ {1, 2}, S.p i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (S.p i)) hjmem
  omega

/-- **`thm:qboundary`** (paper-faithful unconditional bridge): only the
depth-`(q-1)` bound at `n` remains as an explicit hypothesis, exactly as in
the paper statement. -/
theorem thm_qboundary_unconditional (S : NS) (hq : 11 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0)
    (hn : S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q)
    (hexcluded : ¬ (Support12Profile S ∧ 0 < S.p 2))
    (hprev : ∀ T : NS, T.q = S.q - 1 → T.Pleft.card = S.Pleft.card →
      Paper12.Bq (S.q - 1) S.Pleft.card ≤ T.W0) :
    Paper12.Bq S.q S.Pleft.card ≤ S.W0 := by
  by_cases hconc : Paper6Corrected.IsConcentrated S
  · -- Concentrated profiles use the all-depth concentrated bound.
    have h := thm_concband S (by omega : 4 ≤ S.q) hconc (by omega)
    have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
    linarith
  · have hn2 : 2 ≤ S.Pleft.card := by rcases hn with h | h <;> omega
    -- Show the two `lem:boundaryclose` profile cases.
    have hcase : S.p 1 + S.p 2 + S.p 3 < S.Pleft.card ∨
        (S.p 1 + S.p 2 + S.p 3 = S.Pleft.card ∧ 1 ≤ S.p 3) := by
      by_cases hlt : S.p 1 + S.p 2 + S.p 3 < S.Pleft.card
      · exact Or.inl hlt
      · right
        have hP3le := Paper11.LP.profileP3_le_card S (by omega : 4 ≤ S.q)
        have hP3eq : S.p 1 + S.p 2 + S.p 3 = S.Pleft.card := by
          unfold Paper11.LP.profileP3 at hP3le
          omega
        refine ⟨hP3eq, ?_⟩
        by_contra hp3
        have hp30 : S.p 3 = 0 := by omega
        have hp12 : S.p 1 + S.p 2 = S.Pleft.card := by omega
        have hzero := profile_eq_zero_of_p1_p2_eq_card (by omega : 2 ≤ S.q) hp12
        have hsupp : Support12Profile S := by
          intro j hj3 hjq
          exact hzero j hj3 hjq
        by_cases hp2 : 0 < S.p 2
        · exact hexcluded ⟨hsupp, hp2⟩
        · have hp20 : S.p 2 = 0 := by omega
          have hp1 : S.p 1 = S.Pleft.card := by omega
          have hc := Paper11.LP.concentrated_of_p1_eq_card S (by omega) hp1
          exact hconc hc
    -- Truncation propagation and the unconditional boundary close.
    apply correctedBound_of_defectClosed S (by omega) hplast hn2
    · apply hprev (GeneralTruncation.truncNS S (by omega))
      · exact GeneralTruncation.truncNS_q S (by omega)
      · rw [GeneralTruncation.truncNS_Pleft S (by omega) hplast]
    · have hclose := lem_boundaryclose_unconditional (q := S.q) hq S rfl hplast hn hcase
      have hq5 : 5 ≤ S.q := by omega
      rw [← slack_eq_profileSlackClosed_of_ge hq5]
      exact hclose

end NumericalSemigroup.Paper12GapB

#check @NumericalSemigroup.Paper12GapB.rhoBoundIIBoundary_proved
#print axioms NumericalSemigroup.Paper12GapB.rhoBoundIIBoundary_proved
#check @NumericalSemigroup.Paper12GapB.lem_boundarymeasure_unconditional
#print axioms NumericalSemigroup.Paper12GapB.lem_boundarymeasure_unconditional
#check @NumericalSemigroup.Paper12GapB.lem_boundaryclose_unconditional
#print axioms NumericalSemigroup.Paper12GapB.lem_boundaryclose_unconditional
#check @NumericalSemigroup.Paper12GapB.thm_qboundary_unconditional
#print axioms NumericalSemigroup.Paper12GapB.thm_qboundary_unconditional
