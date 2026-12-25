import NumericalSemigroup.Paper32Persistent

/-!
# Paper 32, Proposition `prop:value-walls`

The five persistent failure families F1, F2, G1, G2, G3 of Table
`tab:value-walls` are recorded as concrete data records, and their exact
arithmetic parameters, constants and thresholds are verified (kernel
`decide`/`omega`).  A general theorem `value_wall_fails` derives the negative
`W_bound` for every family from `thm:persistent_core` once the reduced
matching values `B0*, B∞*` are supplied as named certificate hypotheses
(checked exactly by the companion Python bridge).
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper32

open Paper28

/-- Maximum of a list of naturals (0 for the empty list). -/
def muMax (mu : List ℕ) : ℕ := mu.foldr max 0

/-- Exact table data of one persistent value-level failure family. -/
structure ValueWallData where
  A : ℕ
  mu : List ℕ
  m0 : ℕ
  Binf : ℕ
  B0 : ℕ
  qfail : ℕ
  qsparse : ℕ

def famF1 : ValueWallData where
  A := 2
  mu := [3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]
  m0 := 20
  Binf := 13
  B0 := 8
  qfail := 26
  qsparse := 26

def famF2 : ValueWallData where
  A := 2
  mu := [3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]
  m0 := 21
  Binf := 14
  B0 := 9
  qfail := 26
  qsparse := 26

def famG1 : ValueWallData where
  A := 2
  mu := [6, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]
  m0 := 21
  Binf := 14
  B0 := 9
  qfail := 34
  qsparse := 34

def famG2 : ValueWallData where
  A := 3
  mu := [10, 10, 9, 8, 8, 7, 7, 6, 5, 4, 4, 4, 3, 2, 2]
  m0 := 21
  Binf := 15
  B0 := 11
  qfail := 58
  qsparse := 87

def famG3 : ValueWallData where
  A := 4
  mu := [12, 12, 12, 8, 8, 8, 7, 6, 6, 4, 4, 3, 3, 3, 3]
  m0 := 23
  Binf := 15
  B0 := 9
  qfail := 109
  qsparse := 96

/-- Arithmetic validity of the table row of a family. -/
def IsValueWallData (F : ValueWallData) : Prop :=
  1 ≤ F.A ∧
  (∀ x ∈ F.mu, 1 ≤ x) ∧
  muMax F.mu ∈ F.mu ∧
  (∀ x ∈ F.mu, x ≤ muMax F.mu) ∧
  F.m0 = max 20 (F.mu.length + 2 + (F.Binf - F.B0)) ∧
  F.B0 ≤ F.Binf ∧
  (∀ q : ℕ, F.qfail ≤ q →
    muMax F.mu < q - F.A ∧ 2 * muMax F.mu ≤ q - 2 ∧
      muMax F.mu + 2 * F.A + 2 ≤ q) ∧
  (∀ q : ℕ,
    (((F.mu.sum : ℤ) - (F.A : ℤ)) * ((F.m0 : ℤ) - (F.Binf : ℤ)) -
        (2 * (F.Binf : ℤ) - (F.m0 : ℤ)) * (q : ℤ) < 0) ↔ F.qfail ≤ q) ∧
  F.mu.sum - F.A + 1 ≤ F.qsparse

/-- The table arithmetic of each of the five families. -/
theorem value_walls_table :
    IsValueWallData famF1 ∧ IsValueWallData famF2 ∧ IsValueWallData famG1 ∧
    IsValueWallData famG2 ∧ IsValueWallData famG3 := by
  have hF1 : IsValueWallData famF1 := by
    unfold IsValueWallData
    refine ⟨by decide, ?_, by decide, ?_, by decide, by decide, ?_, ?_, by decide⟩
    · intro x hx; simp [famF1] at hx; omega
    · intro x hx; simp [famF1, muMax] at hx ⊢; omega
    · intro q hq
      have hm : muMax famF1.mu = 3 := by decide
      have hA : famF1.A = 2 := rfl
      have hq0 : famF1.qfail = 26 := rfl
      rw [hq0] at hq; rw [hm, hA]
      omega
    · intro q
      have hsum : famF1.mu.sum = 24 := by decide
      rw [hsum]
      rw [show famF1.A = 2 from rfl, show famF1.qfail = 26 from rfl,
        show famF1.m0 = 20 from rfl, show famF1.Binf = 13 from rfl]
      norm_num
      omega
  have hF2 : IsValueWallData famF2 := by
    unfold IsValueWallData
    refine ⟨by decide, ?_, by decide, ?_, by decide, by decide, ?_, ?_, by decide⟩
    · intro x hx; simp [famF2] at hx; omega
    · intro x hx; simp [famF2, muMax] at hx ⊢; omega
    · intro q hq
      have hm : muMax famF2.mu = 3 := by decide
      have hA : famF2.A = 2 := rfl
      have hq0 : famF2.qfail = 26 := rfl
      rw [hq0] at hq; rw [hm, hA]
      omega
    · intro q
      have hsum : famF2.mu.sum = 27 := by decide
      rw [hsum]
      rw [show famF2.A = 2 from rfl, show famF2.qfail = 26 from rfl,
        show famF2.m0 = 21 from rfl, show famF2.Binf = 14 from rfl]
      norm_num
      omega
  have hG1 : IsValueWallData famG1 := by
    unfold IsValueWallData
    refine ⟨by decide, ?_, by decide, ?_, by decide, by decide, ?_, ?_, by decide⟩
    · intro x hx; simp [famG1] at hx; omega
    · intro x hx; simp [famG1, muMax] at hx ⊢; omega
    · intro q hq
      have hm : muMax famG1.mu = 6 := by decide
      have hA : famG1.A = 2 := rfl
      have hq0 : famG1.qfail = 34 := rfl
      rw [hq0] at hq; rw [hm, hA]
      omega
    · intro q
      have hsum : famG1.mu.sum = 35 := by decide
      rw [hsum]
      rw [show famG1.A = 2 from rfl, show famG1.qfail = 34 from rfl,
        show famG1.m0 = 21 from rfl, show famG1.Binf = 14 from rfl]
      norm_num
      omega
  have hG2 : IsValueWallData famG2 := by
    unfold IsValueWallData
    refine ⟨by decide, ?_, by decide, ?_, by decide, by decide, ?_, ?_, by decide⟩
    · intro x hx; simp [famG2] at hx; omega
    · intro x hx; simp [famG2, muMax] at hx ⊢; omega
    · intro q hq
      have hm : muMax famG2.mu = 10 := by decide
      have hA : famG2.A = 3 := rfl
      have hq0 : famG2.qfail = 58 := rfl
      rw [hq0] at hq; rw [hm, hA]
      omega
    · intro q
      have hsum : famG2.mu.sum = 89 := by decide
      rw [hsum]
      rw [show famG2.A = 3 from rfl, show famG2.qfail = 58 from rfl,
        show famG2.m0 = 21 from rfl, show famG2.Binf = 15 from rfl]
      norm_num
      omega
  have hG3 : IsValueWallData famG3 := by
    unfold IsValueWallData
    refine ⟨by decide, ?_, by decide, ?_, by decide, by decide, ?_, ?_, by decide⟩
    · intro x hx; simp [famG3] at hx; omega
    · intro x hx; simp [famG3, muMax] at hx ⊢; omega
    · intro q hq
      have hm : muMax famG3.mu = 12 := by decide
      have hA : famG3.A = 4 := rfl
      have hq0 : famG3.qfail = 109 := rfl
      rw [hq0] at hq; rw [hm, hA]
      omega
    · intro q
      have hsum : famG3.mu.sum = 99 := by decide
      rw [hsum]
      rw [show famG3.A = 4 from rfl, show famG3.qfail = 109 from rfl,
        show famG3.m0 = 23 from rfl, show famG3.Binf = 15 from rfl]
      norm_num
      omega
  exact ⟨hF1, hF2, hG1, hG2, hG3⟩

/-- General failure theorem for a value-wall family: given the three range
conditions, max-flow min-cut attainment, traffic equivalence and the reduced
matching values `B0*, B∞*` (certificate hypotheses), `W_bound` is negative
for every `q ≥ qfail`. -/
theorem value_wall_fails (F : ValueWallData) (hF : IsValueWallData F)
    (q : ℕ) (hq : F.qfail ≤ q)
    (_hCap : TotalSourceBound ((q - F.A) :: F.mu))
    (_hMC : ∀ z : ℕ, BipMinCut (srcCap ((q - F.A) :: F.mu))
      (tgtCapZ ((q - F.A) :: F.mu) z) (bRel q ((q - F.A) :: F.mu)))
    (_hTraffic : PersistentTrafficEquiv F.A F.mu q)
    (hB0 : persistB F.A F.mu 0 = F.B0)
    (hBinf : persistB F.A F.mu F.mu.length = F.Binf) :
    Wbound q F.m0 ((q - F.A) :: F.mu) < 0 := by
  obtain ⟨hA, hpos, hb_mem, hb_max, hm0, hB0le, hqcond, hthresh, hsparse⟩ := hF
  have hq1 : muMax F.mu < q - F.A := (hqcond q hq).1
  have hq2 : 2 * muMax F.mu ≤ q - 2 := (hqcond q hq).2.1
  have hq3 : muMax F.mu + 2 * F.A + 2 ≤ q := (hqcond q hq).2.2
  have hpers := thm_persistent_core F.A hA F.mu hpos (muMax F.mu) hb_mem hb_max
    q hq1 hq2 hq3
  dsimp only at hpers
  have hW := hpers.2.2
  rw [hB0, hBinf] at hW
  rw [← hm0, ← hBinf] at hW
  rw [hW, hBinf]
  exact (hthresh q).mpr hq

/-- Explicit hypotheses for the persistent-core reduction of a value-wall
family at depth `q` (the finite max-flow/min-cut and traffic equivalence are
proved in the persistent-core direction d7). -/
structure ValueWallHyp (F : ValueWallData) (q : ℕ) : Prop where
  hCap : TotalSourceBound ((q - F.A) :: F.mu)
  hMC : ∀ z : ℕ, BipMinCut (srcCap ((q - F.A) :: F.mu))
    (tgtCapZ ((q - F.A) :: F.mu) z) (bRel q ((q - F.A) :: F.mu))
  hTraffic : PersistentTrafficEquiv F.A F.mu q
  hB0 : persistB F.A F.mu 0 = F.B0
  hBinf : persistB F.A F.mu F.mu.length = F.Binf

lemma value_wall_fails_of_hyp (F : ValueWallData) (hF : IsValueWallData F)
    (q : ℕ) (hq : F.qfail ≤ q) (H : ValueWallHyp F q) :
    Wbound q F.m0 ((q - F.A) :: F.mu) < 0 :=
  value_wall_fails F hF q hq H.hCap H.hMC H.hTraffic H.hB0 H.hBinf

/-- Paper 32, Proposition `prop:value-walls` (table arithmetic, and F1/F2
negative from Paper 28 `matchingwall`).  The new-family failures follow from
`value_wall_fails` once the exact reduced matching values are supplied. -/
theorem prop_value_walls_table_weak :
    IsValueWallData famF1 ∧ IsValueWallData famF2 ∧ IsValueWallData famG1 ∧
    IsValueWallData famG2 ∧ IsValueWallData famG3 ∧
    (∀ q : ℕ, 26 ≤ q →
      Wbound q 20 (f1List q) < 0 ∧ Wbound q 21 (f2List q) < 0) ∧
    (∀ q : ℕ, 34 ≤ q → ValueWallHyp famG1 q →
      Wbound q famG1.m0 ((q - famG1.A) :: famG1.mu) < 0) ∧
    (∀ q : ℕ, 58 ≤ q → ValueWallHyp famG2 q →
      Wbound q famG2.m0 ((q - famG2.A) :: famG2.mu) < 0) ∧
    (∀ q : ℕ, 109 ≤ q → ValueWallHyp famG3 q →
      Wbound q famG3.m0 ((q - famG3.A) :: famG3.mu) < 0) := by
  obtain ⟨hF1, hF2, hG1, hG2, hG3⟩ := value_walls_table
  refine ⟨hF1, hF2, hG1, hG2, hG3, ?_, ?_, ?_, ?_⟩
  intro q hq
  have hmw := Paper28.matchingwall
  have hf1 := hmw.1 q hq
  have hf2 := hmw.2.1 q hq
  have hlen1 : (f1List q).length = 14 := Paper28.f1_length q
  have hsum1 : (f1List q).sum = q + 22 := Paper28.f1_sum_Δ q (by omega)
  have hlen2 : (f2List q).length = 15 := Paper28.f2_length q
  have hsum2 : (f2List q).sum = q + 25 := Paper28.f2_sum_Δ q (by omega)
  have hv1 : Bval q 20 (f1List q) = 13 := by
    have h := BMatching_eq_BipB q 20 (f1List q)
    unfold Bval
    rw [hlen1] at h ⊢
    rw [← h]
    exact hf1.1
  have hv2 : Bval q 21 (f2List q) = 14 := by
    have h := BMatching_eq_BipB q 21 (f2List q)
    unfold Bval
    rw [hlen2] at h ⊢
    rw [← h]
    exact hf2.1
  constructor
  · unfold Wbound
    rw [hv1, hsum1]
    push_cast
    omega
  · unfold Wbound
    rw [hv2, hsum2]
    push_cast
    omega

  · intro q hq H
    have hq' : famG1.qfail ≤ q := by simpa [famG1] using hq
    exact value_wall_fails_of_hyp famG1 hG1 q hq' H
  · intro q hq H
    have hq' : famG2.qfail ≤ q := by simpa [famG2] using hq
    exact value_wall_fails_of_hyp famG2 hG2 q hq' H
  · intro q hq H
    have hq' : famG3.qfail ≤ q := by simpa [famG3] using hq
    exact value_wall_fails_of_hyp famG3 hG3 q hq' H

end Paper32
end NumericalSemigroup
