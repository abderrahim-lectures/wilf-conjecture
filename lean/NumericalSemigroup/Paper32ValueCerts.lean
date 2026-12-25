import NumericalSemigroup.Paper32ValueWalls

/-!
# Explicit bounded certificates for the exact reduced flow values

For each persistent family F1, F2, G1, G2, G3 and zero-target capacity
`z = 0` or `z = |mu|`, we give an explicit integral feasible flow and an
explicit cut of equal value, checked by kernel `decide`.  This establishes
the exact values `B0*` and `Binf*` of Table `tab:value-walls`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper32

open Paper28

instance persistRel_decidable (A : ℕ) (mu : List ℕ) (p : PersistSrc mu)
    (c : PersistTgt mu) : Decidable (persistRel A mu p c) := by
  unfold persistRel persistAllowed
  infer_instance

/-- Computable version of the cut value, with the existential condition
expressed over the explicit finite target Finset. -/
noncomputable def cutValC {P C : Type*} [Fintype P] [DecidableEq P]
    [Fintype C] [DecidableEq C]
    (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop) [DecidableRel R]
    (Y : Finset C) : ℕ :=
  (∑ p : P, if ∃ c ∈ (Finset.univ : Finset C), c ∉ Y ∧ R p c then capP p else 0)
    + ∑ c ∈ Y, capC c

lemma bipCutVal_eq_cutValC {P C : Type*} [Fintype P] [DecidableEq P]
    [Fintype C] [DecidableEq C]
    (capP : P → ℕ) (capC : C → ℕ) (R : P → C → Prop) [DecidableRel R]
    (Y : Finset C) :
    bipCutVal capP capC R Y = cutValC capP capC R Y := by
  classical
  unfold bipCutVal cutValC
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : ∃ c : C, c ∉ Y ∧ R p c
  · have h' : ∃ c ∈ (Finset.univ : Finset C), c ∉ Y ∧ R p c := by
      rcases h with ⟨c, hc⟩; exact ⟨c, Finset.mem_univ c, hc⟩
    simp [h, h']
  · have h' : ¬ ∃ c ∈ (Finset.univ : Finset C), c ∉ Y ∧ R p c := by
      intro H; rcases H with ⟨c, _, hc⟩; exact h ⟨c, hc⟩
    simp [h, h']

lemma persistB_eq_of_cert (A : ℕ) (mu : List ℕ) (z K : ℕ)
    (f : PersistSrc mu → PersistTgt mu → ℕ)
    (Y : Finset (PersistTgt mu))
    (hf : IsBipFlow (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) f)
    (hfv : bipFlowValue f = K)
    (hc : cutValC (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) Y = K) :
    persistB A mu z = K := by
  have hc' : bipCutVal (persistSrcCap mu) (persistTgtCap mu z) (persistRel A mu) Y = K := by
    rw [bipCutVal_eq_cutValC]; exact hc
  unfold persistB
  apply le_antisymm
  · rw [← hc']
    exact bipMaxFlow_le_cut _ _ _ Y
  · rw [← hfv]
    exact bipFlowValue_le_max _ _ _ hf


def flow_F1_0 : PersistSrc famF1.mu → PersistTgt famF1.mu → ℕ :=
  fun p c =>
    if p.1 = 2 ∧ c.1 = 1 then 5
    else if p.1 = 3 ∧ c.1 = 2 then 3
    else 0

def cut_F1_0 : Finset (PersistTgt famF1.mu) :=
  {⟨0, by decide⟩}

lemma persistB_F1_z0 : persistB 2 famF1.mu 0 = 8 := by
  refine persistB_eq_of_cert 2 famF1.mu 0 8 (flow_F1_0) (cut_F1_0) ?_ ?_ ?_
  · unfold IsBipFlow
    decide
  · unfold bipFlowValue
    decide
  · unfold cutValC
    decide

def flow_F1_inf : PersistSrc famF1.mu → PersistTgt famF1.mu → ℕ :=
  fun p c =>
    if p.1 = 1 ∧ c.1 = 0 then 5
    else if p.1 = 2 ∧ c.1 = 0 then 5
    else if p.1 = 3 ∧ c.1 = 0 then 3
    else 0

def cut_F1_inf : Finset (PersistTgt famF1.mu) :=
  ∅

lemma persistB_F1_zinf : persistB 2 famF1.mu 13 = 13 := by
  refine persistB_eq_of_cert 2 famF1.mu 13 13 (flow_F1_inf) (cut_F1_inf) ?_ ?_ ?_
  · unfold IsBipFlow
    decide
  · unfold bipFlowValue
    decide
  · unfold cutValC
    decide

def flow_F2_0 : PersistSrc famF2.mu → PersistTgt famF2.mu → ℕ :=
  fun p c =>
    if p.1 = 2 ∧ c.1 = 1 then 5
    else if p.1 = 3 ∧ c.1 = 2 then 4
    else 0

def cut_F2_0 : Finset (PersistTgt famF2.mu) :=
  {⟨0, by decide⟩}

lemma persistB_F2_z0 : persistB 2 famF2.mu 0 = 9 := by
  refine persistB_eq_of_cert 2 famF2.mu 0 9 (flow_F2_0) (cut_F2_0) ?_ ?_ ?_
  · unfold IsBipFlow
    decide
  · unfold bipFlowValue
    decide
  · unfold cutValC
    decide

def flow_F2_inf : PersistSrc famF2.mu → PersistTgt famF2.mu → ℕ :=
  fun p c =>
    if p.1 = 1 ∧ c.1 = 0 then 5
    else if p.1 = 2 ∧ c.1 = 0 then 5
    else if p.1 = 3 ∧ c.1 = 0 then 4
    else 0

def cut_F2_inf : Finset (PersistTgt famF2.mu) :=
  ∅

lemma persistB_F2_zinf : persistB 2 famF2.mu 14 = 14 := by
  refine persistB_eq_of_cert 2 famF2.mu 14 14 (flow_F2_inf) (cut_F2_inf) ?_ ?_ ?_
  · unfold IsBipFlow
    decide
  · unfold bipFlowValue
    decide
  · unfold cutValC
    decide

def flow_G1_0 : PersistSrc famG1.mu → PersistTgt famG1.mu → ℕ :=
  fun p c =>
    if p.1 = 2 ∧ c.1 = 1 then 3
    else if p.1 = 3 ∧ c.1 = 1 then 2
    else if p.1 = 3 ∧ c.1 = 2 then 2
    else if p.1 = 6 ∧ c.1 = 3 then 2
    else 0

def cut_G1_0 : Finset (PersistTgt famG1.mu) :=
  {⟨0, by decide⟩}

lemma persistB_G1_z0 : persistB 2 famG1.mu 0 = 9 := by
  refine persistB_eq_of_cert 2 famG1.mu 0 9 (flow_G1_0) (cut_G1_0) ?_ ?_ ?_
  · unfold IsBipFlow
    decide
  · unfold bipFlowValue
    decide
  · unfold cutValC
    decide

def flow_G1_inf : PersistSrc famG1.mu → PersistTgt famG1.mu → ℕ :=
  fun p c =>
    if p.1 = 1 ∧ c.1 = 0 then 5
    else if p.1 = 2 ∧ c.1 = 0 then 3
    else if p.1 = 3 ∧ c.1 = 0 then 4
    else if p.1 = 6 ∧ c.1 = 3 then 2
    else 0

def cut_G1_inf : Finset (PersistTgt famG1.mu) :=
  ∅

lemma persistB_G1_zinf : persistB 2 famG1.mu 14 = 14 := by
  refine persistB_eq_of_cert 2 famG1.mu 14 14 (flow_G1_inf) (cut_G1_inf) ?_ ?_ ?_
  · unfold IsBipFlow
    decide
  · unfold bipFlowValue
    decide
  · unfold cutValC
    decide

def flow_G2_0 : PersistSrc famG2.mu → PersistTgt famG2.mu → ℕ :=
  fun p c =>
    if p.1 = 4 ∧ c.1 = 2 then 2
    else if p.1 = 5 ∧ c.1 = 3 then 1
    else if p.1 = 6 ∧ c.1 = 4 then 1
    else if p.1 = 7 ∧ c.1 = 4 then 2
    else if p.1 = 8 ∧ c.1 = 5 then 1
    else if p.1 = 8 ∧ c.1 = 6 then 1
    else if p.1 = 9 ∧ c.1 = 7 then 1
    else if p.1 = 10 ∧ c.1 = 7 then 1
    else if p.1 = 10 ∧ c.1 = 8 then 1
    else 0

def cut_G2_0 : Finset (PersistTgt famG2.mu) :=
  {⟨0, by decide⟩, ⟨2, by decide⟩}

lemma persistB_G2_z0 : persistB 3 famG2.mu 0 = 11 := by
  refine persistB_eq_of_cert 3 famG2.mu 0 11 (flow_G2_0) (cut_G2_0) ?_ ?_ ?_
  · unfold IsBipFlow
    decide
  · unfold bipFlowValue
    decide
  · unfold cutValC
    decide

def flow_G2_inf : PersistSrc famG2.mu → PersistTgt famG2.mu → ℕ :=
  fun p c =>
    if p.1 = 2 ∧ c.1 = 0 then 2
    else if p.1 = 3 ∧ c.1 = 0 then 1
    else if p.1 = 4 ∧ c.1 = 0 then 3
    else if p.1 = 5 ∧ c.1 = 2 then 1
    else if p.1 = 6 ∧ c.1 = 2 then 1
    else if p.1 = 7 ∧ c.1 = 3 then 1
    else if p.1 = 7 ∧ c.1 = 4 then 1
    else if p.1 = 8 ∧ c.1 = 4 then 2
    else if p.1 = 9 ∧ c.1 = 5 then 1
    else if p.1 = 10 ∧ c.1 = 6 then 1
    else if p.1 = 10 ∧ c.1 = 7 then 1
    else 0

def cut_G2_inf : Finset (PersistTgt famG2.mu) :=
  ∅

lemma persistB_G2_zinf : persistB 3 famG2.mu 15 = 15 := by
  refine persistB_eq_of_cert 3 famG2.mu 15 15 (flow_G2_inf) (cut_G2_inf) ?_ ?_ ?_
  · unfold IsBipFlow
    decide
  · unfold bipFlowValue
    decide
  · unfold cutValC
    decide

def flow_G3_0 : PersistSrc famG3.mu → PersistTgt famG3.mu → ℕ :=
  fun p c =>
    if p.1 = 6 ∧ c.1 = 3 then 2
    else if p.1 = 7 ∧ c.1 = 3 then 1
    else if p.1 = 8 ∧ c.1 = 3 then 1
    else if p.1 = 8 ∧ c.1 = 4 then 2
    else if p.1 = 12 ∧ c.1 = 7 then 1
    else if p.1 = 12 ∧ c.1 = 8 then 2
    else 0

def cut_G3_0 : Finset (PersistTgt famG3.mu) :=
  {⟨0, by decide⟩}

lemma persistB_G3_z0 : persistB 4 famG3.mu 0 = 9 := by
  refine persistB_eq_of_cert 4 famG3.mu 0 9 (flow_G3_0) (cut_G3_0) ?_ ?_ ?_
  · unfold IsBipFlow
    decide
  · unfold bipFlowValue
    decide
  · unfold cutValC
    decide

def flow_G3_inf : PersistSrc famG3.mu → PersistTgt famG3.mu → ℕ :=
  fun p c =>
    if p.1 = 3 ∧ c.1 = 0 then 4
    else if p.1 = 4 ∧ c.1 = 0 then 2
    else if p.1 = 6 ∧ c.1 = 3 then 2
    else if p.1 = 7 ∧ c.1 = 3 then 1
    else if p.1 = 8 ∧ c.1 = 3 then 1
    else if p.1 = 8 ∧ c.1 = 4 then 2
    else if p.1 = 12 ∧ c.1 = 7 then 1
    else if p.1 = 12 ∧ c.1 = 8 then 2
    else 0

def cut_G3_inf : Finset (PersistTgt famG3.mu) :=
  ∅

lemma persistB_G3_zinf : persistB 4 famG3.mu 15 = 15 := by
  refine persistB_eq_of_cert 4 famG3.mu 15 15 (flow_G3_inf) (cut_G3_inf) ?_ ?_ ?_
  · unfold IsBipFlow
    decide
  · unfold bipFlowValue
    decide
  · unfold cutValC
    decide

/-- The persistent-core hypotheses still needed for the new families G1,G2,G3
(the finite flow values `B0*`, `Binf*` are proved in this file). -/
structure ValueWallHypReduced (F : ValueWallData) (q : ℕ) : Prop where
  hCap : TotalSourceBound ((q - F.A) :: F.mu)
  hMC : ∀ z : ℕ, BipMinCut (srcCap ((q - F.A) :: F.mu))
    (tgtCapZ ((q - F.A) :: F.mu) z) (bRel q ((q - F.A) :: F.mu))
  hTraffic : PersistentTrafficEquiv F.A F.mu q

lemma value_wall_fails_G1 (q : ℕ) (hq : 34 ≤ q) (H : ValueWallHypReduced famG1 q) :
    Wbound q famG1.m0 ((q - famG1.A) :: famG1.mu) < 0 := by
  have hF : IsValueWallData famG1 := value_walls_table.2.2.1
  have hq' : famG1.qfail ≤ q := by simpa [famG1] using hq
  refine value_wall_fails famG1 hF q hq' H.hCap H.hMC H.hTraffic ?_ ?_
  · simpa [famG1, ValueWallData.B0] using persistB_G1_z0
  · simpa [famG1, ValueWallData.Binf] using persistB_G1_zinf

lemma value_wall_fails_G2 (q : ℕ) (hq : 58 ≤ q) (H : ValueWallHypReduced famG2 q) :
    Wbound q famG2.m0 ((q - famG2.A) :: famG2.mu) < 0 := by
  have hF : IsValueWallData famG2 := value_walls_table.2.2.2.1
  have hq' : famG2.qfail ≤ q := by simpa [famG2] using hq
  refine value_wall_fails famG2 hF q hq' H.hCap H.hMC H.hTraffic ?_ ?_
  · simpa [famG2, ValueWallData.B0] using persistB_G2_z0
  · simpa [famG2, ValueWallData.Binf] using persistB_G2_zinf

lemma value_wall_fails_G3 (q : ℕ) (hq : 109 ≤ q) (H : ValueWallHypReduced famG3 q) :
    Wbound q famG3.m0 ((q - famG3.A) :: famG3.mu) < 0 := by
  have hF : IsValueWallData famG3 := value_walls_table.2.2.2.2
  have hq' : famG3.qfail ≤ q := by simpa [famG3] using hq
  refine value_wall_fails famG3 hF q hq' H.hCap H.hMC H.hTraffic ?_ ?_
  · simpa [famG3, ValueWallData.B0] using persistB_G3_z0
  · simpa [famG3, ValueWallData.Binf] using persistB_G3_zinf

/-- Paper 32, Proposition `prop:value-walls` (exact table arithmetic; F1/F2
failure unconditional from Paper 28 `matchingwall`; G1/G2/G3 failure reduced
to the three persistent-core hypotheses, with exact reduced flow values
kernel-checked above). -/
theorem prop_value_walls :
    IsValueWallData famF1 ∧ IsValueWallData famF2 ∧ IsValueWallData famG1 ∧
    IsValueWallData famG2 ∧ IsValueWallData famG3 ∧
    (∀ q : ℕ, 26 ≤ q →
      Wbound q 20 (f1List q) < 0 ∧ Wbound q 21 (f2List q) < 0) ∧
    (∀ q : ℕ, 34 ≤ q → ValueWallHypReduced famG1 q →
      Wbound q famG1.m0 ((q - famG1.A) :: famG1.mu) < 0) ∧
    (∀ q : ℕ, 58 ≤ q → ValueWallHypReduced famG2 q →
      Wbound q famG2.m0 ((q - famG2.A) :: famG2.mu) < 0) ∧
    (∀ q : ℕ, 109 ≤ q → ValueWallHypReduced famG3 q →
      Wbound q famG3.m0 ((q - famG3.A) :: famG3.mu) < 0) := by
  obtain ⟨hF1, hF2, hG1, hG2, hG3⟩ := value_walls_table
  have hweak := prop_value_walls_table_weak
  refine ⟨hF1, hF2, hG1, hG2, hG3, hweak.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro q hq H
    exact value_wall_fails_G1 q hq H
  · intro q hq H
    exact value_wall_fails_G2 q hq H
  · intro q hq H
    exact value_wall_fails_G3 q hq H

end Paper32
end NumericalSemigroup
