import NumericalSemigroup.Paper21Core
import NumericalSemigroup.Paper21M2Partner

/-!
# Paper 21: sparse partner bounds and the sparse frontier (Sections 4--6)

This module records the statement obligations of Sections 4--6 and proves the
logical consequences that follow from them (notably `thm:dominanceextension`
and `cor:domcor`).  All predicates are named `Prop`s over the project `NS`
API; no axiom or `sorry` is introduced.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21

noncomputable section

/-- `S` is a minimal-depth counterexample: `W < 0` and no counterexample has
smaller depth. -/
def IsMinimalDepthCounterexample (S : NS) : Prop :=
  S.W < 0 ∧ ∀ T : NS, T.W < 0 → S.q ≤ T.q

/-- Dominance fails: the large-deficit set has at least two elements and
`a_2 ≤ 2(q - a_1) + 2` (the negation of the dominance inequality). -/
def DominanceFails (S : NS) : Prop :=
  2 ≤ (largeSet S).card ∧
    Paper13.a2 S ≤ 2 * (S.q - Paper13.a1 S) + 2

/-- The hypotheses of Lemma `lem:casebound`. -/
def CaseBoundHyp (S : NS) : Prop :=
  41 ≤ S.q ∧ 20 ≤ S.mult ∧ Delta S ≤ 2 * S.q - 1 ∧ 2 ≤ (largeSet S).card ∧
    Paper13.a2 S ≤ 2 * (S.q - Paper13.a1 S) + 2

/-- Statement of Lemma `lem:casebound`: the partner RHS is at most 12. -/
def CaseBoundStatement : Prop :=
  ∀ S : NS, CaseBoundHyp S → partnerRHS S ≤ 12

/-- **Lemma `lem:casebound`**, as an explicit statement obligation. -/
theorem lem_casebound (h : CaseBoundStatement) (S : NS) (hS : CaseBoundHyp S) :
    partnerRHS S ≤ 12 :=
  h S hS

/-- The hypotheses of Lemma `lem:extension`. -/
def ExtensionHyp (S : NS) : Prop :=
  41 ≤ S.q ∧ 20 ≤ S.mult ∧ Delta S ≤ 2 * S.q + 1 ∧
    2 ≤ (largeSet S).card ∧
    Paper13.a2 S ≤ 2 * (S.q - Paper13.a1 S) + 2

/-- Statement of Lemma `lem:extension`: the partner RHS is at most 13. -/
def ExtensionStatement : Prop :=
  ∀ S : NS, ExtensionHyp S → partnerRHS S ≤ 13

/-- **Lemma `lem:extension`**, as an explicit statement obligation. -/
theorem lem_extension (h : ExtensionStatement) (S : NS) (hS : ExtensionHyp S) :
    partnerRHS S ≤ 13 :=
  h S hS

/-- Statement of Lemma `lem:partner`: the partner bound `D ≤ partnerRHS`. -/
def PartnerBoundStatement : Prop :=
  ∀ S : NS, 2 ≤ S.q → D S ≤ partnerRHS S

/-- **Lemma `lem:partner`**, proved via the m2 partner-flow development
(`Paper21M2.lem_partner`). -/
theorem lem_partner (S : NS) (_hq : 2 ≤ S.q) : D S ≤ partnerRHS S := by
  have h := Paper21M2.lem_partner S
  simpa [partnerRHS, D, largeSet, Paper20.D, Paper21M2.crossCharge] using h

/-- The statement predicate `PartnerBoundStatement` is true (proved from
`lem_partner`). -/
theorem partnerBoundStatement_proved : PartnerBoundStatement :=
  fun S hq => lem_partner S hq

/-- **Theorem `thm:dominanceextension`**: under the hypotheses of
`lem:extension` and the recalled Eliahou theorem, `W(S) ≥ 0`.

The proof is the paper's: if `W(S) < 0`, then `3 e(S) < m(S)` by Eliahou's
recalled theorem, so `D = m - e > 2m/3 ≥ 40/3`, hence `D ≥ 14`; but
`lem:partner` and `lem:extension` give `D ≤ 13`, a contradiction. -/
theorem thm_dominanceextension
    (hPart : PartnerBoundStatement) (hExt : ExtensionStatement)
    (hE : Paper31.RecEliahou) (S : NS) (hq : 41 ≤ S.q) (hm : 20 ≤ S.mult)
    (hDelta : Delta S ≤ 2 * S.q + 1)
    (hk : 2 ≤ (largeSet S).card)
    (hdom : Paper13.a2 S ≤ 2 * (S.q - Paper13.a1 S) + 2) :
    0 ≤ S.W := by
  by_contra hnot
  have hW : S.W < 0 := by omega
  -- Eliahou's recalled theorem rules out `3 e ≥ m`.
  have he_lt : 3 * S.embeddingDim < S.mult := by
    by_contra hge
    have hge' : 3 * S.embeddingDim ≥ S.mult := by omega
    have hnonneg := hE S hge'
    omega
  -- `D = m - e` is at least 14.
  have hD_eq : D S = S.mult - S.embeddingDim := Paper20.D_eq_mult_sub_e S
  have he_le : S.embeddingDim ≤ S.mult := by omega
  have hD_ge : 14 ≤ D S := by
    -- From `3e < m` and `m ≥ 20`, `D = m - e > 2m/3 ≥ 40/3`.
    omega
  -- Combine the partner bound with the extension bound.
  have hSext : ExtensionHyp S := ⟨hq, hm, hDelta, hk, hdom⟩
  have h1 : D S ≤ partnerRHS S := hPart S (by omega)
  have h2 : partnerRHS S ≤ 13 := hExt S hSext
  omega

/-- The sharpness arithmetic of `cor:domcor`: at `(A_1,A_2,R) = (2,2,6)` the
formal partner bound is `C(3,2) + 6/(2-1) + 6/(2-1) = 15 ≥ 14`. -/
theorem cor_domcor_sharpness :
    Nat.choose 3 2 + (6 / (2 - 1) + 6 / (2 - 1)) = 15 := by
  norm_num

/-- **Corollary `cor:domcor`**: every counterexample with `q ≥ 41` in the
dominance-failing case satisfies `|L| ≥ 3q + 2`. -/
theorem cor_domcor
    (hPart : PartnerBoundStatement) (hExt : ExtensionStatement)
    (hE : Paper31.RecEliahou) (S : NS) (hq : 41 ≤ S.q) (hm : 20 ≤ S.mult)
    (hk : 2 ≤ (largeSet S).card)
    (hdom : Paper13.a2 S ≤ 2 * (S.q - Paper13.a1 S) + 2)
    (hW : S.W < 0) :
    3 * S.q + 2 ≤ S.L.card := by
  by_contra hlt
  have hDelta : Delta S ≤ 2 * S.q + 1 := by
    unfold Delta Paper9.sparseDelta
    have hqL : S.q ≤ S.L.card := Paper9.q_le_L_card S
    omega
  have hnonneg := thm_dominanceextension hPart hExt hE S hq hm hDelta hk hdom
  omega

/-! ## The source-pair bound -/

/-- Statement of the arithmetic minimization in Lemma `lem:sourcepair`:
for `q ≥ 1`, the function
`f(m) = m Δ - min(P_any, P_pos + m - 1 - h)(q + Δ)` on integers
`m ≥ max(20,h+1)` is minimized at `m* = max(20, h+1+P_any-P_pos)`. -/
def SourcePairMinStatement : Prop :=
  ∀ Pany Ppos h Delta q : ℕ, 0 < q →
    ∀ m : ℕ, max 20 (h + 1) ≤ m →
      let B : ℕ → ℕ := fun m => min Pany (Ppos + m - 1 - h)
      let f : ℕ → ℤ := fun m =>
        (m : ℤ) * (Delta : ℤ) - (B m : ℤ) * ((q : ℤ) + (Delta : ℤ))
      f (max 20 (h + 1 + Pany - Ppos)) ≤ f m

/-- **Theorem `thm:partnerallq`**: the recalled sparse range `q ≥ 4`,
`|L| ≤ 3q - 1` (Paper 20's `thm:sparseall`). -/
theorem thm_partnerallq (h : SparseAllStatement) (S : NS)
    (hq : 4 ≤ S.q) (hL : S.L.card ≤ 3 * S.q - 1) : 0 ≤ S.W :=
  h S (by omega) hL

/-- **Lemma `lem:sourcepair`**: the two conclusions `D ≤ B_3(q,Δ,m)` and the
minimization of `m Δ - B_3(q,Δ,m)(q+Δ)`. -/
theorem lem_sourcepair (hmin : SourcePairMinStatement) (S : NS) (hq : 2 ≤ S.q) :
    D S ≤ Paper20.B3 S.q (Delta S) S.mult ∧
      (∀ m : ℕ, max 20 (h S + 1) ≤ m →
        let B : ℕ → ℕ := fun m => min (Paper20.Pany S.q (lam S))
          (Paper20.Ppos S.q (lam S) + m - 1 - h S)
        let f : ℕ → ℤ := fun m =>
          (m : ℤ) * (Delta S : ℤ) - (B m : ℤ) * ((S.q : ℤ) + (Delta S : ℤ))
        f (max 20 (h S + 1 + Paper20.Pany S.q (lam S) - Paper20.Ppos S.q (lam S))) ≤ f m) := by
  refine ⟨lem_sourcepair_bound S hq, ?_⟩
  intro m hm
  simpa [Delta, lam] using
    hmin (Paper20.Pany S.q (lam S)) (Paper20.Ppos S.q (lam S)) (h S) (Delta S) S.q
      (by omega) m hm

/-! ## The order-three closure and the sparse layers -/

/-- The target residues counted in `lem:involution`. -/
noncomputable def involutionTargets (S : NS) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (S.mult - 1)).filter (fun r : ℕ =>
    ∃ x : ℕ, 1 ≤ x ∧ x < S.mult ∧
      aperyW S r = aperyW S (S.mult / 2) + aperyW S x)

/-- Statement of `lem:involution`: for even `m` and `u=m/2`, at most
`m/2-1` targets admit a decomposition `w_r = w_u + w_x` with `x ≠ 0`. -/
def InvolutionStatement : Prop :=
  ∀ S : NS, 2 ∣ S.mult →
    (involutionTargets S).card ≤ S.mult / 2 - 1

/-- **Lemma `lem:involution`**, as an explicit statement obligation. -/
theorem lem_involution (h : InvolutionStatement) (S : NS) (heven : 2 ∣ S.mult) :
    (involutionTargets S).card ≤ S.mult / 2 - 1 :=
  h S heven

/-- Statement of Lemma `lem:order3`: under `q ≥ 41`, two deficits `≥ q-2` at
distinct residues and all other deficits `≤ 4` force `u+v ≡ 0` and `3u ≡ 0`
modulo `m`. -/
def Order3Statement : Prop :=
  ∀ S : NS, 41 ≤ S.q →
    ∀ u v : ℕ, 1 ≤ u → u < S.mult → 1 ≤ v → v < S.mult → u ≠ v →
      S.q - 2 ≤ deficit S u → S.q - 2 ≤ deficit S v →
      (∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ u → r ≠ v → deficit S r ≤ 4) →
      (u + v) % S.mult = 0 ∧ (3 * u) % S.mult = 0

/-- **Lemma `lem:order3`**, as an explicit statement obligation. -/
theorem lem_order3 (h : Order3Statement) (S : NS) (hq : 41 ≤ S.q)
    {u v : ℕ} (hu1 : 1 ≤ u) (hum : u < S.mult)
    (hv1 : 1 ≤ v) (hvm : v < S.mult) (huv : u ≠ v)
    (hdu : S.q - 2 ≤ deficit S u) (hdv : S.q - 2 ≤ deficit S v)
    (hrest : ∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ u → r ≠ v → deficit S r ≤ 4) :
    (u + v) % S.mult = 0 ∧ (3 * u) % S.mult = 0 :=
  h S hq u v hu1 hum hv1 hvm huv hdu hdv hrest

/-- Statement of `thm:sparse3q7`. -/
def Sparse3q7Statement : Prop :=
  ∀ S : NS, 41 ≤ S.q → S.L.card ≤ 3 * S.q + 7 → 0 ≤ S.W

/-- **Theorem `thm:sparse3q7`**, as an explicit statement obligation. -/
theorem thm_sparse3q7 (h : Sparse3q7Statement) (S : NS)
    (hq : 41 ≤ S.q) (hL : S.L.card ≤ 3 * S.q + 7) : 0 ≤ S.W :=
  h S hq hL

/-- Statement of `thm:sparse3q17`. -/
def Sparse3q17Statement : Prop :=
  ∀ S : NS, 41 ≤ S.q → S.L.card ≤ 3 * S.q + 17 → 0 ≤ S.W

/-- **Theorem `thm:sparse3q17`**, as an explicit statement obligation. -/
theorem thm_sparse3q17 (h : Sparse3q17Statement) (S : NS)
    (hq : 41 ≤ S.q) (hL : S.L.card ≤ 3 * S.q + 17) : 0 ≤ S.W :=
  h S hq hL

/-- Statement of `thm:sparse3q26`. -/
def Sparse3q26Statement : Prop :=
  ∀ S : NS, 41 ≤ S.q → S.L.card ≤ 3 * S.q + 26 → 0 ≤ S.W

/-- **Theorem `thm:sparse3q26`**, as an explicit statement obligation. -/
theorem thm_sparse3q26 (h : Sparse3q26Statement) (S : NS)
    (hq : 41 ≤ S.q) (hL : S.L.card ≤ 3 * S.q + 26) : 0 ≤ S.W :=
  h S hq hL

/-- Statement of `thm:t8independent`. -/
def T8IndependentStatement : Prop :=
  ∀ S : NS, 41 ≤ S.q → S.L.card ≤ 3 * S.q + 8 → 0 ≤ S.W

/-- **Theorem `thm:t8independent`**, as an explicit statement obligation. -/
theorem thm_t8independent (h : T8IndependentStatement) (S : NS)
    (hq : 41 ≤ S.q) (hL : S.L.card ≤ 3 * S.q + 8) : 0 ≤ S.W :=
  h S hq hL

/-- Statement of `lem:parity`: unique largest deficit forces `m` even and
`u=m/2`; the second clause is the odd-set obstruction of the printed lemma. -/
def ParityStatement : Prop :=
  ∀ S : NS, ∀ u A1 M θ : ℕ,
    1 ≤ u → u < S.mult →
    deficit S u = S.q - A1 →
    (∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ u → deficit S r ≤ M) →
    S.q - 2 * A1 - 1 > M →
    (2 ∣ S.mult ∧ u = S.mult / 2) ∧
    (let P : Finset ℕ :=
        ((Finset.Icc 1 (S.mult - 1)).filter (fun r => r ≠ u ∧ θ ≤ deficit S r)).image
          (deficit S)
     P.card % 2 = 1 → (∀ v ∈ P, A1 + 1 + θ ≤ v) → False)

/-- **Lemma `lem:parity`**, as an explicit statement obligation. -/
theorem lem_parity (h : ParityStatement) (S : NS) {u A1 M θ : ℕ}
    (hu1 : 1 ≤ u) (hum : u < S.mult) (hd : deficit S u = S.q - A1)
    (hrest : ∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ u → deficit S r ≤ M)
    (hcond : S.q - 2 * A1 - 1 > M) :
    (2 ∣ S.mult ∧ u = S.mult / 2) ∧
    (let P : Finset ℕ :=
        ((Finset.Icc 1 (S.mult - 1)).filter (fun r => r ≠ u ∧ θ ≤ deficit S r)).image
          (deficit S)
     P.card % 2 = 1 → (∀ v ∈ P, A1 + 1 + θ ≤ v) → False) :=
  h S u A1 M θ hu1 hum hd hrest hcond


/-- Statement of `thm:cyclebound`: with `m=3u` and `v=2u`, if the two
large deficits are `q-A_u`, `q-A_v` and all others are at most `M` with
`2M < q-1`, then `D ≤ 2m/3 - 1`. -/
def CycleBoundStatement : Prop :=
  ∀ S : NS, ∀ u Au Av M : ℕ,
    S.mult = 3 * u → u < S.mult →
    deficit S u = S.q - Au → deficit S (2 * u % S.mult) = S.q - Av →
    1 ≤ Au → 1 ≤ Av →
    (∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ u → r ≠ 2 * u % S.mult → deficit S r ≤ M) →
    2 * M < S.q - 1 →
    D S ≤ 2 * S.mult / 3 - 1

/-- **Theorem `thm:cyclebound`**, as an explicit statement obligation. -/
theorem thm_cyclebound (h : CycleBoundStatement) (S : NS) {u Au Av M : ℕ}
    (hm : S.mult = 3 * u) (hu : u < S.mult)
    (hdu : deficit S u = S.q - Au) (hdv : deficit S (2 * u % S.mult) = S.q - Av)
    (hAu : 1 ≤ Au) (hAv : 1 ≤ Av)
    (hrest : ∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ u →
      r ≠ 2 * u % S.mult → deficit S r ≤ M)
    (hM : 2 * M < S.q - 1) :
    D S ≤ 2 * S.mult / 3 - 1 :=
  h S u Au Av M hm hu hdu hdv hAu hAv hrest hM

/-- Statement of `lem:k2dhkill`: the `k=2` dominance-holding case. -/
def K2dhKillStatement : Prop :=
  ∀ S : NS, ∀ t : ℕ, 0 ≤ t → 3 * t + 2 ≤ S.q →
    S.L.card = 3 * S.q + t →
    (largeSet S).card = 2 →
    ¬ (Paper13.a2 S ≤ 2 * (S.q - Paper13.a1 S) + 2) →
    0 ≤ S.W

/-- **Lemma `lem:k2dhkill`**, as an explicit statement obligation. -/
theorem lem_k2dhkill (h : K2dhKillStatement) (S : NS) (ht : 0 ≤ t)
    (hq : 3 * t + 2 ≤ S.q) (hL : S.L.card = 3 * S.q + t)
    (hk : (largeSet S).card = 2)
    (hdom : ¬ (Paper13.a2 S ≤ 2 * (S.q - Paper13.a1 S) + 2)) :
    0 ≤ S.W :=
  h S t ht hq hL hk hdom

/-- The threshold `K(t) = floor(2(t+5)/5)+2` of `thm:unifsparse`. -/
def Kt (t : ℕ) : ℕ := 2 * (t + 5) / 5 + 2

/-- The threshold `Q(t) = max(41, 4t+2, t+6K(t))` of `thm:unifsparse`. -/
def Qt (t : ℕ) : ℕ := max (max 41 (4 * t + 2)) (t + 6 * Kt t)

/-- Statement of `thm:unifsparse`. -/
def UnifSparseStatement : Prop :=
  ∀ S : NS, ∀ t : ℕ, Qt t ≤ S.q → S.L.card = 3 * S.q + t → 0 ≤ S.W

/-- **Theorem `thm:unifsparse`**, as an explicit statement obligation. -/
theorem thm_unifsparse (h : UnifSparseStatement) (S : NS) {t : ℕ}
    (hq : Qt t ≤ S.q) (hL : S.L.card = 3 * S.q + t) : 0 ≤ S.W :=
  h S t hq hL

/-- Statement of `thm:sparse3q34`. -/
def Sparse3q34Statement : Prop :=
  ∀ S : NS, 41 ≤ S.q → S.L.card ≤ 3 * S.q + 34 → 0 ≤ S.W

/-- **Theorem `thm:sparse3q34`**, as an explicit statement obligation. -/
theorem thm_sparse3q34 (h : Sparse3q34Statement) (S : NS)
    (hq : 41 ≤ S.q) (hL : S.L.card ≤ 3 * S.q + 34) : 0 ≤ S.W :=
  h S hq hL

/-- Statement of `lem:t35order3`: exact large set `{u,v,w}`, order-three
closure `3 ∣ m` with `{u,v}={m/3,2m/3}`, and the `D ≤ 2m/3` / positivity
conclusions. -/
def T35Order3Statement : Prop :=
  ∀ S : NS, ∀ t u v w A1 A2 A3 Mrest : ℕ,
    41 ≤ S.q → S.L.card = 3 * S.q + t →
    largeSet S = ({u, v, w} : Finset ℕ) →
    3 ∣ S.mult →
    ((u = S.mult / 3 ∧ v = 2 * (S.mult / 3)) ∨
      (v = S.mult / 3 ∧ u = 2 * (S.mult / 3))) →
    deficit S u = S.q - A1 → deficit S v = S.q - A2 →
    deficit S w = S.q - A3 →
    (∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ u → r ≠ v → r ≠ w → deficit S r ≤ Mrest) →
    A3 - 1 > Mrest →
    D S ≤ 2 * S.mult / 3 ∧
      (0 < t → S.W ≥ (S.mult : ℤ) * (2 * (S.q : ℤ) + (t : ℤ)) +
        (S.rho : ℤ) - (2 * ((S.mult / 3 : ℕ) : ℤ)) * (3 * (S.q : ℤ) + (t : ℤ)) ∧
        0 < (S.mult : ℤ) * (2 * (S.q : ℤ) + (t : ℤ)) +
          (S.rho : ℤ) - (2 * ((S.mult / 3 : ℕ) : ℤ)) * (3 * (S.q : ℤ) + (t : ℤ)))

/-- **Lemma `lem:t35order3`**, as an explicit statement obligation. -/
theorem lem_t35order3 (h : T35Order3Statement) (S : NS)
    {t u v w A1 A2 A3 Mrest : ℕ}
    (hq : 41 ≤ S.q) (hL : S.L.card = 3 * S.q + t)
    (hset : largeSet S = ({u, v, w} : Finset ℕ))
    (h3m : 3 ∣ S.mult)
    (hthird : (u = S.mult / 3 ∧ v = 2 * (S.mult / 3)) ∨
      (v = S.mult / 3 ∧ u = 2 * (S.mult / 3)))
    (hdu : deficit S u = S.q - A1) (hdv : deficit S v = S.q - A2)
    (hdw : deficit S w = S.q - A3)
    (hrest : ∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ u → r ≠ v → r ≠ w →
      deficit S r ≤ Mrest)
    (hA : A3 - 1 > Mrest) :
    D S ≤ 2 * S.mult / 3 ∧
      (0 < t → S.W ≥ (S.mult : ℤ) * (2 * (S.q : ℤ) + (t : ℤ)) +
        (S.rho : ℤ) - (2 * ((S.mult / 3 : ℕ) : ℤ)) * (3 * (S.q : ℤ) + (t : ℤ)) ∧
        0 < (S.mult : ℤ) * (2 * (S.q : ℤ) + (t : ℤ)) +
          (S.rho : ℤ) - (2 * ((S.mult / 3 : ℕ) : ℤ)) * (3 * (S.q : ℤ) + (t : ℤ))) :=
  h S t u v w A1 A2 A3 Mrest hq hL hset h3m hthird hdu hdv hdw hrest hA

/-- Statement of `lem:t35involution`: `k=3` dominance-holding with exact
large set `{u,v,w}`, the involution conclusion, the `T_rest` bound `D≤m/2+4`,
and the `t=35` positive lower bound. -/
def T35InvolutionStatement : Prop :=
  ∀ S : NS, ∀ t u v w A1 A2 A3 Mrest : ℕ,
    41 ≤ S.q → S.L.card = 3 * S.q + t →
    largeSet S = ({u, v, w} : Finset ℕ) →
    2 * A1 + 3 ≤ A2 →
    deficit S u = S.q - A1 → deficit S v = S.q - A2 →
    deficit S w = S.q - A3 →
    (∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ u → r ≠ v → r ≠ w →
      deficit S r ≤ Mrest) →
    S.q - 2 * A1 - 1 > max (deficit S v) (max (deficit S w) Mrest) →
    (2 ∣ S.mult ∧ u = S.mult / 2) ∧
      (let Trest : Finset ℕ :=
        ((Finset.Icc 1 (S.mult - 1)).filter
          (fun r => r ≠ u ∧ r ≠ v ∧ r ≠ w ∧ A2 - 1 ≤ deficit S r))
       Trest.card = 1 →
        D S ≤ S.mult / 2 + 4 ∧
        (t = 35 → 20 ≤ S.mult → 2 ∣ S.mult →
          0 ≤ (((S.mult / 2 : ℕ) : ℤ) - 12) * (S.q : ℤ) +
            (((S.mult / 2 : ℕ) : ℤ) - 4) * 35 + (S.rho : ℤ)))

/-- **Lemma `lem:t35involution`**, as an explicit statement obligation. -/
theorem lem_t35involution (h : T35InvolutionStatement) (S : NS)
    {t u v w A1 A2 A3 Mrest : ℕ}
    (hq : 41 ≤ S.q) (hL : S.L.card = 3 * S.q + t)
    (hset : largeSet S = ({u, v, w} : Finset ℕ))
    (hdom : 2 * A1 + 3 ≤ A2)
    (hdu : deficit S u = S.q - A1) (hdv : deficit S v = S.q - A2)
    (hdw : deficit S w = S.q - A3)
    (hrest : ∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ u → r ≠ v → r ≠ w →
      deficit S r ≤ Mrest)
    (hcond : S.q - 2 * A1 - 1 > max (deficit S v) (max (deficit S w) Mrest)) :
    (2 ∣ S.mult ∧ u = S.mult / 2) ∧
      (let Trest : Finset ℕ :=
        ((Finset.Icc 1 (S.mult - 1)).filter
          (fun r => r ≠ u ∧ r ≠ v ∧ r ≠ w ∧ A2 - 1 ≤ deficit S r))
       Trest.card = 1 →
        D S ≤ S.mult / 2 + 4 ∧
        (t = 35 → 20 ≤ S.mult → 2 ∣ S.mult →
          0 ≤ (((S.mult / 2 : ℕ) : ℤ) - 12) * (S.q : ℤ) +
            (((S.mult / 2 : ℕ) : ℤ) - 4) * 35 + (S.rho : ℤ))) :=
  h S t u v w A1 A2 A3 Mrest hq hL hset hdom hdu hdv hdw hrest hcond

/-- Statement of `lem:t35oddset`: exact `k=4` large set `{u,v,w,z}` and
`|L|=3q+t`; the separation conditions admit no valid Kunz vector. -/
def T35OddSetStatement : Prop :=
  ∀ S : NS, ∀ t u v w z A1 A2 A3 A4 Mrest : ℕ,
    41 ≤ S.q → S.L.card = 3 * S.q + t →
    largeSet S = ({u, v, w, z} : Finset ℕ) →
    u < S.mult → v < S.mult → w < S.mult → z < S.mult →
    u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z → w ≠ z →
    2 * A1 + 3 ≤ A2 →
    deficit S u = S.q - A1 → deficit S v = S.q - A2 →
    deficit S w = S.q - A3 → deficit S z = S.q - A4 →
    (∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ u → r ≠ v → r ≠ w → r ≠ z →
      deficit S r ≤ Mrest) →
    S.q - 2 * A1 - 1 >
      max (deficit S v) (max (deficit S w) (max (deficit S z) Mrest)) →
    S.q - A1 - A2 - 1 > Mrest →
    S.q - A1 - A3 - 1 > Mrest →
    S.q - A1 - A4 - 1 > Mrest →
    False

/-- **Lemma `lem:t35oddset`**, as an explicit statement obligation. -/
theorem lem_t35oddset (h : T35OddSetStatement) (S : NS)
    {t u v w z A1 A2 A3 A4 Mrest : ℕ}
    (hq : 41 ≤ S.q) (hL : S.L.card = 3 * S.q + t)
    (hset : largeSet S = ({u, v, w, z} : Finset ℕ))
    (hu : u < S.mult) (hv : v < S.mult) (hw : w < S.mult) (hz : z < S.mult)
    (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (hdom : 2 * A1 + 3 ≤ A2)
    (hdu : deficit S u = S.q - A1) (hdv : deficit S v = S.q - A2)
    (hdw : deficit S w = S.q - A3) (hdz : deficit S z = S.q - A4)
    (hrest : ∀ r : ℕ, 1 ≤ r → r < S.mult → r ≠ u → r ≠ v → r ≠ w → r ≠ z →
      deficit S r ≤ Mrest)
    (h1 : S.q - 2 * A1 - 1 >
      max (deficit S v) (max (deficit S w) (max (deficit S z) Mrest)))
    (h2 : S.q - A1 - A2 - 1 > Mrest)
    (h3 : S.q - A1 - A3 - 1 > Mrest)
    (h4 : S.q - A1 - A4 - 1 > Mrest) : False :=
  h S t u v w z A1 A2 A3 A4 Mrest hq hL hset hu hv hw hz huv huw huz hvw hvz hwz
    hdom hdu hdv hdw hdz hrest h1 h2 h3 h4

/-- Statement of `thm:sparse3q35`. -/
def Sparse3q35Statement : Prop :=
  ∀ S : NS, 41 ≤ S.q → S.L.card ≤ 3 * S.q + 35 → 0 ≤ S.W

/-- **Theorem `thm:sparse3q35`**, as an explicit statement obligation. -/
theorem thm_sparse3q35 (h : Sparse3q35Statement) (S : NS)
    (hq : 41 ≤ S.q) (hL : S.L.card ≤ 3 * S.q + 35) : 0 ≤ S.W :=
  h S hq hL

/-- Statement of `thm:sparse3q36`. -/
def Sparse3q36Statement : Prop :=
  ∀ S : NS, 41 ≤ S.q → S.L.card ≤ 3 * S.q + 36 → 0 ≤ S.W

/-- **Theorem `thm:sparse3q36`**, as an explicit statement obligation. -/
theorem thm_sparse3q36 (h : Sparse3q36Statement) (S : NS)
    (hq : 41 ≤ S.q) (hL : S.L.card ≤ 3 * S.q + 36) : 0 ≤ S.W :=
  h S hq hL

/-- Statement of `thm:q9L54`. -/
def Q9L54Statement : Prop :=
  ∀ S : NS, IsMinimalDepthCounterexample S → S.q = 9 → S.p S.q = 1 →
    54 ≤ S.L.card ∧ 45 ≤ Delta S

/-- **Theorem `thm:q9L54`**, as an explicit statement obligation. -/
theorem thm_q9L54 (h : Q9L54Statement) (S : NS) (hmin : IsMinimalDepthCounterexample S)
    (hq : S.q = 9) (hpq : S.p S.q = 1) : 54 ≤ S.L.card ∧ 45 ≤ Delta S :=
  h S hmin hq hpq

/-- Statement of remark `rem:cd7erratum`: the correction counts of the earlier
CC7 report.  Recorded as an explicit arithmetic predicate. -/
def Cd7ErratumRecord : Prop :=
  (32400 + 51147 = 83547) ∧ (13058 + 33840 = 46898) ∧
    (6807 + 67220 = 74027) ∧ (1592605 + 2415706 = 4008311) ∧
    (21013 ≤ 33695)

/-- **Remark `rem:cd7erratum`**, proved as an arithmetic record. -/
theorem rem_cd7erratum : Cd7ErratumRecord := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Statement of remark `rem:cd7lean`: the `t=36` closure arithmetic was
formalized in `T36Audit` with `K(36)=18`, `Q(36)=146`. -/
def Cd7LeanRecord : Prop :=
  (2 * (36 + 5) / 5 + 2 = 18) ∧
    (max (max 41 (4 * 36 + 2)) (36 + 6 * 18) = 146)

/-- **Remark `rem:cd7lean`**, proved as an arithmetic record. -/
theorem rem_cd7lean : Cd7LeanRecord := by
  norm_num [Cd7LeanRecord]

end
end Paper21
end NumericalSemigroup
