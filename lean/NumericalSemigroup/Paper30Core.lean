import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.N2Assembly

/-!
# Paper 30 core: notation, the cumulative Apéry quotient `Q_w`, exact length,
# and the top-level corollary.

This file formalizes `def:notation`, `thm:qw-length` and `cor:qw-dq` of
`papers/wilf-monomial-apery.tex` on top of the existing `NS` base, the
`MonomialQuotient` machinery and the general-profile band development.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper30

open Section5 Depth5Bands Depth5Gen GeneralProfileBands N2Assembly

noncomputable section

/-! ## `def:notation` -/

/-- `\ell = |L|`. -/
def ell (S : NS) : ℕ := S.L.card

/-- `n = |P ∩ L|`. -/
def n (S : NS) : ℕ := S.Pleft.card

/-- `e = |P|`. -/
def e (S : NS) : ℕ := S.embeddingDim

/-- `p_q = |P ∩ [c, c+m)|`. -/
def pq (S : NS) : ℕ := S.p S.q

/-- `A = P ∩ L = Pleft`. -/
def A (S : NS) : Finset ℕ := S.Pleft

/-- `B = A \ {m}`. -/
def B (S : NS) : Finset ℕ := S.Pleft.erase S.mult

/-- `\widetilde A = {0} ∪ A`. -/
def Atilde (S : NS) : Finset ℕ := insert 0 S.Pleft

lemma mem_A {S : NS} {x : ℕ} : x ∈ A S ↔ x ∈ S.Pleft := Iff.rfl

lemma mem_B {S : NS} {x : ℕ} : x ∈ B S ↔ x ∈ S.Pleft ∧ x ≠ S.mult := by
  simp [B, Finset.mem_erase, and_comm]

lemma mem_Atilde {S : NS} {x : ℕ} : x ∈ Atilde S ↔ x = 0 ∨ x ∈ S.Pleft := by
  simp [Atilde]

lemma A_subset_S (S : NS) : ∀ a ∈ A S, a ∈ S := Pleft_subset_S S

lemma A_ge_mult (S : NS) : ∀ a ∈ A S, S.mult ≤ a := Pleft_ge_mult S

lemma A_pos (S : NS) : ∀ a ∈ A S, 0 < a := by
  intro a ha
  have hge := A_ge_mult S a ha
  have hm := S.mult_pos
  omega

lemma B_subset_A (S : NS) : B S ⊆ A S := by
  intro x hx
  exact (mem_B.mp hx).1

lemma B_subset_S (S : NS) : ∀ a ∈ B S, a ∈ S := by
  intro a ha
  exact A_subset_S S a (B_subset_A S ha)

lemma B_ge_mult (S : NS) : ∀ a ∈ B S, S.mult ≤ a := by
  intro a ha
  exact A_ge_mult S a (B_subset_A S ha)

lemma Atilde_eq_zero_insert_A (S : NS) : Atilde S = insert 0 (A S) := rfl

/-- The monoid of monomials of `R = K[t^b u : b ∈ \widetilde A]`, represented
by `(r, ν)` where `ν` is a sum of at most `r` elements of `A` (padding by
`0 ∈ \widetilde A`). -/
def monoid (S : NS) : Type := monSubmonoid (A S)

instance (S : NS) : AddCommMonoid (monoid S) := inferInstanceAs (AddCommMonoid (monSubmonoid (A S)))

/-- `R = K[t^b u : b ∈ \widetilde A]`. -/
abbrev R (K : Type*) [Field K] (S : NS) :=
  AddMonoidAlgebra K (monSubmonoid (A S))

/-- The three bad conditions of `I^(w) = J_Ap + J_hi^(w) + (U)`, as a predicate
on monomials `(r, ν)` of `R`.  This is `Depth5Bands.bandBad` specialized to
`A = P ∩ L`. -/
def bad (S : NS) (w r ν : ℕ) : Prop :=
  bandBad S (A S) w r ν

/-- The surviving monomials of `Q_w = R / I^(w)`. -/
def good (S : NS) (w : ℕ) : Set (monSubmonoid (A S)) :=
  {p | ¬ bad S w p.1.1 p.1.2}

lemma good_factor (S : NS) (w : ℕ)
    {a b : monSubmonoid (A S)} (hab : a + b ∈ good S w) : b ∈ good S w := by
  intro hbad
  apply hab
  have hbIdeal : monIdeal (A S) (IGenBand S (A S) w) b.1 :=
    (mem_band_ideal_iff (A_subset_S S) (A_ge_mult S) b.2).2 hbad
  have habIdeal : monIdeal (A S) (IGenBand S (A S) w) (a + b).1 := by
    change monIdeal (A S) (IGenBand S (A S) w) (a.1 + b.1)
    rw [add_comm]
    exact monIdeal_add hbIdeal a.2
  exact (mem_band_ideal_iff (A_subset_S S) (A_ge_mult S) (a + b).2).1 habIdeal

/-- The monomial ideal `I^(w) = J_Ap + J_hi^(w) + (U)` in `R`. -/
def Iw (K : Type*) [Field K] (S : NS) (w : ℕ) : Ideal (R K S) :=
  MonomialQuotient.badIdeal (K := K) (good S w)

/-- The cumulative Apéry quotient `Q_w = R / I^(w)`. -/
abbrev Qw (K : Type*) [Field K] (S : NS) (w : ℕ) : Type _ :=
  R K S ⧸ Iw K S w

def goodEquiv (S : NS) (w : ℕ) :
    (Σ r : ℕ, {x : ℕ // x ∈ bandSurv S (A S) w r}) ≃
      {p : monSubmonoid (A S) // p ∈ good S w} where
  toFun x :=
    let h := x.2.2
    ⟨⟨(x.1, x.2.1), (mem_bandSurv.mp h).1⟩, (mem_bandSurv.mp h).2⟩
  invFun p := ⟨p.1.1.1, ⟨p.1.1.2, (mem_bandSurv.mpr ⟨p.1.2, p.2⟩)⟩⟩
  left_inv x := by
    rcases x with ⟨r, x, hx⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨p, hpmon⟩, hp⟩
    cases p
    rfl

/-- Every positive-degree band survivor has degree at most `q`, hence the
survivor basis of `Q_w` is finite. -/
lemma bandSurv_le_q (S : NS) {w r x : ℕ} (hw : 1 ≤ w)
    (hx : x ∈ bandSurv S (A S) w r) : r ≤ S.q := by
  by_cases hr : r = 0
  · omega
  · have hr1 : 1 ≤ r := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hr)
    have hexact := bandSurv_exact (S := S) hr1 hx
    have hap := bandSurv_apery (S := S) (A := A S)
      (A_subset_S S) (A_ge_mult S) hw hr1 hx
    have hge : r * S.mult ≤ x := sumExact_ge (A_ge_mult S) hexact
    have hlt : x < S.conductor + S.mult :=
      S.apery_lt_conductor_add_mult ((S.mem_apery).1 hap.1)
    have hc : S.conductor + S.mult = (S.q + 1) * S.mult - S.rho := by
      rw [S.conductor_eq_q_mul_sub_rho]
      rw [Nat.add_mul, one_mul]
      have hrho := S.rho_lt_mult
      have hqpos := S.q_pos
      have hmle : S.mult ≤ S.q * S.mult := by
        calc S.mult = 1 * S.mult := (one_mul _).symm
          _ ≤ S.q * S.mult := Nat.mul_le_mul_right _ hqpos
      omega
    have hrho := S.rho_lt_mult
    have hup : x < (S.q + 1) * S.mult := by
      rw [hc] at hlt
      omega
    by_contra hnot
    have hq1 : S.q + 1 ≤ r := by omega
    have hmul : (S.q + 1) * S.mult ≤ r * S.mult :=
      Nat.mul_le_mul_right S.mult hq1
    omega

/-- Finite reindexing of the surviving monomials by `r ∈ {0,…,q}`. -/
def goodEquivFin (S : NS) (w : ℕ) (hw : 1 ≤ w) :
    (Σ r : Fin (S.q + 1), {x : ℕ // x ∈ bandSurv S (A S) w r.1}) ≃
      {p : monSubmonoid (A S) // p ∈ good S w} where
  toFun x :=
    let h := x.2.2
    ⟨⟨(x.1.1, x.2.1), (mem_bandSurv.mp h).1⟩, (mem_bandSurv.mp h).2⟩
  invFun p :=
    let h := (mem_bandSurv.mpr ⟨p.1.2, p.2⟩)
    ⟨⟨p.1.1.1, Nat.lt_succ_of_le (bandSurv_le_q S hw h)⟩, ⟨p.1.1.2, h⟩⟩
  left_inv x := by
    rcases x with ⟨r, x, hx⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨p, hpmon⟩, hp⟩
    cases p
    rfl

/-- Canonical monomial basis of `Q_w`, indexed by the finite survivor sets. -/
def qBasis (K : Type*) [Field K] (S : NS) (w : ℕ) (hw : 1 ≤ w) :
    Module.Basis (Σ r : Fin (S.q + 1), {x : ℕ // x ∈ bandSurv S (A S) w r.1}) K
      (Qw K S w) :=
  (MonomialQuotient.quotientBasis (K := K) (good S w)
    (fun {_ _} hab => good_factor S w hab)).reindex (goodEquivFin S w hw).symm

/-- Exact dimension formula for `Q_w` in terms of the band survivor sets. -/
theorem finrank_Qw_eq_sum_bandSurv (K : Type*) [Field K] (S : NS) (w : ℕ)
    (hw : 1 ≤ w) :
    Module.finrank K (Qw K S w) =
      ∑ r ∈ Finset.range (S.q + 1),
        (bandSurv S (A S) w r).card := by
  classical
  rw [Module.finrank_eq_card_basis (qBasis K S w hw)]
  rw [Fintype.card_sigma]
  have hterm : ∀ r : Fin (S.q + 1),
      Fintype.card {x : ℕ // x ∈ bandSurv S (A S) w r.1} =
        (bandSurv S (A S) w r.1).card := fun r => Fintype.card_coe _
  simp_rw [hterm]
  rw [Finset.sum_range]

/-! ## Exact `r`-sum counts `β_{j,r}` using `B` -/

/-- The paper's exact `r`-sum stratum inside `aperyLevel S j`: elements that
are sums of exactly `r` elements of `B = A \ {m}` and of no fewer than `r`
elements of `B`. -/
def betaStratum (S : NS) (j r : ℕ) : Finset ℕ := by
  classical
  exact (aperyLevel S j).filter
    (fun x => x ∈ sumExact (B S) r ∧ x ∉ sumLe (B S) (r - 1))

/-- The exact `r`-sum count `β_{j,r}` of the paper. -/
def beta (S : NS) (j r : ℕ) : ℕ := (betaStratum S j r).card

lemma mem_betaStratum {S : NS} {j r x : ℕ} :
    x ∈ betaStratum S j r ↔
      x ∈ aperyLevel S j ∧ x ∈ sumExact (B S) r ∧ x ∉ sumLe (B S) (r - 1) := by
  classical
  simp [betaStratum]

/-- For an Apéry element, `A`-sums and `B`-sums coincide in every length. -/
lemma sumExact_A_iff_B_of_mem_aperyLevel {S : NS} {j x : ℕ}
    (hx : x ∈ aperyLevel S j) (r : ℕ) :
    x ∈ sumExact (A S) r ↔ x ∈ sumExact (B S) r := by
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hx
  have hxAp : S.IsApery x := Xlevel_isApery hxX
  have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro h
    rcases hxAp.2 with hlt | hnot
    · omega
    · exact hnot h.2
  constructor
  · intro h
    exact sumExact_erase_mult (A_subset_S S) h hnot
  · intro h
    exact sumExact_mono_subset (B_subset_A S) h

lemma sumLe_A_iff_B_of_mem_aperyLevel {S : NS} {j x : ℕ}
    (hx : x ∈ aperyLevel S j) (r : ℕ) :
    x ∈ sumLe (A S) r ↔ x ∈ sumLe (B S) r := by
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hx
  have hxAp : S.IsApery x := Xlevel_isApery hxX
  have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro h
    rcases hxAp.2 with hlt | hnot
    · omega
    · exact hnot h.2
  constructor
  · intro h
    rcases mem_sumLe.mp h with ⟨s, hs, hxs⟩
    exact mem_sumLe.mpr ⟨s, hs, sumExact_erase_mult (A_subset_S S) hxs hnot⟩
  · intro h
    exact sumLe_mono_subset (B_subset_A S) h

lemma betaStratum_eq_gStratum (S : NS) {j r : ℕ} (_hj : 1 ≤ j) (hr : 1 ≤ r) :
    betaStratum S j r = gStratum S S.Pleft j r := by
  ext x
  constructor
  · rw [mem_betaStratum]
    rintro ⟨hx, hex, hnot⟩
    refine (mem_gStratum).mpr ⟨hx, (sumExact_A_iff_B_of_mem_aperyLevel hx r).2 hex, ?_⟩
    refine Or.inr ?_
    intro hle
    exact hnot ((sumLe_A_iff_B_of_mem_aperyLevel hx (r - 1)).1 hle)
  · rw [mem_gStratum]
    rintro ⟨hx, hex, hr0 | hnot⟩
    · omega
    · refine (mem_betaStratum).mpr ⟨hx, (sumExact_A_iff_B_of_mem_aperyLevel hx r).1 hex, ?_⟩
      intro hle
      exact hnot ((sumLe_A_iff_B_of_mem_aperyLevel hx (r - 1)).2 hle)

lemma beta_eq_gbeta (S : NS) {j r : ℕ} (hj : 1 ≤ j) (hr : 1 ≤ r) :
    beta S j r = gbeta S S.Pleft j r := by
  unfold beta gbeta
  rw [betaStratum_eq_gStratum S hj hr]

end

end Paper30
end NumericalSemigroup
