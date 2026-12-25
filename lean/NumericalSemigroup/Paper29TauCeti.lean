import NumericalSemigroup.Paper29Core
import NumericalSemigroup.NSBridge
import NumericalSemigroup.Paper29Positioned
import NumericalSemigroup.Paper29Ap
import NumericalSemigroup.Paper29Affine
import NumericalSemigroup.Paper29Families
import NumericalSemigroup.Paper29Finite

open AddSubmonoid
namespace NumericalSemigroup
namespace Paper29TauCeti

/-- The left part cardinality `ℓ = |L| = |S ∩ [0,c)|`. -/
noncomputable def ell (S : AddSubmonoid ℕ) : ℕ := (TauCetiPath.L S).card

/-- The finite set of gaps of a numerical semigroup. -/
noncomputable def gapsFinset (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) : Finset ℕ :=
  hS.finite_numericalGaps.toFinset

lemma mem_gapsFinset {S : AddSubmonoid ℕ} {hS : S.IsNumericalSemigroup} {x : ℕ} :
    x ∈ gapsFinset S hS ↔ x ∉ S := by
  classical
  unfold gapsFinset
  rw [Set.Finite.mem_toFinset]
  rfl

/-- Integer Frobenius number converted to `ℕ` (`0` on `⊤`; proper case is `F`). -/
noncomputable def frobNat (S : AddSubmonoid ℕ) : ℕ := S.numericalFrobenius.toNat

/-- Second-type gaps: gaps `x` with `F - x` also a gap. -/
noncomputable def secondTypeGaps (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    Finset ℕ := by
  classical
  exact (gapsFinset S hS).filter (fun x => frobNat S - x ∉ S)

lemma mem_secondTypeGaps {S : AddSubmonoid ℕ} {hS : S.IsNumericalSemigroup} {x : ℕ} :
    x ∈ secondTypeGaps S hS ↔ x ∉ S ∧ frobNat S - x ∉ S := by
  classical
  simp [secondTypeGaps, mem_gapsFinset]

/-- The defect `d = |L(S)|`. -/
noncomputable def d (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) : ℕ :=
  (secondTypeGaps S hS).card

/-- Pseudo-Frobenius numbers. -/
noncomputable def pseudoFrobenius (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    Finset ℕ := by
  classical
  exact (gapsFinset S hS).filter (fun x => ∀ s ∈ S, 0 < s → x + s ∈ S)

lemma mem_pseudoFrobenius {S : AddSubmonoid ℕ} {hS : S.IsNumericalSemigroup} {x : ℕ} :
    x ∈ pseudoFrobenius S hS ↔
      x ∉ S ∧ ∀ s ∈ S, 0 < s → x + s ∈ S := by
  classical
  simp [pseudoFrobenius, mem_gapsFinset]

/-- The type `t = |PF(S)|`. -/
noncomputable def type (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) : ℕ :=
  (pseudoFrobenius S hS).card

/-- Number `A_gp` of reflection pairs of gaps. -/
noncomputable def Agp (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) : ℕ := by
  classical
  exact ((secondTypeGaps S hS).filter (fun x => x < frobNat S - x)).card

/-- `ε = 1` if `F` is even, `0` otherwise (integer Frobenius). -/
noncomputable def eps (S : AddSubmonoid ℕ) : ℕ :=
  if Even S.numericalFrobenius then 1 else 0

/-- `δ = d - (t - 1)`. -/
noncomputable def delta (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) : ℕ :=
  d S hS - (type S hS - 1)

/-- `k`-positioned: every gap `x` satisfies `x ≤ k` and `k - x ∈ S`. -/
def IsKPositioned (S : AddSubmonoid ℕ) (k : ℕ) : Prop :=
  ∀ x : ℕ, x ∉ S → x ≤ k ∧ k - x ∈ S

/-- Positioned means `(F + m)`-positioned. -/
def IsPositioned (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) : Prop :=
  IsKPositioned S (frobNat S + TauCetiPath.mult S)

/-- Almost-positioned means `(F + m + 1)`-positioned. -/
def IsAlmostPositioned (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) : Prop :=
  IsKPositioned S (frobNat S + TauCetiPath.mult S + 1)

/-- Membership in `Ap(S,s)` with truncated-subtraction-safe form. -/
def IsAperyGen (S : AddSubmonoid ℕ) (s x : ℕ) : Prop :=
  x ∈ S ∧ (x < s ∨ x - s ∉ S)

/-- For `x ∈ Ap(S,s)` one has `x ≤ F + s`. -/
lemma isAperyGen_le_frob_add (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    {s x : ℕ} (h : IsAperyGen S s x) : x ≤ frobNat S + s := by
  by_cases htop : S = ⊤
  · subst htop
    rcases h with ⟨hmem, hlt | hnot⟩
    · omega
    · exfalso
      exact hnot (by simp)
  · rcases h with ⟨hmem, hlt | hnot⟩
    · omega
    · have hxgap : x - s ∉ S := hnot
      have hxl : x - s < S.numericalConductor := by
        by_contra hge
        exact hxgap (AddSubmonoid.mem_of_numericalConductor_le hS (by omega))
      have hnonneg := AddSubmonoid.numericalFrobenius_nonneg hS htop
      have htoNat : ((S.numericalFrobenius.toNat : ℕ) : ℤ) = S.numericalFrobenius :=
        Int.toNat_of_nonneg hnonneg
      have hc : S.numericalConductor = frobNat S + 1 := by
        unfold frobNat AddSubmonoid.numericalFrobenius
        omega
      have hxl2 : x - s ≤ frobNat S := by omega
      omega

/-- The general Apéry set `Ap(S,s)` as a finite set. -/
noncomputable def Ap (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (s : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range (frobNat S + s + 1)).filter (fun x => IsAperyGen S s x)

lemma mem_Ap {S : AddSubmonoid ℕ} {hS : S.IsNumericalSemigroup} {s x : ℕ} :
    x ∈ Ap S hS s ↔ IsAperyGen S s x := by
  classical
  unfold Ap
  rw [Finset.mem_filter]
  constructor
  · intro h; exact h.2
  · intro h
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (isAperyGen_le_frob_add S hS h)), h⟩


/-! ## Gap bound and bridge lemmas to the project `NS` base -/

lemma le_frobNat (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∉ S) :
    x ≤ frobNat S := by
  by_cases htop : S = ⊤
  · subst htop
    exact (hx (by simp)).elim
  · have hnonneg := AddSubmonoid.numericalFrobenius_nonneg hS htop
    have htoNat : ((S.numericalFrobenius.toNat : ℕ) : ℤ) = S.numericalFrobenius :=
      Int.toNat_of_nonneg hnonneg
    have hdef : S.numericalFrobenius = (S.numericalConductor : ℤ) - 1 := rfl
    have hcInt : (S.numericalConductor : ℤ) = (S.numericalFrobenius.toNat : ℤ) + 1 := by
      omega
    have hcNat : S.numericalConductor = frobNat S + 1 := by
      unfold frobNat
      exact_mod_cast hcInt
    have hxl : x < S.numericalConductor := by
      by_contra hge
      exact hx (AddSubmonoid.mem_of_numericalConductor_le hS (by omega))
    omega

lemma numericalGenus_eq_gapsFinset_card (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    S.numericalGenus = (gapsFinset S hS).card := by
  unfold AddSubmonoid.numericalGenus gapsFinset
  exact Set.ncard_eq_toFinset_card (S : Set ℕ)ᶜ hS.finite_numericalGaps

lemma numericalGenus_eq_genus_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) : S.numericalGenus = (TauCetiPath.toNS S hS hp).genus := by
  have hg : (TauCetiPath.toNS S hS hp).genus = (gapsFinset S hS).card := by
    unfold NS.genus NS.gapsFinset gapsFinset TauCetiPath.toNS
    rfl
  rw [hg, ← numericalGenus_eq_gapsFinset_card]

lemma ell_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    ell S = (TauCetiPath.toNS S hS hp).ell := by
  rw [ell, NS.ell, ← NS.L_toAddSubmonoid (TauCetiPath.toNS S hS hp),
    TauCetiPath.toAddSubmonoid_toNS]

lemma secondTypeGaps_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    secondTypeGaps S hS = (TauCetiPath.toNS S hS hp).secondTypeGaps := by
  classical
  ext x
  rw [mem_secondTypeGaps, NS.mem_secondTypeGaps]
  have hfrob : (TauCetiPath.toNS S hS hp).frob = frobNat S := by
    have h := NS.frob_toAddSubmonoid (TauCetiPath.toNS S hS hp)
    rw [TauCetiPath.toAddSubmonoid_toNS] at h
    rw [TauCetiPath.frob] at h
    unfold frobNat
    have hnonneg := AddSubmonoid.numericalFrobenius_nonneg hS hp
    omega
  rw [hfrob]
  rfl

lemma d_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    d S hS = (TauCetiPath.toNS S hS hp).d := by
  unfold d NS.d
  rw [secondTypeGaps_toNS]

lemma pseudoFrobenius_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    pseudoFrobenius S hS = (TauCetiPath.toNS S hS hp).pseudoFrobenius := by
  classical
  ext x
  rw [mem_pseudoFrobenius, NS.mem_pseudoFrobenius]
  rfl

lemma type_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    type S hS = (TauCetiPath.toNS S hS hp).type := by
  unfold type NS.type
  rw [pseudoFrobenius_toNS]

lemma Agp_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    Agp S hS = (TauCetiPath.toNS S hS hp).Agp := by
  classical
  unfold Agp NS.Agp
  have hfrob : (TauCetiPath.toNS S hS hp).frob = frobNat S := by
    have h := NS.frob_toAddSubmonoid (TauCetiPath.toNS S hS hp)
    rw [TauCetiPath.toAddSubmonoid_toNS] at h
    rw [TauCetiPath.frob] at h
    unfold frobNat
    have hnonneg := AddSubmonoid.numericalFrobenius_nonneg hS hp
    omega
  rw [secondTypeGaps_toNS, hfrob]

lemma even_toNat_iff (z : ℤ) (hz : 0 ≤ z) : Even z.toNat ↔ Even z := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(k : ℤ), by omega⟩
  · rintro ⟨k, hk⟩
    have hk0 : 0 ≤ k := by omega
    refine ⟨k.toNat, ?_⟩
    have hkcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
    omega

lemma eps_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    eps S = (TauCetiPath.toNS S hS hp).eps := by
  unfold eps NS.eps
  have hfrob : (TauCetiPath.toNS S hS hp).frob = frobNat S := by
    have h := NS.frob_toAddSubmonoid (TauCetiPath.toNS S hS hp)
    rw [TauCetiPath.toAddSubmonoid_toNS] at h
    rw [TauCetiPath.frob] at h
    unfold frobNat
    have hnonneg := AddSubmonoid.numericalFrobenius_nonneg hS hp
    omega
  rw [hfrob]
  have hnonneg := AddSubmonoid.numericalFrobenius_nonneg hS hp
  have heven : Even (frobNat S) ↔ Even S.numericalFrobenius := by
    unfold frobNat
    exact even_toNat_iff S.numericalFrobenius hnonneg
  simp only [heven]

lemma delta_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    delta S hS = (TauCetiPath.toNS S hS hp).delta := by
  unfold delta NS.delta
  rw [d_toNS, type_toNS]

lemma isKPositioned_toNS_iff (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) {k : ℕ} (hk : ∀ x : ℕ, x ∉ S → x ≤ k) :
    (TauCetiPath.toNS S hS hp).IsKPositioned k ↔ IsKPositioned S k := by
  unfold NS.IsKPositioned IsKPositioned
  constructor
  · intro h x hx
    exact ⟨hk x hx, h x (by exact hx)⟩
  · intro h x hx
    exact (h x hx).2

lemma isPositioned_toNS_iff (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hp).IsPositioned ↔ IsPositioned S hS := by
  unfold NS.IsPositioned IsPositioned
  have hfrob : (TauCetiPath.toNS S hS hp).frob = frobNat S := by
    have h := NS.frob_toAddSubmonoid (TauCetiPath.toNS S hS hp)
    rw [TauCetiPath.toAddSubmonoid_toNS] at h
    rw [TauCetiPath.frob] at h
    unfold frobNat
    have hnonneg := AddSubmonoid.numericalFrobenius_nonneg hS hp
    omega
  have hmult : (TauCetiPath.toNS S hS hp).mult = TauCetiPath.mult S := rfl
  rw [hfrob, hmult]
  apply isKPositioned_toNS_iff
  intro x hx
  have := le_frobNat S hS hx
  omega

lemma isAlmostPositioned_toNS_iff (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hp).IsAlmostPositioned ↔ IsAlmostPositioned S hS := by
  unfold NS.IsAlmostPositioned IsAlmostPositioned
  have hfrob : (TauCetiPath.toNS S hS hp).frob = frobNat S := by
    have h := NS.frob_toAddSubmonoid (TauCetiPath.toNS S hS hp)
    rw [TauCetiPath.toAddSubmonoid_toNS] at h
    rw [TauCetiPath.frob] at h
    unfold frobNat
    have hnonneg := AddSubmonoid.numericalFrobenius_nonneg hS hp
    omega
  have hmult : (TauCetiPath.toNS S hS hp).mult = TauCetiPath.mult S := rfl
  rw [hfrob, hmult]
  apply isKPositioned_toNS_iff
  intro x hx
  have := le_frobNat S hS hx
  omega

lemma isAperyGen_toNS_iff (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) {s x : ℕ} :
    (TauCetiPath.toNS S hS hp).IsAperyGen s x ↔ IsAperyGen S s x :=
  Iff.rfl

lemma Ap_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) (s : ℕ) :
    Ap S hS s = (TauCetiPath.toNS S hS hp).Ap s := by
  classical
  ext x
  rw [mem_Ap, NS.mem_Ap]
  exact isAperyGen_toNS_iff S hS hp

lemma primitives_card_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) :
    (TauCetiPath.primitives S).card = (TauCetiPath.toNS S hS hp).embeddingDim := by
  have h := NS.primitives_toAddSubmonoid (TauCetiPath.toNS S hS hp)
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  unfold NS.embeddingDim
  rw [h]

lemma Pleft_card_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) :
    (TauCetiPath.Pleft S).card = (TauCetiPath.toNS S hS hp).Pleft.card := by
  rw [TauCetiPath.Pleft_toNS]

lemma L_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hp).L = TauCetiPath.L S := by
  have h := NS.L_toAddSubmonoid (TauCetiPath.toNS S hS hp)
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  exact h.symm

lemma W_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hp).W = TauCetiPath.W S := by
  have h := NS.W_toAddSubmonoid (TauCetiPath.toNS S hS hp)
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  exact h.symm

lemma dq_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hp).dq = TauCetiPath.dq S := by
  have h := NS.dq_toAddSubmonoid (TauCetiPath.toNS S hS hp)
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  exact h.symm

/-! ## Basic invariant bridges -/

lemma mult_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hp).mult = TauCetiPath.mult S := rfl

lemma conductor_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hp).conductor = TauCetiPath.conductor S := by
  rw [← NS.conductor_toAddSubmonoid (TauCetiPath.toNS S hS hp),
    TauCetiPath.toAddSubmonoid_toNS]

lemma frob_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hp).frob = frobNat S := by
  have h := NS.frob_toAddSubmonoid (TauCetiPath.toNS S hS hp)
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  rw [TauCetiPath.frob] at h
  unfold frobNat
  have hnonneg := AddSubmonoid.numericalFrobenius_nonneg hS hp
  omega

lemma primitives_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    (TauCetiPath.toNS S hS hp).primitives = TauCetiPath.primitives S := by
  have h := NS.primitives_toAddSubmonoid (TauCetiPath.toNS S hS hp)
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  exact h.symm

lemma p_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) (j : ℕ) :
    (TauCetiPath.toNS S hS hp).p j = TauCetiPath.p S j := by
  unfold NS.p TauCetiPath.p
  have h := NS.Plevel_toAddSubmonoid (TauCetiPath.toNS S hS hp) j
  rw [TauCetiPath.toAddSubmonoid_toNS] at h
  rw [h]

/-! ## Dictionary identities and recalled source lemmas on the TauCeti base -/

lemma genus_eq_ell_add_d (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    S.numericalGenus = ell S + d S hS := by
  rw [numericalGenus_eq_genus_toNS, ell_toNS, d_toNS]
  exact (TauCetiPath.toNS S hS hp).genus_eq_ell_add_d

lemma conductor_eq_two_ell_add_d (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) :
    TauCetiPath.conductor S = 2 * ell S + d S hS := by
  rw [← conductor_toNS, ell_toNS, d_toNS]
  exact (TauCetiPath.toNS S hS hp).conductor_eq_two_ell_add_d

lemma d_eq_conductor_sub_two_ell (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) :
    d S hS = TauCetiPath.conductor S - 2 * ell S := by
  rw [← conductor_toNS, ell_toNS, d_toNS]
  exact (TauCetiPath.toNS S hS hp).d_eq_conductor_sub_two_ell

/-- Source Lemma 34 (`rec:lemma34`): `2g = c + d`. -/
lemma two_mul_genus_eq_conductor_add_d (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    2 * S.numericalGenus = TauCetiPath.conductor S + d S hS := by
  rw [numericalGenus_eq_genus_toNS, ← conductor_toNS, d_toNS]
  exact (TauCetiPath.toNS S hS hp).two_mul_genus_eq_conductor_add_d

/-- Source Lemma 34 (`rec:lemma34`): `g = (F+1+d)/2 = (c+d)/2`. -/
lemma genus_eq_conductor_add_d_div_two (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    S.numericalGenus = (TauCetiPath.conductor S + d S hS) / 2 := by
  rw [numericalGenus_eq_genus_toNS, ← conductor_toNS, d_toNS]
  exact (TauCetiPath.toNS S hS hp).genus_eq_conductor_add_d_div_two

lemma rec_lemma34_frob (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    S.numericalGenus = (frobNat S + 1 + d S hS) / 2 := by
  have hc : TauCetiPath.conductor S = frobNat S + 1 := by
    rw [← conductor_toNS S hS hp, ← frob_toNS S hS hp]
    rfl
  rw [← hc]
  exact genus_eq_conductor_add_d_div_two S hS hp

/-- `W(S) = (e-2)ℓ - d` on the TauCeti base. -/
lemma W_eq_ell_d (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    TauCetiPath.W S =
      (((TauCetiPath.primitives S).card : ℤ) - 2) * (ell S : ℤ) - (d S hS : ℤ) := by
  have h := (TauCetiPath.toNS S hS hp).W_eq_ell_d
  rw [W_toNS S hS hp, ← ell_toNS S hS hp, ← d_toNS S hS hp] at h
  have he : (TauCetiPath.toNS S hS hp).embeddingDim =
      (TauCetiPath.primitives S).card := (primitives_card_toNS S hS hp).symm
  rw [he] at h
  exact h

/-- `W(S) = W_0(S) + p_q (ℓ - q)` on the TauCeti base. -/
lemma W_eq_W0_add_pq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    TauCetiPath.W S =
      (TauCetiPath.p S (TauCetiPath.q S) : ℤ) *
        ((ell S : ℤ) - (TauCetiPath.q S : ℤ)) + TauCetiPath.W0 S := by
  have h := (TauCetiPath.toNS S hS hp).wilf_eq_pq_add_W0
  rw [W_toNS S hS hp, TauCetiPath.W0_toNS S hS hp] at h
  rw [TauCetiPath.q_toNS S hS hp] at h
  rw [p_toNS S hS hp] at h
  have hL : (TauCetiPath.toNS S hS hp).L.card = ell S := (ell_toNS S hS hp).symm
  rw [hL] at h
  exact h

/-- Dictionary identity `d = 2 A_gp + ε` on the TauCeti base. -/
lemma d_eq_two_Agp_add_eps (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) :
    d S hS = 2 * Agp S hS + eps S := by
  rw [d_toNS, Agp_toNS, eps_toNS]
  exact (TauCetiPath.toNS S hS hp).d_eq_two_Agp_add_eps

lemma type_sub_one_le_d (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤) :
    type S hS - 1 ≤ d S hS := by
  rw [type_toNS, d_toNS]
  exact (TauCetiPath.toNS S hS hp).type_sub_one_le_d

/-- Source Lemma 2 (`rec:lemma2`): an AP-semigroup contains `m + 1`. -/
lemma almostPositioned_mult_add_one_mem (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (h : IsAlmostPositioned S hS) : TauCetiPath.mult S + 1 ∈ S := by
  have hT : (TauCetiPath.toNS S hS hp).IsAlmostPositioned :=
    (isAlmostPositioned_toNS_iff S hS hp).2 h
  have := (TauCetiPath.toNS S hS hp).almostPositioned_mult_add_one_mem hT
  exact this

/-- Lemma `lem:left-equals-m` on the TauCeti base. -/
theorem left_equals_m (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq2 : 2 ≤ TauCetiPath.q S) (hL : ell S = TauCetiPath.q S) :
    (TauCetiPath.primitives S).card = TauCetiPath.mult S := by
  have hp : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S hq2
  let T := TauCetiPath.toNS S hS hp
  have hqT : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS hp
  have hLT : T.ell = T.q := by
    rw [← ell_toNS S hS hp, hL, hqT]
  have h := T.left_equals_m (by omega) hLT
  have hprim := primitives_card_toNS S hS hp
  -- hprim : (TauCetiPath.primitives S).card = T.embeddingDim
  rw [hprim, h]
  rfl

/-! ## Helpers: faithful `k`-positioned transfer -/

lemma isKPositioned_toNS_iff_of_frob_le (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) {k : ℕ} (hk : frobNat S ≤ k) :
    (TauCetiPath.toNS S hS hp).IsKPositioned k ↔ IsKPositioned S k :=
  isKPositioned_toNS_iff S hS hp (fun x hx => le_trans (le_frobNat S hS hx) hk)

lemma mem_secondTypeGaps_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (x : ℕ) :
    x ∈ secondTypeGaps S hS ↔ x ∈ (TauCetiPath.toNS S hS hp).secondTypeGaps := by
  rw [secondTypeGaps_toNS]

lemma mem_Ap_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (s x : ℕ) :
    x ∈ Ap S hS s ↔ x ∈ (TauCetiPath.toNS S hS hp).Ap s := by
  rw [Ap_toNS]

/-! ## Section 3: shift criterion and positioned theorem -/

/-- Paper `lem:shift-criterion` on the TauCeti base. -/
theorem shift_criterion (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤)
    {s : ℕ} (hs : s ∈ S) (hspos : s ≠ 0)
    (hpos : IsKPositioned S (frobNat S + s)) (x : ℕ) :
    x ∈ secondTypeGaps S hS ↔
      x + s ∈ Ap S hS s ∧ frobNat S - x + s ∈ Ap S hS s := by
  let T := TauCetiPath.toNS S hS hp
  have hkT : T.IsKPositioned (T.frob + s) := by
    rw [frob_toNS S hS hp]
    exact (isKPositioned_toNS_iff_of_frob_le S hS hp (Nat.le_add_right _ _)).2 hpos
  have hc := NS.shift_criterion T hs hspos hkT x
  rw [frob_toNS S hS hp] at hc
  rw [secondTypeGaps_toNS S hS hp, Ap_toNS S hS hp]
  exact hc

/-- General-shift defect bound of Remark `rem:shift-family` on the TauCeti base. -/
theorem shift_d_le_two_ell (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) {s : ℕ} (hs : s ∈ S) (hspos : s ≠ 0)
    (hpos : IsKPositioned S (frobNat S + s)) (hF : 2 * s ≤ frobNat S) :
    d S hS ≤ 2 * ell S := by
  let T := TauCetiPath.toNS S hS hp
  have hkT : T.IsKPositioned (T.frob + s) := by
    rw [frob_toNS S hS hp]
    exact (isKPositioned_toNS_iff_of_frob_le S hS hp (Nat.le_add_right _ _)).2 hpos
  have hFT : 2 * s ≤ T.frob := by
    rw [frob_toNS S hS hp]
    exact hF
  have h := NS.shift_d_le_two_ell T hs hspos hkT hFT
  rw [d_toNS S hS hp, ell_toNS S hS hp]
  exact h

/-- Defect bound of `thm:positioned-wilf`(i) on the TauCeti base. -/
theorem positioned_d_le_two_ell (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (hpos : IsPositioned S hS)
    (hF : 2 * TauCetiPath.mult S ≤ frobNat S) : d S hS ≤ 2 * ell S := by
  let T := TauCetiPath.toNS S hS hp
  have hposT : T.IsPositioned := (isPositioned_toNS_iff S hS hp).2 hpos
  have hFT : 2 * T.mult ≤ T.frob := by
    rw [frob_toNS S hS hp]
    exact hF
  have h := NS.positioned_d_le_two_ell T hposT hFT
  rw [d_toNS S hS hp, ell_toNS S hS hp]
  exact h

/-- Quoted `rec:lemma38(2)` on the TauCeti base. -/
def Lemma38e23 (S : AddSubmonoid ℕ) : Prop :=
  (TauCetiPath.primitives S).card ≤ 3 → 0 ≤ TauCetiPath.W S

lemma lemma38e23_toNS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤)
    (h38 : Lemma38e23 S) : (TauCetiPath.toNS S hS hp).Lemma38e23 := by
  intro he
  have hcard : (TauCetiPath.primitives S).card ≤ 3 := by
    rw [primitives_card_toNS S hS hp]
    exact he
  have hW := h38 hcard
  rw [← W_toNS S hS hp] at hW
  exact hW

/-- `rec:lemma38(1)` on the TauCeti base: elementary semigroups satisfy Wilf. -/
theorem lemma38_elementary (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (hF : frobNat S < 2 * TauCetiPath.mult S) :
    0 ≤ TauCetiPath.W S := by
  let T := TauCetiPath.toNS S hS hp
  have hFT : T.frob < 2 * T.mult := by
    rw [frob_toNS S hS hp]
    exact hF
  have h := NS.lemma38_elementary T hFT
  rwa [W_toNS S hS hp] at h

/-- `thm:positioned-wilf`(i) on the TauCeti base. -/
theorem positioned_wilf_i (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (hpos : IsPositioned S hS) (h38 : Lemma38e23 S)
    (hF : 2 * TauCetiPath.mult S ≤ frobNat S) :
    d S hS ≤ 2 * ell S ∧ 0 ≤ TauCetiPath.W S := by
  let T := TauCetiPath.toNS S hS hp
  have hposT : T.IsPositioned := (isPositioned_toNS_iff S hS hp).2 hpos
  have hFT : 2 * T.mult ≤ T.frob := by
    rw [frob_toNS S hS hp]
    exact hF
  have h := NS.positioned_wilf_i T hposT (lemma38e23_toNS S hS hp h38) hFT
  rw [d_toNS S hS hp, ell_toNS S hS hp, ← W_toNS S hS hp]
  exact h

/-- `thm:positioned-wilf`(ii) on the TauCeti base. -/
theorem positioned_wilf_ii (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (hpos : IsPositioned S hS) (h38 : Lemma38e23 S) :
    0 ≤ TauCetiPath.W S := by
  let T := TauCetiPath.toNS S hS hp
  have hposT : T.IsPositioned := (isPositioned_toNS_iff S hS hp).2 hpos
  have h := NS.positioned_wilf_ii T hposT (lemma38e23_toNS S hS hp h38)
  rwa [W_toNS S hS hp] at h

/-- `thm:positioned-wilf` on the TauCeti base. -/
theorem positioned_wilf (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (hpos : IsPositioned S hS) (h38 : Lemma38e23 S) :
    (2 * TauCetiPath.mult S ≤ frobNat S → d S hS ≤ 2 * ell S ∧ 0 ≤ TauCetiPath.W S) ∧
      0 ≤ TauCetiPath.W S :=
  ⟨fun hF => positioned_wilf_i S hS hp hpos h38 hF,
    positioned_wilf_ii S hS hp hpos h38⟩

/-- `cor:positioned-bound` on the TauCeti base. -/
theorem positioned_bound (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (hpos : IsPositioned S hS) (h38 : Lemma38e23 S)
    (hF : 2 * TauCetiPath.mult S ≤ frobNat S) :
    d S hS ≤ 2 * ell S ∧ 0 ≤ TauCetiPath.W S :=
  positioned_wilf_i S hS hp hpos h38 hF

/-! ## Section 4: almost-positioned criterion -/

/-- `prop:ap-criterion`(i) on the TauCeti base. -/
theorem prop_ap_criterion_i (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (hm1 : TauCetiPath.mult S + 1 ∈ S) (x : ℕ)
    (hx : ({x + (TauCetiPath.mult S + 1),
        frobNat S - x + (TauCetiPath.mult S + 1)} : Finset ℕ) ⊆
      Ap S hS (TauCetiPath.mult S + 1)) :
    x ∈ secondTypeGaps S hS := by
  let T := TauCetiPath.toNS S hS hp
  have hm1T : T.mult + 1 ∈ T := hm1
  have hxT : ({x + (T.mult + 1), T.frob - x + (T.mult + 1)} : Finset ℕ) ⊆
      T.Ap (T.mult + 1) := by
    intro y hy
    rw [frob_toNS S hS hp] at hy
    exact (mem_Ap_toNS S hS hp (T.mult + 1) y).mp (hx hy)
  have hres := Paper29Ap.prop_ap_criterion_i T hm1T x hxT
  exact (mem_secondTypeGaps_toNS S hS hp x).mpr hres

/-- `prop:ap-criterion`(ii) on the TauCeti base. -/
theorem prop_ap_criterion_ii (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (hm1 : TauCetiPath.mult S + 1 ∈ S) :
    (∀ x : ℕ, x ∈ secondTypeGaps S hS →
      ({x + (TauCetiPath.mult S + 1),
        frobNat S - x + (TauCetiPath.mult S + 1)} : Finset ℕ) ⊆
        Ap S hS (TauCetiPath.mult S + 1)) ↔ IsAlmostPositioned S hS := by
  let T := TauCetiPath.toNS S hS hp
  have hm1T : T.mult + 1 ∈ T := hm1
  have hb := Paper29Ap.prop_ap_criterion_ii T hm1T
  constructor
  · intro h
    have hT : ∀ x : ℕ, x ∈ T.secondTypeGaps →
        ({x + (T.mult + 1), T.frob - x + (T.mult + 1)} : Finset ℕ) ⊆
          T.Ap (T.mult + 1) := by
      intro x hx
      have hxS : x ∈ secondTypeGaps S hS :=
        (mem_secondTypeGaps_toNS S hS hp x).mpr hx
      have hset := h x hxS
      intro y hy
      rw [frob_toNS S hS hp] at hy
      exact (mem_Ap_toNS S hS hp (T.mult + 1) y).mp (hset hy)
    have hTpos : T.IsAlmostPositioned := hb.1 hT
    exact (isAlmostPositioned_toNS_iff S hS hp).1 hTpos
  · intro hpos
    have hTpos : T.IsAlmostPositioned := (isAlmostPositioned_toNS_iff S hS hp).2 hpos
    have hT := hb.2 hTpos
    intro x hx
    have hxT : x ∈ T.secondTypeGaps :=
      (mem_secondTypeGaps_toNS S hS hp x).mp hx
    have hset := hT x hxT
    intro y hy
    have hyT : y ∈ T.Ap (T.mult + 1) := by
      rw [← frob_toNS S hS hp] at hy
      exact hset hy
    exact (mem_Ap_toNS S hS hp (T.mult + 1) y).mpr hyT

/-- The map `f(x) = min{x + m + 1, F - x + m + 1}` on the TauCeti base. -/
noncomputable def apMap (S : AddSubmonoid ℕ) (x : ℕ) : ℕ :=
  min (x + (TauCetiPath.mult S + 1)) (frobNat S - x + (TauCetiPath.mult S + 1))

/-- `prop:ap-criterion`(iii) on the TauCeti base. -/
theorem prop_ap_criterion_iii (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (hm1 : TauCetiPath.mult S + 1 ∈ S)
    (hap : IsAlmostPositioned S hS) (hF : 2 * TauCetiPath.mult S < frobNat S) :
    (∀ x ∈ secondTypeGaps S hS, apMap S x ∈ TauCetiPath.L S) ∧
    (∀ y : ℕ, ((secondTypeGaps S hS).filter (fun x => apMap S x = y)).card ≤ 2) ∧
    d S hS ≤ 2 * ell S := by
  let T := TauCetiPath.toNS S hS hp
  have hm1T : T.mult + 1 ∈ T := hm1
  have hapT : T.IsAlmostPositioned := (isAlmostPositioned_toNS_iff S hS hp).2 hap
  have hFT : 2 * T.mult < T.frob := by
    rw [frob_toNS S hS hp]
    exact hF
  have h := Paper29Ap.prop_ap_criterion_iii T hm1T hapT hFT
  have hmap : ∀ x : ℕ, apMap S x = Paper29Ap.apMap T x := by
    intro x
    unfold apMap Paper29Ap.apMap
    rw [frob_toNS S hS hp]
    rfl
  have hL : T.L = TauCetiPath.L S := L_toNS S hS hp
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hxT : x ∈ T.secondTypeGaps := (mem_secondTypeGaps_toNS S hS hp x).mp hx
    have hmem := h.1 x hxT
    rw [← hmap] at hmem
    rwa [hL] at hmem
  · intro y
    have hfilt : (secondTypeGaps S hS).filter (fun x => apMap S x = y) =
        (T.secondTypeGaps).filter (fun x => Paper29Ap.apMap T x = y) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hxy⟩
        exact ⟨(mem_secondTypeGaps_toNS S hS hp x).mp hx, by rwa [← hmap]⟩
      · rintro ⟨hx, hxy⟩
        exact ⟨(mem_secondTypeGaps_toNS S hS hp x).mpr hx, by rwa [hmap]⟩
    rw [hfilt]
    exact h.2.1 y
  · have hd : T.d = d S hS := (d_toNS S hS hp).symm
    have hell : T.L.card = ell S := (ell_toNS S hS hp).symm
    rw [← hd, ← hell]
    exact h.2.2

/-! ## Section 4: `d ≤ 2ℓ` equivalence, Wilf and minimal failure -/

/-- `prop:d2ell-wilf`(i) on the TauCeti base. -/
theorem prop_d2ell_wilf_i (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) :
    d S hS ≤ 2 * ell S ↔
      4 * S.numericalGenus ≤ 3 * TauCetiPath.conductor S := by
  let T := TauCetiPath.toNS S hS hp
  have h := Paper29Ap.prop_d2ell_wilf_i T
  rw [d_toNS S hS hp, ell_toNS S hS hp,
    numericalGenus_eq_genus_toNS S hS hp, ← conductor_toNS S hS hp]
  exact h

/-- `prop:d2ell-wilf`(ii) on the TauCeti base, with the per-semigroup Svoray
bound as an explicit hypothesis. -/
theorem prop_d2ell_wilf_ii (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (hsv : (TauCetiPath.Pleft S).card ≤ 4 → 0 ≤ TauCetiPath.W S)
    (hd : d S hS ≤ 2 * ell S) : 0 ≤ TauCetiPath.W S := by
  let T := TauCetiPath.toNS S hS hp
  have hsvT : T.Pleft.card ≤ 4 → 0 ≤ T.W := by
    intro hP
    have hP' : (TauCetiPath.Pleft S).card ≤ 4 := by
      rwa [TauCetiPath.Pleft_toNS S hS hp] at hP
    have hW := hsv hP'
    rw [← W_toNS S hS hp] at hW
    exact hW
  have hdT : T.d ≤ 2 * T.L.card := by
    have hLcard : T.L.card = ell S := (ell_toNS S hS hp).symm
    rw [← d_toNS S hS hp, hLcard]
    exact hd
  have h := Paper29Ap.prop_d2ell_wilf_ii_of_bound T hsvT hdT
  rwa [W_toNS S hS hp] at h


/-! ## Section 5: affine bounds for the defect -/

/-- `prop:affine-threshold` on the TauCeti base. -/
theorem affine_threshold (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤)
    (he5 : 5 ≤ (TauCetiPath.primitives S).card)
    (hem : (TauCetiPath.primitives S).card < TauCetiPath.mult S)
    (c0 c1 : ℤ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hbd : (d S hS : ℤ) ≤ c0 * (ell S : ℤ) + c1) :
    3 ≤ ell S ∧
      (((TauCetiPath.primitives S).card : ℤ) - 2 - c0) * (ell S : ℤ) - c1 ≤
        TauCetiPath.W S := by
  let T := TauCetiPath.toNS S hS hp
  have hcard : (TauCetiPath.primitives S).card = T.embeddingDim :=
    primitives_card_toNS S hS hp
  have hd_eq : T.d = d S hS := (d_toNS S hS hp).symm
  have hell_eq : T.ell = ell S := (ell_toNS S hS hp).symm
  have he5T : 5 ≤ T.embeddingDim := by rw [← hcard]; exact he5
  have hemT : T.embeddingDim < T.mult := by rw [← hcard]; exact hem
  have hbdT : (T.d : ℤ) ≤ c0 * (T.ell : ℤ) + c1 := by
    rw [hd_eq, hell_eq]; exact hbd
  have h := NS.affine_threshold T he5T hemT c0 c1 hc0 hc1 hbdT
  obtain ⟨h3, hW⟩ := h
  refine ⟨?_, ?_⟩
  · rwa [hell_eq] at h3
  · rw [← hcard, hell_eq, W_toNS S hS hp] at hW
    exact hW

/-- `cor:affine-windows`(i) on the TauCeti base. -/
theorem affine_windows_i (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤)
    (he5 : 5 ≤ (TauCetiPath.primitives S).card)
    (hem : (TauCetiPath.primitives S).card < TauCetiPath.mult S)
    (hbd : (d S hS : ℤ) ≤ 3 * (ell S : ℤ)) : 0 ≤ TauCetiPath.W S := by
  let T := TauCetiPath.toNS S hS hp
  have hcard : (TauCetiPath.primitives S).card = T.embeddingDim :=
    primitives_card_toNS S hS hp
  have hd_eq : T.d = d S hS := (d_toNS S hS hp).symm
  have hell_eq : T.ell = ell S := (ell_toNS S hS hp).symm
  have he5T : 5 ≤ T.embeddingDim := by rw [← hcard]; exact he5
  have hemT : T.embeddingDim < T.mult := by rw [← hcard]; exact hem
  have hbdT : (T.d : ℤ) ≤ 3 * (T.ell : ℤ) := by rw [hd_eq, hell_eq]; exact hbd
  have h := NS.affine_windows_i T he5T hemT hbdT
  rwa [W_toNS S hS hp] at h

/-- `cor:affine-windows`(ii) on the TauCeti base. -/
theorem affine_windows_ii (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤)
    (he5 : 5 ≤ (TauCetiPath.primitives S).card)
    (hem : (TauCetiPath.primitives S).card < TauCetiPath.mult S)
    (c0 c1 : ℤ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hc0le : c0 ≤ 2) (hc1le : c1 ≤ 3 * (3 - c0))
    (hbd : (d S hS : ℤ) ≤ c0 * (ell S : ℤ) + c1) : 0 ≤ TauCetiPath.W S := by
  let T := TauCetiPath.toNS S hS hp
  have hcard : (TauCetiPath.primitives S).card = T.embeddingDim :=
    primitives_card_toNS S hS hp
  have hd_eq : T.d = d S hS := (d_toNS S hS hp).symm
  have hell_eq : T.ell = ell S := (ell_toNS S hS hp).symm
  have he5T : 5 ≤ T.embeddingDim := by rw [← hcard]; exact he5
  have hemT : T.embeddingDim < T.mult := by rw [← hcard]; exact hem
  have hbdT : (T.d : ℤ) ≤ c0 * (T.ell : ℤ) + c1 := by rw [hd_eq, hell_eq]; exact hbd
  have h := NS.affine_windows_ii T he5T hemT c0 c1 hc0 hc1 hc0le hc1le hbdT
  rwa [W_toNS S hS hp] at h

/-- `cor:affine-windows`(iii), analytic reduction on the TauCeti base. -/
theorem affine_windows_iii_reduce (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (he5 : 5 ≤ (TauCetiPath.primitives S).card)
    (hem : (TauCetiPath.primitives S).card < TauCetiPath.mult S)
    (hbd : (d S hS : ℤ) ≤ 2 * (ell S : ℤ) + 4) (hWneg : TauCetiPath.W S < 0) :
    (TauCetiPath.primitives S).card = 5 ∧ ell S = 3 ∧ d S hS = 10 ∧
      TauCetiPath.q S = 2 ∧ S.numericalGenus = 13 ∧
        TauCetiPath.conductor S = 16 := by
  let T := TauCetiPath.toNS S hS hp
  have hcard : (TauCetiPath.primitives S).card = T.embeddingDim :=
    primitives_card_toNS S hS hp
  have hd_eq : T.d = d S hS := (d_toNS S hS hp).symm
  have hell_eq : T.ell = ell S := (ell_toNS S hS hp).symm
  have he5T : 5 ≤ T.embeddingDim := by rw [← hcard]; exact he5
  have hemT : T.embeddingDim < T.mult := by rw [← hcard]; exact hem
  have hbdT : (T.d : ℤ) ≤ 2 * (T.ell : ℤ) + 4 := by rw [hd_eq, hell_eq]; exact hbd
  have hnegT : T.W < 0 := by rw [W_toNS S hS hp]; exact hWneg
  have h := NS.affine_windows_iii_reduce T he5T hemT hbdT hnegT
  obtain ⟨he, hell, hd, hq, hg, hc⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← hcard] at he
  · rwa [hell_eq] at hell
  · rwa [hd_eq] at hd
  · rwa [TauCetiPath.q_toNS S hS hp] at hq
  · rwa [← numericalGenus_eq_genus_toNS S hS hp] at hg
  · rwa [conductor_toNS S hS hp] at hc

/-- Exact genus-13 tuple exclusion on the TauCeti base. -/
def Genus13TupleExcluded : Prop :=
  ¬ ∃ (S : AddSubmonoid ℕ) (_hS : S.IsNumericalSemigroup), S ≠ ⊤ ∧
      (TauCetiPath.primitives S).card = 5 ∧ ell S = 3 ∧ d S _hS = 10 ∧
        TauCetiPath.q S = 2 ∧ S.numericalGenus = 13 ∧
          TauCetiPath.conductor S = 16

lemma genus13TupleExcluded_of_NS (hno : NS.Genus13TupleExcluded) :
    Genus13TupleExcluded := by
  rintro ⟨S, hS, hp, he, hell, hd, hq, hg, hc⟩
  let T := TauCetiPath.toNS S hS hp
  apply hno
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← primitives_card_toNS S hS hp]; exact he
  · rw [← ell_toNS S hS hp]; exact hell
  · rw [← d_toNS S hS hp]; exact hd
  · rw [TauCetiPath.q_toNS S hS hp]; exact hq
  · rw [← numericalGenus_eq_genus_toNS S hS hp]; exact hg
  · rw [conductor_toNS S hS hp]; exact hc

/-- `cor:affine-windows`(iii) on the TauCeti base, conditional on the genus-13
tuple exclusion. -/
theorem affine_windows_iii (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (he5 : 5 ≤ (TauCetiPath.primitives S).card)
    (hem : (TauCetiPath.primitives S).card < TauCetiPath.mult S)
    (hbd : (d S hS : ℤ) ≤ 2 * (ell S : ℤ) + 4)
    (hno : Genus13TupleExcluded) : 0 ≤ TauCetiPath.W S := by
  by_contra hneg
  have hneg' : TauCetiPath.W S < 0 := lt_of_not_ge hneg
  obtain ⟨he, hell, hd, hq, hg, hc⟩ :=
    affine_windows_iii_reduce S hS hp he5 hem hbd hneg'
  exact hno ⟨S, hS, hp, he, hell, hd, hq, hg, hc⟩

theorem affine_windows_iii_of_NS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (he5 : 5 ≤ (TauCetiPath.primitives S).card)
    (hem : (TauCetiPath.primitives S).card < TauCetiPath.mult S)
    (hbd : (d S hS : ℤ) ≤ 2 * (ell S : ℤ) + 4)
    (hno : NS.Genus13TupleExcluded) : 0 ≤ TauCetiPath.W S :=
  affine_windows_iii S hS hp he5 hem hbd (genus13TupleExcluded_of_NS hno)

/-- `cor:affine-windows`(iv), analytic reduction on the TauCeti base. -/
theorem affine_windows_iv_reduce (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (he5 : 5 ≤ (TauCetiPath.primitives S).card)
    (hem : (TauCetiPath.primitives S).card < TauCetiPath.mult S)
    (hbd : (d S hS : ℤ) ≤ 2 * (ell S : ℤ) + 5) (hWneg : TauCetiPath.W S < 0) :
    (TauCetiPath.primitives S).card = 5 ∧
      ((S.numericalGenus = 13 ∧ TauCetiPath.conductor S = 16) ∨
       (S.numericalGenus = 14 ∧ TauCetiPath.conductor S = 17) ∨
       (S.numericalGenus = 17 ∧ TauCetiPath.conductor S = 21)) := by
  let T := TauCetiPath.toNS S hS hp
  have hcard : (TauCetiPath.primitives S).card = T.embeddingDim :=
    primitives_card_toNS S hS hp
  have hd_eq : T.d = d S hS := (d_toNS S hS hp).symm
  have hell_eq : T.ell = ell S := (ell_toNS S hS hp).symm
  have he5T : 5 ≤ T.embeddingDim := by rw [← hcard]; exact he5
  have hemT : T.embeddingDim < T.mult := by rw [← hcard]; exact hem
  have hbdT : (T.d : ℤ) ≤ 2 * (T.ell : ℤ) + 5 := by rw [hd_eq, hell_eq]; exact hbd
  have hnegT : T.W < 0 := by rw [W_toNS S hS hp]; exact hWneg
  have h := NS.affine_windows_iv_reduce T he5T hemT hbdT hnegT
  obtain ⟨he, hpairs⟩ := h
  refine ⟨?_, ?_⟩
  · rwa [← hcard] at he
  · have hgen := numericalGenus_eq_genus_toNS S hS hp
    have hcond := conductor_toNS S hS hp
    rcases hpairs with ⟨hg, hc⟩ | ⟨hg, hc⟩ | ⟨hg, hc⟩
    · left
      rw [hgen, ← hcond]; exact ⟨hg, hc⟩
    · right; left
      rw [hgen, ← hcond]; exact ⟨hg, hc⟩
    · right; right
      rw [hgen, ← hcond]; exact ⟨hg, hc⟩

/-- Exact genus ≤ 17 pair exclusion on the TauCeti base. -/
def Genus17PairsExcluded : Prop :=
  ¬ ∃ (S : AddSubmonoid ℕ) (_hS : S.IsNumericalSemigroup), S ≠ ⊤ ∧
      TauCetiPath.W S < 0 ∧
        ((S.numericalGenus = 13 ∧ TauCetiPath.conductor S = 16) ∨
         (S.numericalGenus = 14 ∧ TauCetiPath.conductor S = 17) ∨
         (S.numericalGenus = 17 ∧ TauCetiPath.conductor S = 21))

lemma genus17PairsExcluded_of_NS (hno : NS.Genus17PairsExcluded) :
    Genus17PairsExcluded := by
  rintro ⟨S, hS, hp, hW, hpairs⟩
  let T := TauCetiPath.toNS S hS hp
  apply hno
  refine ⟨T, ?_, ?_⟩
  · rw [W_toNS S hS hp]; exact hW
  · have hgen := numericalGenus_eq_genus_toNS S hS hp
    have hcond := conductor_toNS S hS hp
    rcases hpairs with ⟨hg, hc⟩ | ⟨hg, hc⟩ | ⟨hg, hc⟩
    · left; rw [← hgen, hcond]; exact ⟨hg, hc⟩
    · right; left; rw [← hgen, hcond]; exact ⟨hg, hc⟩
    · right; right; rw [← hgen, hcond]; exact ⟨hg, hc⟩

/-- `cor:affine-windows`(iv) on the TauCeti base, conditional on the genus ≤ 17
pair exclusion. -/
theorem affine_windows_iv (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (he5 : 5 ≤ (TauCetiPath.primitives S).card)
    (hem : (TauCetiPath.primitives S).card < TauCetiPath.mult S)
    (hbd : (d S hS : ℤ) ≤ 2 * (ell S : ℤ) + 5)
    (hno : Genus17PairsExcluded) : 0 ≤ TauCetiPath.W S := by
  by_contra hneg
  have hneg' : TauCetiPath.W S < 0 := lt_of_not_ge hneg
  obtain ⟨_, hpairs⟩ := affine_windows_iv_reduce S hS hp he5 hem hbd hneg'
  exact hno ⟨S, hS, hp, hneg', hpairs⟩

theorem affine_windows_iv_of_NS (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (he5 : 5 ≤ (TauCetiPath.primitives S).card)
    (hem : (TauCetiPath.primitives S).card < TauCetiPath.mult S)
    (hbd : (d S hS : ℤ) ≤ 2 * (ell S : ℤ) + 5)
    (hno : NS.Genus17PairsExcluded) : 0 ≤ TauCetiPath.W S :=
  affine_windows_iv S hS hp he5 hem hbd (genus17PairsExcluded_of_NS hno)

/-- The `c₁ = 6` reduction of `cor:affine-windows`(iv) on the TauCeti base. -/
theorem affine_windows_c1eq6_reduce (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (he5 : 5 ≤ (TauCetiPath.primitives S).card)
    (hem : (TauCetiPath.primitives S).card < TauCetiPath.mult S)
    (hbd : (d S hS : ℤ) ≤ 2 * (ell S : ℤ) + 6) (hWneg : TauCetiPath.W S < 0) :
    (TauCetiPath.primitives S).card = 5 ∧ ell S ≤ 5 ∧
      (ell S = 5 → d S hS = 16 ∧ TauCetiPath.conductor S = 26 ∧
        S.numericalGenus = 21) := by
  let T := TauCetiPath.toNS S hS hp
  have hcard : (TauCetiPath.primitives S).card = T.embeddingDim :=
    primitives_card_toNS S hS hp
  have hd_eq : T.d = d S hS := (d_toNS S hS hp).symm
  have hell_eq : T.ell = ell S := (ell_toNS S hS hp).symm
  have he5T : 5 ≤ T.embeddingDim := by rw [← hcard]; exact he5
  have hemT : T.embeddingDim < T.mult := by rw [← hcard]; exact hem
  have hbdT : (T.d : ℤ) ≤ 2 * (T.ell : ℤ) + 6 := by rw [hd_eq, hell_eq]; exact hbd
  have hnegT : T.W < 0 := by rw [W_toNS S hS hp]; exact hWneg
  have h := NS.affine_windows_c1eq6_reduce T he5T hemT hbdT hnegT
  obtain ⟨he, hell, hrest⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rwa [← hcard] at he
  · rwa [hell_eq] at hell
  · intro hell5
    have hellT : T.ell = 5 := by rw [hell_eq]; exact hell5
    obtain ⟨hd, hc, hg⟩ := hrest hellT
    refine ⟨?_, ?_, ?_⟩
    · rwa [hd_eq] at hd
    · rwa [conductor_toNS S hS hp] at hc
    · rwa [← numericalGenus_eq_genus_toNS S hS hp] at hg


/-! ## Section 5: family `S_{e,k}` and `thm:no-affine-bound` -/

lemma frobNat_toAddSubmonoid (T : NS) : frobNat T.toAddSubmonoid = T.frob := by
  have h := NS.frob_toAddSubmonoid T
  change (TauCetiPath.frob T.toAddSubmonoid).toNat = T.frob
  rw [h]
  exact Int.toNat_natCast T.frob

lemma ell_toAddSubmonoid (T : NS) : ell T.toAddSubmonoid = T.ell := by
  unfold ell NS.ell
  rw [NS.L_toAddSubmonoid T]

lemma secondTypeGaps_toAddSubmonoid (T : NS) :
    secondTypeGaps T.toAddSubmonoid T.isNumericalSemigroup_toAddSubmonoid =
      T.secondTypeGaps := by
  ext x
  rw [mem_secondTypeGaps, NS.mem_secondTypeGaps, frobNat_toAddSubmonoid]
  rfl

lemma d_toAddSubmonoid (T : NS) :
    d T.toAddSubmonoid T.isNumericalSemigroup_toAddSubmonoid = T.d := by
  unfold d NS.d
  rw [secondTypeGaps_toAddSubmonoid]

lemma conductor_toAddSubmonoidT (T : NS) :
    TauCetiPath.conductor T.toAddSubmonoid = T.conductor :=
  NS.conductor_toAddSubmonoid T

lemma mult_toAddSubmonoidT (T : NS) :
    TauCetiPath.mult T.toAddSubmonoid = T.mult := rfl

lemma q_toAddSubmonoidT (T : NS) :
    TauCetiPath.q T.toAddSubmonoid = T.q := NS.q_toAddSubmonoid T

lemma rho_toAddSubmonoidT (T : NS) :
    TauCetiPath.rho T.toAddSubmonoid = T.rho := NS.rho_toAddSubmonoid T

lemma W_toAddSubmonoidT (T : NS) :
    TauCetiPath.W T.toAddSubmonoid = T.W := NS.W_toAddSubmonoid T

lemma primitives_card_toAddSubmonoid (T : NS) :
    (TauCetiPath.primitives T.toAddSubmonoid).card = T.embeddingDim := by
  have h := NS.primitives_toAddSubmonoid T
  rw [h]
  rfl

lemma Pleft_toAddSubmonoidT (T : NS) :
    TauCetiPath.Pleft T.toAddSubmonoid = T.Pleft :=
  NS.Pleft_toAddSubmonoid T

/-- The TauCeti-base version of `S_{e,k}`. -/
noncomputable def familyTauCeti (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    AddSubmonoid ℕ :=
  (NS.familyNS e k he hk).toAddSubmonoid

lemma familyTauCeti_isNS (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (familyTauCeti e k he hk).IsNumericalSemigroup :=
  (NS.familyNS e k he hk).isNumericalSemigroup_toAddSubmonoid

/-- The TauCeti-base ordinary semigroup `O_m`. -/
noncomputable def ordinaryTauCeti (m : ℕ) (hm : 2 ≤ m) : AddSubmonoid ℕ :=
  (NS.ordinaryNS m hm).toAddSubmonoid

lemma ordinaryTauCeti_isNS (m : ℕ) (hm : 2 ≤ m) :
    (ordinaryTauCeti m hm).IsNumericalSemigroup :=
  (NS.ordinaryNS m hm).isNumericalSemigroup_toAddSubmonoid

lemma familyTauCeti_mult (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    TauCetiPath.mult (familyTauCeti e k he hk) = e := by
  unfold familyTauCeti
  rw [mult_toAddSubmonoidT]
  exact NS.familyNS_mult e k he hk

lemma familyTauCeti_frob (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    frobNat (familyTauCeti e k he hk) = k * e - 1 := by
  unfold familyTauCeti
  rw [frobNat_toAddSubmonoid]
  exact NS.familyNS_frob e k he hk

lemma familyTauCeti_conductor (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    TauCetiPath.conductor (familyTauCeti e k he hk) = k * e := by
  unfold familyTauCeti
  rw [conductor_toAddSubmonoidT]
  exact NS.familyNS_conductor e k he hk

lemma familyTauCeti_ell (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    ell (familyTauCeti e k he hk) = k := by
  unfold familyTauCeti
  rw [ell_toAddSubmonoid]
  exact NS.familyNS_ell e k he hk

lemma familyTauCeti_d (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    d (familyTauCeti e k he hk) (familyTauCeti_isNS e k he hk) = (e - 2) * k := by
  unfold familyTauCeti
  rw [d_toAddSubmonoid]
  exact NS.familyNS_d e k he hk

lemma familyTauCeti_W (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    TauCetiPath.W (familyTauCeti e k he hk) = 0 := by
  unfold familyTauCeti
  rw [W_toAddSubmonoidT]
  exact NS.familyNS_W e k he hk

lemma familyTauCeti_q (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    TauCetiPath.q (familyTauCeti e k he hk) = k := by
  unfold familyTauCeti
  rw [q_toAddSubmonoidT]
  exact NS.familyNS_q e k he hk

lemma familyTauCeti_rho (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    TauCetiPath.rho (familyTauCeti e k he hk) = 0 := by
  unfold familyTauCeti
  rw [rho_toAddSubmonoidT]
  exact NS.familyNS_rho e k he hk

lemma familyTauCeti_embeddingDim (e k : ℕ) (he : 2 ≤ e) (hk : 1 ≤ k) :
    (TauCetiPath.primitives (familyTauCeti e k he hk)).card = e := by
  unfold familyTauCeti
  rw [primitives_card_toAddSubmonoid]
  exact NS.familyNS_embeddingDim e k he hk

lemma familyTauCeti_Pleft_card (e k : ℕ) (he : 2 ≤ e) (hk : 2 ≤ k) :
    (TauCetiPath.Pleft (familyTauCeti e k he (by omega : 1 ≤ k))).card = 1 := by
  unfold familyTauCeti
  rw [Pleft_toAddSubmonoidT]
  exact NS.familyNS_Pleft_card_one e k he hk

lemma ordinaryTauCeti_mult (m : ℕ) (hm : 2 ≤ m) :
    TauCetiPath.mult (ordinaryTauCeti m hm) = m := by
  unfold ordinaryTauCeti
  rw [mult_toAddSubmonoidT]
  exact NS.ordinaryNS_mult m hm

lemma ordinaryTauCeti_conductor (m : ℕ) (hm : 2 ≤ m) :
    TauCetiPath.conductor (ordinaryTauCeti m hm) = m := by
  unfold ordinaryTauCeti
  rw [conductor_toAddSubmonoidT]
  exact NS.ordinaryNS_conductor m hm

lemma ordinaryTauCeti_ell (m : ℕ) (hm : 2 ≤ m) :
    ell (ordinaryTauCeti m hm) = 1 := by
  unfold ordinaryTauCeti
  rw [ell_toAddSubmonoid]
  exact NS.ordinaryNS_ell m hm

lemma ordinaryTauCeti_d (m : ℕ) (hm : 2 ≤ m) :
    d (ordinaryTauCeti m hm) (ordinaryTauCeti_isNS m hm) = m - 2 := by
  unfold ordinaryTauCeti
  rw [d_toAddSubmonoid]
  exact NS.ordinaryNS_d m hm

lemma ordinaryTauCeti_W (m : ℕ) (hm : 2 ≤ m) :
    TauCetiPath.W (ordinaryTauCeti m hm) = 0 := by
  unfold ordinaryTauCeti
  rw [W_toAddSubmonoidT]
  exact NS.ordinaryNS_W m hm

lemma ordinaryTauCeti_q (m : ℕ) (hm : 2 ≤ m) :
    TauCetiPath.q (ordinaryTauCeti m hm) = 1 := by
  unfold ordinaryTauCeti
  rw [q_toAddSubmonoidT]
  exact NS.ordinaryNS_q m hm

lemma ordinaryTauCeti_ne_top (m : ℕ) (hm : 2 ≤ m) :
    ordinaryTauCeti m hm ≠ ⊤ := by
  intro htop
  have hmem : (1 : ℕ) ∈ ordinaryTauCeti m hm := by
    rw [htop]; simp
  have hmem' : (1 : ℕ) ∈ NS.ordinaryNS m hm := hmem
  rw [NS.mem_ordinaryNS] at hmem'
  omega

/-- `thm:no-affine-bound` on the TauCeti base. -/
theorem no_affine_bound (c0 c1 : ℕ) :
    ∃ (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup),
      S ≠ ⊤ ∧ c0 * ell S + c1 < d S hS := by
  let m := c0 + c1 + 3
  have hm : 2 ≤ m := by omega
  let U := ordinaryTauCeti m hm
  have hU : U.IsNumericalSemigroup := ordinaryTauCeti_isNS m hm
  refine ⟨U, hU, ordinaryTauCeti_ne_top m hm, ?_⟩
  rw [ordinaryTauCeti_ell, ordinaryTauCeti_d]
  omega

/-- `thm:no-affine-bound` on the TauCeti base, integer-constant form. -/
theorem no_affine_bound_int (c0 c1 : ℤ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) :
    ∃ (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup),
      S ≠ ⊤ ∧ c0 * (ell S : ℤ) + c1 < (d S hS : ℤ) := by
  obtain ⟨S, hS, hp, h⟩ := no_affine_bound c0.toNat c1.toNat
  refine ⟨S, hS, hp, ?_⟩
  have h' : ((c0.toNat : ℤ) * (ell S : ℤ) + (c1.toNat : ℤ)) < (d S hS : ℤ) := by
    exact_mod_cast h
  rwa [Int.toNat_of_nonneg hc0, Int.toNat_of_nonneg hc1] at h'

/-- `prop:affine-families`(i) on the TauCeti base. -/
theorem prop_affine_families_part1 (e : ℕ) (he : 2 ≤ e) :
    (∀ k (hk : 1 ≤ k),
      d (familyTauCeti e k he hk) (familyTauCeti_isNS e k he hk) =
        (e - 2) * ell (familyTauCeti e k he hk))
    ∧ (∀ c0 : ℕ,
      (∀ k (hk : 1 ≤ k),
        d (familyTauCeti e k he hk) (familyTauCeti_isNS e k he hk) ≤
          c0 * ell (familyTauCeti e k he hk))
      → e - 2 ≤ c0)
    ∧ (∀ c0 : ℕ, c0 < e - 2 → ∃ k : ℕ, ∃ hk : 1 ≤ k,
      c0 * ell (familyTauCeti e k he hk) <
        d (familyTauCeti e k he hk) (familyTauCeti_isNS e k he hk)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [familyTauCeti_d, familyTauCeti_ell]
  · intro c0 hc
    have h := hc 1 (le_refl 1)
    rw [familyTauCeti_d, familyTauCeti_ell] at h
    simpa using h
  · intro c0 hc0
    refine ⟨1, le_refl 1, ?_⟩
    rw [familyTauCeti_d, familyTauCeti_ell]
    simpa using hc0

/-- `prop:affine-families`(ii), family half on the TauCeti base. -/
theorem prop_affine_families_part2_family (k : ℕ) (hk : 2 ≤ k) :
    (∀ e : ℕ, ∀ he : 2 ≤ e,
      TauCetiPath.q (familyTauCeti e k he (by omega : 1 ≤ k)) = k ∧
      ell (familyTauCeti e k he (by omega : 1 ≤ k)) = k ∧
      (TauCetiPath.Pleft (familyTauCeti e k he (by omega : 1 ≤ k))).card = 1 ∧
      d (familyTauCeti e k he (by omega : 1 ≤ k))
          (familyTauCeti_isNS e k he (by omega : 1 ≤ k)) = (e - 2) * k)
    ∧ (∀ B : ℕ, ∃ e : ℕ, ∃ he : 2 ≤ e,
      B < d (familyTauCeti e k he (by omega : 1 ≤ k))
        (familyTauCeti_isNS e k he (by omega : 1 ≤ k))) := by
  constructor
  · intro e he
    exact ⟨familyTauCeti_q e k he (by omega),
      familyTauCeti_ell e k he (by omega),
      familyTauCeti_Pleft_card e k he hk,
      familyTauCeti_d e k he (by omega)⟩
  · intro B
    obtain ⟨e, he, hB⟩ := NS.familyNS_d_unbounded k hk B
    refine ⟨e, he, ?_⟩
    have hd := familyTauCeti_d e k he (by omega : 1 ≤ k)
    have hns := NS.familyNS_d e k he (by omega : 1 ≤ k)
    rw [hd]
    rwa [hns] at hB

/-- `prop:affine-families`(ii), ordinary half on the TauCeti base. -/
theorem prop_affine_families_part2_ordinary :
    (∀ m : ℕ, ∀ hm : 2 ≤ m,
      ell (ordinaryTauCeti m hm) = 1 ∧
        d (ordinaryTauCeti m hm) (ordinaryTauCeti_isNS m hm) = m - 2)
    ∧ (∀ B : ℕ, ∃ m : ℕ, ∃ hm : 2 ≤ m,
      B < d (ordinaryTauCeti m hm) (ordinaryTauCeti_isNS m hm)) := by
  constructor
  · intro m hm
    exact ⟨ordinaryTauCeti_ell m hm, ordinaryTauCeti_d m hm⟩
  · intro B
    refine ⟨B + 3, by omega, ?_⟩
    rw [ordinaryTauCeti_d]
    omega

/-- `prop:affine-families` on the TauCeti base. -/
theorem prop_affine_families :
    (∀ e (he : 2 ≤ e),
      (∀ k (hk : 1 ≤ k),
        d (familyTauCeti e k he hk) (familyTauCeti_isNS e k he hk) =
          (e - 2) * ell (familyTauCeti e k he hk)) ∧
      (∀ c0 : ℕ,
        (∀ k (hk : 1 ≤ k),
          d (familyTauCeti e k he hk) (familyTauCeti_isNS e k he hk) ≤
            c0 * ell (familyTauCeti e k he hk))
        → e - 2 ≤ c0) ∧
      (∀ c0 : ℕ, c0 < e - 2 → ∃ k : ℕ, ∃ _hk : 1 ≤ k,
        c0 * ell (familyTauCeti e k he _hk) <
          d (familyTauCeti e k he _hk) (familyTauCeti_isNS e k he _hk))) ∧
    (∀ k (hk : 2 ≤ k),
      (∀ e : ℕ, ∀ he : 2 ≤ e,
        TauCetiPath.q (familyTauCeti e k he (by omega : 1 ≤ k)) = k ∧
        ell (familyTauCeti e k he (by omega : 1 ≤ k)) = k ∧
        (TauCetiPath.Pleft (familyTauCeti e k he (by omega : 1 ≤ k))).card = 1 ∧
        d (familyTauCeti e k he (by omega : 1 ≤ k))
            (familyTauCeti_isNS e k he (by omega : 1 ≤ k)) = (e - 2) * k) ∧
      (∀ B : ℕ, ∃ e : ℕ, ∃ he : 2 ≤ e,
        B < d (familyTauCeti e k he (by omega : 1 ≤ k))
          (familyTauCeti_isNS e k he (by omega : 1 ≤ k)))) ∧
    ((∀ m : ℕ, ∀ hm : 2 ≤ m,
        ell (ordinaryTauCeti m hm) = 1 ∧
          d (ordinaryTauCeti m hm) (ordinaryTauCeti_isNS m hm) = m - 2) ∧
      (∀ B : ℕ, ∃ m : ℕ, ∃ hm : 2 ≤ m,
        B < d (ordinaryTauCeti m hm) (ordinaryTauCeti_isNS m hm))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact prop_affine_families_part1 e he
  · intro k hk
    exact prop_affine_families_part2_family k hk
  · exact prop_affine_families_part2_ordinary


/-! ## Remaining transferred results: `rec:prop37`, minimal failure, unconditional windows -/

/-- `rec:prop37` (source Proposition 37) on the TauCeti base. -/
theorem rec_prop37 (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤)
    (hap : IsAlmostPositioned S hS) (x : ℕ) :
    x ∈ secondTypeGaps S hS ↔
      x + (TauCetiPath.mult S + 1) ∈ Ap S hS (TauCetiPath.mult S + 1) ∧
        frobNat S - x + (TauCetiPath.mult S + 1) ∈ Ap S hS (TauCetiPath.mult S + 1) := by
  have hm1 : TauCetiPath.mult S + 1 ∈ S :=
    almostPositioned_mult_add_one_mem S hS hp hap
  constructor
  · intro hx
    have hset := (prop_ap_criterion_ii S hS hp hm1).2 hap x hx
    exact ⟨hset (by simp), hset (by simp)⟩
  · rintro ⟨h1, h2⟩
    apply prop_ap_criterion_i S hS hp hm1 x
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact h1
    · exact h2

/-- `prop:d2ell-wilf`(iii), genus ≤ 3 half on the TauCeti base. -/
theorem d_le_two_ell_of_genus_le_three (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (hg : S.numericalGenus ≤ 3) : d S hS ≤ 2 * ell S := by
  let T := TauCetiPath.toNS S hS hp
  have hgT : T.genus ≤ 3 := by
    rw [← numericalGenus_eq_genus_toNS S hS hp]; exact hg
  have h := Paper29Ap.d_le_two_L_of_genus_le_three T hgT
  rw [d_toNS S hS hp, ell_toNS S hS hp]
  change T.d ≤ 2 * T.L.card
  exact h

lemma ordinaryTauCeti_embeddingDim (m : ℕ) (hm : 2 ≤ m) :
    (TauCetiPath.primitives (ordinaryTauCeti m hm)).card = m := by
  unfold ordinaryTauCeti
  rw [primitives_card_toAddSubmonoid]
  exact NS.ordinaryNS_embeddingDim m hm

/-- The TauCeti-base `O_5 = {0} ∪ [5,∞)`. -/
noncomputable def O5TauCeti : AddSubmonoid ℕ := ordinaryTauCeti 5 (by norm_num)

lemma O5TauCeti_invariants :
    O5TauCeti.IsNumericalSemigroup ∧ O5TauCeti ≠ ⊤ ∧
      O5TauCeti.numericalGenus = 4 ∧
      TauCetiPath.conductor O5TauCeti = 5 ∧
      TauCetiPath.mult O5TauCeti = 5 ∧
      (TauCetiPath.primitives O5TauCeti).card = 5 ∧
      ell O5TauCeti = 1 ∧
      d O5TauCeti (ordinaryTauCeti_isNS 5 (by norm_num)) = 3 ∧
      TauCetiPath.W O5TauCeti = 0 ∧
      ¬ d O5TauCeti (ordinaryTauCeti_isNS 5 (by norm_num)) ≤ 2 * ell O5TauCeti := by
  unfold O5TauCeti
  have hS : (ordinaryTauCeti 5 (by norm_num)).IsNumericalSemigroup :=
    ordinaryTauCeti_isNS 5 (by norm_num)
  have hp : ordinaryTauCeti 5 (by norm_num) ≠ ⊤ :=
    ordinaryTauCeti_ne_top 5 (by norm_num)
  have hell : ell (ordinaryTauCeti 5 (by norm_num)) = 1 :=
    ordinaryTauCeti_ell 5 (by norm_num)
  have hd : d (ordinaryTauCeti 5 (by norm_num))
      (ordinaryTauCeti_isNS 5 (by norm_num)) = 5 - 2 :=
    ordinaryTauCeti_d 5 (by norm_num)
  have hd3 : d (ordinaryTauCeti 5 (by norm_num))
      (ordinaryTauCeti_isNS 5 (by norm_num)) = 3 := by
    have := hd
    norm_num at this
    exact this
  have hg : (ordinaryTauCeti 5 (by norm_num)).numericalGenus = 4 := by
    have h := genus_eq_ell_add_d (ordinaryTauCeti 5 (by norm_num))
      (ordinaryTauCeti_isNS 5 (by norm_num)) hp
    rw [h, hell, hd3]
  refine ⟨ordinaryTauCeti_isNS 5 (by norm_num),
    ordinaryTauCeti_ne_top 5 (by norm_num), hg,
    ordinaryTauCeti_conductor 5 (by norm_num),
    ordinaryTauCeti_mult 5 (by norm_num),
    ordinaryTauCeti_embeddingDim 5 (by norm_num),
    hell, hd3, ordinaryTauCeti_W 5 (by norm_num), ?_⟩
  rw [hd3, hell]
  norm_num

/-- Unconditional `cor:affine-windows`(iii) on the TauCeti base. -/
theorem affine_windows_iii_unconditional (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (he5 : 5 ≤ (TauCetiPath.primitives S).card)
    (hem : (TauCetiPath.primitives S).card < TauCetiPath.mult S)
    (hbd : (d S hS : ℤ) ≤ 2 * (ell S : ℤ) + 4) : 0 ≤ TauCetiPath.W S :=
  affine_windows_iii S hS hp he5 hem hbd
    (genus13TupleExcluded_of_NS (fun h => Paper29Finite.genus13TupleExcluded_finite h))

/-- Unconditional `cor:affine-windows`(iv) on the TauCeti base. -/
theorem affine_windows_iv_unconditional (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hp : S ≠ ⊤) (he5 : 5 ≤ (TauCetiPath.primitives S).card)
    (hem : (TauCetiPath.primitives S).card < TauCetiPath.mult S)
    (hbd : (d S hS : ℤ) ≤ 2 * (ell S : ℤ) + 5) : 0 ≤ TauCetiPath.W S :=
  affine_windows_iv S hS hp he5 hem hbd
    (genus17PairsExcluded_of_NS (fun h => Paper29Finite.genus17PairsExcluded_finite h))


/-- For `k ≥ F` the project `NS` truncated-subtraction `IsKPositioned k` agrees
with the faithful integer-subtraction definition `x ≤ k ∧ k - x ∈ S`.  All
shifts used in Paper 29 (`F+m`, `F+m+1`, `F+s` with `s ∈ S \\ {0}`) satisfy
this hypothesis. -/
lemma isKPositioned_guard_iff_ns (S : NS) {k : ℕ} (hk : S.frob ≤ k) :
    S.IsKPositioned k ↔ ∀ x : ℕ, x ∉ S → x ≤ k ∧ k - x ∈ S := by
  constructor
  · intro h x hx
    exact ⟨le_trans (S.le_frob hx) hk, h x hx⟩
  · intro h x hx
    exact (h x hx).2

/-- `Ap(S,s)` has exactly `s` elements for `s ∈ S \\ {0}` on the TauCeti base. -/
theorem Ap_card (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (hp : S ≠ ⊤)
    {s : ℕ} (hs : s ∈ S) (hspos : 0 < s) : (Ap S hS s).card = s := by
  let T := TauCetiPath.toNS S hS hp
  have h : (T.Ap s).card = s := T.Ap_card (s := s) hs hspos
  rw [Ap_toNS S hS hp]
  exact h

end Paper29TauCeti
end NumericalSemigroup
