import Mathlib

/-!
# Paper 16 (`wilf-apery-incidence-algebra`): finite-poset incidence-algebra API

This module collects the general finite-poset facts used in the paper:
the incidence algebra (`zeta`, `mu`), Hall's chain formula, the reduced Möbius
value `μhat`, the zeta polynomial value `Z_Q(0)`, the counts `N_μ`, `S_μ`,
cover relations, chains, and the general bounds of Section 6.

No axiom, `sorry`, `admit` or `native_decide` occurs.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

section FinitePoset

variable {P : Type*} [PartialOrder P] [Fintype P]

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

/-! ## Möbius function of a finite poset -/

/-- The Möbius function `μ_P(x,y)` of a finite poset `P`, as the inverse of
the zeta function in Mathlib's incidence algebra. -/
def muP (x y : P) : ℤ := IncidenceAlgebra.mu ℤ x y

lemma muP_self (x : P) : muP x x = 1 := by simp [muP]

lemma muP_eq_zero_of_not_le {x y : P} (h : ¬ x ≤ y) : muP x y = 0 := by
  exact IncidenceAlgebra.apply_eq_zero_of_not_le h (IncidenceAlgebra.mu ℤ)

lemma muP_eq_neg_sum_Ico {x y : P} (hxy : x ≠ y) :
    muP x y = -∑ z ∈ Finset.Ico x y, muP x z := by
  exact IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy

lemma muP_sum_Icc_right (x y : P) :
    ∑ z ∈ Finset.Icc x y, muP x z = if x = y then 1 else 0 := by
  simpa [muP] using IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) x y

lemma muP_sum_Icc_left' (x y : P) :
    ∑ z ∈ Finset.Icc x y, muP z y = if x = y then 1 else 0 := by
  simpa [muP] using IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) x y

/-! ## Chains, covers and Möbius counts -/

/-- A finite set is a chain if every two of its elements are comparable. -/
def IsChain (s : Finset P) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a

/-- The type of nonempty chains of `P`. -/
abbrev ChainType (P : Type*) [PartialOrder P] :=
  {s : Finset P // IsChain s ∧ s.Nonempty}

instance chainTypeFintype : Fintype (ChainType P) := by
  classical
  exact Subtype.fintype _

/-- The number `C(P)` of nonempty chains of `P`. -/
def chainCount : ℕ := Fintype.card (ChainType P)

/-- The type of strict comparable pairs `{(x,y) : x < y}`. -/
abbrev StrictPairType (P : Type*) [PartialOrder P] :=
  {p : P × P // p.1 < p.2}

instance strictPairFintype : Fintype (StrictPairType P) := by
  classical
  exact Subtype.fintype _

/-- The number `c₂(P)` of strict comparable pairs of `P`. -/
def strictPairCount : ℕ := Fintype.card (StrictPairType P)

/-- `x` is covered by `y` in `P`: `x < y` and there is no element strictly
between them. -/
def IsCover (x y : P) : Prop :=
  x < y ∧ ∀ z : P, x ≤ z → z ≤ y → z = x ∨ z = y

/-- The type of cover relations of `P`. -/
abbrev CoverType (P : Type*) [PartialOrder P] :=
  {p : P × P // IsCover p.1 p.2}

instance coverTypeFintype : Fintype (CoverType P) := by
  classical
  exact Subtype.fintype _

/-- The number `cov(P)` of cover relations of `P`. -/
def coverCount : ℕ := Fintype.card (CoverType P)

/-- The type of minimal elements of `P`. -/
abbrev MinType (P : Type*) [PartialOrder P] :=
  {x : P // ∀ y : P, y ≤ x → y = x}

instance minTypeFintype : Fintype (MinType P) := by
  classical
  exact Subtype.fintype _

/-- The number of minimal elements of `P`. -/
def minCount : ℕ := Fintype.card (MinType P)

/-- The type of maximal elements of `P`. -/
abbrev MaxType (P : Type*) [PartialOrder P] :=
  {x : P // ∀ y : P, x ≤ y → y = x}

instance maxTypeFintype : Fintype (MaxType P) := by
  classical
  exact Subtype.fintype _

/-- The number of maximal elements of `P`. -/
def maxCount : ℕ := Fintype.card (MaxType P)

/-- The type of comparable pairs with nonzero Möbius value. -/
abbrev NonzeroMuPairType (P : Type*) [PartialOrder P] [Fintype P] :=
  {p : P × P // p.1 ≤ p.2 ∧ muP p.1 p.2 ≠ 0}

instance nonzeroMuPairFintype : Fintype (NonzeroMuPairType P) := by
  classical
  exact Subtype.fintype _

/-- The number `N_μ(P)` of comparable pairs with nonzero Möbius value. -/
def Nmu : ℕ := Fintype.card (NonzeroMuPairType P)

/-- The sum `S_μ(P)` of absolute Möbius values over comparable pairs. -/
def Smu : ℤ :=
  ∑ x : P, ∑ y : P, if x ≤ y then (Int.natAbs (muP x y) : ℤ) else 0

/-- The type of comparable pairs of `P`. -/
abbrev ComparablePairType (P : Type*) [PartialOrder P] :=
  {p : P × P // p.1 ≤ p.2}

instance comparablePairFintype : Fintype (ComparablePairType P) := by
  classical
  exact Subtype.fintype _

/-- The number of comparable pairs of `P`. -/
def comparablePairCount : ℕ := Fintype.card (ComparablePairType P)

/-! ## Adjoining a bottom and a top -/

/-- The poset `P^∧ = P` with a new bottom and a new top adjoined. -/
inductive Adjoined (P : Type*) where
  | bot : Adjoined P
  | mid : P → Adjoined P
  | top : Adjoined P
deriving DecidableEq

namespace Adjoined

variable {P : Type*} [PartialOrder P]

/-- The order on `P^∧`: bottom below everything, everything below top, and the
old order on `P` in the middle. -/
def le : Adjoined P → Adjoined P → Prop
  | bot, _ => True
  | _, top => True
  | mid a, mid b => a ≤ b
  | mid _, bot => False
  | top, bot => False
  | top, mid _ => False

instance : LE (Adjoined P) := ⟨le⟩

lemma bot_le_any {x : Adjoined P} : bot ≤ x := by cases x <;> trivial
lemma any_le_top {x : Adjoined P} : x ≤ top := by cases x <;> trivial
lemma mid_le_mid {a b : P} : (mid a : Adjoined P) ≤ mid b ↔ a ≤ b := Iff.rfl

lemma le_refl (x : Adjoined P) : x ≤ x := by
  cases x <;> simp [LE.le, le]

lemma le_trans {x y z : Adjoined P} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  cases x with
  | bot => trivial
  | top =>
      cases y with
      | bot => exact False.elim hxy
      | mid _ => exact False.elim hxy
      | top =>
          cases z with
          | bot => exact False.elim hyz
          | mid _ => exact False.elim hyz
          | top => trivial
  | mid a =>
      cases y with
      | bot => exact False.elim hxy
      | top =>
          cases z with
          | bot => exact False.elim hyz
          | mid _ => exact False.elim hyz
          | top => trivial
      | mid b =>
          cases z with
          | bot => exact False.elim hyz
          | top => trivial
          | mid c => exact _root_.le_trans hxy hyz

lemma le_antisymm {x y : Adjoined P} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  cases x with
  | bot =>
      cases y with
      | bot => rfl
      | mid _ => exact False.elim hyx
      | top => exact False.elim hyx
  | top =>
      cases y with
      | bot => exact False.elim hxy
      | mid _ => exact False.elim hxy
      | top => rfl
  | mid a =>
      cases y with
      | bot => exact False.elim hxy
      | mid b => exact congrArg mid (_root_.le_antisymm hxy hyx)
      | top => exact False.elim hyx

instance : PartialOrder (Adjoined P) where
  le := (· ≤ ·)
  le_refl := le_refl
  le_trans := fun _ _ _ => le_trans
  le_antisymm := fun _ _ => le_antisymm

instance : OrderBot (Adjoined P) where
  bot := bot
  bot_le := fun x => bot_le_any

instance : OrderTop (Adjoined P) where
  top := top
  le_top := fun x => any_le_top

instance [Fintype P] : Fintype (Adjoined P) := by
  classical
  exact Fintype.ofEquiv (Option (Option P))
    { toFun := fun o =>
        match o with
        | none => top
        | some none => bot
        | some (some a) => mid a
      invFun := fun x =>
        match x with
        | top => none
        | bot => some none
        | mid a => some (some a)
      left_inv := by
        intro o
        cases o with
        | none => rfl
        | some o => cases o <;> rfl
      right_inv := by
        intro x
        cases x <;> rfl }

instance [Fintype P] : LocallyFiniteOrder (Adjoined P) := by
  classical
  exact Fintype.toLocallyFiniteOrder

end Adjoined

/-- The reduced Möbius value `μhat(P) = μ_{P^∧}(⊥,⊤)`. -/
def muHat : ℤ := muP (⊥ : Adjoined P) (⊤ : Adjoined P)

/-- The zeta-polynomial value `Z_P(0) = ∑_{∅≠C chain} (-1)^{|C|-1}`. -/
def zetaPolyZero : ℤ :=
  ∑ s : ChainType P, (-1 : ℤ) ^ (s.1.card - 1)

/-- Hall's chain sum for the interval `[x,y]`: the sum of
`(-1)^{|C|-1}` over all chains `C` with `x,y ∈ C` and `C ⊆ [x,y]`. -/
def HallSum (x y : P) : ℤ :=
  ∑ s ∈ (Finset.univ.filter (fun s : Finset P =>
      IsChain s ∧ x ∈ s ∧ y ∈ s ∧ s ⊆ Finset.Icc x y)),
    (-1 : ℤ) ^ (s.card - 1)

/-! ## Hall's chain sum -/

/-- The family of chains with endpoints `x,y` inside the interval `[x,y]`. -/
def HallFam (x y : P) : Finset (Finset P) :=
  Finset.univ.filter (fun s : Finset P =>
    IsChain s ∧ x ∈ s ∧ y ∈ s ∧ s ⊆ Finset.Icc x y)

lemma mem_HallFam {x y : P} {s : Finset P} :
    s ∈ HallFam x y ↔ IsChain s ∧ x ∈ s ∧ y ∈ s ∧ s ⊆ Finset.Icc x y := by
  simp [HallFam]

lemma HallSum_eq_sum_fam (x y : P) :
    HallSum (P := P) x y =
      ∑ s ∈ HallFam x y, (-1 : ℤ) ^ (s.card - 1) := rfl

lemma HallSum_self (x : P) : HallSum (P := P) x x = 1 := by
  classical
  have hfam : HallFam (P := P) x x = {({x} : Finset P)} := by
    ext s
    rw [mem_HallFam, Finset.mem_singleton]
    constructor
    · rintro ⟨hchain, hx1, -, hsub⟩
      have hsub' : s ⊆ {x} := by
        intro a ha
        have haI := hsub ha
        simpa using haI
      exact Finset.Subset.antisymm hsub' (Finset.singleton_subset_iff.mpr hx1)
    · intro hs
      subst s
      refine ⟨?_, by simp, by simp, ?_⟩
      · intro a ha b hb
        simp only [Finset.mem_singleton] at ha hb
        subst ha; subst hb; exact Or.inl le_rfl
      · intro a ha
        simpa using ha
  rw [HallSum_eq_sum_fam, hfam]
  simp

/-! ## Elementary cover existence and count bounds -/

/-- Every non-maximal element has an upper cover. -/
lemma exists_upper_cover_of_not_max {x : P} (hx : ¬ ∀ y : P, x ≤ y → y = x) :
    ∃ y : P, IsCover x y := by
  classical
  have hnonempty : ∃ y : P, x < y := by
    push Not at hx
    rcases hx with ⟨y, hxy, hyx⟩
    refine ⟨y, lt_of_le_of_ne hxy ?_⟩
    intro h
    exact hyx h.symm
  let S : Finset P := Finset.univ.filter (fun y => x < y)
  have hS : S.Nonempty := by
    rcases hnonempty with ⟨y, hy⟩
    exact ⟨y, by simp [S, hy]⟩
  rcases S.exists_minimal hS with ⟨y, hyMin⟩
  have hyS : y ∈ S := hyMin.1
  have hxy : x < y := (Finset.mem_filter.mp hyS).2
  refine ⟨y, hxy, ?_⟩
  intro z hxz hzy
  by_cases hzx : z = x
  · exact Or.inl hzx
  · right
    have hxz' : x < z := lt_of_le_of_ne hxz (Ne.symm hzx)
    have hzS : z ∈ S := by simp [S, hxz']
    exact le_antisymm hzy (hyMin.2 hzS hzy)

/-- Every non-minimal element has a lower cover. -/
lemma exists_lower_cover_of_not_min {x : P} (hx : ¬ ∀ y : P, y ≤ x → y = x) :
    ∃ y : P, IsCover y x := by
  classical
  have hnonempty : ∃ y : P, y < x := by
    push Not at hx
    rcases hx with ⟨y, hyx, hyxne⟩
    refine ⟨y, lt_of_le_of_ne hyx ?_⟩
    intro h
    exact hyxne h
  let S : Finset P := Finset.univ.filter (fun y => y < x)
  have hS : S.Nonempty := by
    rcases hnonempty with ⟨y, hy⟩
    exact ⟨y, by simp [S, hy]⟩
  rcases S.exists_maximal hS with ⟨y, hyMax⟩
  have hyS : y ∈ S := hyMax.1
  have hyx : y < x := (Finset.mem_filter.mp hyS).2
  refine ⟨y, hyx, ?_⟩
  intro z hyz hzx
  by_cases hzx' : z = x
  · exact Or.inr hzx'
  · left
    have hzx'' : z < x := lt_of_le_of_ne hzx hzx'
    have hzS : z ∈ S := by simp [S, hzx'']
    exact le_antisymm (hyMax.2 hzS hyz) hyz

/-- The number of non-maximal elements is `|P| - |Max P|`. -/
lemma card_nonMaxType :
    Fintype.card {x : P // ¬ ∀ y : P, x ≤ y → y = x} =
      Fintype.card P - maxCount (P := P) := by
  classical
  simpa [maxCount, MaxType] using
    (Fintype.card_subtype_compl (α := P) (fun x : P => ∀ y : P, x ≤ y → y = x))

/-- The number of non-minimal elements is `|P| - |Min P|`. -/
lemma card_nonMinType :
    Fintype.card {x : P // ¬ ∀ y : P, y ≤ x → y = x} =
      Fintype.card P - minCount (P := P) := by
  classical
  simpa [minCount, MinType] using
    (Fintype.card_subtype_compl (α := P) (fun x : P => ∀ y : P, y ≤ x → y = x))

/-- Cover-count lower bound: `cov(P) ≥ |P| - |Max P|` and dually
`cov(P) ≥ |P| - |Min P|`. -/
theorem coverCount_lower :
    max (Fintype.card P - maxCount (P := P))
      (Fintype.card P - minCount (P := P)) ≤ coverCount (P := P) := by
  classical
  have h1 : Fintype.card P - maxCount (P := P) ≤ coverCount (P := P) := by
    let NM := {x : P // ¬ ∀ y : P, x ≤ y → y = x}
    let f : NM → CoverType P := fun x =>
      let hex := exists_upper_cover_of_not_max x.2
      ⟨(x.1, Classical.choose hex), Classical.choose_spec hex⟩
    have hinj : Function.Injective f := by
      intro x₁ x₂ h
      have h1 : (x₁.1, Classical.choose (exists_upper_cover_of_not_max x₁.2)) =
          (x₂.1, Classical.choose (exists_upper_cover_of_not_max x₂.2)) :=
        congrArg Subtype.val h
      exact Subtype.ext (congrArg Prod.fst h1)
    have hcard := Fintype.card_le_of_injective f hinj
    rw [card_nonMaxType] at hcard
    simpa [coverCount] using hcard
  have h2 : Fintype.card P - minCount (P := P) ≤ coverCount (P := P) := by
    let NM := {x : P // ¬ ∀ y : P, y ≤ x → y = x}
    let f : NM → CoverType P := fun x =>
      let hex := exists_lower_cover_of_not_min x.2
      ⟨(Classical.choose hex, x.1), Classical.choose_spec hex⟩
    have hinj : Function.Injective f := by
      intro x₁ x₂ h
      have h1 : (Classical.choose (exists_lower_cover_of_not_min x₁.2), x₁.1) =
          (Classical.choose (exists_lower_cover_of_not_min x₂.2), x₂.1) :=
        congrArg Subtype.val h
      exact Subtype.ext (congrArg Prod.snd h1)
    have hcard := Fintype.card_le_of_injective f hinj
    rw [card_nonMinType] at hcard
    simpa [coverCount] using hcard
  exact max_le h1 h2

/-- `N_μ(P) ≥ |P| + cov(P)`: diagonal intervals and cover intervals are
distinct intervals with nonzero Möbius values. -/
theorem Nmu_ge_card_add_cover :
    Fintype.card P + coverCount (P := P) ≤ Nmu (P := P) := by
  classical
  let diag : {x : P // True} → NonzeroMuPairType P := fun x =>
    ⟨(x.1, x.1), by
      refine ⟨le_rfl, ?_⟩
      rw [muP_self]
      norm_num⟩
  have hdiag_inj : Function.Injective diag := by
    intro x y h
    exact Subtype.ext (congrArg (fun p : NonzeroMuPairType P => p.1.1) h)
  let cov : CoverType P → NonzeroMuPairType P := fun p =>
    ⟨(p.1.1, p.1.2), by
      refine ⟨le_of_lt p.2.1, ?_⟩
      have hne : muP p.1.1 p.1.2 = -1 := by
        rw [muP_eq_neg_sum_Ico (ne_of_lt p.2.1)]
        have hIco : Finset.Ico p.1.1 p.1.2 = {p.1.1} := by
          ext z
          simp only [Finset.mem_Ico, Finset.mem_singleton]
          constructor
          · rintro ⟨hxz, hzy⟩
            have hz := p.2.2 z hxz (le_of_lt hzy)
            rcases hz with rfl | rfl
            · rfl
            · exact (lt_irrefl p.1.2 hzy).elim
          · intro h
            subst z
            exact ⟨le_rfl, p.2.1⟩
        rw [hIco, Finset.sum_singleton, muP_self]
      rw [hne]
      norm_num⟩
  have hcov_inj : Function.Injective cov := by
    intro x y h
    have h1 := congrArg (fun p : NonzeroMuPairType P => p.1) h
    exact Subtype.ext h1
  have hdisj : Disjoint (Finset.univ.image diag) (Finset.univ.image cov) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨x, -, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨c, -, hc⟩
    have hval := congrArg (fun q : NonzeroMuPairType P => q.1) hc
    have hlt : c.1.1 < c.1.2 := c.2.1
    have h1 : c.1.1 = x.1 := congrArg Prod.fst hval
    have h2 : c.1.2 = x.1 := congrArg Prod.snd hval
    exact (ne_of_lt hlt) (h1.trans h2.symm)
  have hsumcard : (Finset.univ.image diag).card + (Finset.univ.image cov).card ≤
      (Finset.univ : Finset (NonzeroMuPairType P)).card := by
    calc
      _ = ((Finset.univ.image diag) ∪ (Finset.univ.image cov)).card := by
        rw [Finset.card_union_of_disjoint hdisj]
      _ ≤ (Finset.univ : Finset (NonzeroMuPairType P)).card :=
        Finset.card_le_card (Finset.subset_univ _)
  have hd : (Finset.univ.image diag).card = Fintype.card P := by
    rw [Finset.card_image_of_injective _ hdiag_inj, Finset.card_univ]
    simp
  have hc : (Finset.univ.image cov).card = coverCount (P := P) := by
    rw [Finset.card_image_of_injective _ hcov_inj, Finset.card_univ]
    rfl
  rw [hd, hc, Finset.card_univ] at hsumcard
  unfold Nmu
  exact hsumcard

/-- The general Möbius-cover lower bound `N_μ(P) ≥ k + max(k-a, k-b)`. -/
theorem Nmu_ge_card_add_max :
    Fintype.card P +
      max (Fintype.card P - minCount (P := P))
        (Fintype.card P - maxCount (P := P)) ≤ Nmu (P := P) := by
  have h1 := Nmu_ge_card_add_cover (P := P)
  have h2 := coverCount_lower (P := P)
  omega

/-- `N_μ(P) ≤ |P| + c₂(P)`: the diagonal pairs inject into the singletons
and the strictly comparable pairs into the two-element chains. -/
theorem Nmu_le_card_add_strict :
    Nmu (P := P) ≤ Fintype.card P + strictPairCount (P := P) := by
  classical
  let f : NonzeroMuPairType P →
      ({x : P // True} ⊕ {p : P × P // p.1 < p.2}) := fun p =>
    if h : p.1.1 = p.1.2 then Sum.inl ⟨p.1.1, trivial⟩
    else Sum.inr ⟨p.1, lt_of_le_of_ne p.2.1 h⟩
  have hinj : Function.Injective f := by
    intro p q hpq
    by_cases hp : p.1.1 = p.1.2 <;> by_cases hq : q.1.1 = q.1.2
    · simp only [f, dite_eq_left hp, dite_eq_left hq, Sum.inl.injEq] at hpq
      apply Subtype.ext
      have hx : p.1.1 = q.1.1 :=
        congrArg (fun z : {x : P // True} => z.1) hpq
      exact Prod.ext hx (by
        calc
          p.1.2 = p.1.1 := hp.symm
          _ = q.1.1 := hx
          _ = q.1.2 := hq)
    · simp [f, hp, hq] at hpq
    · simp [f, hp, hq] at hpq
    · simp only [f, dite_eq_right hp, dite_eq_right hq, Sum.inr.injEq] at hpq
      exact Subtype.ext
        (congrArg (fun z : {p : P × P // p.1 < p.2} => z.1) hpq)
  have hcard := Fintype.card_le_of_injective f hinj
  have hsum : Fintype.card ({x : P // True} ⊕ {p : P × P // p.1 < p.2}) =
      Fintype.card P + strictPairCount (P := P) := by
    simp [Fintype.card_sum, strictPairCount]
  rw [hsum] at hcard
  exact hcard

/-- `N_μ(P) ≤ C(P)` (every diagonal gives its singleton chain and every
non-diagonal nonzero pair gives its two-element chain). -/
theorem Nmu_le_chainCount :
    Nmu (P := P) ≤ chainCount (P := P) := by
  classical
  let toChain : NonzeroMuPairType P → ChainType P := fun p =>
    if h : p.1.1 = p.1.2 then
      ⟨{p.1.1}, by
        constructor
        · intro a ha b hb
          simp only [Finset.mem_singleton] at ha hb
          subst ha; subst hb; exact Or.inl le_rfl
        · exact Finset.singleton_nonempty _⟩
    else
      ⟨{p.1.1, p.1.2}, by
        have hlt : p.1.1 < p.1.2 := lt_of_le_of_ne p.2.1 h
        constructor
        · intro a ha b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact Or.inl le_rfl
          · exact Or.inl (le_of_lt hlt)
          · exact Or.inr (le_of_lt hlt)
          · exact Or.inl le_rfl
        · exact ⟨p.1.1, by simp⟩⟩
  have hinj : Function.Injective toChain := by
    intro p q hpq
    have hval := congrArg (fun c : ChainType P => c.1) hpq
    by_cases hp : p.1.1 = p.1.2
    · by_cases hq : q.1.1 = q.1.2
      · simp only [toChain, dite_eq_left hp, dite_eq_left hq] at hval
        have hx : p.1.1 = q.1.1 := by
          have := (Finset.ext_iff.mp hval) p.1.1
          simpa using this.mp (by simp)
        apply Subtype.ext
        exact Prod.ext hx (by
          calc
            p.1.2 = p.1.1 := hp.symm
            _ = q.1.1 := hx
            _ = q.1.2 := hq)
      · simp only [toChain, dite_eq_left hp, dite_eq_right hq] at hval
        have hiff := Finset.ext_iff.mp hval
        have hm1 : q.1.1 = p.1.1 := by
          simpa using (hiff q.1.1).mpr (by simp)
        have hm2 : q.1.2 = p.1.1 := by
          simpa using (hiff q.1.2).mpr (by simp)
        exact (hq (hm1.trans hm2.symm)).elim
    · by_cases hq : q.1.1 = q.1.2
      · simp only [toChain, dite_eq_right hp, dite_eq_left hq] at hval
        have hiff := Finset.ext_iff.mp hval
        have hm1 : p.1.1 = q.1.1 := by
          simpa using (hiff p.1.1).mp (by simp)
        have hm2 : p.1.2 = q.1.1 := by
          simpa using (hiff p.1.2).mp (by simp)
        exact (hp (hm1.trans hm2.symm)).elim
      · simp only [toChain, dite_eq_right hp, dite_eq_right hq] at hval
        have hltp : p.1.1 < p.1.2 := lt_of_le_of_ne p.2.1 hp
        have hltq : q.1.1 < q.1.2 := lt_of_le_of_ne q.2.1 hq
        have hiff := Finset.ext_iff.mp hval
        have hxmem : p.1.1 ∈ ({q.1.1, q.1.2} : Finset P) :=
          (hiff p.1.1).mp (by simp)
        have hymem : p.1.2 ∈ ({q.1.1, q.1.2} : Finset P) :=
          (hiff p.1.2).mp (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem hymem
        rcases hxmem with hx1 | hx1
        · rcases hymem with hy1 | hy2
          · exact absurd (hx1.trans hy1.symm) (ne_of_lt hltp)
          · apply Subtype.ext
            exact Prod.ext hx1 hy2
        · rcases hymem with hy1 | hy2
          · have : q.1.2 < q.1.1 := by
              rw [← hx1, ← hy1]
              exact hltp
            exact (lt_asymm hltq this).elim
          · exact absurd (hx1.trans hy2.symm) (ne_of_lt hltp)
  have hcard := Fintype.card_le_of_injective toChain hinj
  simpa [Nmu, chainCount] using hcard

end FinitePoset

end

end Paper16
end NumericalSemigroup
