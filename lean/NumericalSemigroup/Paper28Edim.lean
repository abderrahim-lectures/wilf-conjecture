import NumericalSemigroup.Paper28FiberProduct

namespace Wilf28
open NumericalSemigroup

/-- Extended value pairs in `(ℕ ∪ {∞})²`; `none` represents `∞`. -/
abbrev Ext := Option ℕ × Option ℕ

@[simp] def extInf : Ext := (none, none)
@[simp] def extZero : Ext := (some 0, some 0)

def minOpt : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

def addOpt : Option ℕ → Option ℕ → Option ℕ
  | none, _ => none
  | _, none => none
  | some a, some b => some (a + b)

def extMin (x y : Ext) : Ext := (minOpt x.1 y.1, minOpt x.2 y.2)
def extAdd (x y : Ext) : Ext := (addOpt x.1 y.1, addOpt x.2 y.2)

@[simp] lemma minOpt_none_left (y : Option ℕ) : minOpt none y = y := rfl
@[simp] lemma minOpt_none_right (x : Option ℕ) : minOpt x none = x := by
  cases x <;> rfl
@[simp] lemma addOpt_none_left (y : Option ℕ) : addOpt none y = none := rfl
@[simp] lemma addOpt_none_right (x : Option ℕ) : addOpt x none = none := by
  cases x <;> rfl

lemma addOpt_eq_some_iff {x y : Option ℕ} {p : ℕ} :
    addOpt x y = some p ↔ ∃ a b : ℕ, x = some a ∧ y = some b ∧ a + b = p := by
  cases x <;> cases y <;> simp [addOpt]

lemma addOpt_eq_none_iff {x y : Option ℕ} :
    addOpt x y = none ↔ x = none ∨ y = none := by
  cases x <;> cases y <;> simp [addOpt]

lemma minOpt_eq_none_iff {x y : Option ℕ} :
    minOpt x y = none ↔ x = none ∧ y = none := by
  cases x <;> cases y <;> simp [minOpt]

lemma minOpt_eq_some_iff {x y : Option ℕ} {p : ℕ} :
    minOpt x y = some p ↔
      (x = none ∧ y = some p) ∨ (y = none ∧ x = some p) ∨
        (∃ a b : ℕ, x = some a ∧ y = some b ∧ min a b = p) := by
  cases x <;> cases y <;> simp [minOpt]



@[simp] lemma extAdd_zero_left (x : Ext) : extAdd extZero x = x := by
  rcases x with ⟨a, b⟩; cases a <;> cases b <;> simp [extAdd, addOpt, extZero]
@[simp] lemma extAdd_zero_right (x : Ext) : extAdd x extZero = x := by
  rcases x with ⟨a, b⟩; cases a <;> cases b <;> simp [extAdd, addOpt, extZero]
@[simp] lemma extMin_inf_left (x : Ext) : extMin extInf x = x := by
  rcases x with ⟨a, b⟩; cases a <;> cases b <;> simp [extMin, minOpt, extInf]
@[simp] lemma extMin_inf_right (x : Ext) : extMin x extInf = x := by
  rcases x with ⟨a, b⟩; cases a <;> cases b <;> simp [extMin, minOpt, extInf]

/-- Membership in the semiring `Γ_S` of limits of a good semigroup `S`. -/
def gammaMem (S : GoodSemigroup) : Ext → Prop
  | (some a, some b) => S.mem a b
  | (some a, none) => S.mem a S.c2
  | (none, some b) => S.mem S.c1 b
  | (none, none) => True

/-- `Δ^S(α) = ∅` in `ℤ²`. -/
def deltaEmpty (S : GoodSemigroup) (a b : ℤ) : Prop :=
  ¬ (∃ x y : ℕ, (x : ℤ) = a ∧ b < (y : ℤ) ∧ S.mem x y) ∧
  ¬ (∃ x y : ℕ, (y : ℤ) = b ∧ a < (x : ℤ) ∧ S.mem x y)

/-- Absolute elements of `Γ_S` (Maugeri--Zito Definition 6). -/
def isAbsolute (S : GoodSemigroup) (x : Ext) : Prop :=
  gammaMem S x ∧
    match x with
    | (some a, some b) => deltaEmpty S (a : ℤ) (b : ℤ)
    | _ => True

/-- Irreducible element of `Γ_S` with respect to `+` (Definition 4). -/
def isIrreducible (S : GoodSemigroup) (x : Ext) : Prop :=
  gammaMem S x ∧ x ≠ extZero ∧
    ∀ β γ : Ext, gammaMem S β → gammaMem S γ → extAdd β γ = x → β = x ∨ γ = x

/-- `I_A(S)`: irreducible absolute elements of `Γ_S`. -/
def IA (S : GoodSemigroup) : Set Ext :=
  {x | isAbsolute S x ∧ isIrreducible S x}

/-- Semiring generation of `Γ_S` by a set `η` under `⊕ = extMin`, `⊙ = extAdd`,
with the two semiring constants `0 = extZero` and `∞ = extInf`. -/
inductive Generates (S : GoodSemigroup) (η : Set Ext) : Ext → Prop
  | of_mem {x : Ext} : x ∈ η → Generates S η x
  | zero : Generates S η extZero
  | top : Generates S η extInf
  | min {x y : Ext} : Generates S η x → Generates S η y → Generates S η (extMin x y)
  | add {x y : Ext} : Generates S η x → Generates S η y → Generates S η (extAdd x y)

/-- A system of representatives in the sense of Maugeri--Zito Definition 15,
using the equivalent semiring-generation formulation (Theorem 10). -/
def IsSOR (S : GoodSemigroup) (η : Set Ext) : Prop :=
  (∀ x ∈ η, x ∈ IA S) ∧ (∀ x : Ext, gammaMem S x → Generates S η x)

/-- Embedding dimension `edim(S)` (Maugeri--Zito Definition 18). -/
noncomputable def edim (S : GoodSemigroup) : ℕ :=
  sInf {k : ℕ | ∃ η : Finset Ext, IsSOR S (↑η) ∧ η.card = k}

/-- The candidate system of representatives for a fiber product: primitive
generators of `T1` at `(a,∞)` and primitive generators of `T2` at `(∞,b)`. -/
noncomputable def primitiveInfSet (T1 T2 : NumericalSemigroup.NS) : Finset Ext :=
  (T1.primitives.image (fun a => (some a, none))) ∪
    (T2.primitives.image (fun b => (none, some b)))

lemma mem_primitiveInfSet_iff (T1 T2 : NumericalSemigroup.NS) (x : Ext) :
    x ∈ primitiveInfSet T1 T2 ↔
      (∃ a, a ∈ T1.primitives ∧ x = (some a, none)) ∨
      (∃ b, b ∈ T2.primitives ∧ x = (none, some b)) := by
  classical
  unfold primitiveInfSet
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩

section FiberGamma

variable (T1 T2 : NumericalSemigroup.NS)

lemma fiber_gamma_some_none (a : ℕ) :
    gammaMem (fiberProduct T1 T2) (some a, none) ↔ 0 < a ∧ a ∈ T1 := by
  unfold gammaMem
  simp only [fiberProduct_c2]
  change (fiberProduct T1 T2).mem a T2.conductor ↔ _
  rw [mem_fiberProduct_iff]
  have hc2pos := T2.conductor_pos
  have hc2mem := T2.conductor_mem
  constructor
  · rintro (⟨_, hzero⟩ | ⟨ha0, _, haT, _⟩)
    · omega
    · exact ⟨ha0, haT⟩
  · rintro ⟨ha0, haT⟩
    exact Or.inr ⟨ha0, hc2pos, haT, hc2mem⟩

lemma fiber_gamma_none_some (b : ℕ) :
    gammaMem (fiberProduct T1 T2) (none, some b) ↔ 0 < b ∧ b ∈ T2 := by
  unfold gammaMem
  simp only [fiberProduct_c1]
  change (fiberProduct T1 T2).mem T1.conductor b ↔ _
  rw [mem_fiberProduct_iff]
  have hc1pos := T1.conductor_pos
  have hc1mem := T1.conductor_mem
  constructor
  · rintro (⟨hzero, _⟩ | ⟨_, hb0, _, hbT⟩)
    · omega
    · exact ⟨hb0, hbT⟩
  · rintro ⟨hb0, hbT⟩
    exact Or.inr ⟨hc1pos, hb0, hc1mem, hbT⟩

lemma fiber_gamma_some_some (a b : ℕ) :
    gammaMem (fiberProduct T1 T2) (some a, some b) ↔
      (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b ∧ a ∈ T1 ∧ b ∈ T2) := by
  unfold gammaMem
  exact mem_fiberProduct_iff T1 T2 a b

/-- Closure of `Γ_S` under tropical sum for a fiber product. -/
lemma fiber_gamma_extAdd_closed {x y : Ext}
    (hx : gammaMem (fiberProduct T1 T2) x) (hy : gammaMem (fiberProduct T1 T2) y) :
    gammaMem (fiberProduct T1 T2) (extAdd x y) := by
  rcases x with ⟨a1, a2⟩
  rcases y with ⟨b1, b2⟩
  rcases a1 with _ | a1 <;> rcases a2 with _ | a2 <;>
    rcases b1 with _ | b1 <;> rcases b2 with _ | b2
  · simp [extAdd, addOpt, gammaMem]
  · simp [extAdd, addOpt, gammaMem]
  · simp [extAdd, addOpt, gammaMem]
  · simp [extAdd, addOpt, gammaMem]
  · simp [extAdd, addOpt, gammaMem]
  · simp only [fiber_gamma_none_some] at hx hy
    simp only [extAdd, addOpt]
    rw [fiber_gamma_none_some]
    exact ⟨by omega, T2.add_mem hx.2 hy.2⟩
  · simp [extAdd, addOpt, gammaMem]
  · simp only [fiber_gamma_none_some, fiber_gamma_some_some] at hx hy
    simp only [extAdd, addOpt]
    rw [fiber_gamma_none_some]
    rcases hy with hy0 | ⟨hb10, hb20, hbT1, hbT2⟩
    · refine ⟨by omega, ?_⟩
      simpa [hy0] using hx.2
    · exact ⟨by omega, T2.add_mem hx.2 hbT2⟩
  · simp [extAdd, addOpt, gammaMem]
  · simp [extAdd, addOpt, gammaMem]
  · simp only [fiber_gamma_some_none] at hx hy
    simp only [extAdd, addOpt]
    rw [fiber_gamma_some_none]
    exact ⟨by omega, T1.add_mem hx.2 hy.2⟩
  · simp only [fiber_gamma_some_none, fiber_gamma_some_some] at hx hy
    simp only [extAdd, addOpt]
    rw [fiber_gamma_some_none]
    rcases hy with hy0 | ⟨hb10, hb20, hbT1, hbT2⟩
    · refine ⟨by omega, ?_⟩
      simpa [hy0] using hx.2
    · exact ⟨by omega, T1.add_mem hx.2 hbT1⟩
  · simp [extAdd, addOpt, gammaMem]
  · simp only [fiber_gamma_none_some, fiber_gamma_some_some] at hx hy
    simp only [extAdd, addOpt]
    rw [fiber_gamma_none_some]
    rcases hx with hx0 | ⟨ha10, ha20, haT1, haT2⟩
    · refine ⟨by omega, ?_⟩
      simpa [hx0] using hy.2
    · exact ⟨by omega, T2.add_mem haT2 hy.2⟩
  · simp only [fiber_gamma_some_none, fiber_gamma_some_some] at hx hy
    simp only [extAdd, addOpt]
    rw [fiber_gamma_some_none]
    rcases hx with hx0 | ⟨ha10, ha20, haT1, haT2⟩
    · refine ⟨by omega, ?_⟩
      simpa [hx0] using hy.2
    · exact ⟨by omega, T1.add_mem haT1 hy.2⟩
  · simp only [fiber_gamma_some_some] at hx hy
    simp only [extAdd, addOpt]
    rw [fiber_gamma_some_some]
    rcases hx with hx0 | ⟨ha10, ha20, haT1, haT2⟩
    · rcases hy with hy0 | ⟨hb10, hb20, hbT1, hbT2⟩
      · left; constructor <;> simp [hx0, hy0]
      · right; refine ⟨?_, ?_, ?_, ?_⟩
        · simp [hx0]; exact hb10
        · simp [hx0]; exact hb20
        · simpa [hx0] using hbT1
        · simpa [hx0] using hbT2
    · rcases hy with hy0 | ⟨hb10, hb20, hbT1, hbT2⟩
      · right; refine ⟨?_, ?_, ?_, ?_⟩
        · simp [hy0]; exact ha10
        · simp [hy0]; exact ha20
        · simpa [hy0] using haT1
        · simpa [hy0] using haT2
      · right; exact ⟨by omega, by omega, T1.add_mem haT1 hbT1, T2.add_mem haT2 hbT2⟩


/-- Closure of `Γ_S` under tropical minimum for a fiber product. -/
lemma fiber_gamma_extMin_closed {x y : Ext}
    (hx : gammaMem (fiberProduct T1 T2) x) (hy : gammaMem (fiberProduct T1 T2) y) :
    gammaMem (fiberProduct T1 T2) (extMin x y) := by
  rcases x with ⟨a1, a2⟩
  rcases y with ⟨b1, b2⟩
  rcases a1 with _ | a1 <;> rcases a2 with _ | a2 <;>
    rcases b1 with _ | b1 <;> rcases b2 with _ | b2
  · simp [extMin, minOpt, gammaMem]
  · simpa [extMin, minOpt] using hy
  · simpa [extMin, minOpt] using hy
  · simpa [extMin, minOpt] using hy
  · simpa [extMin, minOpt] using hx
  · simp only [fiber_gamma_none_some] at hx hy
    simp only [extMin, minOpt]
    rw [fiber_gamma_none_some]
    refine ⟨lt_min hx.1 hy.1, ?_⟩
    by_cases hle : a2 ≤ b2
    · rw [Nat.min_eq_left hle]; exact hx.2
    · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact hy.2
  · simp only [fiber_gamma_none_some, fiber_gamma_some_none] at hx hy
    simp only [extMin, minOpt]
    rw [fiber_gamma_some_some]
    exact Or.inr ⟨hy.1, hx.1, hy.2, hx.2⟩
  · simp only [fiber_gamma_none_some, fiber_gamma_some_some] at hx hy
    simp only [extMin, minOpt]
    rw [fiber_gamma_some_some]
    rcases hy with hy0 | ⟨hb10, hb20, hbT1, hbT2⟩
    · left; simp [hy0]
    · right
      refine ⟨by omega, ?_, ?_, ?_⟩
      · exact lt_min hx.1 hb20
      · exact hbT1
      · by_cases hle : a2 ≤ b2
        · rw [Nat.min_eq_left hle]; exact hx.2
        · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact hbT2
  · simpa [extMin, minOpt] using hx
  · simp only [fiber_gamma_some_none, fiber_gamma_none_some] at hx hy
    simp only [extMin, minOpt]
    rw [fiber_gamma_some_some]
    exact Or.inr ⟨hx.1, hy.1, hx.2, hy.2⟩
  · simp only [fiber_gamma_some_none] at hx hy
    simp only [extMin, minOpt]
    rw [fiber_gamma_some_none]
    refine ⟨lt_min hx.1 hy.1, ?_⟩
    by_cases hle : a1 ≤ b1
    · rw [Nat.min_eq_left hle]; exact hx.2
    · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact hy.2
  · simp only [fiber_gamma_some_none, fiber_gamma_some_some] at hx hy
    simp only [extMin, minOpt]
    rw [fiber_gamma_some_some]
    rcases hy with hy0 | ⟨hb10, hb20, hbT1, hbT2⟩
    · left; simp [hy0]
    · right
      refine ⟨?_, hb20, ?_, hbT2⟩
      · exact lt_min hx.1 hb10
      · by_cases hle : a1 ≤ b1
        · rw [Nat.min_eq_left hle]; exact hx.2
        · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact hbT1
  · simpa [extMin, minOpt] using hx
  · simp only [fiber_gamma_none_some, fiber_gamma_some_some] at hx hy
    simp only [extMin, minOpt]
    rw [fiber_gamma_some_some]
    rcases hx with hx0 | ⟨ha10, ha20, haT1, haT2⟩
    · left; simp [hx0]
    · right
      refine ⟨ha10, ?_, haT1, ?_⟩
      · exact lt_min ha20 hy.1
      · by_cases hle : a2 ≤ b2
        · rw [Nat.min_eq_left hle]; exact haT2
        · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact hy.2
  · simp only [fiber_gamma_some_none, fiber_gamma_some_some] at hx hy
    simp only [extMin, minOpt]
    rw [fiber_gamma_some_some]
    rcases hx with hx0 | ⟨ha10, ha20, haT1, haT2⟩
    · left; simp [hx0]
    · right
      refine ⟨?_, ha20, ?_, haT2⟩
      · exact lt_min ha10 hy.1
      · by_cases hle : a1 ≤ b1
        · rw [Nat.min_eq_left hle]; exact haT1
        · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact hy.2
  · simp only [fiber_gamma_some_some] at hx hy
    simp only [extMin, minOpt]
    rw [fiber_gamma_some_some]
    rcases hx with hx0 | ⟨ha10, ha20, haT1, haT2⟩
    · left
      refine ⟨?_, ?_⟩ <;> simp [hx0]
    · rcases hy with hy0 | ⟨hb10, hb20, hbT1, hbT2⟩
      · left
        refine ⟨?_, ?_⟩ <;> simp [hy0]
      · right
        refine ⟨by omega, by omega, ?_, ?_⟩
        · by_cases hle : a1 ≤ b1
          · rw [Nat.min_eq_left hle]; exact haT1
          · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact hbT1
        · by_cases hle : a2 ≤ b2
          · rw [Nat.min_eq_left hle]; exact haT2
          · rw [Nat.min_eq_right (le_of_not_ge hle)]; exact hbT2

end FiberGamma









section FiberIA

variable (T1 T2 : NumericalSemigroup.NS)

lemma fiber_gamma_finite_props {a b : ℕ}
    (h : gammaMem (fiberProduct T1 T2) (some a, some b)) :
    a ∈ T1 ∧ b ∈ T2 ∧ ((a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b)) := by
  rw [fiber_gamma_some_some] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨ha0, hb0, haT, hbT⟩
  · exact ⟨T1.zero_mem, T2.zero_mem, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨haT, hbT, Or.inr ⟨ha0, hb0⟩⟩

lemma fiber_gamma_finite_zero_first {b : ℕ}
    (h : gammaMem (fiberProduct T1 T2) (some 0, some b)) : b = 0 := by
  have hp := fiber_gamma_finite_props T1 T2 h
  rcases hp.2.2 with h0 | hpos
  · exact h0.2
  · omega

lemma fiber_gamma_finite_zero_second {a : ℕ}
    (h : gammaMem (fiberProduct T1 T2) (some a, some 0)) : a = 0 := by
  have hp := fiber_gamma_finite_props T1 T2 h
  rcases hp.2.2 with h0 | hpos
  · exact h0.1
  · omega

/-- Irreducibility of `(p, ∞)` for a primitive `p ∈ T1`. -/
lemma fiber_primitive_some_none_irreducible {p : ℕ} (hpT : p ∈ T1)
    (hp0 : 0 < p)
    (hpnot : ∀ y z : ℕ, y ∈ T1 → z ∈ T1 → 0 < y → 0 < z → p ≠ y + z) :
    isIrreducible (fiberProduct T1 T2) (some p, none) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fiber_gamma_some_none]; exact ⟨hp0, hpT⟩
  · intro heq
    have h2 : (none : Option ℕ) = some 0 := congrArg Prod.snd heq
    cases h2
  · intro β γ hβ hγ hadd
    rcases β with ⟨bo1, bo2⟩
    rcases γ with ⟨co1, co2⟩
    have hf : addOpt bo1 co1 = some p := congrArg Prod.fst hadd
    have hs : addOpt bo2 co2 = none := congrArg Prod.snd hadd
    rw [addOpt_eq_some_iff] at hf
    rcases hf with ⟨b1, c1, hbo1, hco1, hbc⟩
    subst hbo1
    subst hco1
    rw [addOpt_eq_none_iff] at hs
    rcases hs with hbo2 | hco2
    · subst hbo2
      have hb := (fiber_gamma_some_none T1 T2 b1).mp hβ
      cases co2 with
      | none =>
        have hc := (fiber_gamma_some_none T1 T2 c1).mp hγ
        exfalso
        exact hpnot b1 c1 hb.2 hc.2 hb.1 hc.1 (by omega)
      | some c2 =>
        by_cases hc1 : c1 = 0
        · have hc2 : c2 = 0 := by
            have hg := fiber_gamma_finite_props T1 T2 hγ
            rcases hg.2.2 with h0 | hpos
            · exact h0.2
            · omega
          left
          have hbp : b1 = p := by omega
          rw [hbp]
        · have hg := fiber_gamma_finite_props T1 T2 hγ
          have hcpos : 0 < c1 := Nat.pos_of_ne_zero hc1
          exfalso
          exact hpnot b1 c1 hb.2 hg.1 hb.1 hcpos (by omega)
    · subst hco2
      have hc := (fiber_gamma_some_none T1 T2 c1).mp hγ
      cases bo2 with
      | none =>
        have hb := (fiber_gamma_some_none T1 T2 b1).mp hβ
        exfalso
        exact hpnot b1 c1 hb.2 hc.2 hb.1 hc.1 (by omega)
      | some b2 =>
        by_cases hb1 : b1 = 0
        · have hb2 : b2 = 0 := by
            have hg := fiber_gamma_finite_props T1 T2 hβ
            rcases hg.2.2 with h0 | hpos
            · exact h0.2
            · omega
          right
          have hcp : c1 = p := by omega
          rw [hcp]
        · have hg := fiber_gamma_finite_props T1 T2 hβ
          have hbpos : 0 < b1 := Nat.pos_of_ne_zero hb1
          exfalso
          exact hpnot b1 c1 hg.1 hc.2 hbpos hc.1 (by omega)

/-- Irreducibility of `(∞, q)` for a primitive `q ∈ T2` (symmetric). -/
lemma fiber_primitive_none_some_irreducible {q : ℕ} (hqT : q ∈ T2)
    (hq0 : 0 < q)
    (hqnot : ∀ y z : ℕ, y ∈ T2 → z ∈ T2 → 0 < y → 0 < z → q ≠ y + z) :
    isIrreducible (fiberProduct T1 T2) (none, some q) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fiber_gamma_none_some]; exact ⟨hq0, hqT⟩
  · intro heq
    have h1 : (none : Option ℕ) = some 0 := congrArg Prod.fst heq
    cases h1
  · intro β γ hβ hγ hadd
    rcases β with ⟨bo1, bo2⟩
    rcases γ with ⟨co1, co2⟩
    have hf : addOpt bo1 co1 = none := congrArg Prod.fst hadd
    have hs : addOpt bo2 co2 = some q := congrArg Prod.snd hadd
    rw [addOpt_eq_some_iff] at hs
    rcases hs with ⟨b2, c2, hbo2, hco2, hbc⟩
    subst hbo2
    subst hco2
    rw [addOpt_eq_none_iff] at hf
    rcases hf with hbo1 | hco1
    · subst hbo1
      have hb := (fiber_gamma_none_some T1 T2 b2).mp hβ
      cases co1 with
      | none =>
        have hc := (fiber_gamma_none_some T1 T2 c2).mp hγ
        exfalso
        exact hqnot b2 c2 hb.2 hc.2 hb.1 hc.1 (by omega)
      | some c1 =>
        by_cases hc2 : c2 = 0
        · have hc1 : c1 = 0 := by
            have hg := fiber_gamma_finite_props T1 T2 hγ
            rcases hg.2.2 with h0 | hpos
            · exact h0.1
            · omega
          left
          have hbq : b2 = q := by omega
          rw [hbq]
        · have hg := fiber_gamma_finite_props T1 T2 hγ
          have hcpos : 0 < c2 := Nat.pos_of_ne_zero hc2
          exfalso
          exact hqnot b2 c2 hb.2 hg.2.1 hb.1 hcpos (by omega)
    · subst hco1
      have hc := (fiber_gamma_none_some T1 T2 c2).mp hγ
      cases bo1 with
      | none =>
        have hb := (fiber_gamma_none_some T1 T2 b2).mp hβ
        exfalso
        exact hqnot b2 c2 hb.2 hc.2 hb.1 hc.1 (by omega)
      | some b1 =>
        by_cases hb2 : b2 = 0
        · have hb1 : b1 = 0 := by
            have hg := fiber_gamma_finite_props T1 T2 hβ
            rcases hg.2.2 with h0 | hpos
            · exact h0.1
            · omega
          right
          have hcq : c2 = q := by omega
          rw [hcq]
        · have hg := fiber_gamma_finite_props T1 T2 hβ
          have hbpos : 0 < b2 := Nat.pos_of_ne_zero hb2
          exfalso
          exact hqnot b2 c2 hg.2.1 hc.2 hbpos hc.1 (by omega)

/-- Every element of the candidate set belongs to `I_A(S(T1,T2))`. -/
lemma primitiveInf_mem_IA {x : Ext} (hx : x ∈ primitiveInfSet T1 T2) :
    x ∈ IA (fiberProduct T1 T2) := by
  rw [mem_primitiveInfSet_iff] at hx
  rcases hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
  · have hp' := (T1.mem_primitives).1 hp
    constructor
    · constructor
      · rw [fiber_gamma_some_none]; exact ⟨hp'.2.1, hp'.1⟩
      · trivial
    · exact fiber_primitive_some_none_irreducible T1 T2 hp'.1 hp'.2.1 hp'.2.2
  · have hq' := (T2.mem_primitives).1 hq
    constructor
    · constructor
      · rw [fiber_gamma_none_some]; exact ⟨hq'.2.1, hq'.1⟩
      · trivial
    · exact fiber_primitive_none_some_irreducible T1 T2 hq'.1 hq'.2.1 hq'.2.2

end FiberIA


section FiberGenerates

variable (T1 T2 : NumericalSemigroup.NS)

lemma generates_some_none_of_list (η : Set Ext)
    (hη : ∀ p ∈ T1.primitives, (some p, none) ∈ η) :
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ T1.primitives) → l ≠ [] →
      Generates (fiberProduct T1 T2) η (some l.sum, none) := by
  intro l
  induction l with
  | nil =>
    intro _ hne
    exact (hne rfl).elim
  | cons p t ih =>
    intro hall hne
    have hp : p ∈ T1.primitives := hall p (by simp)
    have hpgen : Generates (fiberProduct T1 T2) η (some p, none) :=
      Generates.of_mem (hη p hp)
    cases t with
    | nil => simpa using hpgen
    | cons q r =>
      have hall' : ∀ x ∈ q :: r, x ∈ T1.primitives := by
        intro x hx; exact hall x (by simp [hx])
      have hne' : q :: r ≠ [] := List.cons_ne_nil q r
      have ihg := ih hall' hne'
      have h := Generates.add hpgen ihg
      have heq : extAdd (some p, none) (some (q :: r).sum, none) =
          (some ((p :: q :: r).sum), none) := by
        simp [extAdd, addOpt, List.sum_cons]
      rwa [heq] at h

lemma generates_none_some_of_list (η : Set Ext)
    (hη : ∀ q ∈ T2.primitives, (none, some q) ∈ η) :
    ∀ l : List ℕ, (∀ q ∈ l, q ∈ T2.primitives) → l ≠ [] →
      Generates (fiberProduct T1 T2) η (none, some l.sum) := by
  intro l
  induction l with
  | nil =>
    intro _ hne
    exact (hne rfl).elim
  | cons p t ih =>
    intro hall hne
    have hp : p ∈ T2.primitives := hall p (by simp)
    have hpgen : Generates (fiberProduct T1 T2) η (none, some p) :=
      Generates.of_mem (hη p hp)
    cases t with
    | nil => simpa using hpgen
    | cons q r =>
      have hall' : ∀ x ∈ q :: r, x ∈ T2.primitives := by
        intro x hx; exact hall x (by simp [hx])
      have hne' : q :: r ≠ [] := List.cons_ne_nil q r
      have ihg := ih hall' hne'
      have h := Generates.add hpgen ihg
      have heq : extAdd (none, some p) (none, some (q :: r).sum) =
          (none, some ((p :: q :: r).sum)) := by
        simp [extAdd, addOpt, List.sum_cons]
      rwa [heq] at h

/-- If `η` contains all primitive pairs of both branches, it generates `Γ_S`. -/
lemma generates_gamma_of_primitive_eta (η : Set Ext)
    (hη1 : ∀ p ∈ T1.primitives, (some p, none) ∈ η)
    (hη2 : ∀ q ∈ T2.primitives, (none, some q) ∈ η) :
    ∀ x : Ext, gammaMem (fiberProduct T1 T2) x →
      Generates (fiberProduct T1 T2) η x := by
  intro x hx
  rcases x with ⟨o1, o2⟩
  cases o1 with
  | none =>
    cases o2 with
    | none => exact Generates.top
    | some b =>
      rw [fiber_gamma_none_some] at hx
      obtain ⟨hb0, hbT⟩ := hx
      obtain ⟨_, _, l, hl, hsum⟩ := sumOfPrimitives_of_pos T2 hbT hb0
      have hne : l ≠ [] := by
        intro hl0; subst hl0; simp at hsum; omega
      have hgen := generates_none_some_of_list T1 T2 η hη2 l hl hne
      rwa [hsum] at hgen
  | some a =>
    cases o2 with
    | none =>
      rw [fiber_gamma_some_none] at hx
      obtain ⟨ha0, haT⟩ := hx
      obtain ⟨_, _, l, hl, hsum⟩ := sumOfPrimitives_of_pos T1 haT ha0
      have hne : l ≠ [] := by
        intro hl0; subst hl0; simp at hsum; omega
      have hgen := generates_some_none_of_list T1 T2 η hη1 l hl hne
      rwa [hsum] at hgen
    | some b =>
      rw [fiber_gamma_some_some] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨ha0, hb0, haT, hbT⟩
      · exact Generates.zero
      · obtain ⟨_, _, l1, hl1, hsum1⟩ := sumOfPrimitives_of_pos T1 haT ha0
        obtain ⟨_, _, l2, hl2, hsum2⟩ := sumOfPrimitives_of_pos T2 hbT hb0
        have hne1 : l1 ≠ [] := by
          intro hl0; subst hl0; simp at hsum1; omega
        have hne2 : l2 ≠ [] := by
          intro hl0; subst hl0; simp at hsum2; omega
        have hg1 := generates_some_none_of_list T1 T2 η hη1 l1 hl1 hne1
        have hg2 := generates_none_some_of_list T1 T2 η hη2 l2 hl2 hne2
        rw [hsum1] at hg1
        rw [hsum2] at hg2
        have hm := Generates.min hg1 hg2
        have heq : extMin (some a, none) (none, some b) = (some a, some b) := by
          simp [extMin, minOpt]
        rwa [heq] at hm

/-- The candidate set `primitiveInfSet` is a system of representatives:
it lies in `I_A` and generates `Γ_S`. -/
lemma primitiveInfSet_isSOR :
    IsSOR (fiberProduct T1 T2) (↑(primitiveInfSet T1 T2) : Set Ext) := by
  constructor
  · intro x hx
    exact primitiveInf_mem_IA T1 T2 (by simpa using hx)
  · intro x hx
    apply generates_gamma_of_primitive_eta T1 T2 _ _ _ x hx
    · intro p hp
      show (some p, none) ∈ (↑(primitiveInfSet T1 T2) : Set Ext)
      rw [Finset.mem_coe, mem_primitiveInfSet_iff]
      exact Or.inl ⟨p, hp, rfl⟩
    · intro q hq
      show (none, some q) ∈ (↑(primitiveInfSet T1 T2) : Set Ext)
      rw [Finset.mem_coe, mem_primitiveInfSet_iff]
      exact Or.inr ⟨q, hq, rfl⟩

end FiberGenerates


section FiberEdim

variable (T1 T2 : NumericalSemigroup.NS)

lemma fiber_gamma_first_pos_mem {x : Ext}
    (h : gammaMem (fiberProduct T1 T2) x) {a : ℕ} (hx1 : x.1 = some a) (ha : 0 < a) :
    a ∈ T1 := by
  rcases x with ⟨o1, o2⟩
  simp only at hx1
  subst hx1
  cases o2 with
  | none => exact ((fiber_gamma_some_none T1 T2 a).mp h).2
  | some b => exact (fiber_gamma_finite_props T1 T2 h).1

lemma fiber_gamma_second_pos_mem {x : Ext}
    (h : gammaMem (fiberProduct T1 T2) x) {b : ℕ} (hx2 : x.2 = some b) (hb : 0 < b) :
    b ∈ T2 := by
  rcases x with ⟨o1, o2⟩
  simp only at hx2
  subst hx2
  cases o1 with
  | none => exact ((fiber_gamma_none_some T1 T2 b).mp h).2
  | some a => exact (fiber_gamma_finite_props T1 T2 h).2.1

/-- If a generating set `η ⊆ Γ_S` produces all of `Γ_S`, then for every
primitive `p ∈ T1` it must contain `(p, ∞)`. -/
lemma mem_of_generates_some_none {η : Set Ext} {p : ℕ}
    (hp : p ∈ T1.primitives)
    (hηg : ∀ y ∈ η, gammaMem (fiberProduct T1 T2) y) :
    ∀ {x : Ext}, Generates (fiberProduct T1 T2) η x → x = (some p, none) →
      (some p, none) ∈ η := by
  have gen_gamma : ∀ {x : Ext}, Generates (fiberProduct T1 T2) η x →
      gammaMem (fiberProduct T1 T2) x := by
    intro x hx
    induction hx with
    | of_mem h => exact hηg _ h
    | zero =>
      simp [gammaMem, extZero, GoodSemigroup.mem, (fiberProduct T1 T2).zero_mem]
    | top => simp [gammaMem, extInf]
    | min _ _ ih1 ih2 => exact fiber_gamma_extMin_closed T1 T2 ih1 ih2
    | add _ _ ih1 ih2 => exact fiber_gamma_extAdd_closed T1 T2 ih1 ih2
  refine @Generates.rec (fiberProduct T1 T2) η
    (fun z _ => z = (some p, none) → (some p, none) ∈ η) ?_ ?_ ?_ ?_ ?_
  · intro x hx heq
    rw [heq] at hx
    exact hx
  · intro heq
    have := congrArg Prod.snd heq
    simp [extZero] at this
  · intro heq
    have := congrArg Prod.fst heq
    simp [extInf] at this
  · intro x y hx hy ihx ihy heq
    have h1 : minOpt x.1 y.1 = some p := congrArg Prod.fst heq
    have h2 : minOpt x.2 y.2 = none := congrArg Prod.snd heq
    rw [minOpt_eq_none_iff] at h2
    rw [minOpt_eq_some_iff] at h1
    rcases h2 with ⟨hx2, hy2⟩
    rcases h1 with ⟨hx1, hy1⟩ | ⟨hy1, hx1⟩ | ⟨a, b, hx1, hy1, hmin⟩
    · have hyy : y = (some p, none) := Prod.ext hy1 hy2
      exact ihy hyy
    · have hxx : x = (some p, none) := Prod.ext hx1 hx2
      exact ihx hxx
    · have hab : a = p ∨ b = p := by omega
      rcases hab with ha | hb
      · subst a
        have hxx : x = (some p, none) := Prod.ext hx1 hx2
        exact ihx hxx
      · subst b
        have hyy : y = (some p, none) := Prod.ext hy1 hy2
        exact ihy hyy
  · intro x y hx hy ihx ihy heq
    rcases x with ⟨xo1, xo2⟩
    rcases y with ⟨yo1, yo2⟩
    have h1 : addOpt xo1 yo1 = some p := congrArg Prod.fst heq
    have h2 : addOpt xo2 yo2 = none := congrArg Prod.snd heq
    rw [addOpt_eq_some_iff] at h1
    rw [addOpt_eq_none_iff] at h2
    rcases h1 with ⟨a, b, hx1, hy1, hab⟩
    have hp' := (T1.mem_primitives).1 hp
    have hpnot := hp'.2.2
    rcases h2 with hx2 | hy2
    · -- x has second coordinate ∞
      have hgx_raw := gen_gamma hx
      rw [hx1, hx2] at hgx_raw
      rw [fiber_gamma_some_none] at hgx_raw
      by_cases hap : a = p
      · have hxx : (xo1, xo2) = (some p, none) :=
          Prod.ext (by rw [hx1, hap]) hx2
        exact ihx hxx
      · have hbpos : 0 < b := by omega
        have hgy_raw := gen_gamma hy
        rw [hy1] at hgy_raw
        have hbT : b ∈ T1 := by
          cases yo2 with
          | none =>
            rw [fiber_gamma_some_none] at hgy_raw
            exact hgy_raw.2
          | some c =>
            exact (fiber_gamma_finite_props T1 T2 hgy_raw).1
        exfalso
        exact hpnot a b hgx_raw.2 hbT hgx_raw.1 hbpos (by omega)
    · -- y has second coordinate ∞
      have hgy_raw := gen_gamma hy
      rw [hy1, hy2] at hgy_raw
      rw [fiber_gamma_some_none] at hgy_raw
      by_cases hbp : b = p
      · have hyy : (yo1, yo2) = (some p, none) :=
          Prod.ext (by rw [hy1, hbp]) hy2
        exact ihy hyy
      · have hapos : 0 < a := by omega
        have hgx_raw := gen_gamma hx
        rw [hx1] at hgx_raw
        have haT : a ∈ T1 := by
          cases xo2 with
          | none =>
            rw [fiber_gamma_some_none] at hgx_raw
            exact hgx_raw.2
          | some c =>
            exact (fiber_gamma_finite_props T1 T2 hgx_raw).1
        exfalso
        exact hpnot a b haT hgy_raw.2 hapos hgy_raw.1 (by omega)

/-- Symmetric forcing: every primitive `q ∈ T2` forces `(∞, q)` into any
generating set. -/
lemma mem_of_generates_none_some {η : Set Ext} {q : ℕ}
    (hq : q ∈ T2.primitives)
    (hηg : ∀ y ∈ η, gammaMem (fiberProduct T1 T2) y) :
    ∀ {x : Ext}, Generates (fiberProduct T1 T2) η x → x = (none, some q) →
      (none, some q) ∈ η := by
  have gen_gamma : ∀ {x : Ext}, Generates (fiberProduct T1 T2) η x →
      gammaMem (fiberProduct T1 T2) x := by
    intro x hx
    induction hx with
    | of_mem h => exact hηg _ h
    | zero =>
      simp [gammaMem, extZero, GoodSemigroup.mem, (fiberProduct T1 T2).zero_mem]
    | top => simp [gammaMem, extInf]
    | min _ _ ih1 ih2 => exact fiber_gamma_extMin_closed T1 T2 ih1 ih2
    | add _ _ ih1 ih2 => exact fiber_gamma_extAdd_closed T1 T2 ih1 ih2
  refine @Generates.rec (fiberProduct T1 T2) η
    (fun z _ => z = (none, some q) → (none, some q) ∈ η) ?_ ?_ ?_ ?_ ?_
  · intro x hx heq
    rw [heq] at hx
    exact hx
  · intro heq
    have := congrArg Prod.fst heq
    simp [extZero] at this
  · intro heq
    have := congrArg Prod.snd heq
    simp [extInf] at this
  · intro x y hx hy ihx ihy heq
    have h1 : minOpt x.1 y.1 = none := congrArg Prod.fst heq
    have h2 : minOpt x.2 y.2 = some q := congrArg Prod.snd heq
    rw [minOpt_eq_none_iff] at h1
    rw [minOpt_eq_some_iff] at h2
    rcases h1 with ⟨hx1, hy1⟩
    rcases h2 with ⟨hx2, hy2⟩ | ⟨hy2, hx2⟩ | ⟨a, b, hx2, hy2, hmin⟩
    · -- y = (none, some q), x = (none, none)
      have hyy : y = (none, some q) := Prod.ext hy1 hy2
      exact ihy hyy
    · -- x = (none, some q), y = (none, none)
      have hxx : x = (none, some q) := Prod.ext hx1 hx2
      exact ihx hxx
    · have hab : a = q ∨ b = q := by omega
      rcases hab with ha | hb
      · subst a
        have hxx : x = (none, some q) := Prod.ext hx1 hx2
        exact ihx hxx
      · subst b
        have hyy : y = (none, some q) := Prod.ext hy1 hy2
        exact ihy hyy
  · intro x y hx hy ihx ihy heq
    rcases x with ⟨xo1, xo2⟩
    rcases y with ⟨yo1, yo2⟩
    have h1 : addOpt xo1 yo1 = none := congrArg Prod.fst heq
    have h2 : addOpt xo2 yo2 = some q := congrArg Prod.snd heq
    rw [addOpt_eq_none_iff] at h1
    rw [addOpt_eq_some_iff] at h2
    rcases h2 with ⟨a, b, hx2, hy2, hab⟩
    have hq' := (T2.mem_primitives).1 hq
    have hqnot := hq'.2.2
    rcases h1 with hx1 | hy1
    · -- x has first coordinate ∞
      have hgx_raw := gen_gamma hx
      rw [hx1, hx2] at hgx_raw
      rw [fiber_gamma_none_some] at hgx_raw
      by_cases haq : a = q
      · have hxx : (xo1, xo2) = (none, some q) :=
          Prod.ext hx1 (by rw [hx2, haq])
        exact ihx hxx
      · have hbpos : 0 < b := by omega
        have hgy_raw := gen_gamma hy
        rw [hy2] at hgy_raw
        have hbT : b ∈ T2 := by
          cases yo1 with
          | none =>
            rw [fiber_gamma_none_some] at hgy_raw
            exact hgy_raw.2
          | some c =>
            exact (fiber_gamma_finite_props T1 T2 hgy_raw).2.1
        exfalso
        exact hqnot a b hgx_raw.2 hbT hgx_raw.1 hbpos (by omega)
    · -- y has first coordinate ∞
      have hgy_raw := gen_gamma hy
      rw [hy1, hy2] at hgy_raw
      rw [fiber_gamma_none_some] at hgy_raw
      by_cases hbq : b = q
      · have hyy : (yo1, yo2) = (none, some q) :=
          Prod.ext hy1 (by rw [hy2, hbq])
        exact ihy hyy
      · have hapos : 0 < a := by omega
        have hgx_raw := gen_gamma hx
        rw [hx2] at hgx_raw
        have haT : a ∈ T2 := by
          cases xo1 with
          | none =>
            rw [fiber_gamma_none_some] at hgx_raw
            exact hgx_raw.2
          | some c =>
            exact (fiber_gamma_finite_props T1 T2 hgx_raw).2.1
        exfalso
        exact hqnot a b haT hgy_raw.2 hapos hgy_raw.1 (by omega)

end FiberEdim


section FiberEdimFinal

variable (T1 T2 : NumericalSemigroup.NS)

/-- Cardinality of the candidate representative set: `e1 + e2`. -/
lemma card_primitiveInfSet :
    (primitiveInfSet T1 T2).card = T1.embeddingDim + T2.embeddingDim := by
  classical
  unfold primitiveInfSet NumericalSemigroup.NS.embeddingDim
  have hinj1 : Function.Injective (fun a : ℕ => ((some a, none) : Ext)) := by
    intro a b h
    have := congrArg (fun z : Ext => z.1) h
    simpa using this
  have hinj2 : Function.Injective (fun b : ℕ => ((none, some b) : Ext)) := by
    intro a b h
    have := congrArg (fun z : Ext => z.2) h
    simpa using this
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ hinj1,
        Finset.card_image_of_injective _ hinj2]
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨a, _, rfl⟩
    rcases hx2 with ⟨b, _, h⟩
    have := congrArg (fun z : Ext => z.1) h
    simp at this

/-- Every system of representatives contains the whole candidate set. -/
lemma primitiveInfSet_subset_of_isSOR {η : Finset Ext}
    (h : IsSOR (fiberProduct T1 T2) (↑η : Set Ext)) :
    primitiveInfSet T1 T2 ⊆ η := by
  intro x hx
  have hηg : ∀ y ∈ (↑η : Set Ext), gammaMem (fiberProduct T1 T2) y := by
    intro y hy
    exact (h.1 y hy).1.1
  have hxIA : x ∈ IA (fiberProduct T1 T2) := primitiveInf_mem_IA T1 T2 hx
  have hgam : gammaMem (fiberProduct T1 T2) x := hxIA.1.1
  have hgen : Generates (fiberProduct T1 T2) (↑η : Set Ext) x := h.2 x hgam
  rw [mem_primitiveInfSet_iff] at hx
  rcases hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
  · exact mem_of_generates_some_none T1 T2 hp hηg hgen rfl
  · exact mem_of_generates_none_some T1 T2 hq hηg hgen rfl

/-- `edim(S(T1,T2)) = e1 + e2` (Maugeri--Zito embedding dimension). -/
theorem edim_fiberProduct :
    edim (fiberProduct T1 T2) = T1.embeddingDim + T2.embeddingDim := by
  classical
  set S := fiberProduct T1 T2
  set K := T1.embeddingDim + T2.embeddingDim
  let A : Set ℕ := {k : ℕ | ∃ η : Finset Ext, IsSOR S (↑η : Set Ext) ∧ η.card = k}
  have hmemK : K ∈ A := by
    refine ⟨primitiveInfSet T1 T2, primitiveInfSet_isSOR T1 T2, ?_⟩
    exact card_primitiveInfSet T1 T2
  have hle : edim S ≤ K := by
    unfold edim
    exact Nat.sInf_le hmemK
  have hge : K ≤ edim S := by
    by_contra hnot
    have hlt : edim S < K := by omega
    have hne : A.Nonempty := ⟨K, hmemK⟩
    have hmem := Nat.sInf_mem hne
    rcases hmem with ⟨η, hη, hcard⟩
    have hsub := primitiveInfSet_subset_of_isSOR T1 T2 hη
    have hcard' : η.card = edim S := by
      unfold edim
      simpa [A] using hcard
    have hcardle : K ≤ η.card := by
      change T1.embeddingDim + T2.embeddingDim ≤ η.card
      have hc := card_primitiveInfSet T1 T2
      rw [← hc]
      exact Finset.card_le_card hsub
    unfold edim at hlt
    omega
  exact Nat.le_antisymm hle hge

/-- `c_S` of the fiber product is `c1 + c2`. -/
lemma fiberProduct_cS :
    (fiberProduct T1 T2).cS = T1.conductor + T2.conductor := by
  unfold GoodSemigroup.cS
  simp [fiberProduct_c1, fiberProduct_c2]

/-- Good Wilf number of a local good semigroup: `W_good = edim * ℓ - c_S`. -/
noncomputable def goodWilf (S : GoodSemigroup) : ℤ :=
  (edim S : ℤ) * (S.length : ℤ) - (S.cS : ℤ)

/-- Exact good Wilf formula for the fiber product (Theorem `thm:fiberproduct`). -/
theorem fiberProduct_goodWilf :
    goodWilf (fiberProduct T1 T2) =
      T1.W + T2.W +
        (T1.embeddingDim : ℤ) * ((T2.L.card : ℤ) - 1) +
        (T2.embeddingDim : ℤ) * ((T1.L.card : ℤ) - 1) := by
  have hn1 : 0 < T1.L.card := Finset.card_pos.mpr ⟨0, NS_zero_mem_L T1⟩
  have hn2 : 0 < T2.L.card := Finset.card_pos.mpr ⟨0, NS_zero_mem_L T2⟩
  have hcast : ((T1.L.card + T2.L.card - 1 : ℕ) : ℤ) =
      (T1.L.card : ℤ) + (T2.L.card : ℤ) - 1 := by omega
  unfold goodWilf
  rw [edim_fiberProduct, fiberProduct_length, fiberProduct_cS, hcast]
  unfold NumericalSemigroup.NS.W
  push_cast
  ring

/-- Combined statement of Theorem `thm:fiberproduct` (combinatorial part). -/
theorem fiberproduct_theorem :
    (fiberProduct T1 T2).cS = T1.conductor + T2.conductor ∧
    (fiberProduct T1 T2).length = T1.L.card + T2.L.card - 1 ∧
    (fiberProduct T1 T2).genus = T1.genus + T2.genus + 1 ∧
    edim (fiberProduct T1 T2) = T1.embeddingDim + T2.embeddingDim ∧
    goodWilf (fiberProduct T1 T2) =
      T1.W + T2.W +
        (T1.embeddingDim : ℤ) * ((T2.L.card : ℤ) - 1) +
        (T2.embeddingDim : ℤ) * ((T1.L.card : ℤ) - 1) := by
  exact ⟨fiberProduct_cS T1 T2, fiberProduct_length T1 T2,
    fiberProduct_genus T1 T2, edim_fiberProduct T1 T2,
    fiberProduct_goodWilf T1 T2⟩

end FiberEdimFinal

end Wilf28
