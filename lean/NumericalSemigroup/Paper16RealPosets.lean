import NumericalSemigroup.Paper16RealPosetTables

namespace NumericalSemigroup
namespace Paper16

open Paper30Census

/-- Transport a finite poset to one of a certified family of Boolean tables. -/
theorem exists_orderIso_certifiedTable {n k : ℕ}
    (P : Type*) [Fintype P] [PartialOrder P] (hcard : Fintype.card P = n)
    (tables : Fin k → Table n) (valid : ∀ i, IsPosetTable (tables i))
    (enum : ∀ r, IsPosetTable r → ∃ i, TableIso r (tables i)) :
    ∃ i : Fin k, Nonempty (P ≃o TableCarrier ⟨tables i, valid i⟩) := by
  classical
  let e : P ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let r : Table n := fun a b => decide (e.symm a ≤ e.symm b)
  have hr : IsPosetTable r := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      simp [r]
    · intro a b c hab hbc
      simp only [r, decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc
    · intro a b hab hba
      simp only [r, decide_eq_true_eq] at hab hba
      exact e.symm.injective (le_antisymm hab hba)
  obtain ⟨i, σ, hσ⟩ := enum r hr
  refine ⟨i, ⟨{
    toEquiv := e.trans σ
    map_rel_iff' := ?_ }⟩⟩
  intro a b
  change tables i (σ (e a)) (σ (e b)) = true ↔ a ≤ b
  rw [← hσ (e a) (e b)]
  simp [r, e]

/-- Realisability is invariant under order isomorphism. -/
lemma realisable_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (h : Realisable P) (e : P ≃o Q) : Realisable Q := by
  rcases h with ⟨S, ⟨f⟩⟩
  exact ⟨S, ⟨f.trans e⟩⟩

/-- Realisability is equivalent on order-isomorphic types. -/
lemma realisable_iff_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : Realisable P ↔ Realisable Q :=
  ⟨fun h => realisable_of_orderIso h e,
    fun h => realisable_of_orderIso h e.symm⟩


/-- Minimality in an arbitrary partial order. -/
def IsMinimalElement (P : Type*) [PartialOrder P] (a : P) : Prop :=
  ∀ b : P, b ≤ a → b = a

/-- Existence of exactly one minimal element. -/
def HasUniqueMinimal (P : Type*) [PartialOrder P] : Prop :=
  ∃ a : P, IsMinimalElement P a ∧ ∀ b, IsMinimalElement P b → b = a

/-- Totality of a partial order. -/
def IsChainPoset (P : Type*) [PartialOrder P] : Prop :=
  ∀ a b : P, a ≤ b ∨ b ≤ a

instance {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (fun a b : P => a ≤ b)] (a : P) :
    Decidable (IsMinimalElement P a) := by
  unfold IsMinimalElement
  infer_instance

instance {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (fun a b : P => a ≤ b)] : Decidable (HasUniqueMinimal P) := by
  unfold HasUniqueMinimal
  infer_instance

instance {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableRel (fun a b : P => a ≤ b)] : Decidable (IsChainPoset P) := by
  unfold IsChainPoset
  infer_instance

/-- Order isomorphisms preserve minimality at corresponding points. -/
lemma isMinimalElement_orderIso_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (a : P) :
    IsMinimalElement P a ↔ IsMinimalElement Q (e a) := by
  constructor
  · intro ha b hb
    have hba : e.symm b ≤ a := by simpa using e.symm.monotone hb
    have heq : e.symm b = a := ha _ hba
    rw [← heq, e.apply_symm_apply]
  · intro ha b hb
    have heb : e b ≤ e a := e.monotone hb
    have heq : e b = e a := ha _ heb
    exact e.injective heq

/-- Order isomorphisms preserve the unique-minimum property. -/
lemma hasUniqueMinimal_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (h : HasUniqueMinimal P) : HasUniqueMinimal Q := by
  rcases h with ⟨a, ha, hunique⟩
  refine ⟨e a, (isMinimalElement_orderIso_iff e a).mp ha, ?_⟩
  intro b hb
  have hmin : IsMinimalElement P (e.symm b) := by
    rw [isMinimalElement_orderIso_iff e (e.symm b), e.apply_symm_apply]
    exact hb
  have heq : e.symm b = a := hunique _ hmin
  rw [← heq, e.apply_symm_apply]

/-- A unique minimal element of `Q(S)` forces the semigroup to have two
primitive generators and forces `Q(S)` to be a chain. -/
theorem chain_of_unique_minimal (S : NS) (h : HasUniqueMinimal (QType S)) :
    S.embeddingDim = 2 ∧ IsChainPoset (QType S) := by
  classical
  rcases h with ⟨a, ha, hunique⟩
  let amin : MinType (QType S) := ⟨a, ha⟩
  have hcard1 : Fintype.card (MinType (QType S)) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨amin, ?_⟩
    intro x
    apply Subtype.ext
    exact hunique x.1 x.2
  have hepos : 0 < S.embeddingDim := by
    exact Finset.card_pos.mpr ⟨S.mult, S.mult_mem_primitives⟩
  have he : S.embeddingDim = 2 := by
    rw [card_minType_QType] at hcard1
    omega
  refine ⟨he, ?_⟩
  have hcard : S.primitives.card = 2 := he
  obtain ⟨u, v, huv, hpr⟩ := Finset.card_eq_two.mp hcard
  have hm_mem : S.mult ∈ S.primitives := S.mult_mem_primitives
  rw [hpr] at hm_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
  obtain ⟨n, hn_ne, hpr'⟩ : ∃ n, n ≠ S.mult ∧ S.primitives = {S.mult, n} := by
    rcases hm_mem with hmu | hmv
    · refine ⟨v, ?_, ?_⟩
      · intro hvn
        apply huv
        rw [← hmu, hvn]
      · rw [hpr, hmu]
    · refine ⟨u, ?_, ?_⟩
      · intro hun
        apply huv
        rw [← hmv, hun]
      · rw [hpr, hmv, Finset.pair_comm]
  have hnprim : S.IsPrimitive n := by
    apply S.mem_primitives.mp
    rw [hpr']
    simp
  have hnS : n ∈ S := hnprim.1
  have hn_mul : ∀ c : ℕ, c * n ∈ S := by
    intro c
    induction c with
    | zero => simpa using S.zero_mem
    | succ c ih =>
        rw [Nat.succ_mul]
        exact S.add_mem ih hnS
  have hrepr : ∀ x, x ∈ S → ∃ aa bb : ℕ, x = aa * S.mult + bb * n := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
        intro hxS
        by_cases hx0 : x = 0
        · subst x
          exact ⟨0, 0, by ring⟩
        · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
          by_cases hprim : S.IsPrimitive x
          · have hxmem : x ∈ S.primitives := S.mem_primitives.mpr hprim
            rw [hpr'] at hxmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
            rcases hxmem with rfl | rfl
            · exact ⟨1, 0, by ring⟩
            · exact ⟨0, 1, by ring⟩
          · have hdecomp : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
              by_contra hno
              apply hprim
              refine ⟨hxS, hxpos, ?_⟩
              intro y z hy hz hypos hzpos hxyz
              exact hno ⟨y, z, hy, hz, hypos, hzpos, hxyz⟩
            obtain ⟨y, z, hyS, hzS, hypos, hzpos, hxyz⟩ := hdecomp
            obtain ⟨ay, b1, hyrep⟩ := ih y (by omega) hyS
            obtain ⟨az, bz, hzrep⟩ := ih z (by omega) hzS
            refine ⟨ay + az, b1 + bz, ?_⟩
            rw [hxyz, hyrep, hzrep]
            ring
  have hQrepr : ∀ x : QType S, ∃ bb : ℕ, x.1 = bb * n := by
    intro x
    obtain ⟨aa, bb, hx⟩ := hrepr x.1 (Q_val_mem x)
    refine ⟨bb, ?_⟩
    by_cases haa : aa = 0
    · subst aa
      simpa using hx
    · exfalso
      obtain ⟨a0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero haa
      have hsubmem : x.1 - S.mult ∈ S := by
        have hmem : a0 * S.mult + bb * n ∈ S :=
          S.add_mem (S.mul_mult_mem a0) (hn_mul bb)
        have heq : x.1 - S.mult = a0 * S.mult + bb * n := by
          rw [hx, Nat.succ_mul]
          omega
        rw [heq]
        exact hmem
      have hxA := (S.mem_apery).1 x.2.1
      rcases hxA.2 with hlt | hnot
      · have hmle := Q_val_ge_mult x
        omega
      · exact hnot hsubmem
  intro x y
  obtain ⟨i, hi⟩ := hQrepr x
  obtain ⟨j, hj⟩ := hQrepr y
  rcases le_total i j with hij | hji
  · left
    refine ⟨(j - i) * n, hn_mul _, ?_⟩
    rw [hi, hj, ← Nat.add_mul]
    congr 1
    omega
  · right
    refine ⟨(i - j) * n, hn_mul _, ?_⟩
    rw [hi, hj, ← Nat.add_mul]
    congr 1
    omega

/-- No non-chain poset with a unique minimum is realisable. -/
theorem not_realisable_of_unique_min_nonchain {P : Type*} [PartialOrder P]
    (hmin : HasUniqueMinimal P) (hchain : ¬ IsChainPoset P) : ¬ Realisable P := by
  rintro ⟨S, ⟨e⟩⟩
  have hQmin : HasUniqueMinimal (QType S) :=
    hasUniqueMinimal_orderIso e.symm hmin
  have hQchain := (chain_of_unique_minimal S hQmin).2
  apply hchain
  intro a b
  rcases hQchain (e.symm a) (e.symm b) with hab | hba
  · exact Or.inl (by simpa using e.monotone hab)
  · exact Or.inr (by simpa using e.monotone hba)


/-- Strict semigroup order on two Apéry-poset elements from its arithmetic
characterisation. -/
lemma qlt_of_val_lt_sub_mem {S : NS} {x y : QType S}
    (hlt : x.1 < y.1) (hmem : y.1 - x.1 ∈ S) : x < y := by
  apply lt_of_le_of_ne
  · exact (Qle_iff_sub_mem (Nat.le_of_lt hlt)).mpr hmem
  · intro heq
    have hv := congrArg Subtype.val heq
    omega

/-- The natural-number values strictly increase along the Apéry order. -/
lemma val_lt_of_qlt {S : NS} {x y : QType S} (h : x < y) : x.1 < y.1 := by
  have hle := SLe_le (le_of_lt h)
  apply lt_of_le_of_ne hle
  intro hv
  exact (ne_of_lt h) (Subtype.ext hv)

/-- The difference of two strictly comparable Apéry elements is again in
`Q(S)` (`lem:realbasic`, first part). -/
def differenceQ {S : NS} {x y : QType S} (hxy : x < y) : QType S := by
  have hsub : y.1 - x.1 ∈ S := (Qle_iff_sub_mem (Nat.le_of_lt (val_lt_of_qlt hxy))).mp
    (le_of_lt hxy)
  have hAp : S.IsApery (y.1 - x.1) :=
    NS.Paper16.isApery_sub_of_semigroupLE x.2.1 y.2.1
      ⟨Nat.le_of_lt (val_lt_of_qlt hxy), hsub⟩
  exact ⟨y.1 - x.1, (S.mem_apery).mpr hAp,
    Nat.ne_of_gt (Nat.sub_pos_of_lt (val_lt_of_qlt hxy))⟩

@[simp] lemma differenceQ_val {S : NS} {x y : QType S} (hxy : x < y) :
    (differenceQ hxy).1 = y.1 - x.1 := rfl

/-- A cover difference is a minimal Apéry element (`lem:realbasic`, second
part). -/
def coverDifferenceMin {S : NS} {x y : QType S} (hxy : x ⋖ y) :
    MinType (QType S) := by
  have hlt := val_lt_of_qlt hxy.lt
  have hsub : y.1 - x.1 ∈ S := (Qle_iff_sub_mem (Nat.le_of_lt hlt)).mp
    (le_of_lt hxy.lt)
  have hcov : NS.Paper16.IsCoverQ S x.1 y.1 := by
    refine ⟨x.2, y.2, ⟨hlt, hsub⟩, ?_⟩
    intro z hz hxz hzy
    let zq : QType S := ⟨z, hz⟩
    have hxq : x < zq := qlt_of_val_lt_sub_mem hxz.1 hxz.2
    have hzyq : zq < y := qlt_of_val_lt_sub_mem hzy.1 hzy.2
    exact hxy.2 hxq hzyq
  have hmin := NS.Paper16.isMinimalQ_sub_of_isCoverQ hcov
  refine ⟨differenceQ hxy.lt, ?_⟩
  intro z hz
  apply Subtype.ext
  apply hmin.2 z.1 z.2
  have hle : z.1 ≤ y.1 - x.1 := SLe_le hz
  exact ⟨hle, (Qle_iff_sub_mem hle).mp hz⟩

/-- The four non-chain unique-minimum representatives are not realisable. -/
theorem not_realisable_rep4_three : ¬ Realisable (TableCarrier (rep4 3)) :=
  not_realisable_of_unique_min_nonchain (by decide) (by decide)

theorem not_realisable_rep4_eight : ¬ Realisable (TableCarrier (rep4 8)) :=
  not_realisable_of_unique_min_nonchain (by decide) (by decide)

theorem not_realisable_rep4_ten : ¬ Realisable (TableCarrier (rep4 10)) :=
  not_realisable_of_unique_min_nonchain (by decide) (by decide)

theorem not_realisable_rep4_thirteen : ¬ Realisable (TableCarrier (rep4 13)) :=
  not_realisable_of_unique_min_nonchain (by decide) (by decide)


/-- Order isomorphisms preserve and reflect covering relations. -/
lemma covBy_orderIso_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {a b : P} : a ⋖ b ↔ e a ⋖ e b := by
  constructor
  · intro h
    refine ⟨(e.lt_iff_lt).mpr h.lt, ?_⟩
    intro z haz hzb
    apply h.2 (c := e.symm z)
    · apply (e.lt_iff_lt).mp
      simpa using haz
    · apply (e.lt_iff_lt).mp
      simpa using hzb
  · intro h
    refine ⟨(e.lt_iff_lt).mp h.lt, ?_⟩
    intro z haz hzb
    apply h.2 (c := e z)
    · exact (e.lt_iff_lt).mpr haz
    · exact (e.lt_iff_lt).mpr hzb

/-- `K_{2,2}` is not a realisable Apéry poset. -/
theorem not_realisable_rep4_nine : ¬ Realisable (TableCarrier (rep4 9)) := by
  rintro ⟨S, ⟨e⟩⟩
  let a : QType S := e.symm 0
  let b : QType S := e.symm 2
  let c : QType S := e.symm 1
  let d : QType S := e.symm 3
  have ea : e a = 0 := by simp [a]
  have eb : e b = 2 := by simp [b]
  have ec : e c = 1 := by simp [c]
  have ed : e d = 3 := by simp [d]
  have hab : a ≠ b := by
    intro h
    have he := congrArg e h
    rw [ea, eb] at he
    exact (by decide : (0 : TableCarrier (rep4 9)) ≠ 2) he
  have hcd : c ≠ d := by
    intro h
    have he := congrArg e h
    rw [ec, ed] at he
    exact (by decide : (1 : TableCarrier (rep4 9)) ≠ 3) he
  have hac : a ⋖ c := (covBy_orderIso_iff e).mpr (by simpa [ea, ec] using
    (show (0 : TableCarrier (rep4 9)) ⋖ 1 by decide))
  have hbc : b ⋖ c := (covBy_orderIso_iff e).mpr (by simpa [eb, ec] using
    (show (2 : TableCarrier (rep4 9)) ⋖ 1 by decide))
  have had : a ⋖ d := (covBy_orderIso_iff e).mpr (by simpa [ea, ed] using
    (show (0 : TableCarrier (rep4 9)) ⋖ 3 by decide))
  have hbd : b ⋖ d := (covBy_orderIso_iff e).mpr (by simpa [eb, ed] using
    (show (2 : TableCarrier (rep4 9)) ⋖ 3 by decide))
  have minimal_cases (z : MinType (QType S)) : e z.1 = 0 ∨ e z.1 = 2 := by
    have hmin : IsMinimalElement (TableCarrier (rep4 9)) (e z.1) :=
      (isMinimalElement_orderIso_iff e z.1).mp z.2
    have huAll : ∀ u : TableCarrier (rep4 9), u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
      decide
    rcases huAll (e z.1) with h0 | h1 | h2 | h3
    · exact Or.inl h0
    · exfalso
      have hle : (0 : TableCarrier (rep4 9)) ≤ e z.1 := by rw [h1]; decide
      have heq := hmin 0 hle
      rw [h1] at heq
      exact (by decide : (0 : TableCarrier (rep4 9)) ≠ 1) heq
    · exact Or.inr h2
    · exfalso
      have hle : (0 : TableCarrier (rep4 9)) ≤ e z.1 := by rw [h3]; decide
      have heq := hmin 0 hle
      rw [h3] at heq
      exact (by decide : (0 : TableCarrier (rep4 9)) ≠ 3) heq
  have diff_cases {x y : QType S} (hxy : x ⋖ y) :
      y.1 - x.1 = a.1 ∨ y.1 - x.1 = b.1 := by
    have hm := minimal_cases (coverDifferenceMin hxy)
    change e (differenceQ hxy.lt) = 0 ∨ e (differenceQ hxy.lt) = 2 at hm
    rcases hm with h0 | h2
    · left
      have heq : differenceQ hxy.lt = a := e.injective (h0.trans ea.symm)
      exact congrArg Subtype.val heq
    · right
      have heq : differenceQ hxy.lt = b := e.injective (h2.trans eb.symm)
      exact congrArg Subtype.val heq
  have upper_sum {x : QType S} (hax : a ⋖ x) (hbx : b ⋖ x) :
      x.1 = a.1 + b.1 := by
    have hale := Nat.le_of_lt (val_lt_of_qlt hax.lt)
    have hble := Nat.le_of_lt (val_lt_of_qlt hbx.lt)
    have hAB : a.1 ≠ b.1 := by
      intro h
      exact hab (Subtype.ext h)
    rcases diff_cases hax with ha' | ha' <;> rcases diff_cases hbx with hb' | hb'
    · exfalso; omega
    · exfalso; omega
    · omega
    · exfalso; omega
  have hc := upper_sum hac hbc
  have hd := upper_sum had hbd
  apply hcd
  apply Subtype.ext
  omega


/-- The disjoint union of `Λ` and an isolated point is not realisable. -/
theorem not_realisable_rep4_two : ¬ Realisable (TableCarrier (rep4 2)) := by
  rintro ⟨S, ⟨e⟩⟩
  let b : QType S := e.symm 0
  let c : QType S := e.symm 1
  let a : QType S := e.symm 2
  let d : QType S := e.symm 3
  have eb : e b = 0 := by simp [b]
  have ec : e c = 1 := by simp [c]
  have ea : e a = 2 := by simp [a]
  have ed : e d = 3 := by simp [d]
  have hcd : c ≠ d := by
    intro h
    have he := congrArg e h
    rw [ec, ed] at he
    exact (by decide : (1 : TableCarrier (rep4 2)) ≠ 3) he
  have hac : a ⋖ c := (covBy_orderIso_iff e).mpr (by simpa [ea, ec] using
    (show (2 : TableCarrier (rep4 2)) ⋖ 1 by decide))
  have had : a ⋖ d := (covBy_orderIso_iff e).mpr (by simpa [ea, ed] using
    (show (2 : TableCarrier (rep4 2)) ⋖ 3 by decide))
  have minimal_cases (z : MinType (QType S)) : e z.1 = 0 ∨ e z.1 = 2 := by
    have hmin : IsMinimalElement (TableCarrier (rep4 2)) (e z.1) :=
      (isMinimalElement_orderIso_iff e z.1).mp z.2
    have huAll : ∀ u : TableCarrier (rep4 2), u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
      decide
    rcases huAll (e z.1) with h0 | h1 | h2 | h3
    · exact Or.inl h0
    · exfalso
      have hle : (2 : TableCarrier (rep4 2)) ≤ e z.1 := by rw [h1]; decide
      have heq := hmin 2 hle
      rw [h1] at heq
      exact (by decide : (2 : TableCarrier (rep4 2)) ≠ 1) heq
    · exact Or.inr h2
    · exfalso
      have hle : (2 : TableCarrier (rep4 2)) ≤ e z.1 := by rw [h3]; decide
      have heq := hmin 2 hle
      rw [h3] at heq
      exact (by decide : (2 : TableCarrier (rep4 2)) ≠ 3) heq
  have diff_cases {x y : QType S} (hxy : x ⋖ y) :
      y.1 - x.1 = a.1 ∨ y.1 - x.1 = b.1 := by
    have hm := minimal_cases (coverDifferenceMin hxy)
    change e (differenceQ hxy.lt) = 0 ∨ e (differenceQ hxy.lt) = 2 at hm
    rcases hm with h0 | h2
    · right
      have heq : differenceQ hxy.lt = b := e.injective (h0.trans eb.symm)
      exact congrArg Subtype.val heq
    · left
      have heq : differenceQ hxy.lt = a := e.injective (h2.trans ea.symm)
      exact congrArg Subtype.val heq
  have sum_false {x : QType S} (hx : e x = 1 ∨ e x = 3)
      (hsum : x.1 = a.1 + b.1) : False := by
    have hblt : b.1 < x.1 := by
      have ha := Q_val_pos a
      omega
    have hsub : x.1 - b.1 = a.1 := by omega
    have hbx : b < x := qlt_of_val_lt_sub_mem hblt (hsub ▸ Q_val_mem a)
    have ht := (e.lt_iff_lt).mpr hbx
    rw [eb] at ht
    rcases hx with h1 | h3
    · rw [h1] at ht
      exact (by decide : ¬ (0 : TableCarrier (rep4 2)) < 1) ht
    · rw [h3] at ht
      exact (by decide : ¬ (0 : TableCarrier (rep4 2)) < 3) ht
  have hcle := Nat.le_of_lt (val_lt_of_qlt hac.lt)
  have hdle := Nat.le_of_lt (val_lt_of_qlt had.lt)
  rcases diff_cases hac with hc | hc
  · rcases diff_cases had with hd | hd
    · apply hcd
      apply Subtype.ext
      omega
    · exact sum_false (Or.inr ed) (by omega)
  · exact sum_false (Or.inl ec) (by omega)


/-- The fork with two minima below a common element below a top is not
realisable. -/
theorem not_realisable_rep4_fourteen : ¬ Realisable (TableCarrier (rep4 14)) := by
  rintro ⟨S, ⟨e⟩⟩
  let a : QType S := e.symm 0
  let c : QType S := e.symm 1
  let d : QType S := e.symm 2
  let b : QType S := e.symm 3
  have ea : e a = 0 := by simp [a]
  have ec : e c = 1 := by simp [c]
  have ed : e d = 2 := by simp [d]
  have eb : e b = 3 := by simp [b]
  have hab : a ≠ b := by
    intro h
    have he := congrArg e h
    rw [ea, eb] at he
    exact (by decide : (0 : TableCarrier (rep4 14)) ≠ 3) he
  have hac : a ⋖ c := (covBy_orderIso_iff e).mpr (by simpa [ea, ec] using
    (show (0 : TableCarrier (rep4 14)) ⋖ 1 by decide))
  have hbc : b ⋖ c := (covBy_orderIso_iff e).mpr (by simpa [eb, ec] using
    (show (3 : TableCarrier (rep4 14)) ⋖ 1 by decide))
  have hcd : c ⋖ d := (covBy_orderIso_iff e).mpr (by simpa [ec, ed] using
    (show (1 : TableCarrier (rep4 14)) ⋖ 2 by decide))
  have had : a < d := (e.lt_iff_lt).mp (by simpa [ea, ed] using
    (show (0 : TableCarrier (rep4 14)) < 2 by decide))
  have hbd : b < d := (e.lt_iff_lt).mp (by simpa [eb, ed] using
    (show (3 : TableCarrier (rep4 14)) < 2 by decide))
  have hnab : ¬ a < b := by
    intro h
    have ht := (e.lt_iff_lt).mpr h
    rw [ea, eb] at ht
    exact (by decide : ¬ (0 : TableCarrier (rep4 14)) < 3) ht
  have hnba : ¬ b < a := by
    intro h
    have ht := (e.lt_iff_lt).mpr h
    rw [eb, ea] at ht
    exact (by decide : ¬ (3 : TableCarrier (rep4 14)) < 0) ht
  have minimal_cases (z : MinType (QType S)) : e z.1 = 0 ∨ e z.1 = 3 := by
    have hmin : IsMinimalElement (TableCarrier (rep4 14)) (e z.1) :=
      (isMinimalElement_orderIso_iff e z.1).mp z.2
    have huAll : ∀ u : TableCarrier (rep4 14), u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
      decide
    rcases huAll (e z.1) with h0 | h1 | h2 | h3
    · exact Or.inl h0
    · exfalso
      have hle : (0 : TableCarrier (rep4 14)) ≤ e z.1 := by rw [h1]; decide
      have heq := hmin 0 hle
      rw [h1] at heq
      exact (by decide : (0 : TableCarrier (rep4 14)) ≠ 1) heq
    · exfalso
      have hle : (0 : TableCarrier (rep4 14)) ≤ e z.1 := by rw [h2]; decide
      have heq := hmin 0 hle
      rw [h2] at heq
      exact (by decide : (0 : TableCarrier (rep4 14)) ≠ 2) heq
    · exact Or.inr h3
  have diff_cases {x y : QType S} (hxy : x ⋖ y) :
      y.1 - x.1 = a.1 ∨ y.1 - x.1 = b.1 := by
    have hm := minimal_cases (coverDifferenceMin hxy)
    change e (differenceQ hxy.lt) = 0 ∨ e (differenceQ hxy.lt) = 3 at hm
    rcases hm with h0 | h3
    · left
      have heq : differenceQ hxy.lt = a := e.injective (h0.trans ea.symm)
      exact congrArg Subtype.val heq
    · right
      have heq : differenceQ hxy.lt = b := e.injective (h3.trans eb.symm)
      exact congrArg Subtype.val heq
  have hc : c.1 = a.1 + b.1 := by
    have hale := Nat.le_of_lt (val_lt_of_qlt hac.lt)
    have hble := Nat.le_of_lt (val_lt_of_qlt hbc.lt)
    have hAB : a.1 ≠ b.1 := by
      intro h
      exact hab (Subtype.ext h)
    rcases diff_cases hac with ha' | ha' <;> rcases diff_cases hbc with hb' | hb'
    · exfalso; omega
    · exfalso; omega
    · omega
    · exfalso; omega
  have element_cases (q : QType S) : q = a ∨ q = b ∨ q = c ∨ q = d := by
    have huAll : ∀ u : TableCarrier (rep4 14), u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
      decide
    rcases huAll (e q) with h0 | h1 | h2 | h3
    · exact Or.inl (e.injective (h0.trans ea.symm))
    · exact Or.inr (Or.inr (Or.inl (e.injective (h1.trans ec.symm))))
    · exact Or.inr (Or.inr (Or.inr (e.injective (h2.trans ed.symm))))
    · exact Or.inr (Or.inl (e.injective (h3.trans eb.symm)))
  have double_a_not_old (hdval : d.1 = 2 * a.1 + b.1)
      {q : QType S} (hq : q.1 = 2 * a.1) : False := by
    have ha := Q_val_pos a
    have hb := Q_val_pos b
    rcases element_cases q with rfl | rfl | rfl | rfl
    · omega
    · apply hnab
      apply qlt_of_val_lt_sub_mem (by omega)
      have hsub : b.1 - a.1 = a.1 := by omega
      rw [hsub]
      exact Q_val_mem a
    · apply hab
      apply Subtype.ext
      omega
    · omega
  have double_b_not_old (hdval : d.1 = 2 * b.1 + a.1)
      {q : QType S} (hq : q.1 = 2 * b.1) : False := by
    have ha := Q_val_pos a
    have hb := Q_val_pos b
    rcases element_cases q with rfl | rfl | rfl | rfl
    · apply hnba
      apply qlt_of_val_lt_sub_mem (by omega)
      have hsub : a.1 - b.1 = b.1 := by omega
      rw [hsub]
      exact Q_val_mem b
    · omega
    · apply hab
      apply Subtype.ext
      omega
    · omega
  have hdc := diff_cases hcd
  have hcle := Nat.le_of_lt (val_lt_of_qlt hcd.lt)
  rcases hdc with hd | hd
  · have hdval : d.1 = 2 * a.1 + b.1 := by omega
    have hq : (differenceQ hbd).1 = 2 * a.1 := by
      simp only [differenceQ_val]
      omega
    exact double_a_not_old hdval hq
  · have hdval : d.1 = 2 * b.1 + a.1 := by omega
    have hq : (differenceQ had).1 = 2 * b.1 := by
      simp only [differenceQ_val]
      omega
    exact double_b_not_old hdval hq


namespace KunzRealisation

noncomputable section

variable (k : List ℕ) (hk : IsKunzList 5 k)

/-- The multiplicity-five semigroup attached to a Kunz vector. -/
abbrev S : NS := nsOfCode 5 k hk

/-- The residue of an Apéry element, viewed modulo the literal five. -/
def residue (x : QType (S k hk)) : Fin (S k hk).mult :=
  ⟨x.1 % 5, by rw [nsOfCode_mult]; exact Nat.mod_lt _ (by norm_num)⟩

lemma residue_val (x : QType (S k hk)) : (residue k hk x).1 = x.1 % 5 := rfl

lemma eq_aperyRep_residue (x : QType (S k hk)) :
    x.1 = (S k hk).aperyRep (residue k hk x) := by
  have h := (S k hk).eq_aperyRep_of_mem_apery x.2.1
  simpa only [residue, nsOfCode_mult] using h

lemma residue_ne_zero (x : QType (S k hk)) : (residue k hk x).1 ≠ 0 := by
  intro hzero
  have hr0 : residue k hk x = ⟨0, (S k hk).mult_pos⟩ := by
    apply Fin.ext
    exact hzero
  have hx0 : x.1 = 0 := by
    rw [eq_aperyRep_residue k hk x, hr0, (S k hk).aperyRep_zero]
  exact x.2.2 hx0

/-- The zero-based index `1,2,3,4 ↦ 0,1,2,3`. -/
def index (x : QType (S k hk)) : Fin 4 :=
  ⟨(residue k hk x).1 - 1, by
    have hr : (residue k hk x).1 < 5 := by
      simpa only [nsOfCode_mult] using (residue k hk x).2
    have hne := residue_ne_zero k hk x
    omega⟩

lemma index_add_one (x : QType (S k hk)) :
    (index k hk x).1 + 1 = (residue k hk x).1 := by
  have hne := residue_ne_zero k hk x
  simp [index]
  omega

lemma index_injective : Function.Injective (index k hk) := by
  intro x y hxy
  apply Subtype.ext
  have hmod : (residue k hk x).1 = (residue k hk y).1 := by
    have h := congrArg Fin.val hxy
    have hx := index_add_one k hk x
    have hy := index_add_one k hk y
    change (index k hk x).1 = (index k hk y).1 at h
    omega
  have hr : residue k hk x = residue k hk y := Fin.ext hmod
  calc
    x.1 = (S k hk).aperyRep (residue k hk x) := eq_aperyRep_residue k hk x
    _ = (S k hk).aperyRep (residue k hk y) := by rw [hr]
    _ = y.1 := (eq_aperyRep_residue k hk y).symm

/-- The residue index is an equivalence, by finiteness and cardinality. -/
def indexEquiv : QType (S k hk) ≃ Fin 4 :=
  Equiv.ofBijective (index k hk) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨index_injective k hk, by
      rw [Q_card, nsOfCode_mult]
      simp⟩

/-- The Apéry value attached to one of the four nonzero residues. -/
def value (i : Fin 4) : ℕ := Xget 5 k (i.1 + 1)

lemma value_mod (i : Fin 4) : value k i % 5 = i.1 + 1 := by
  exact Xget_mod 5 k (by norm_num) (by omega)

lemma eq_value (x : QType (S k hk)) : x.1 = value k (index k hk x) := by
  calc
    x.1 = (S k hk).aperyRep (residue k hk x) := eq_aperyRep_residue k hk x
    _ = Xget 5 k (residue k hk x).1 := nsOfCode_aperyRep 5 k hk (residue k hk x)
    _ = value k (index k hk x) := by rw [value, index_add_one]

/-- Boolean semigroup order on the four residue indices. -/
def leBool (i j : Fin 4) : Bool :=
  decide (value k i ≤ value k j ∧
    Xget 5 k ((value k j - value k i) % 5) ≤ value k j - value k i)

/-- The Boolean relation is exactly the Apéry order. -/
lemma le_iff_leBool (x y : QType (S k hk)) :
    x ≤ y ↔ leBool k (index k hk x) (index k hk y) = true := by
  simp only [leBool, decide_eq_true_eq]
  rw [← eq_value k hk x, ← eq_value k hk y]
  constructor
  · intro h
    have hle : x.1 ≤ y.1 := SLe_le h
    have hmem : y.1 - x.1 ∈ S k hk := (Qle_iff_sub_mem hle).mp h
    exact ⟨hle, hmem⟩
  · intro h
    apply (Qle_iff_sub_mem h.1).mpr
    exact h.2

/-- The Boolean Kunz table on four nonzero residues. -/
def table : Table 4 := leBool k

/-- Transport a Kunz semigroup to its explicitly identified representative. -/
def orderIso (i : Fin 16) (ht : table k = tables4 i) :
    QType (S k hk) ≃o TableCarrier (rep4 i) where
  toEquiv := indexEquiv k hk
  map_rel_iff' := by
    intro x y
    change tables4 i (index k hk x) (index k hk y) = true ↔ x ≤ y
    rw [← ht]
    exact (le_iff_leBool k hk x y).symm

include hk

/-- A Kunz vector whose table is representative `i` realises that poset. -/
theorem realisable (i : Fin 16) (ht : table k = tables4 i) :
    Realisable (TableCarrier (rep4 i)) :=
  ⟨S k hk, ⟨orderIso k hk i ht⟩⟩

end

end KunzRealisation

/-- The first positive witness `(1,1,1,1)`. -/
def kunz0 : List ℕ := [1, 1, 1, 1]

lemma kunz0_valid : IsKunzList 5 kunz0 :=
  ((validKunz_eq_true_iff 5 kunz0).mp (by decide)).1

theorem realisable_rep4_zero : Realisable (TableCarrier (rep4 0)) :=
  KunzRealisation.realisable kunz0 kunz0_valid 0 (by decide)


/-- The remaining eight positive Kunz witnesses from the paper. -/
def kunz1 : List ℕ := [1, 2, 1, 1]
def kunz4 : List ℕ := [1, 1, 2, 1]
def kunz5 : List ℕ := [1, 2, 3, 2]
def kunz6 : List ℕ := [3, 1, 1, 2]
def kunz7 : List ℕ := [1, 1, 2, 2]
def kunz11 : List ℕ := [1, 1, 1, 2]
def kunz12 : List ℕ := [1, 2, 3, 1]
def kunz15 : List ℕ := [1, 2, 3, 4]

lemma kunz1_valid : IsKunzList 5 kunz1 :=
  ((validKunz_eq_true_iff 5 kunz1).mp (by decide)).1
lemma kunz4_valid : IsKunzList 5 kunz4 :=
  ((validKunz_eq_true_iff 5 kunz4).mp (by decide)).1
lemma kunz5_valid : IsKunzList 5 kunz5 :=
  ((validKunz_eq_true_iff 5 kunz5).mp (by decide)).1
lemma kunz6_valid : IsKunzList 5 kunz6 :=
  ((validKunz_eq_true_iff 5 kunz6).mp (by decide)).1
lemma kunz7_valid : IsKunzList 5 kunz7 :=
  ((validKunz_eq_true_iff 5 kunz7).mp (by decide)).1
lemma kunz11_valid : IsKunzList 5 kunz11 :=
  ((validKunz_eq_true_iff 5 kunz11).mp (by decide)).1
lemma kunz12_valid : IsKunzList 5 kunz12 :=
  ((validKunz_eq_true_iff 5 kunz12).mp (by decide)).1
lemma kunz15_valid : IsKunzList 5 kunz15 :=
  ((validKunz_eq_true_iff 5 kunz15).mp (by decide)).1

theorem realisable_rep4_one : Realisable (TableCarrier (rep4 1)) :=
  KunzRealisation.realisable kunz1 kunz1_valid 1 (by decide)
theorem realisable_rep4_four : Realisable (TableCarrier (rep4 4)) :=
  KunzRealisation.realisable kunz4 kunz4_valid 4 (by decide)
theorem realisable_rep4_five : Realisable (TableCarrier (rep4 5)) :=
  KunzRealisation.realisable kunz5 kunz5_valid 5 (by decide)
theorem realisable_rep4_six : Realisable (TableCarrier (rep4 6)) :=
  KunzRealisation.realisable kunz6 kunz6_valid 6 (by decide)
theorem realisable_rep4_seven : Realisable (TableCarrier (rep4 7)) :=
  KunzRealisation.realisable kunz7 kunz7_valid 7 (by decide)
theorem realisable_rep4_eleven : Realisable (TableCarrier (rep4 11)) :=
  KunzRealisation.realisable kunz11 kunz11_valid 11 (by decide)
theorem realisable_rep4_twelve : Realisable (TableCarrier (rep4 12)) :=
  KunzRealisation.realisable kunz12 kunz12_valid 12 (by decide)
theorem realisable_rep4_fifteen : Realisable (TableCarrier (rep4 15)) :=
  KunzRealisation.realisable kunz15 kunz15_valid 15 (by decide)


namespace SmallKunz

noncomputable section

variable (n : ℕ) (k : List ℕ) (hk : IsKunzList (n + 1) k)

abbrev S : NS := nsOfCode (n + 1) k hk

def residue (x : QType (S n k hk)) : Fin (S n k hk).mult :=
  ⟨x.1 % (n + 1), by rw [nsOfCode_mult]; exact Nat.mod_lt _ (Nat.succ_pos n)⟩

lemma eq_aperyRep_residue (x : QType (S n k hk)) :
    x.1 = (S n k hk).aperyRep (residue n k hk x) := by
  have h := (S n k hk).eq_aperyRep_of_mem_apery x.2.1
  simpa only [residue, nsOfCode_mult] using h

lemma residue_ne_zero (x : QType (S n k hk)) : (residue n k hk x).1 ≠ 0 := by
  intro hzero
  have hr0 : residue n k hk x = ⟨0, (S n k hk).mult_pos⟩ := Fin.ext hzero
  have hx0 : x.1 = 0 := by
    rw [eq_aperyRep_residue n k hk x, hr0, (S n k hk).aperyRep_zero]
  exact x.2.2 hx0

def index (x : QType (S n k hk)) : Fin n :=
  ⟨(residue n k hk x).1 - 1, by
    have hr : (residue n k hk x).1 < n + 1 := by
      simpa only [nsOfCode_mult] using (residue n k hk x).2
    have hne := residue_ne_zero n k hk x
    omega⟩

lemma index_add_one (x : QType (S n k hk)) :
    (index n k hk x).1 + 1 = (residue n k hk x).1 := by
  have hne := residue_ne_zero n k hk x
  simp [index]
  omega

lemma index_injective : Function.Injective (index n k hk) := by
  intro x y hxy
  apply Subtype.ext
  have hmod : (residue n k hk x).1 = (residue n k hk y).1 := by
    have h := congrArg Fin.val hxy
    have hx := index_add_one n k hk x
    have hy := index_add_one n k hk y
    change (index n k hk x).1 = (index n k hk y).1 at h
    omega
  have hr : residue n k hk x = residue n k hk y := Fin.ext hmod
  calc
    x.1 = (S n k hk).aperyRep (residue n k hk x) := eq_aperyRep_residue n k hk x
    _ = (S n k hk).aperyRep (residue n k hk y) := by rw [hr]
    _ = y.1 := (eq_aperyRep_residue n k hk y).symm

def indexEquiv : QType (S n k hk) ≃ Fin n :=
  Equiv.ofBijective (index n k hk) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨index_injective n k hk, by
      rw [Q_card, nsOfCode_mult]
      simp⟩

def value (i : Fin n) : ℕ := Xget (n + 1) k (i.1 + 1)

lemma value_mod (i : Fin n) : value n k i % (n + 1) = i.1 + 1 := by
  exact Xget_mod (n + 1) k (Nat.succ_pos n) (by omega)

lemma eq_value (x : QType (S n k hk)) : x.1 = value n k (index n k hk x) := by
  calc
    x.1 = (S n k hk).aperyRep (residue n k hk x) := eq_aperyRep_residue n k hk x
    _ = Xget (n + 1) k (residue n k hk x).1 :=
      nsOfCode_aperyRep (n + 1) k hk (residue n k hk x)
    _ = value n k (index n k hk x) := by rw [value, index_add_one]

def leBool (i j : Fin n) : Bool :=
  decide (value n k i ≤ value n k j ∧
    Xget (n + 1) k ((value n k j - value n k i) % (n + 1)) ≤ value n k j - value n k i)

lemma le_iff_leBool (x y : QType (S n k hk)) :
    x ≤ y ↔ leBool n k (index n k hk x) (index n k hk y) = true := by
  simp only [leBool, decide_eq_true_eq]
  rw [← eq_value n k hk x, ← eq_value n k hk y]
  constructor
  · intro h
    have hle : x.1 ≤ y.1 := SLe_le h
    have hmem : y.1 - x.1 ∈ S n k hk := (Qle_iff_sub_mem hle).mp h
    exact ⟨hle, hmem⟩
  · intro h
    apply (Qle_iff_sub_mem h.1).mpr
    exact h.2

def table : Table n := leBool n k

def orderIso (C : CertifiedTable n) (ht : table n k = C.table) :
    QType (S n k hk) ≃o TableCarrier C where
  toEquiv := indexEquiv n k hk
  map_rel_iff' := by
    intro x y
    change C.table (index n k hk x) (index n k hk y) = true ↔ x ≤ y
    rw [← ht]
    exact (le_iff_leBool n k hk x y).symm

include hk in
theorem realisable (C : CertifiedTable n) (ht : table n k = C.table) :
    Realisable (TableCarrier C) :=
  ⟨S n k hk, ⟨orderIso n k hk C ht⟩⟩

end

end SmallKunz

/-- Positive Kunz vectors in multiplicities two, three and four. -/
def small1 : List ℕ := [1]
def small20 : List ℕ := [1, 1]
def small21 : List ℕ := [1, 2]
def small30 : List ℕ := [1, 1, 1]
def small31 : List ℕ := [1, 2, 1]
def small33 : List ℕ := [1, 1, 2]
def small34 : List ℕ := [1, 2, 3]

lemma small1_valid : IsKunzList 2 small1 :=
  ((validKunz_eq_true_iff 2 small1).mp (by decide)).1
lemma small20_valid : IsKunzList 3 small20 :=
  ((validKunz_eq_true_iff 3 small20).mp (by decide)).1
lemma small21_valid : IsKunzList 3 small21 :=
  ((validKunz_eq_true_iff 3 small21).mp (by decide)).1
lemma small30_valid : IsKunzList 4 small30 :=
  ((validKunz_eq_true_iff 4 small30).mp (by decide)).1
lemma small31_valid : IsKunzList 4 small31 :=
  ((validKunz_eq_true_iff 4 small31).mp (by decide)).1
lemma small33_valid : IsKunzList 4 small33 :=
  ((validKunz_eq_true_iff 4 small33).mp (by decide)).1
lemma small34_valid : IsKunzList 4 small34 :=
  ((validKunz_eq_true_iff 4 small34).mp (by decide)).1

theorem realisable_rep1_zero : Realisable (TableCarrier (rep1 0)) :=
  SmallKunz.realisable 1 small1 small1_valid (rep1 0) (by decide)
theorem realisable_rep2_zero : Realisable (TableCarrier (rep2 0)) :=
  SmallKunz.realisable 2 small20 small20_valid (rep2 0) (by decide)
theorem realisable_rep2_one : Realisable (TableCarrier (rep2 1)) :=
  SmallKunz.realisable 2 small21 small21_valid (rep2 1) (by decide)
theorem realisable_rep3_zero : Realisable (TableCarrier (rep3 0)) :=
  SmallKunz.realisable 3 small30 small30_valid (rep3 0) (by decide)
theorem realisable_rep3_one : Realisable (TableCarrier (rep3 1)) :=
  SmallKunz.realisable 3 small31 small31_valid (rep3 1) (by decide)
theorem realisable_rep3_three : Realisable (TableCarrier (rep3 3)) :=
  SmallKunz.realisable 3 small33 small33_valid (rep3 3) (by decide)
theorem realisable_rep3_four : Realisable (TableCarrier (rep3 4)) :=
  SmallKunz.realisable 3 small34 small34_valid (rep3 4) (by decide)

/-- The unique excluded poset below size four. -/
theorem not_realisable_rep3_two : ¬ Realisable (TableCarrier (rep3 2)) :=
  not_realisable_of_unique_min_nonchain (by decide) (by decide)


/-- Boolean markers for the realisable representatives. -/
def good1 : Fin 1 → Bool := ![true]
def good2 : Fin 2 → Bool := ![true, true]
def good3 : Fin 5 → Bool := ![true, true, false, true, true]
def good4 : Fin 16 → Bool :=
  ![true, true, false, false, true, true, true, true,
    false, false, false, true, true, false, false, true]

/-- The finite sets of good representatives. -/
def goodIndices1 : Finset (Fin 1) := Finset.univ.filter (fun i => good1 i = true)
def goodIndices2 : Finset (Fin 2) := Finset.univ.filter (fun i => good2 i = true)
def goodIndices3 : Finset (Fin 5) := Finset.univ.filter (fun i => good3 i = true)
def goodIndices4 : Finset (Fin 16) := Finset.univ.filter (fun i => good4 i = true)

/-- Exact realisability status of every representative. -/
theorem realisable_rep1_iff (i : Fin 1) :
    Realisable (TableCarrier (rep1 i)) ↔ good1 i = true := by
  fin_cases i
  exact iff_of_true realisable_rep1_zero (by decide)

theorem realisable_rep2_iff (i : Fin 2) :
    Realisable (TableCarrier (rep2 i)) ↔ good2 i = true := by
  fin_cases i
  · exact iff_of_true realisable_rep2_zero (by decide)
  · exact iff_of_true realisable_rep2_one (by decide)

theorem realisable_rep3_iff (i : Fin 5) :
    Realisable (TableCarrier (rep3 i)) ↔ good3 i = true := by
  fin_cases i
  · exact iff_of_true realisable_rep3_zero (by decide)
  · exact iff_of_true realisable_rep3_one (by decide)
  · exact iff_of_false not_realisable_rep3_two (by decide)
  · exact iff_of_true realisable_rep3_three (by decide)
  · exact iff_of_true realisable_rep3_four (by decide)

theorem realisable_rep4_iff (i : Fin 16) :
    Realisable (TableCarrier (rep4 i)) ↔ good4 i = true := by
  fin_cases i
  · exact iff_of_true realisable_rep4_zero (by decide)
  · exact iff_of_true realisable_rep4_one (by decide)
  · exact iff_of_false not_realisable_rep4_two (by decide)
  · exact iff_of_false not_realisable_rep4_three (by decide)
  · exact iff_of_true realisable_rep4_four (by decide)
  · exact iff_of_true realisable_rep4_five (by decide)
  · exact iff_of_true realisable_rep4_six (by decide)
  · exact iff_of_true realisable_rep4_seven (by decide)
  · exact iff_of_false not_realisable_rep4_eight (by decide)
  · exact iff_of_false not_realisable_rep4_nine (by decide)
  · exact iff_of_false not_realisable_rep4_ten (by decide)
  · exact iff_of_true realisable_rep4_eleven (by decide)
  · exact iff_of_true realisable_rep4_twelve (by decide)
  · exact iff_of_false not_realisable_rep4_thirteen (by decide)
  · exact iff_of_false not_realisable_rep4_fourteen (by decide)
  · exact iff_of_true realisable_rep4_fifteen (by decide)

/-- A family of tables classifies realisability when every poset is
represented and the good markers are exactly the realisable ones. -/
def IsRealisableClassification {n k : ℕ} (tables : Fin k → Table n)
    (valid : ∀ i, IsPosetTable (tables i)) (good : Fin k → Bool) : Prop :=
  ∀ (P : Type*) [Fintype P] [PartialOrder P], Fintype.card P = n →
    (Realisable P ↔ ∃ i : Fin k,
      Nonempty (P ≃o TableCarrier ⟨tables i, valid i⟩) ∧ good i = true)

/-- The generic classification proof, given table enumeration and the status
of each representative. -/
theorem isRealisableClassification_of {n k : ℕ} (tables : Fin k → Table n)
    (valid : ∀ i, IsPosetTable (tables i)) (good : Fin k → Bool)
    (enum : ∀ r, IsPosetTable r → ∃ i, TableIso r (tables i))
    (hstatus : ∀ i, Realisable (TableCarrier ⟨tables i, valid i⟩) ↔ good i = true) :
    IsRealisableClassification tables valid good := by
  intro P _ _ hcard
  constructor
  · intro hreal
    obtain ⟨i, ⟨e⟩⟩ := exists_orderIso_certifiedTable P hcard tables valid enum
    refine ⟨i, ⟨e⟩, ?_⟩
    apply (hstatus i).mp
    exact (realisable_iff_orderIso e).mp hreal
  · rintro ⟨i, ⟨e⟩, hgood⟩
    have hrep : Realisable (TableCarrier ⟨tables i, valid i⟩) :=
      (hstatus i).mpr hgood
    exact (realisable_iff_orderIso e).mpr hrep

/-- A certified table family is complete: every finite poset of the
corresponding cardinality is order-isomorphic to one of its representatives. -/
def CompleteFamily {n k : ℕ} (tables : Fin k → Table n)
    (valid : ∀ i, IsPosetTable (tables i)) : Prop :=
  ∀ (P : Type*) [Fintype P] [PartialOrder P], Fintype.card P = n →
    ∃ i : Fin k, Nonempty (P ≃o TableCarrier ⟨tables i, valid i⟩)

/-- Table enumeration proves completeness for arbitrary finite posets. -/
theorem completeFamily_of_enum {n k : ℕ} (tables : Fin k → Table n)
    (valid : ∀ i, IsPosetTable (tables i))
    (enum : ∀ r, IsPosetTable r → ∃ i, TableIso r (tables i)) :
    CompleteFamily tables valid := by
  intro P _ _ hcard
  exact exists_orderIso_certifiedTable P hcard tables valid enum

/-- A table family has no duplicate isomorphism classes. -/
def PairwiseNonisomorphic {n k : ℕ} (tables : Fin k → Table n) : Prop :=
  ∀ i j, TableIso (tables i) (tables j) → i = j

instance {n k : ℕ} (tables : Fin k → Table n) :
    Decidable (PairwiseNonisomorphic tables) := by
  unfold PairwiseNonisomorphic
  infer_instance

/-- Pairwise non-isomorphism of the complete representatives. -/
theorem tables1_pairwise : PairwiseNonisomorphic tables1 := by decide +revert
theorem tables2_pairwise : PairwiseNonisomorphic tables2 := by decide +revert
theorem tables3_pairwise : PairwiseNonisomorphic tables3 := by decide +revert
/-- Symmetry of table isomorphism. -/
lemma tableIso_symm {r s : Table 4} (h : TableIso r s) : TableIso s r := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨σ.symm, ?_⟩
  intro a b
  have h' := hσ (σ.symm a) (σ.symm b)
  simpa using h'.symm

/-- Transitivity of table isomorphism. -/
lemma tableIso_trans {r s t : Table 4} (hrs : TableIso r s) (hst : TableIso s t) :
    TableIso r t := by
  rcases hrs with ⟨σ, hσ⟩
  rcases hst with ⟨τ, hτ⟩
  refine ⟨σ.trans τ, ?_⟩
  intro a b
  exact (hσ a b).trans (hτ (σ a) (σ b))

set_option maxRecDepth 100000 in
/-- The explicit permutation list contains every bijection. -/
theorem perms4_complete : ∀ σ : Fin 4 → Fin 4, Function.Bijective σ → σ ∈ perms4 := by
  decide

/-- Boolean and propositional formulations of a table isomorphism agree. -/
lemma tableIso_iff_exists_permutedEq (r s : Table 4) :
    TableIso r s ↔ ∃ σ, σ ∈ perms4 ∧ permutedEq r s σ = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, perms4_complete σ σ.bijective, ?_⟩
    apply List.all_eq_true.mpr
    intro a _
    apply List.all_eq_true.mpr
    intro b _
    exact beq_iff_eq.mpr (hσ a b)
  · rintro ⟨σ, hmem, hσ⟩
    exact tableIso_of_permutedEq hmem hσ

/-- A failed search cannot overlook a supplied matching permutation. -/
lemma findPerm_isSome_of_match {r s : Table 4} {l : List (Fin 4 → Fin 4)}
    {σ : Fin 4 → Fin 4} (hmem : σ ∈ l) (hσ : permutedEq r s σ = true) :
    (findPerm r s l).isSome = true := by
  induction l with
  | nil => simp at hmem
  | cons τ rest ih =>
      by_cases hτ : permutedEq r s τ
      · simp [findPerm, hτ]
      · simp only [findPerm, hτ, Bool.false_eq_true, ↓reduceIte]
        apply ih
        rcases List.mem_cons.mp hmem with rfl | h
        · exact False.elim (hτ hσ)
        · exact h

/-- Existence of a match is exactly success of `findPerm`. -/
lemma findPerm_isSome_iff (r s : Table 4) (l : List (Fin 4 → Fin 4)) :
    (findPerm r s l).isSome = true ↔
      ∃ σ, σ ∈ l ∧ permutedEq r s σ = true := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp h
    exact ⟨σ, findPerm_spec r s l hσ⟩
  · rintro ⟨σ, hmem, hσ⟩
    exact findPerm_isSome_of_match hmem hσ

/-- The first-match search sees the same representatives after a table
isomorphism. -/
lemma findPerm_isSome_eq_of_tableIso {r s : Table 4} (h : TableIso r s) (t : Table 4) :
    (findPerm r t perms4).isSome = (findPerm s t perms4).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [findPerm_isSome_iff, findPerm_isSome_iff,
    ← tableIso_iff_exists_permutedEq, ← tableIso_iff_exists_permutedEq]
  exact ⟨fun hrt => tableIso_trans (tableIso_symm h) hrt,
    fun hst => tableIso_trans h hst⟩

/-- The optional canonical class index. -/
def repIndexOption (r : Table 4) : Option (Fin 16) :=
  (findRep r (List.finRange 16)).map Prod.fst

/-- The total canonical class index, with unreachable default zero. -/
def classIndex (r : Table 4) : Fin 16 := (repIndexOption r).getD 0

/-- The optional class index is invariant under isomorphism. -/
lemma repIndexOption_eq_of_tableIso {r s : Table 4} (h : TableIso r s) :
    repIndexOption r = repIndexOption s := by
  unfold repIndexOption
  generalize List.finRange 16 = l
  induction l with
  | nil => rfl
  | cons j rest ih =>
      have hm := findPerm_isSome_eq_of_tableIso h (tables4 j)
      cases hp : findPerm r (tables4 j) perms4 with
      | none =>
          cases hq : findPerm s (tables4 j) perms4 with
          | none => simp [findRep, hp, hq, ih]
          | some σ =>
              rw [hp, hq] at hm
              simp at hm
      | some σ =>
          cases hq : findPerm s (tables4 j) perms4 with
          | none =>
              rw [hp, hq] at hm
              simp at hm
          | some τ => simp [findRep, hp, hq]

/-- The total class index is invariant under isomorphism. -/
lemma classIndex_eq_of_tableIso {r s : Table 4} (h : TableIso r s) :
    classIndex r = classIndex s := by
  unfold classIndex
  rw [repIndexOption_eq_of_tableIso h]

/-- Each representative has its own index as canonical index. -/
theorem classIndex_self (i : Fin 16) : classIndex (tables4 i) = i := by
  fin_cases i <;> decide

/-- Pairwise non-isomorphism follows from invariance and the self-index
certificates. -/
theorem tables4_pairwise : PairwiseNonisomorphic tables4 := by
  intro i j h
  have hij := classIndex_eq_of_tableIso h
  rw [classIndex_self i, classIndex_self j] at hij
  exact hij

/-- Paper 16, `thm:realposets`: the numbers of unlabeled posets are
`1,2,5,16`, exactly `1,2,4,9` are realisable, and the good-representative
condition classifies every finite partial order of the corresponding size. -/
theorem thm_realposets :
    (PairwiseNonisomorphic tables1 ∧ PairwiseNonisomorphic tables2 ∧
      PairwiseNonisomorphic tables3 ∧ PairwiseNonisomorphic tables4) ∧
    (Fintype.card (Fin 1) = 1 ∧ Fintype.card (Fin 2) = 2 ∧
      Fintype.card (Fin 5) = 5 ∧ Fintype.card (Fin 16) = 16) ∧
    (goodIndices1.card = 1 ∧ goodIndices2.card = 2 ∧
      goodIndices3.card = 4 ∧ goodIndices4.card = 9) ∧
    IsRealisableClassification tables1 tables1_valid good1 ∧
    IsRealisableClassification tables2 tables2_valid good2 ∧
    IsRealisableClassification tables3 tables3_valid good3 ∧
    IsRealisableClassification tables4 tables4_valid good4 ∧
    CompleteFamily tables1 tables1_valid ∧
    CompleteFamily tables2 tables2_valid ∧
    CompleteFamily tables3 tables3_valid ∧
    CompleteFamily tables4 tables4_valid := by
  refine ⟨⟨tables1_pairwise, tables2_pairwise, tables3_pairwise, tables4_pairwise⟩,
    by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isRealisableClassification_of tables1 tables1_valid good1
      enumerate_poset_tables1 realisable_rep1_iff
  · exact isRealisableClassification_of tables2 tables2_valid good2
      enumerate_poset_tables2 realisable_rep2_iff
  · exact isRealisableClassification_of tables3 tables3_valid good3
      enumerate_poset_tables3 realisable_rep3_iff
  · exact isRealisableClassification_of tables4 tables4_valid good4
      enumerate_poset_tables4 realisable_rep4_iff
  · exact completeFamily_of_enum tables1 tables1_valid enumerate_poset_tables1
  · exact completeFamily_of_enum tables2 tables2_valid enumerate_poset_tables2
  · exact completeFamily_of_enum tables3 tables3_valid enumerate_poset_tables3
  · exact completeFamily_of_enum tables4 tables4_valid enumerate_poset_tables4

/-- The seven excluded size-four representatives, in the paper's four
obstruction categories. -/
theorem thm_realposets_seven_excluded :
    (¬ Realisable (TableCarrier (rep4 3)) ∧
      ¬ Realisable (TableCarrier (rep4 8)) ∧
      ¬ Realisable (TableCarrier (rep4 10)) ∧
      ¬ Realisable (TableCarrier (rep4 13))) ∧
    ¬ Realisable (TableCarrier (rep4 9)) ∧
    ¬ Realisable (TableCarrier (rep4 2)) ∧
    ¬ Realisable (TableCarrier (rep4 14)) :=
  ⟨⟨not_realisable_rep4_three, not_realisable_rep4_eight,
    not_realisable_rep4_ten, not_realisable_rep4_thirteen⟩,
    not_realisable_rep4_nine, not_realisable_rep4_two,
    not_realisable_rep4_fourteen⟩


/-- Strengthened form of `thm:realposets`, explicitly recording that the
representatives are pairwise non-isomorphic as well as complete. -/
theorem thm_realposets_unlabeled :
    (PairwiseNonisomorphic tables1 ∧ PairwiseNonisomorphic tables2 ∧
      PairwiseNonisomorphic tables3 ∧ PairwiseNonisomorphic tables4) ∧
    CompleteFamily tables1 tables1_valid ∧
    CompleteFamily tables2 tables2_valid ∧
    CompleteFamily tables3 tables3_valid ∧
    CompleteFamily tables4 tables4_valid := by
  exact ⟨⟨tables1_pairwise, tables2_pairwise, tables3_pairwise, tables4_pairwise⟩,
    completeFamily_of_enum tables1 tables1_valid enumerate_poset_tables1,
    completeFamily_of_enum tables2 tables2_valid enumerate_poset_tables2,
    completeFamily_of_enum tables3 tables3_valid enumerate_poset_tables3,
    completeFamily_of_enum tables4 tables4_valid enumerate_poset_tables4⟩

end Paper16
end NumericalSemigroup
