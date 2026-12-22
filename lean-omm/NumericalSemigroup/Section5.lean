import NumericalSemigroup.Basic

/-!
# The cumulative Apéry algebra at depth four (paper Section 5)

This file formalizes the combinatorial skeleton of Section 5 of
`paper/wilf-conjecture.tex`:

* exact and cumulative sumsets of the first-level primitive set
  `A = {m} ∪ X_1`;
* the monomial ideal `I = J_Ap + J_hi + (U)` of the cumulative Apéry
  algebra and the monomial membership criterion (Lemma `lem:cumideal`);
* the survivor counts in degrees `0,1,2,3,4` for a concentrated profile
  `(k,0,0)` (Lemma `lem:hilbertcum`);
* the arithmetic deductions from Macaulay's inequality (Lemmas `lem:three`
  and Theorem `thm:C`).

The transcendental algebra itself is represented by its monomial basis:
a monomial `t^ν u^j` is encoded by the pair `(j, ν)`.
-/

namespace NumericalSemigroup

open scoped BigOperators

namespace Section5

/-- Exact `j`-fold sumset of `A ⊆ ℕ`, repetitions allowed. -/
def sumExact (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | j + 1 => ((sumExact A j).biUnion fun x => A.image fun a => x + a)

lemma mem_sumExact_zero {A : Finset ℕ} {ν : ℕ} :
    ν ∈ sumExact A 0 ↔ ν = 0 := by
  simp [sumExact]

lemma mem_sumExact_succ {A : Finset ℕ} {j ν : ℕ} :
    ν ∈ sumExact A (j + 1) ↔
      ∃ x ∈ sumExact A j, ∃ a ∈ A, x + a = ν := by
  simp [sumExact, Finset.mem_biUnion, Finset.mem_image]

/-- Sums of at most `j` elements of `A` (including the empty sum `0`). -/
def sumLe (A : Finset ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.range (j + 1)).biUnion (sumExact A)

lemma mem_sumLe {A : Finset ℕ} {j ν : ℕ} :
    ν ∈ sumLe A j ↔ ∃ r ≤ j, ν ∈ sumExact A r := by
  simp [sumLe, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]

lemma sumExact_subset_sumLe {A : Finset ℕ} {j ν : ℕ}
    (h : ν ∈ sumExact A j) : ν ∈ sumLe A j := by
  rw [mem_sumLe]
  exact ⟨j, le_rfl, h⟩

lemma mem_sumLe_zero {A : Finset ℕ} {ν : ℕ} :
    ν ∈ sumLe A 0 ↔ ν = 0 := by
  rw [mem_sumLe]
  constructor
  · rintro ⟨r, hr, hν⟩
    have hr0 : r = 0 := by omega
    subst hr0
    exact mem_sumExact_zero.mp hν
  · intro h
    subst h
    exact ⟨0, le_rfl, mem_sumExact_zero.mpr rfl⟩

lemma sumLe_mono {A : Finset ℕ} {i j : ℕ} (hij : i ≤ j) :
    sumLe A i ⊆ sumLe A j := by
  intro ν hν
  rw [mem_sumLe] at hν ⊢
  rcases hν with ⟨r, hr, hνr⟩
  exact ⟨r, le_trans hr hij, hνr⟩

/-- Closure of exact sumsets under addition. -/
lemma sumExact_add_mem {A : Finset ℕ} {i j x y : ℕ}
    (hx : x ∈ sumExact A i) (hy : y ∈ sumExact A j) :
    x + y ∈ sumExact A (i + j) := by
  induction j generalizing y with
  | zero =>
      have hy0 : y = 0 := mem_sumExact_zero.mp hy
      subst hy0
      simpa using hx
  | succ j ih =>
      rw [mem_sumExact_succ] at hy
      rcases hy with ⟨y', hy', a, ha, rfl⟩
      have hsum : x + (y' + a) = (x + y') + a := by omega
      rw [hsum]
      have hxy' : x + y' ∈ sumExact A (i + j) := ih hy'
      rw [show i + (j + 1) = (i + j) + 1 by omega]
      rw [mem_sumExact_succ]
      exact ⟨x + y', hxy', a, ha, rfl⟩

lemma sumExact_add_mem' {A : Finset ℕ} {i j x y : ℕ}
    (hx : x ∈ sumExact A i) (hy : y ∈ sumExact A j) :
    x + y ∈ sumExact A (j + i) := by
  rw [Nat.add_comm j i]
  exact sumExact_add_mem hx hy

/-- Every element of `sumExact A j` is a sum of elements of `A`, hence in `S`
when `A ⊆ S`. -/
lemma sumExact_subset_of_subset {A : Finset ℕ} {S : NS}
    (hA : ∀ a ∈ A, a ∈ S) {j x : ℕ} (hx : x ∈ sumExact A j) : x ∈ S := by
  induction j generalizing x with
  | zero =>
      rw [mem_sumExact_zero] at hx
      subst hx
      exact S.zero_mem
  | succ j ih =>
      rw [mem_sumExact_succ] at hx
      rcases hx with ⟨y, hy, a, ha, rfl⟩
      exact S.add_mem (ih hy) (hA a ha)

lemma sumLe_subset_of_subset {A : Finset ℕ} {S : NS}
    (hA : ∀ a ∈ A, a ∈ S) {j x : ℕ} (hx : x ∈ sumLe A j) : x ∈ S := by
  rw [mem_sumLe] at hx
  rcases hx with ⟨r, -, hxr⟩
  exact sumExact_subset_of_subset hA hxr

/-- If every element of `A` is at least `m`, then a sum of `j` elements of `A`
is at least `j * m`. -/
lemma sumExact_ge {A : Finset ℕ} {m : ℕ} (hA : ∀ a ∈ A, m ≤ a) :
    ∀ {j x : ℕ}, x ∈ sumExact A j → j * m ≤ x := by
  intro j
  induction j with
  | zero =>
      intro x hx
      rw [mem_sumExact_zero] at hx
      subst hx
      simp
  | succ j ih =>
      intro x hx
      rw [mem_sumExact_succ] at hx
      rcases hx with ⟨y, hy, a, ha, rfl⟩
      have hyge := ih hy
      have hage := hA a ha
      calc
        (j + 1) * m = j * m + m := by ring
        _ ≤ y + a := Nat.add_le_add hyge hage

/-- The monomials of `R = K[t^a u : a ∈ \tilde A]` are pairs `(j, ν)` with
`ν ∈ j \tilde A`. -/
def Mon (A : Finset ℕ) (p : ℕ × ℕ) : Prop :=
  p.2 ∈ sumLe A p.1

lemma Mon_zero (A : Finset ℕ) : Mon A (0, 0) := by
  unfold Mon
  rw [mem_sumLe]
  exact ⟨0, le_rfl, mem_sumExact_zero.mpr rfl⟩

lemma Mon_add {A : Finset ℕ} {p q : ℕ × ℕ}
    (hp : Mon A p) (hq : Mon A q) : Mon A (p + q) := by
  unfold Mon at hp hq ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  rw [mem_sumLe] at hp hq ⊢
  rcases hp with ⟨r, hr, hpr⟩
  rcases hq with ⟨s, hs, hqs⟩
  refine ⟨r + s, Nat.add_le_add hr hs, ?_⟩
  have h := sumExact_add_mem hpr hqs
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

/-! ## Monomial generators of the cumulative ideal -/

/-- Generators of `J_Ap`: `t^ν u^j` with `ν ∈ j \tilde A` and `ν - m ∈ S`. -/
def JApGen (S : NS) (A : Finset ℕ) (p : ℕ × ℕ) : Prop :=
  p.2 ∈ sumLe A p.1 ∧ S.mult ≤ p.2 ∧ p.2 - S.mult ∈ S

/-- Generators of `J_hi`: `t^ν u^j` with `j ≥ 1`, `ν ∈ jA`, and
`ν ≥ jm + e₀`, where `e₀ = m - ρ`. -/
def JHiGen (S : NS) (A : Finset ℕ) (p : ℕ × ℕ) : Prop :=
  1 ≤ p.1 ∧ p.2 ∈ sumExact A p.1 ∧
    p.1 * S.mult + (S.mult - S.rho) ≤ p.2

/-- The generator `U = t^0 u`: degree-one multiples of `U` are monomials with
exponent a sum of at most `j-1` elements of `A`. -/
def UGen (A : Finset ℕ) (p : ℕ × ℕ) : Prop :=
  1 ≤ p.1 ∧ p.2 ∈ sumLe A (p.1 - 1)

/-- The generating set of `I = J_Ap + J_hi + (U)`. -/
def IGen (S : NS) (A : Finset ℕ) (p : ℕ × ℕ) : Prop :=
  JApGen S A p ∨ JHiGen S A p ∨ UGen A p

/-- Membership in the monomial ideal generated by `G` inside the monoid of
monomials of `R`. -/
def monIdeal (A : Finset ℕ) (G : ℕ × ℕ → Prop) (p : ℕ × ℕ) : Prop :=
  ∃ g h : ℕ × ℕ, G g ∧ Mon A h ∧ g + h = p

/-- **Lemma `lem:cumideal`** (monomial membership criterion): a monomial
`t^ν u^j` of `R` lies in `I` iff at least one of (a), (b), (c) holds. -/
theorem mem_cumulative_ideal_iff {S : NS} {A : Finset ℕ}
    (hA : ∀ a ∈ A, a ∈ S) (hApos : ∀ a ∈ A, S.mult ≤ a) {j ν : ℕ} (hmon : Mon A (j, ν)) :
    monIdeal A (IGen S A) (j, ν) ↔
      (1 ≤ j ∧ ν ∈ sumLe A (j - 1)) ∨
      (S.mult ≤ ν ∧ ν - S.mult ∈ S) ∨
      (1 ≤ j ∧ ν ∈ sumExact A j ∧ j * S.mult + (S.mult - S.rho) ≤ ν) := by
  constructor
  · -- forward: a product of a generator and a monomial
    rintro ⟨g, h, hg, hh, hsum⟩
    unfold IGen at hg
    rcases hg with hgJAp | (hgJHi | hgU)
    · -- J_Ap generator
      right; left
      simp only [JApGen] at hgJAp
      rcases hgJAp with ⟨-, hmle, hsub⟩
      have hhS : h.2 ∈ S := sumLe_subset_of_subset hA hh
      have hsum2 : ν = g.2 + h.2 := by
        have := congrArg Prod.snd hsum
        simpa using this.symm
      refine ⟨?_, ?_⟩
      · -- m ≤ ν
        omega
      · have : ν - S.mult = (g.2 - S.mult) + h.2 := by omega
        rw [this]
        exact S.add_mem hsub hhS
    · -- J_hi generator
      rcases hgJHi with ⟨hj1, hexact, hcut⟩
      by_cases hhprev : h.2 ∈ sumLe A (h.1 - 1)
      · by_cases hh0 : h.1 = 0
        · -- the cofactor is the monomial 1: the generator itself is J_hi
          right; right
          have h2zero : h.2 = 0 := by
            have := hhprev
            rw [hh0] at this
            exact mem_sumLe_zero.mp this
          have hprod0 : h = (0, 0) := by
            ext <;> simp [hh0, h2zero]
          have hg_eq : g = (j, ν) := by
            rw [← hsum, hprod0]
            ext <;> simp
          have hj1' : 1 ≤ j := by
            simpa [hg_eq] using hj1
          have hexact' : ν ∈ sumExact A j := by
            simpa [hg_eq] using hexact
          have hcut' : j * S.mult + (S.mult - S.rho) ≤ ν := by
            simpa [hg_eq] using hcut
          exact ⟨hj1', hexact', hcut'⟩
        · -- the cofactor uses at most j-1 summands
          left
          have hhpos : 1 ≤ h.1 := by omega
          have hdeg : h.1 + 1 ≤ j := by
            have := congrArg Prod.fst hsum
            simp only [Prod.fst_add] at this
            omega
          refine ⟨by omega, ?_⟩
          have hsplit : j - 1 = g.1 + (h.1 - 1) := by
            have := congrArg Prod.fst hsum
            simp only [Prod.fst_add] at this
            omega
          rw [hsplit]
          have hgLe : g.2 ∈ sumLe A g.1 := by
            rw [mem_sumLe]
            exact ⟨g.1, le_rfl, hexact⟩
          have hprod : g.2 + h.2 ∈ sumLe A (g.1 + (h.1 - 1)) := by
            rw [mem_sumLe] at hgLe hhprev ⊢
            rcases hgLe with ⟨r, hr, hgr⟩
            rcases hhprev with ⟨s, hs, hhs⟩
            refine ⟨r + s, Nat.add_le_add hr hs, ?_⟩
            exact sumExact_add_mem hgr hhs
          have hνeq : ν = g.2 + h.2 := by
            have := congrArg Prod.snd hsum
            simpa using this.symm
          rwa [hνeq]
      · -- the cofactor uses exactly h.1 summands
        right; right
        have hmemLe := hh
        unfold Mon at hmemLe
        rw [mem_sumLe] at hmemLe
        rcases hmemLe with ⟨s, hsle, hhs⟩
        have hs_eq : s = h.1 := by
          by_contra hne
          have hslt : s < h.1 := lt_of_le_of_ne hsle hne
          apply hhprev
          rw [mem_sumLe]
          refine ⟨s, ?_, hhs⟩
          omega
        subst hs_eq
        refine ⟨?_, ?_, ?_⟩
        · have := congrArg Prod.fst hsum
          simp only [Prod.fst_add] at this
          omega
        · have hνeq : ν = g.2 + h.2 := by
            have := congrArg Prod.snd hsum
            simpa using this.symm
          have hdeg : g.1 + h.1 = j := by
            have := congrArg Prod.fst hsum
            simpa using this
          rw [hνeq]
          simpa [hdeg] using sumExact_add_mem hexact hhs
        · have hνeq : ν = g.2 + h.2 := by
            have := congrArg Prod.snd hsum
            simpa using this.symm
          have hdeg := congrArg Prod.fst hsum
          simp only [Prod.fst_add] at hdeg
          have hcut' : g.1 * S.mult + (S.mult - S.rho) ≤ g.2 := by
            simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcut
          have hcut2 : j * S.mult + (S.mult - S.rho) ≤ g.2 + h.2 := by
            have hmul : j * S.mult = g.1 * S.mult + h.1 * S.mult := by
              rw [← Nat.add_mul, hdeg]
            rw [hmul]
            have : g.1 * S.mult + h.1 * S.mult + (S.mult - S.rho)
                ≤ g.2 + h.2 := by
              calc
                g.1 * S.mult + h.1 * S.mult + (S.mult - S.rho)
                    = (g.1 * S.mult + (S.mult - S.rho)) + h.1 * S.mult := by omega
                _ ≤ g.2 + h.1 * S.mult := Nat.add_le_add_right hcut' _
                _ ≤ g.2 + h.2 := by
                  have : h.1 * S.mult ≤ h.2 := by
                    exact sumExact_ge hApos hhs
                  exact Nat.add_le_add_left this g.2
            exact this
          simpa [hνeq] using hcut2
    · -- U generator
      left
      rcases hgU with ⟨hg1, hgprev⟩
      have hdeg := congrArg Prod.fst hsum
      simp only [Prod.fst_add] at hdeg
      refine ⟨by omega, ?_⟩
      have hsplit : j - 1 = (g.1 - 1) + h.1 := by omega
      rw [hsplit]
      unfold Mon at hh
      rw [mem_sumLe] at hgprev hh ⊢
      rcases hgprev with ⟨r, hr, hgr⟩
      rcases hh with ⟨s, hs, hhs⟩
      refine ⟨r + s, Nat.add_le_add hr hs, ?_⟩
      have hνeq : ν = g.2 + h.2 := by
        have := congrArg Prod.snd hsum
        simpa using this.symm
      rw [hνeq]
      exact sumExact_add_mem hgr hhs
  · -- backward: conditions (a), (b), (c) produce a generator decomposition
    intro hcond
    rcases hcond with ⟨hj1, hprev⟩ | (⟨hmle, hsub⟩ | ⟨hj1, hexact, hcut⟩)
    · -- (a) U * t^ν u^{j-1}
      refine ⟨(1, 0), (j - 1, ν), ?_, ?_, ?_⟩
      · right; right
        refine ⟨by norm_num, ?_⟩
        rw [mem_sumLe]
        exact ⟨0, Nat.zero_le 0, mem_sumExact_zero.mpr rfl⟩
      · simpa [Mon, mem_sumLe] using hprev
      · ext <;> simp <;> omega
    · -- (b) the monomial itself is a J_Ap generator
      refine ⟨(j, ν), (0, 0), ?_, Mon_zero A, ?_⟩
      · left
        exact ⟨hmon, hmle, hsub⟩
      · ext <;> simp
    · -- (c) the monomial itself is a J_hi generator
      refine ⟨(j, ν), (0, 0), ?_, Mon_zero A, ?_⟩
      · right; left
        exact ⟨hj1, hexact, hcut⟩
      · ext <;> simp


/-! ## Basic facts about levels, Apéry levels, and primitive decompositions -/

lemma inLevel_unique {S : NS} {i j x : ℕ}
    (hi : S.inLevel i x) (hj : S.inLevel j x) : i = j := by
  unfold NS.inLevel at hi hj
  by_contra hne
  have hlt : i < j ∨ j < i := Nat.lt_or_gt_of_ne hne
  rcases hlt with hij | hji
  · have hstep : i + 1 ≤ j := by omega
    have hupper : (i + 1) * S.mult - S.rho ≤ j * S.mult - S.rho :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult hstep) S.rho
    omega
  · have hstep : j + 1 ≤ i := by omega
    have hupper : (j + 1) * S.mult - S.rho ≤ i * S.mult - S.rho :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult hstep) S.rho
    omega

lemma level_lower_pos {S : NS} {j x : ℕ} (hj : 1 ≤ j) (h : S.inLevel j x) :
    0 < x := by
  unfold NS.inLevel at h
  have hmul : S.mult ≤ j * S.mult := by
    simpa using Nat.mul_le_mul_right S.mult hj
  have hlt : S.rho < j * S.mult := lt_of_lt_of_le S.rho_lt_mult hmul
  have hpos : 0 < j * S.mult - S.rho := Nat.sub_pos_of_lt hlt
  omega

lemma Xlevel_isApery {S : NS} {j x : ℕ} (hx : x ∈ S.Xlevel j) :
    S.IsApery x :=
  (S.mem_apery).1 ((S.mem_Xlevel).1 hx).1

lemma Xlevel_mem_S {S : NS} {j x : ℕ} (hx : x ∈ S.Xlevel j) : x ∈ S :=
  (Xlevel_isApery hx).1

lemma Xlevel_lt_conductor_add_mult {S : NS} {j x : ℕ} (hx : x ∈ S.Xlevel j) :
    x < S.conductor + S.mult :=
  S.apery_lt_conductor_add_mult (Xlevel_isApery hx)

lemma Xlevel_pos {S : NS} {j x : ℕ} (hj : 1 ≤ j) (hx : x ∈ S.Xlevel j) :
    0 < x := by
  have h := (S.mem_Xlevel).1 hx
  exact level_lower_pos hj h.2

lemma Xlevel_ge_mult {S : NS} {j x : ℕ} (hj : 1 ≤ j) (hx : x ∈ S.Xlevel j) :
    S.mult ≤ x := by
  exact S.mult_le (Xlevel_mem_S hx) (Xlevel_pos hj hx)

lemma Xlevel_lt_upper {S : NS} {j x : ℕ} (hx : x ∈ S.Xlevel j) :
    x < (j + 1) * S.mult - S.rho :=
  ((S.mem_Xlevel).1 hx).2.2

/-- The first-level primitive set `A = {m} ∪ X₁` of a concentrated profile at
depth four. -/
noncomputable def firstLevelPrims (S : NS) : Finset ℕ :=
  insert S.mult (S.Xlevel 1)

lemma firstLevelPrims_subset_S (S : NS) :
    ∀ a ∈ firstLevelPrims S, a ∈ S := by
  intro a ha
  unfold firstLevelPrims at ha
  rw [Finset.mem_insert] at ha
  rcases ha with rfl | ha
  · exact S.mult_mem
  · exact Xlevel_mem_S ha

lemma firstLevelPrims_ge_mult (S : NS) :
    ∀ a ∈ firstLevelPrims S, S.mult ≤ a := by
  intro a ha
  unfold firstLevelPrims at ha
  rw [Finset.mem_insert] at ha
  rcases ha with rfl | ha
  · exact le_rfl
  · exact Xlevel_ge_mult (by norm_num) ha

/-- Every positive element of `S` is a sum of primitive elements. -/
lemma exists_list_primitives (S : NS) {x : ℕ} (hx : x ∈ S) :
    ∃ l : List ℕ, (∀ p ∈ l, S.IsPrimitive p) ∧ l.sum = x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨[], by simp, by simp⟩
      · have hpos : 0 < x := Nat.pos_of_ne_zero hx0
        by_cases hp : S.IsPrimitive x
        · exact ⟨[x], by simp [hp], by simp⟩
        · have hdec : ∃ y z, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
            by_contra h
            apply hp
            refine ⟨hx, hpos, ?_⟩
            intro y z hy hz hypos hzpos hxy
            exact h ⟨y, z, hy, hz, hypos, hzpos, hxy⟩
          rcases hdec with ⟨y, z, hy, hz, hypos, hzpos, hxy⟩
          have hyx : y < x := by omega
          have hzx : z < x := by omega
          rcases ih y hyx hy with ⟨ly, hly, hsumy⟩
          rcases ih z hzx hz with ⟨lz, hlz, hsumz⟩
          refine ⟨ly ++ lz, ?_, ?_⟩
          · intro p hp'
            rw [List.mem_append] at hp'
            rcases hp' with hp' | hp'
            · exact hly p hp'
            · exact hlz p hp'
          · simp [List.sum_append, hsumy, hsumz, hxy]

lemma list_sum_mem_sumExact {A : Finset ℕ} {l : List ℕ}
    (hl : ∀ a ∈ l, a ∈ A) :
    l.sum ∈ sumExact A l.length := by
  induction l with
  | nil =>
      simp [sumExact]
  | cons a t ih =>
      have ha : a ∈ A := hl a (by simp)
      have ht : ∀ b ∈ t, b ∈ A := by
        intro b hb
        exact hl b (by simp [hb])
      have hsum : a + t.sum = t.sum + a := Nat.add_comm a t.sum
      rw [List.sum_cons, hsum]
      rw [List.length_cons, show t.length + 1 = t.length + 1 from rfl]
      rw [mem_sumExact_succ]
      exact ⟨t.sum, ih ht, a, ha, rfl⟩

lemma sumExact_lt_mul {A : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (hA : ∀ a ∈ A, a < B) {j x : ℕ} (hj : 1 ≤ j) (hx : x ∈ sumExact A j) :
    x < j * B := by
  induction j generalizing x with
  | zero => omega
  | succ j ih =>
      rw [mem_sumExact_succ] at hx
      rcases hx with ⟨y, hy, a, ha, rfl⟩
      have hay : a < B := hA a ha
      by_cases hj0 : j = 0
      · subst hj0
        have hy0 : y = 0 := mem_sumExact_zero.mp hy
        subst hy0
        simpa using hay
      · have hj1 : 1 ≤ j := by omega
        have hyge := ih hj1 hy
        calc
          y + a < j * B + B := Nat.add_lt_add hyge hay
          _ = (j + 1) * B := by ring

/-- A nonempty list of positive elements of `S` has sum at least `m`. -/
lemma list_sum_ge_mult {S : NS} {l : List ℕ}
    (hl : ∀ p ∈ l, p ∈ S) (hpos : ∀ p ∈ l, 0 < p) (hne : l ≠ []) :
    S.mult ≤ l.sum := by
  cases l with
  | nil => contradiction
  | cons a t =>
      have haS : a ∈ S := hl a (by simp)
      have hapos : 0 < a := hpos a (by simp)
      have hle : S.mult ≤ a := S.mult_le haS hapos
      have hsum : a ≤ a + t.sum := Nat.le_add_right a t.sum
      exact le_trans hle (by simpa [List.sum_cons] using hsum)

lemma sum_eq_add_sum_erase (l : List ℕ) (p : ℕ) (hp : p ∈ l) :
    l.sum = p + (l.erase p).sum := by
  induction l with
  | nil => simp at hp
  | cons a t ih =>
      by_cases hap : a = p
      · subst hap
        simp [List.erase_cons_head]
      · have hp' : p ∈ t := by
          rcases List.mem_cons.mp hp with h | h
          · exact absurd h.symm hap
          · exact h
        have h := ih hp'
        have herase : (a :: t).erase p = a :: t.erase p := by
          simp [List.erase_cons_tail, hap]
        rw [List.sum_cons, herase, List.sum_cons, h]
        omega

lemma length_erase_eq (l : List ℕ) (p : ℕ) (hp : p ∈ l) :
    (l.erase p).length + 1 = l.length := by
  simpa using List.length_erase_add_one (l := l) (a := p) hp

/-- Every element of a list of primitives with at least two terms and sum
`x < c + m` is `< c`, and the sum of the remaining terms is in `S`. -/
lemma primitive_mem_A_of_mem_Xlevel {S : NS}
    (hq : S.q = 4) (hconc : S.Pleft = firstLevelPrims S)
    {j x : ℕ} (hj : j = 2 ∨ j = 3 ∨ j = 4) (hx : x ∈ S.Xlevel j)
    (hnonprim : x ∉ S.primitives)
    {l : List ℕ} (hprim : ∀ p ∈ l, S.IsPrimitive p) (hsum : l.sum = x) :
    ∀ p ∈ l, p ∈ firstLevelPrims S := by
  have hxS : x ∈ S := Xlevel_mem_S hx
  have hxAp : S.IsApery x := Xlevel_isApery hx
  have hxlev : S.inLevel j x := ((S.mem_Xlevel).1 hx).2
  have hxltcm : x < S.conductor + S.mult := Xlevel_lt_conductor_add_mult hx
  have hlen : 2 ≤ l.length := by
    by_contra hlt
    have hle1 : l.length ≤ 1 := by omega
    have hne : l ≠ [] := by
      intro hnil
      subst hnil
      simp at hsum
      -- x = 0 contradicts Xlevel j with j≥1
      have hjpos : 1 ≤ j := by rcases hj with rfl | rfl | rfl <;> norm_num
      have hxpos := Xlevel_pos hjpos hx
      omega
    have hlenpos : 0 < l.length := List.length_pos_of_ne_nil hne
    have hlen1 : l.length = 1 := by omega
    rcases l with _ | ⟨a, t⟩
    · simp at hlen1
    · cases t with
      | nil =>
          have hpprim : S.IsPrimitive a := hprim a (by simp)
          have hax : a = x := by simpa using hsum
          subst hax
          exact hnonprim ((S.mem_primitives).2 hpprim)
      | cons b u =>
          simp at hlen1
  intro p hp
  have hpS : p ∈ S := (hprim p hp).1
  have hppos : 0 < p := (hprim p hp).2.1
  have hpm : S.mult ≤ p := S.mult_le hpS hppos
  -- p < x because there is at least one other positive summand
  have herase_nonempty : l.erase p ≠ [] := by
    intro hnil
    have hlen0 : (l.erase p).length = 0 := by simp [hnil]
    have := length_erase_eq l p hp
    omega
  have hrest_mem : ∀ q ∈ l.erase p, q ∈ S := by
    intro q hq
    exact (hprim q (List.mem_of_mem_erase hq)).1
  have hrest_pos : ∀ q ∈ l.erase p, 0 < q := by
    intro q hq
    exact (hprim q (List.mem_of_mem_erase hq)).2.1
  have hrest_ge : S.mult ≤ (l.erase p).sum :=
    list_sum_ge_mult hrest_mem hrest_pos herase_nonempty
  have hsum_eq := sum_eq_add_sum_erase l p hp
  have hpx : p + S.mult ≤ x := by
    rw [← hsum, hsum_eq]
    exact Nat.add_le_add_left hrest_ge p
  have hpc : p < S.conductor := by omega
  have hpprim : p ∈ S.primitives := (S.mem_primitives).2 (hprim p hp)
  have hpA : p ∈ S.Pleft := (S.mem_Pleft).2 ⟨hpprim, hpc⟩
  rw [hconc] at hpA
  exact hpA


lemma not_isApery_mult (S : NS) : ¬ S.IsApery S.mult := by
  intro h
  rcases h.2 with hlt | hnot
  · exact Nat.lt_irrefl _ hlt
  · apply hnot
    have hsub : S.mult - S.mult = 0 := Nat.sub_self S.mult
    rw [hsub]
    exact S.zero_mem

lemma list_sum_mem_S {S : NS} {l : List ℕ} (hl : ∀ a ∈ l, a ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons a t ih =>
      have ha : a ∈ S := hl a (by simp)
      have ht : ∀ b ∈ t, b ∈ S := by
        intro b hb
        exact hl b (by simp [hb])
      have hmem : a + t.sum ∈ S := S.add_mem ha (ih ht)
      simpa [List.sum_cons] using hmem

lemma Xlevel_not_primitive_two_three {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) {j x : ℕ}
    (hj : j = 2 ∨ j = 3) (hx : x ∈ S.Xlevel j) : x ∉ S.primitives := by
  intro hprim
  have hxlev : S.inLevel j x := ((S.mem_Xlevel).1 hx).2
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hxc : x < S.conductor := by
    rw [hc]
    rcases hj with rfl | rfl
    · have hu := hxlev.2
      have hm := S.mult_pos
      omega
    · exact hxlev.2
  have hxPleft : x ∈ S.Pleft := (S.mem_Pleft).2 ⟨hprim, hxc⟩
  rw [hconc] at hxPleft
  rw [firstLevelPrims, Finset.mem_insert] at hxPleft
  rcases hxPleft with hxm | hxX1
  · subst hxm
    exact not_isApery_mult S (Xlevel_isApery hx)
  · have hlev1 : S.inLevel 1 x := ((S.mem_Xlevel).1 hxX1).2
    have heq := inLevel_unique hxlev hlev1
    rcases hj with rfl | rfl <;> omega

/-- Structural inclusions of Proposition `prop:inclusions`. -/
theorem Xlevel_inclusion {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    (∀ x ∈ S.Xlevel 2, x ∈ sumExact (S.Xlevel 1) 2) ∧
    (∀ x ∈ S.Xlevel 3,
      x ∈ sumExact (S.Xlevel 1) 2 ∨ x ∈ sumExact (S.Xlevel 1) 3) ∧
    (∀ x ∈ S.Xlevel 4, x ∉ S.primitives →
      x ∈ sumExact (S.Xlevel 1) 3 ∨ x ∈ sumExact (S.Xlevel 1) 4) := by
  have hX1ge : ∀ a ∈ S.Xlevel 1, S.mult ≤ a := by
    intro a ha
    exact Xlevel_ge_mult (by norm_num) ha
  have hX1lt : ∀ a ∈ S.Xlevel 1, a < 2 * S.mult - S.rho := by
    intro a ha
    simpa using Xlevel_lt_upper ha
  -- a uniform decomposition lemma
  have hmain : ∀ {j x : ℕ}, (j = 2 ∨ j = 3 ∨ j = 4) →
      x ∈ S.Xlevel j → x ∉ S.primitives →
      (j = 2 → x ∈ sumExact (S.Xlevel 1) 2) ∧
      (j = 3 → x ∈ sumExact (S.Xlevel 1) 2 ∨ x ∈ sumExact (S.Xlevel 1) 3) ∧
      (j = 4 → x ∈ sumExact (S.Xlevel 1) 3 ∨ x ∈ sumExact (S.Xlevel 1) 4) := by
    intro j x hj hx hnonprim
    have hxS : x ∈ S := Xlevel_mem_S hx
    rcases exists_list_primitives S hxS with ⟨l, hprim, hsum⟩
    have hmemA : ∀ p ∈ l, p ∈ firstLevelPrims S :=
      primitive_mem_A_of_mem_Xlevel hq hconc hj hx hnonprim hprim hsum
    have hxAp : S.IsApery x := Xlevel_isApery hx
    have hxge : S.mult ≤ x := Xlevel_ge_mult (by rcases hj with rfl | rfl | rfl <;> norm_num) hx
    have hmemX1 : ∀ p ∈ l, p ∈ S.Xlevel 1 := by
      intro p hp
      have hpA := hmemA p hp
      have hpne : p ≠ S.mult := by
        intro hpm
        have hsum_eq := sum_eq_add_sum_erase l p hp
        have hrestS : (l.erase p).sum ∈ S := by
          apply list_sum_mem_S
          intro q hq
          exact (hprim q (List.mem_of_mem_erase hq)).1
        have hxm : x - S.mult = (l.erase p).sum := by omega
        have hxnot : x - S.mult ∉ S := by
          rcases hxAp.2 with hltm | hnot
          · omega
          · exact hnot
        exact hxnot (by rwa [hxm])
      rw [firstLevelPrims, Finset.mem_insert] at hpA
      rcases hpA with hpm | hpX1
      · exact absurd hpm hpne
      · exact hpX1
    have hxmem : x ∈ sumExact (S.Xlevel 1) l.length := by
      rw [← hsum]
      exact list_sum_mem_sumExact hmemX1
    have hlen_ge : 2 ≤ l.length := by
      by_contra hlt
      have hle1 : l.length ≤ 1 := by omega
      have hne : l ≠ [] := by
        intro hnil
        subst hnil
        simp at hsum
        have hjpos : 1 ≤ j := by rcases hj with rfl | rfl | rfl <;> norm_num
        have hxpos := Xlevel_pos hjpos hx
        omega
      have hlenpos : 0 < l.length := List.length_pos_of_ne_nil hne
      have hlen1 : l.length = 1 := by omega
      rcases l with _ | ⟨a, t⟩
      · simp at hlen1
      · cases t with
        | nil =>
            have happrim : S.IsPrimitive a := hprim a (by simp)
            have hax : a = x := by simpa using hsum
            subst hax
            exact hnonprim ((S.mem_primitives).2 happrim)
        | cons b u => simp at hlen1
    have hlen_le : l.length ≤ j := by
      have hge : l.length * S.mult ≤ x := by
        have hxsum : x ∈ sumExact (S.Xlevel 1) l.length := hxmem
        exact sumExact_ge hX1ge hxsum
      have hupper := Xlevel_lt_upper hx
      by_contra hgt
      have hstep : j + 1 ≤ l.length := by omega
      have hmul : (j + 1) * S.mult ≤ l.length * S.mult :=
        Nat.mul_le_mul_right S.mult hstep
      have : x < (j + 1) * S.mult := lt_of_lt_of_le hupper (Nat.sub_le _ _)
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro hj2; subst hj2
      have heq : l.length = 2 := by omega
      rwa [heq] at hxmem
    · intro hj3; subst hj3
      have hcases : l.length = 2 ∨ l.length = 3 := by omega
      rcases hcases with heq | heq
      · left; rwa [heq] at hxmem
      · right; rwa [heq] at hxmem
    · intro hj4; subst hj4
      have hcases : l.length = 2 ∨ l.length = 3 ∨ l.length = 4 := by omega
      rcases hcases with heq | heq | heq
      · exfalso
        have h2 : x ∈ sumExact (S.Xlevel 1) 2 := by rwa [heq] at hxmem
        have hBpos : 0 < 2 * S.mult - S.rho := by
          have := S.rho_lt_mult
          have hmpos := S.mult_pos
          omega
        have hxlt := sumExact_lt_mul hBpos hX1lt (by norm_num : 1 ≤ 2) h2
        have hxlev : S.inLevel 4 x := ((S.mem_Xlevel).1 hx).2
        have hlow : 4 * S.mult - S.rho ≤ x := hxlev.1
        have hle : 2 * (2 * S.mult - S.rho) ≤ 4 * S.mult - S.rho := by
          have := S.rho_lt_mult
          have := S.mult_pos
          omega
        omega
      · left; rwa [heq] at hxmem
      · right; rwa [heq] at hxmem
  constructor
  · intro x hx
    exact (hmain (j := 2) (by norm_num) hx
      (Xlevel_not_primitive_two_three hq hconc (by norm_num) hx)).1 rfl
  constructor
  · intro x hx
    exact (hmain (j := 3) (by norm_num) hx
      (Xlevel_not_primitive_two_three hq hconc (by norm_num) hx)).2.1 rfl
  · intro x hx hnon
    exact (hmain (j := 4) (by norm_num) hx hnon).2.2 rfl


/-! ## Survivors of the cumulative ideal and their counts -/

/-- The three bad conditions (a), (b), (c) of Lemma `lem:hilbertcum`. -/
def cumBad (S : NS) (A : Finset ℕ) (j ν : ℕ) : Prop :=
  (1 ≤ j ∧ ν ∈ sumLe A (j - 1)) ∨
  (S.mult ≤ ν ∧ ν - S.mult ∈ S) ∨
  (1 ≤ j ∧ ν ∈ sumExact A j ∧ j * S.mult + (S.mult - S.rho) ≤ ν)

noncomputable def cumSurvivors (S : NS) (A : Finset ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (sumLe A j).filter (fun ν => ¬ cumBad S A j ν)

lemma mem_cumSurvivors {S : NS} {A : Finset ℕ} {j ν : ℕ} :
    ν ∈ cumSurvivors S A j ↔ ν ∈ sumLe A j ∧ ¬ cumBad S A j ν := by
  classical
  unfold cumSurvivors
  simp

lemma cumSurvivors_zero (S : NS) (A : Finset ℕ) :
    cumSurvivors S A 0 = {0} := by
  ext ν
  rw [mem_cumSurvivors]
  constructor
  · rintro ⟨hν, -⟩
    simpa using mem_sumLe_zero.mp hν
  · intro hν
    have hν0 : ν = 0 := Finset.mem_singleton.mp hν
    subst hν0
    refine ⟨(mem_sumLe_zero).2 rfl, ?_⟩
    intro hbad
    have hmpos := S.mult_pos
    rcases hbad with ⟨h1, -⟩ | ⟨hm, -⟩ | ⟨h1, -, -⟩
    · omega
    · omega
    · omega

lemma sumExact_mono_subset {A B : Finset ℕ} (hAB : A ⊆ B) :
    ∀ {j x : ℕ}, x ∈ sumExact A j → x ∈ sumExact B j := by
  intro j
  induction j with
  | zero =>
      intro x hx
      rw [mem_sumExact_zero] at hx ⊢
      exact hx
  | succ j ih =>
      intro x hx
      rw [mem_sumExact_succ] at hx ⊢
      rcases hx with ⟨y, hy, a, ha, rfl⟩
      exact ⟨y, ih hy, a, hAB ha, rfl⟩

lemma sumLe_mono_subset {A B : Finset ℕ} (hAB : A ⊆ B) :
    ∀ {j x : ℕ}, x ∈ sumLe A j → x ∈ sumLe B j := by
  intro j x hx
  rw [mem_sumLe] at hx ⊢
  rcases hx with ⟨r, hr, hxr⟩
  exact ⟨r, hr, sumExact_mono_subset hAB hxr⟩

lemma X1_subset_firstLevelPrims (S : NS) :
    S.Xlevel 1 ⊆ firstLevelPrims S := by
  intro x hx
  exact Finset.mem_insert_of_mem hx

/-- Degree-one survivors are exactly `X_1`. -/
lemma cumSurvivors_one_eq_Xlevel_one (S : NS) :
    cumSurvivors S (firstLevelPrims S) 1 = S.Xlevel 1 := by
  ext ν
  rw [mem_cumSurvivors]
  constructor
  · rintro ⟨hν, hnotbad⟩
    rw [mem_sumLe] at hν
    rcases hν with ⟨r, hr, hνr⟩
    have hr_cases : r = 0 ∨ r = 1 := by omega
    rcases hr_cases with rfl | rfl
    · -- r = 0: ν = 0 is killed by (a)
      rw [mem_sumExact_zero] at hνr
      subst hνr
      have : cumBad S (firstLevelPrims S) 1 0 := by
        left
        refine ⟨by norm_num, ?_⟩
        rw [mem_sumLe]
        exact ⟨0, le_rfl, mem_sumExact_zero.mpr rfl⟩
      exact absurd this hnotbad
    · -- r = 1: ν ∈ firstLevelPrims S
      have hνA : ν ∈ firstLevelPrims S := by
        rw [mem_sumExact_succ] at hνr
        rcases hνr with ⟨y, hy, a, ha, rfl⟩
        rw [mem_sumExact_zero] at hy
        subst hy
        simpa using ha
      rw [firstLevelPrims, Finset.mem_insert] at hνA
      rcases hνA with rfl | hνX1
      · -- ν = m is killed by (b)
        have : cumBad S (firstLevelPrims S) 1 S.mult := by
          right; left
          refine ⟨le_rfl, ?_⟩
          have hsub : S.mult - S.mult = 0 := Nat.sub_self S.mult
          rw [hsub]
          exact S.zero_mem
        exact absurd this hnotbad
      · exact hνX1
  · intro hν
    have hνA : ν ∈ firstLevelPrims S := X1_subset_firstLevelPrims S hν
    have hνLe : ν ∈ sumLe (firstLevelPrims S) 1 := by
      rw [mem_sumLe]
      exact ⟨1, le_rfl, by
        rw [mem_sumExact_succ]
        exact ⟨0, mem_sumExact_zero.mpr rfl, ν, hνA, by simp⟩⟩
    refine ⟨hνLe, ?_⟩
    intro hbad
    rcases hbad with ⟨-, ha⟩ | ⟨hmle, hsub⟩ | ⟨-, hexact, hcut⟩
    · -- (a): ν ∈ sumLe A 0 = {0}, impossible since ν ∈ X_1
      have hν0 : ν = 0 := mem_sumLe_zero.mp ha
      subst hν0
      have := Xlevel_pos (by norm_num : 1 ≤ 1) hν
      omega
    · -- (b): m ≤ ν and ν - m ∈ S contradict Apéry
      have hνAp := Xlevel_isApery hν
      rcases hνAp.2 with hlt | hnot
      · have := Xlevel_ge_mult (by norm_num : 1 ≤ 1) hν
        omega
      · exact hnot hsub
    · -- (c): ν < 2m - ρ by the level-one upper bound
      have hup := Xlevel_lt_upper hν
      have heq : 1 * S.mult + (S.mult - S.rho) = 2 * S.mult - S.rho := by
        have := S.rho_lt_mult
        have := S.mult_pos
        omega
      omega

/-- Degree-two survivors are exactly `X_2`. -/
lemma cumSurvivors_two_eq_Xlevel_two {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    cumSurvivors S (firstLevelPrims S) 2 = S.Xlevel 2 := by
  have hA := firstLevelPrims_subset_S S
  have hAge := firstLevelPrims_ge_mult S
  have hApos : ∀ a ∈ firstLevelPrims S, 0 < a := by
    intro a ha
    have hle := hAge a ha
    have hm := S.mult_pos
    omega
  ext ν
  rw [mem_cumSurvivors]
  constructor
  · rintro ⟨hν, hnotbad⟩
    have hnota : ¬ (1 ≤ 2 ∧ ν ∈ sumLe (firstLevelPrims S) (2 - 1)) :=
      fun h => hnotbad (Or.inl h)
    have hnotb : ¬ (S.mult ≤ ν ∧ ν - S.mult ∈ S) :=
      fun h => hnotbad (Or.inr (Or.inl h))
    have hnotc : ¬ (1 ≤ 2 ∧ ν ∈ sumExact (firstLevelPrims S) 2 ∧
        2 * S.mult + (S.mult - S.rho) ≤ ν) :=
      fun h => hnotbad (Or.inr (Or.inr h))
    rw [mem_sumLe] at hν
    rcases hν with ⟨r, hr2, hνr⟩
    have hr2eq : r = 2 := by
      by_contra hne
      have hrle1 : r ≤ 1 := by omega
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [mem_sumLe]
      exact ⟨r, hrle1, hνr⟩
    subst hr2eq
    have hνS : ν ∈ S := sumExact_subset_of_subset (S := S) hA hνr
    have hνge : 2 * S.mult ≤ ν := sumExact_ge hAge hνr
    have hνAp : S.IsApery ν := by
      refine ⟨hνS, Or.inr ?_⟩
      intro hsub
      exact hnotb ⟨by omega, hsub⟩
    have hνlt : ν < 3 * S.mult - S.rho := by
      by_contra hge
      apply hnotc
      refine ⟨by norm_num, hνr, ?_⟩
      have heq : 2 * S.mult + (S.mult - S.rho) = 3 * S.mult - S.rho := by
        have := S.rho_lt_mult
        have := S.mult_pos
        omega
      omega
    have hνlev : S.inLevel 2 ν := by
      unfold NS.inLevel
      refine ⟨?_, hνlt⟩
      have hle : 2 * S.mult - S.rho ≤ 2 * S.mult := Nat.sub_le _ _
      omega
    exact (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hνAp, hνlev⟩
  · intro hν
    have hνAp := Xlevel_isApery hν
    have hνlev : S.inLevel 2 ν := ((S.mem_Xlevel).1 hν).2
    have hνmem2 : ν ∈ sumExact (S.Xlevel 1) 2 :=
      (Xlevel_inclusion hq hconc).1 ν hν
    have hνmemA2 : ν ∈ sumExact (firstLevelPrims S) 2 :=
      sumExact_mono_subset (X1_subset_firstLevelPrims S) hνmem2
    have hνLe : ν ∈ sumLe (firstLevelPrims S) 2 := sumExact_subset_sumLe hνmemA2
    refine ⟨hνLe, ?_⟩
    intro hbad
    rcases hbad with h | ⟨hmle, hsub⟩ | ⟨-, -, hcut⟩
    · -- (a): ν ∈ sumLe A 1
      rcases h with ⟨-, hν1⟩
      rw [mem_sumLe] at hν1
      rcases hν1 with ⟨r, hr1, hνr⟩
      have hr : r = 0 ∨ r = 1 := by omega
      rcases hr with rfl | rfl
      · rw [mem_sumExact_zero] at hνr
        subst hνr
        exact (Xlevel_pos (by norm_num : 1 ≤ 2) hν).ne' rfl
      · -- ν ∈ firstLevelPrims S, i.e. m or X_1
        rw [mem_sumExact_succ] at hνr
        rcases hνr with ⟨y, hy, a, ha, hya⟩
        rw [mem_sumExact_zero] at hy
        subst hy
        have hνeq : ν = a := by omega
        rw [hνeq] at hν hνAp hνlev
        have haA : a ∈ firstLevelPrims S := by simpa using ha
        rw [firstLevelPrims, Finset.mem_insert] at haA
        rcases haA with rfl | haX1
        · exact not_isApery_mult S hνAp
        · have hlev1 : S.inLevel 1 a := ((S.mem_Xlevel).1 haX1).2
          have h12 := inLevel_unique hνlev hlev1
          omega
    · -- (b)
      rcases hνAp.2 with hlt | hnot
      · have := Xlevel_ge_mult (by norm_num : 1 ≤ 2) hν
        omega
      · exact hnot hsub
    · -- (c): ν < 3m - ρ
      have hup := hνlev.2
      have heq : 2 * S.mult + (S.mult - S.rho) = 3 * S.mult - S.rho := by
        have := S.rho_lt_mult
        have := S.mult_pos
        omega
      omega


lemma mult_not_mem_Xlevel_one (S : NS) : S.mult ∉ S.Xlevel 1 := by
  intro h
  exact not_isApery_mult S (Xlevel_isApery h)

lemma erase_mult_firstLevelPrims (S : NS) :
    (firstLevelPrims S).erase S.mult = S.Xlevel 1 := by
  ext x
  rw [Finset.mem_erase, firstLevelPrims, Finset.mem_insert]
  constructor
  · rintro ⟨hne, hx⟩
    rcases hx with hxm | hxX1
    · exact absurd hxm hne
    · exact hxX1
  · intro hx
    refine ⟨?_, Or.inr hx⟩
    intro hxm
    subst hxm
    exact mult_not_mem_Xlevel_one S hx

/-- An Apéry sum of `j` elements of `A` cannot use `m` as a summand, hence lies
in the `j`-fold sumset of `A \ {m}`. -/
lemma sumExact_erase_mult {S : NS} {A : Finset ℕ} (hA : ∀ a ∈ A, a ∈ S) :
    ∀ {j x : ℕ}, x ∈ sumExact A j → ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) →
      x ∈ sumExact (A.erase S.mult) j := by
  intro j
  induction j with
  | zero =>
      intro x hx hnot
      rw [mem_sumExact_zero] at hx
      subst hx
      exact mem_sumExact_zero.mpr rfl
  | succ j ih =>
      intro x hx hnot
      rw [mem_sumExact_succ] at hx
      rcases hx with ⟨y, hy, a, ha, rfl⟩
      have hyS : y ∈ S := sumExact_subset_of_subset hA hy
      have haS : a ∈ S := hA a ha
      have hane : a ≠ S.mult := by
        intro h
        subst h
        apply hnot
        refine ⟨Nat.le_add_left _ _, ?_⟩
        have hsub : y + S.mult - S.mult = y := by omega
        rw [hsub]
        exact hyS
      have hnoty : ¬ (S.mult ≤ y ∧ y - S.mult ∈ S) := by
        rintro ⟨hmley, hsub⟩
        apply hnot
        refine ⟨by omega, ?_⟩
        have : y + a - S.mult = (y - S.mult) + a := by omega
        rw [this]
        exact S.add_mem hsub haS
      have hy' : y ∈ sumExact (A.erase S.mult) j := ih hy hnoty
      rw [mem_sumExact_succ]
      exact ⟨y, hy', a, by
        rw [Finset.mem_erase]
        exact ⟨hane, ha⟩, rfl⟩

/-- If `y ∈ sumLe A 2` and `y` is an Apéry element in level `j ≥ 2`, then
`y ∈ sumExact (A.erase m) 2`. -/
lemma sumLe_two_apery_to_X1 {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) {j y : ℕ} (hj : 2 ≤ j)
    (hy : y ∈ S.Xlevel j) (hyLe : y ∈ sumLe (firstLevelPrims S) 2) :
    y ∈ sumExact (S.Xlevel 1) 2 := by
  have hA := firstLevelPrims_subset_S S
  have hyAp := Xlevel_isApery hy
  have hyge : S.mult ≤ y := Xlevel_ge_mult (by omega) hy
  rw [mem_sumLe] at hyLe
  rcases hyLe with ⟨r, hr2, hyr⟩
  have hr2' : r = 2 := by
    by_contra hne
    have hrle1 : r ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrle1 with rfl | rfl
    · rw [mem_sumExact_zero] at hyr
      have := Xlevel_pos (by omega : 1 ≤ j) hy
      omega
    · rw [mem_sumExact_succ] at hyr
      rcases hyr with ⟨z, hz, a, ha, hza⟩
      rw [mem_sumExact_zero] at hz
      subst hz
      have hay : a = y := by omega
      subst hay
      have haA : a ∈ firstLevelPrims S := ha
      rw [firstLevelPrims, Finset.mem_insert] at haA
      rcases haA with rfl | haX1
      · exact not_isApery_mult S (by simpa using hyAp)
      · have hlev1 := ((S.mem_Xlevel).1 haX1).2
        have h12 := inLevel_unique (((S.mem_Xlevel).1 hy).2) hlev1
        omega
  subst hr2'
  have hnot : ¬ (S.mult ≤ y ∧ y - S.mult ∈ S) := by
    rintro ⟨-, hsub⟩
    rcases hyAp.2 with hlt | hnot
    · omega
    · exact hnot hsub
  have hmem := sumExact_erase_mult hA hyr hnot
  rwa [erase_mult_firstLevelPrims S] at hmem

/-- Degree-three survivors are `(X_3 ∩ 3X_1) \ 2X_1`. -/
lemma cumSurvivors_three_eq {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    cumSurvivors S (firstLevelPrims S) 3 =
      (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3) \ sumExact (S.Xlevel 1) 2 := by
  have hA := firstLevelPrims_subset_S S
  have hAge := firstLevelPrims_ge_mult S
  have hinc := (Xlevel_inclusion hq hconc).2.1
  ext ν
  rw [mem_cumSurvivors, Finset.mem_sdiff, Finset.mem_inter]
  constructor
  · rintro ⟨hν, hnotbad⟩
    have hnota : ¬ (1 ≤ 3 ∧ ν ∈ sumLe (firstLevelPrims S) (3 - 1)) :=
      fun h => hnotbad (Or.inl h)
    have hnotb : ¬ (S.mult ≤ ν ∧ ν - S.mult ∈ S) :=
      fun h => hnotbad (Or.inr (Or.inl h))
    have hnotc : ¬ (1 ≤ 3 ∧ ν ∈ sumExact (firstLevelPrims S) 3 ∧
        3 * S.mult + (S.mult - S.rho) ≤ ν) :=
      fun h => hnotbad (Or.inr (Or.inr h))
    rw [show (3 : ℕ) - 1 = 2 by rfl] at hnota
    rw [mem_sumLe] at hν
    rcases hν with ⟨r, hr3, hνr⟩
    have hr3eq : r = 3 := by
      by_contra hne
      have hrle2 : r ≤ 2 := by omega
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [mem_sumLe]
      exact ⟨r, hrle2, hνr⟩
    subst hr3eq
    have hνS : ν ∈ S := sumExact_subset_of_subset hA hνr
    have hνge : 3 * S.mult ≤ ν := sumExact_ge hAge hνr
    have hνAp : S.IsApery ν := by
      refine ⟨hνS, Or.inr ?_⟩
      intro hsub
      exact hnotb ⟨by omega, hsub⟩
    have hνlt : ν < 4 * S.mult - S.rho := by
      by_contra hge
      apply hnotc
      refine ⟨by norm_num, hνr, ?_⟩
      have heq : 3 * S.mult + (S.mult - S.rho) = 4 * S.mult - S.rho := by
        have := S.rho_lt_mult
        have := S.mult_pos
        omega
      omega
    have hνlev : S.inLevel 3 ν := by
      unfold NS.inLevel
      refine ⟨?_, hνlt⟩
      have hle : 3 * S.mult - S.rho ≤ 3 * S.mult := Nat.sub_le _ _
      omega
    have hνX3 : ν ∈ S.Xlevel 3 :=
      (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hνAp, hνlev⟩
    have hnoterase : ¬ (S.mult ≤ ν ∧ ν - S.mult ∈ S) := hnotb
    have hνX1 : ν ∈ sumExact (S.Xlevel 1) 3 := by
      have := sumExact_erase_mult hA hνr hnoterase
      rwa [erase_mult_firstLevelPrims S] at this
    have hνnot2 : ν ∉ sumExact (S.Xlevel 1) 2 := by
      intro h2
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [mem_sumLe]
      exact ⟨2, le_rfl, sumExact_mono_subset (X1_subset_firstLevelPrims S) h2⟩
    exact ⟨⟨hνX3, hνX1⟩, hνnot2⟩
  · rintro ⟨⟨hνX3, hνX1⟩, hνnot2⟩
    have hνAp := Xlevel_isApery hνX3
    have hνlev : S.inLevel 3 ν := ((S.mem_Xlevel).1 hνX3).2
    have hνA3 : ν ∈ sumExact (firstLevelPrims S) 3 :=
      sumExact_mono_subset (X1_subset_firstLevelPrims S) hνX1
    have hνLe : ν ∈ sumLe (firstLevelPrims S) 3 := sumExact_subset_sumLe hνA3
    refine ⟨hνLe, ?_⟩
    intro hbad
    rcases hbad with h | ⟨hmle,hsub⟩ | ⟨-, hexact, hcut⟩
    · rcases h with ⟨-, hνLe2⟩
      have h2 := sumLe_two_apery_to_X1 hq hconc (by norm_num : 2 ≤ 3) hνX3 hνLe2
      exact hνnot2 h2
    · rcases hνAp.2 with hlt | hnot
      · have := Xlevel_ge_mult (by norm_num : 1 ≤ 3) hνX3
        omega
      · exact hnot hsub
    · have hup := hνlev.2
      have heq : 3 * S.mult + (S.mult - S.rho) = 4 * S.mult - S.rho := by
        have := S.rho_lt_mult
        have := S.mult_pos
        omega
      omega

/-- Counts `u, v, w, z, ov_3, ov_4` used in the paper. -/
noncomputable def X4D (S : NS) : Finset ℕ :=
  (S.Xlevel 4).filter (fun x => x ∉ S.primitives)

noncomputable def u (S : NS) : ℕ :=
  (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 2).card

noncomputable def v (S : NS) : ℕ :=
  (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3).card

noncomputable def w (S : NS) : ℕ :=
  (X4D S ∩ sumExact (S.Xlevel 1) 3).card

noncomputable def z (S : NS) : ℕ :=
  (X4D S ∩ sumExact (S.Xlevel 1) 4).card

noncomputable def ov3 (S : NS) : ℕ :=
  (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 2 ∩ sumExact (S.Xlevel 1) 3).card

noncomputable def ov4 (S : NS) : ℕ :=
  (X4D S ∩ sumExact (S.Xlevel 1) 3 ∩ sumExact (S.Xlevel 1) 4).card

lemma card_cumSurvivors_three {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    (cumSurvivors S (firstLevelPrims S) 3).card = v S - ov3 S := by
  rw [cumSurvivors_three_eq hq hconc]
  have h1 : ((S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3) \
      sumExact (S.Xlevel 1) 2).card =
      (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3).card -
      (sumExact (S.Xlevel 1) 2 ∩
        (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3)).card := by
    rw [Finset.card_sdiff]
  have h2 : (sumExact (S.Xlevel 1) 2 ∩
      (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3)) =
      S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 2 ∩
        sumExact (S.Xlevel 1) 3 := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [h1, h2]
  rfl


lemma mem_sumExact_one {A : Finset ℕ} {x : ℕ} :
    x ∈ sumExact A 1 ↔ x ∈ A := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, mem_sumExact_succ]
  constructor
  · rintro ⟨y, hy, a, ha, rfl⟩
    rw [mem_sumExact_zero] at hy
    subst hy
    simpa using ha
  · intro hx
    exact ⟨0, mem_sumExact_zero.mpr rfl, x, hx, by simp⟩

lemma sumExact_four_not_primitive {S : NS} {A : Finset ℕ}
    (hApos : ∀ a ∈ A, 0 < a) (hA : ∀ a ∈ A, a ∈ S) {x : ℕ}
    (hx : x ∈ sumExact A 4) : ¬ S.IsPrimitive x := by
  intro hprim
  rw [show (4 : ℕ) = 3 + 1 by rfl, mem_sumExact_succ] at hx
  rcases hx with ⟨y, hy, a, ha, rfl⟩
  have hyS : y ∈ S := sumExact_subset_of_subset hA hy
  have haS : a ∈ S := hA a ha
  have hypos : 0 < y := by
    have hge : 3 * 1 ≤ y := sumExact_ge (m := 1) (fun b hb => hApos b hb) hy
    omega
  have hapos : 0 < a := hApos a ha
  exact hprim.2.2 y a hyS haS hypos hapos rfl

lemma Xlevel4_not_sumLe_three {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) {x : ℕ}
    (hx : x ∈ S.Xlevel 4) (hnot3 : x ∉ sumExact (S.Xlevel 1) 3) :
    x ∉ sumLe (firstLevelPrims S) 3 := by
  intro hle
  have hA := firstLevelPrims_subset_S S
  have hX1lt : ∀ a ∈ S.Xlevel 1, a < 2 * S.mult - S.rho := by
    intro a ha
    simpa using Xlevel_lt_upper ha
  have hxAp := Xlevel_isApery hx
  have hxge : S.mult ≤ x := Xlevel_ge_mult (by norm_num : 1 ≤ 4) hx
  have hxnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    rintro ⟨-, hsub⟩
    rcases hxAp.2 with hlt | hnot
    · omega
    · exact hnot hsub
  rw [mem_sumLe] at hle
  rcases hle with ⟨r, hr3, hxr⟩
  have hrcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hrcases with rfl | rfl | rfl | rfl
  · rw [mem_sumExact_zero] at hxr
    have hpos := Xlevel_pos (by norm_num : 1 ≤ 4) hx
    omega
  · rw [mem_sumExact_one] at hxr
    rw [firstLevelPrims, Finset.mem_insert] at hxr
    rcases hxr with hxm | hxX1
    · subst hxm
      exact not_isApery_mult S (Xlevel_isApery hx)
    · have h12 := inLevel_unique (((S.mem_Xlevel).1 hx).2)
        (((S.mem_Xlevel).1 hxX1).2)
      omega
  · have h2 : x ∈ sumExact (S.Xlevel 1) 2 := by
      have hmem := sumExact_erase_mult hA hxr hxnot
      rwa [erase_mult_firstLevelPrims S] at hmem
    have hBpos : 0 < 2 * S.mult - S.rho := by
      have := S.rho_lt_mult
      have := S.mult_pos
      omega
    have hxlt := sumExact_lt_mul hBpos hX1lt (by norm_num : 1 ≤ 2) h2
    have hlow : 4 * S.mult - S.rho ≤ x := (((S.mem_Xlevel).1 hx).2).1
    have hleB : 2 * (2 * S.mult - S.rho) ≤ 4 * S.mult - S.rho := by
      have := S.rho_lt_mult
      have := S.mult_pos
      omega
    omega
  · have h3 : x ∈ sumExact (S.Xlevel 1) 3 := by
      have hmem := sumExact_erase_mult hA hxr hxnot
      rwa [erase_mult_firstLevelPrims S] at hmem
    exact hnot3 h3

lemma mem_X4D {S : NS} {x : ℕ} :
    x ∈ X4D S ↔ x ∈ S.Xlevel 4 ∧ x ∉ S.primitives := by
  simp [X4D]

/-- Degree-four survivors are `(X_4 ∩ D ∩ 4X_1) \ 3X_1`. -/
lemma cumSurvivors_four_eq {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    cumSurvivors S (firstLevelPrims S) 4 =
      (X4D S ∩ sumExact (S.Xlevel 1) 4) \ sumExact (S.Xlevel 1) 3 := by
  have hA := firstLevelPrims_subset_S S
  have hAge := firstLevelPrims_ge_mult S
  have hApos : ∀ a ∈ firstLevelPrims S, 0 < a := by
    intro a ha
    have hle := hAge a ha
    have hm := S.mult_pos
    omega
  have hinc := (Xlevel_inclusion hq hconc).2.2
  ext ν
  rw [mem_cumSurvivors, Finset.mem_sdiff, Finset.mem_inter]
  constructor
  · rintro ⟨hν, hnotbad⟩
    have hnota : ¬ (1 ≤ 4 ∧ ν ∈ sumLe (firstLevelPrims S) (4 - 1)) :=
      fun h => hnotbad (Or.inl h)
    have hnotb : ¬ (S.mult ≤ ν ∧ ν - S.mult ∈ S) :=
      fun h => hnotbad (Or.inr (Or.inl h))
    have hnotc : ¬ (1 ≤ 4 ∧ ν ∈ sumExact (firstLevelPrims S) 4 ∧
        4 * S.mult + (S.mult - S.rho) ≤ ν) :=
      fun h => hnotbad (Or.inr (Or.inr h))
    rw [show (4 : ℕ) - 1 = 3 by rfl] at hnota
    rw [mem_sumLe] at hν
    rcases hν with ⟨r, hr4, hνr⟩
    have hr4eq : r = 4 := by
      by_contra hne
      have hrle3 : r ≤ 3 := by omega
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [mem_sumLe]
      exact ⟨r, hrle3, hνr⟩
    subst hr4eq
    have hνS : ν ∈ S := sumExact_subset_of_subset hA hνr
    have hνge : 4 * S.mult ≤ ν := sumExact_ge hAge hνr
    have hνAp : S.IsApery ν := by
      refine ⟨hνS, Or.inr ?_⟩
      intro hsub
      exact hnotb ⟨by omega, hsub⟩
    have hc : S.conductor = 4 * S.mult - S.rho := by
      rw [S.conductor_eq_q_mul_sub_rho, hq]
    have hνltcm : ν < S.conductor + S.mult :=
      S.apery_lt_conductor_add_mult hνAp
    have hνlt : ν < 5 * S.mult - S.rho := by
      rw [hc] at hνltcm
      have heq : 4 * S.mult - S.rho + S.mult = 5 * S.mult - S.rho := by
        have := S.rho_lt_mult
        have := S.mult_pos
        omega
      omega
    have hνlev : S.inLevel 4 ν := by
      unfold NS.inLevel
      refine ⟨?_, hνlt⟩
      have hle : 4 * S.mult - S.rho ≤ 4 * S.mult := Nat.sub_le _ _
      omega
    have hνX4 : ν ∈ S.Xlevel 4 :=
      (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hνAp, hνlev⟩
    have hνnotprim : ν ∉ S.primitives := by
      intro hprim
      exact sumExact_four_not_primitive hApos hA hνr
        ((S.mem_primitives).1 hprim)
    have hνX4D : ν ∈ X4D S := (mem_X4D).2 ⟨hνX4, hνnotprim⟩
    have hνX1 : ν ∈ sumExact (S.Xlevel 1) 4 := by
      have := sumExact_erase_mult hA hνr hnotb
      rwa [erase_mult_firstLevelPrims S] at this
    have hνnot3 : ν ∉ sumExact (S.Xlevel 1) 3 := by
      intro h3
      apply hnota
      refine ⟨by norm_num, ?_⟩
      rw [mem_sumLe]
      exact ⟨3, le_rfl, sumExact_mono_subset (X1_subset_firstLevelPrims S) h3⟩
    exact ⟨⟨hνX4D, hνX1⟩, hνnot3⟩
  · rintro ⟨⟨hνX4D, hνX1⟩, hνnot3⟩
    rcases (mem_X4D).1 hνX4D with ⟨hνX4, hνnotprim⟩
    have hνAp := Xlevel_isApery hνX4
    have hνlev : S.inLevel 4 ν := ((S.mem_Xlevel).1 hνX4).2
    have hνA4 : ν ∈ sumExact (firstLevelPrims S) 4 :=
      sumExact_mono_subset (X1_subset_firstLevelPrims S) hνX1
    have hνLe : ν ∈ sumLe (firstLevelPrims S) 4 := sumExact_subset_sumLe hνA4
    refine ⟨hνLe, ?_⟩
    intro hbad
    rcases hbad with h | ⟨hmle, hsub⟩ | ⟨-, hexact, hcut⟩
    · rcases h with ⟨-, hνLe3⟩
      exact Xlevel4_not_sumLe_three hq hconc hνX4 hνnot3 hνLe3
    · rcases hνAp.2 with hlt | hnot
      · have := Xlevel_ge_mult (by norm_num : 1 ≤ 4) hνX4
        omega
      · exact hnot hsub
    · have hup := hνlev.2
      have heq : 4 * S.mult + (S.mult - S.rho) = 5 * S.mult - S.rho := by
        have := S.rho_lt_mult
        have := S.mult_pos
        omega
      omega

lemma card_cumSurvivors_four {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    (cumSurvivors S (firstLevelPrims S) 4).card = z S - ov4 S := by
  rw [cumSurvivors_four_eq hq hconc]
  have h1 : ((X4D S ∩ sumExact (S.Xlevel 1) 4) \
      sumExact (S.Xlevel 1) 3).card =
      (X4D S ∩ sumExact (S.Xlevel 1) 4).card -
      (sumExact (S.Xlevel 1) 3 ∩
        (X4D S ∩ sumExact (S.Xlevel 1) 4)).card := by
    rw [Finset.card_sdiff]
  have h2 : (sumExact (S.Xlevel 1) 3 ∩
      (X4D S ∩ sumExact (S.Xlevel 1) 4)) =
      X4D S ∩ sumExact (S.Xlevel 1) 3 ∩
        sumExact (S.Xlevel 1) 4 := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [h1, h2]
  rfl


lemma cumSurvivors_ge_five_empty {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) {j : ℕ} (hj : 5 ≤ j) :
    cumSurvivors S (firstLevelPrims S) j = ∅ := by
  ext ν
  simp
  intro hν
  rw [mem_cumSurvivors] at hν
  rcases hν with ⟨hle, hnotbad⟩
  have hnota : ¬ (1 ≤ j ∧ ν ∈ sumLe (firstLevelPrims S) (j - 1)) :=
    fun h => hnotbad (Or.inl h)
  have hnotb : ¬ (S.mult ≤ ν ∧ ν - S.mult ∈ S) :=
    fun h => hnotbad (Or.inr (Or.inl h))
  have hAge := firstLevelPrims_ge_mult S
  have hA := firstLevelPrims_subset_S S
  rw [mem_sumLe] at hle
  rcases hle with ⟨r, hrj, hνr⟩
  have hreq : r = j := by
    by_contra hne
    have hrle : r ≤ j - 1 := by omega
    apply hnota
    refine ⟨by omega, ?_⟩
    rw [mem_sumLe]
    exact ⟨r, hrle, hνr⟩
  subst r
  have hνge : j * S.mult ≤ ν := sumExact_ge hAge hνr
  have hνge5 : 5 * S.mult ≤ ν := by
    have := Nat.mul_le_mul_right S.mult hj
    omega
  have hνS : ν ∈ S := sumExact_subset_of_subset hA hνr
  have hνAp : S.IsApery ν := by
    refine ⟨hνS, Or.inr ?_⟩
    intro hsub
    exact hnotb ⟨by omega, hsub⟩
  have hc : S.conductor = 4 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hlt := S.apery_lt_conductor_add_mult hνAp
  have hlt' : ν < 5 * S.mult - S.rho := by
    rw [hc] at hlt
    have heq : 4 * S.mult - S.rho + S.mult = 5 * S.mult - S.rho := by
      have := S.rho_lt_mult
      have := S.mult_pos
      omega
    omega
  omega

lemma alpha_two_eq_Xlevel_two {S : NS} (hq : S.q = 4) :
    S.alpha 2 = (S.Xlevel 2).card := by
  unfold NS.alpha
  rw [if_pos (by omega)]

/-- **Lemma `lem:hilbertcum`**: the cumulative quotient has Hilbert function
`(1, |X_1|, α_2, v - ov_3, z - ov_4, 0, 0, ...)`. -/
theorem hilbert_cumulative_formula {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    (cumSurvivors S (firstLevelPrims S) 0).card = 1 ∧
    (cumSurvivors S (firstLevelPrims S) 1).card = (S.Xlevel 1).card ∧
    (cumSurvivors S (firstLevelPrims S) 2).card = S.alpha 2 ∧
    (cumSurvivors S (firstLevelPrims S) 3).card = v S - ov3 S ∧
    (cumSurvivors S (firstLevelPrims S) 4).card = z S - ov4 S ∧
    (∀ j, 5 ≤ j → (cumSurvivors S (firstLevelPrims S) j).card = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cumSurvivors_zero]
    simp
  · rw [cumSurvivors_one_eq_Xlevel_one]
  · rw [cumSurvivors_two_eq_Xlevel_two hq hconc, alpha_two_eq_Xlevel_two hq]
  · exact card_cumSurvivors_three hq hconc
  · exact card_cumSurvivors_four hq hconc
  · intro j hj
    rw [cumSurvivors_ge_five_empty hq hconc hj]
    simp

lemma alpha_three_eq {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.alpha 3 = u S + v S - ov3 S := by
  have hq3 : S.alpha 3 = (S.Xlevel 3).card := by
    unfold NS.alpha
    rw [if_pos (by omega)]
  have hinc := (Xlevel_inclusion hq hconc).2.1
  have hunion : S.Xlevel 3 =
      (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 2) ∪
        (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3) := by
    ext x
    constructor
    · intro hx
      rcases hinc x hx with h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h3⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_inter.mp h).1
  have hinter : (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 2) ∩
      (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3) =
      S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 2 ∩
        sumExact (S.Xlevel 1) 3 := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  have hcard := Finset.card_union_add_card_inter
    (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 2)
    (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3)
  have hcard' : ((S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 2) ∪
      (S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3)).card = u S + v S - ov3 S := by
    rw [hinter] at hcard
    rw [u, v, ov3]
    omega
  rw [hq3, hunion, hcard']

lemma alpha_four_eq {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.alpha 4 = w S + z S - ov4 S := by
  have hX4D : S.alpha 4 = (X4D S).card := by
    unfold NS.alpha NS.XqMinusP X4D
    rw [if_neg (by omega : ¬ (4 < S.q)), if_pos (by omega : (4 : ℕ) = S.q)]
    rw [hq]
  have hinc := (Xlevel_inclusion hq hconc).2.2
  have hunion : X4D S =
      (X4D S ∩ sumExact (S.Xlevel 1) 3) ∪
        (X4D S ∩ sumExact (S.Xlevel 1) 4) := by
    ext x
    rw [mem_X4D]
    constructor
    · rintro ⟨hx4, hnp⟩
      rcases hinc x hx4 hnp with h3 | h4
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(mem_X4D).2 ⟨hx4, hnp⟩, h3⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(mem_X4D).2 ⟨hx4, hnp⟩, h4⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (mem_X4D).1 (Finset.mem_inter.mp h).1
      · exact (mem_X4D).1 (Finset.mem_inter.mp h).1
  have hinter : (X4D S ∩ sumExact (S.Xlevel 1) 3) ∩
      (X4D S ∩ sumExact (S.Xlevel 1) 4) =
      X4D S ∩ sumExact (S.Xlevel 1) 3 ∩
        sumExact (S.Xlevel 1) 4 := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  have hcard := Finset.card_union_add_card_inter
    (X4D S ∩ sumExact (S.Xlevel 1) 3)
    (X4D S ∩ sumExact (S.Xlevel 1) 4)
  have hcard' : ((X4D S ∩ sumExact (S.Xlevel 1) 3) ∪
      (X4D S ∩ sumExact (S.Xlevel 1) 4)).card = w S + z S - ov4 S := by
    rw [hinter] at hcard
    rw [w, z, ov4]
    omega
  rw [hX4D, hunion, hcard']


/-- `R(k) = 3k(k-1) + C(k,3)`. -/
def R (k : ℕ) : ℕ := 3 * k * (k - 1) + Nat.choose k 3

/-- The three numerical inequalities derived in the paper from condensed
Macaulay applied to the Apéry quotient algebras.  They are kept as a structure
so that the algebraic derivation of Theorem C is separated from the missing
Lean formalization of condensed Macaulay itself. -/
structure MacaulayBoundsFor (S : NS) : Prop where
  hk : 4 ≤ S.Pleft.card
  lemma_one : 4 * z S ≤ S.Pleft.card * (S.alpha 2 + v S)
  lemma_two : 4 * (v S + w S) ≤ R S.Pleft.card +
    (S.Pleft.card - 4) * (S.alpha 2 + u S)
  lemma_three : 4 * (z S - ov4 S) ≤ S.Pleft.card *
    (S.alpha 2 + (v S - ov3 S))

/-- **Theorem `thm:C`** (arithmetic part): the Macaulay inequalities imply
`4 α_4 ≤ R + (2k-4) α_2 + (k-4) α_3`. -/
theorem theorem_C_arithmetic (k α2 α3 α4 u v w z ov3 ov4 : ℕ)
    (hk : 4 ≤ k)
    (ha3 : (α3 : ℤ) + (ov3 : ℤ) = (u : ℤ) + (v : ℤ))
    (ha4 : (α4 : ℤ) = (w : ℤ) + ((z : ℤ) - (ov4 : ℤ)))
    (h2 : 4 * ((v : ℤ) + (w : ℤ)) ≤
      (R k : ℤ) + ((k : ℤ) - 4) * ((α2 : ℤ) + (u : ℤ)))
    (h3 : 4 * ((z : ℤ) - (ov4 : ℤ)) ≤
      (k : ℤ) * ((α2 : ℤ) + ((v : ℤ) - (ov3 : ℤ)))) :
    4 * (α4 : ℤ) ≤ (R k : ℤ) + (2 * (k : ℤ) - 4) * (α2 : ℤ) +
      ((k : ℤ) - 4) * (α3 : ℤ) := by
  have hov3 : (0 : ℤ) ≤ (ov3 : ℤ) := by positivity
  have hk' : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  nlinarith [h2, h3, ha3, ha4, hov3, hk']

lemma ov3_le_u (S : NS) : ov3 S ≤ u S := by
  have hsub : S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 2 ∩
      sumExact (S.Xlevel 1) 3 ⊆ S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 2 := by
    intro x hx
    simp only [Finset.mem_inter] at hx ⊢
    exact hx.1
  exact Finset.card_le_card hsub

lemma ov4_le_w (S : NS) : ov4 S ≤ w S := by
  have hsub : X4D S ∩ sumExact (S.Xlevel 1) 3 ∩
      sumExact (S.Xlevel 1) 4 ⊆ X4D S ∩ sumExact (S.Xlevel 1) 3 := by
    intro x hx
    simp only [Finset.mem_inter] at hx ⊢
    exact hx.1
  exact Finset.card_le_card hsub

/-- **Theorem `thm:C`** for a concentrated profile at depth four, conditional on
the three Macaulay bounds. -/
theorem theorem_C_concentrated {S : NS} (hq : S.q = 4)
    (hconc : S.Pleft = firstLevelPrims S) (hM : MacaulayBoundsFor S) :
    (4 : ℤ) * (S.alpha 4 : ℤ) ≤ (R S.Pleft.card : ℤ) +
      (2 * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
      ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ) := by
  have hk : 4 ≤ S.Pleft.card := hM.hk
  have ha3 := alpha_three_eq hq hconc
  have ha4 := alpha_four_eq hq hconc
  have ha3Z : (S.alpha 3 : ℤ) + (ov3 S : ℤ) = (u S : ℤ) + (v S : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) ha3
    have hle : ov3 S ≤ u S + v S := by
      have := ov3_le_u S; omega
    rw [Nat.cast_sub hle] at h
    push_cast at h
    omega
  have ha4Z : (S.alpha 4 : ℤ) = (w S : ℤ) + ((z S : ℤ) - (ov4 S : ℤ)) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) ha4
    have hle : ov4 S ≤ w S + z S := by
      have := ov4_le_w S; omega
    rw [Nat.cast_sub hle] at h
    push_cast at h
    linarith
  have h2Z : 4 * ((v S : ℤ) + (w S : ℤ)) ≤
      (R S.Pleft.card : ℤ) + ((S.Pleft.card : ℤ) - 4) *
        ((S.alpha 2 : ℤ) + (u S : ℤ)) := by
    have h := hM.lemma_two
    have h' : (4 : ℤ) * ((v S + w S : ℕ) : ℤ) ≤
        (R S.Pleft.card : ℤ) +
        ((S.Pleft.card - 4 : ℕ) : ℤ) * ((S.alpha 2 + u S : ℕ) : ℤ) := by
      exact_mod_cast h
    have hk4 : 4 ≤ S.Pleft.card := hk
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hk4] at h'
    exact h'
  have h3Z : 4 * ((z S : ℤ) - (ov4 S : ℤ)) ≤
      (S.Pleft.card : ℤ) * ((S.alpha 2 : ℤ) + ((v S : ℤ) - (ov3 S : ℤ))) := by
    have h := hM.lemma_three
    have h' : (4 : ℤ) * ((z S - ov4 S : ℕ) : ℤ) ≤
        (S.Pleft.card : ℤ) *
          (((S.alpha 2 : ℕ) : ℤ) + ((v S - ov3 S : ℕ) : ℤ)) := by
      exact_mod_cast h
    have hov3le : ov3 S ≤ v S := by
      have hsub : S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 2 ∩
          sumExact (S.Xlevel 1) 3 ⊆ S.Xlevel 3 ∩ sumExact (S.Xlevel 1) 3 := by
        intro x hx
        simp only [Finset.mem_inter] at hx ⊢
        exact ⟨hx.1.1, hx.2⟩
      exact Finset.card_le_card hsub
    have hov4_z : ov4 S ≤ z S := by
      have hsub : X4D S ∩ sumExact (S.Xlevel 1) 3 ∩
          sumExact (S.Xlevel 1) 4 ⊆ X4D S ∩ sumExact (S.Xlevel 1) 4 := by
        intro x hx
        simp only [Finset.mem_inter] at hx ⊢
        exact ⟨hx.1.1, hx.2⟩
      exact Finset.card_le_card hsub
    rw [Nat.cast_sub hov4_z, Nat.cast_sub hov3le] at h'
    simpa [Nat.cast_add] using h'
  exact theorem_C_arithmetic S.Pleft.card (S.alpha 2) (S.alpha 3) (S.alpha 4)
    (u S) (v S) (w S) (z S) (ov3 S) (ov4 S) hk ha3Z ha4Z h2Z h3Z

end Section5

end NumericalSemigroup
