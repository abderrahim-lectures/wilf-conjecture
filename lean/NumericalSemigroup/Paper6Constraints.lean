import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.Paper5StrongFail

/-!
# Paper 6, Section 6: additive constraints

This file formalizes the five additive constraints of Section 6 of
`papers/wilf-corrected-concentrated-bound.tex` (v3) at arbitrary depth `q`:

* `lem_ckpm`  -- multi-source sumset capacity;
* `lem_s1`    -- level-1 shift capacity;
* `residue_sum_packing_core`, `lem_rs` -- residue-sum packing (concentrated);
* `lem_rsg`   -- general residue-sum packing;
* `lem_sc`    -- scaling inequality;

together with the specializations recorded in `rem:linear` and the basic
multiset / sumset infrastructure they rely on.

All statements are over `S : NS` and the exact-length strata
`gStratum S S.Pleft j r` of `Depth5GenStrata`.  The multiset bound is
`gB S.Pleft.card r = C(n+r-2, r)` with `n = |S.Pleft|`.
-/

open scoped BigOperators
open NumericalSemigroup Section5 Depth5Gen
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Depth5Bands

namespace NumericalSemigroup.Paper6Constraints

noncomputable section

/-! ## Notation from the paper -/

/-- The paper's set `B = P ∩ L \ {m}` of left primitives other than `m`. -/
def Bset (S : NS) : Finset ℕ := S.Pleft.erase S.mult

/-- The paper's exact-length stratum `A_{u,r}`. -/
abbrev stratumA (S : NS) (u r : ℕ) : Finset ℕ := gStratum S S.Pleft u r

/-- The paper's `β_{u,r} = |A_{u,r}|`. -/
abbrev betaA (S : NS) (u r : ℕ) : ℕ := gbeta S S.Pleft u r

/-- The paper's multiset count `B_r = C(n+r-2, r)` with `n = |P ∩ L|`. -/
abbrev BandCount (S : NS) (r : ℕ) : ℕ := gB S.Pleft.card r

/-! ## Elementary level and stratum facts -/

/-- Membership in a level rewritten as an additive interval condition for
`x + ρ`.  For `j ≥ 1`, `x ∈ I_j` iff `j m ≤ x + ρ < (j+1) m`. -/
lemma inLevel_iff_add {S : NS} {j x : ℕ} (hj : 1 ≤ j) :
    S.inLevel j x ↔ j * S.mult ≤ x + S.rho ∧ x + S.rho < (j + 1) * S.mult := by
  unfold NS.inLevel
  have hm := S.mult_pos
  have hρ := S.rho_lt_mult
  have hjρ : S.rho ≤ j * S.mult := by
    have h1 : S.mult ≤ j * S.mult := by
      simpa using Nat.mul_le_mul_right S.mult hj
    omega
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor <;> omega

/-- A stratum element lies in the Apéry level `j` of `S`. -/
lemma stratumA_subset_Xlevel {S : NS} {j r x : ℕ} (hx : x ∈ stratumA S j r) :
    x ∈ S.Xlevel j :=
  Depth5Bands.aperyLevel_subset_Xlevel S j (gStratum_subset_aperyLevel hx)

/-- A stratum element lies in level `j`. -/
lemma stratumA_inLevel {S : NS} {j r x : ℕ} (hx : x ∈ stratumA S j r) :
    S.inLevel j x :=
  ((S.mem_Xlevel).1 (stratumA_subset_Xlevel hx)).2

/-- A stratum element is Apéry. -/
lemma stratumA_isApery {S : NS} {j r x : ℕ} (hx : x ∈ stratumA S j r) :
    S.IsApery x :=
  Xlevel_isApery (stratumA_subset_Xlevel hx)

/-- A stratum element belongs to `sumExact S.Pleft r`. -/
lemma stratumA_mem_sumExact {S : NS} {j r x : ℕ} (hx : x ∈ stratumA S j r) :
    x ∈ sumExact S.Pleft r :=
  (mem_gStratum.mp hx).2.1

/-- An element of `A_{j,r}` with `r ≥ 1` is positive and at least `r * m`. -/
lemma stratumA_ge {S : NS} {j r x : ℕ} (_hr : 1 ≤ r) (hx : x ∈ stratumA S j r) :
    r * S.mult ≤ x :=
  sumExact_ge (Depth5Gen.Pleft_ge_mult S) (stratumA_mem_sumExact hx)

/-- An Apéry stratum `A_{j,r}` with `r ≥ 1` has `r ≤ j`. -/
lemma stratumA_le_level {S : NS} {j r x : ℕ} (hr : 1 ≤ r) (hx : x ∈ stratumA S j r) :
    r ≤ j := by
  have hge : r * S.mult ≤ x := stratumA_ge hr hx
  have hup : x < (j + 1) * S.mult - S.rho := (stratumA_inLevel hx).2
  have hsub : (j + 1) * S.mult - S.rho ≤ (j + 1) * S.mult := Nat.sub_le _ _
  have hlt : r * S.mult < (j + 1) * S.mult := by omega
  have hlt' : r < j + 1 := Nat.lt_of_mul_lt_mul_right hlt
  omega

/-- The level of an element of `A_{j,r}` (`r ≥ 1`) is in `[1, q]`. -/
lemma stratumA_level_bounds {S : NS} {j r x : ℕ} (hr : 1 ≤ r) (hx : x ∈ stratumA S j r) :
    1 ≤ j ∧ j ≤ S.q := by
  have hrj := stratumA_le_level hr hx
  have h1 : 1 ≤ j := le_trans hr hrj
  have hap := stratumA_isApery hx
  obtain ⟨j', hj'q, hj'⟩ := Depth5Bands.exists_level_of_apery ((S.mem_apery).2 hap)
  have heq : j' = j := inLevel_unique hj' (stratumA_inLevel hx)
  subst heq
  exact ⟨h1, hj'q⟩

/-- A stratum element has level `j` only when `1 ≤ j ≤ q` (for `r ≥ 1`). -/
lemma stratumA_eq_empty_of_level_zero {S : NS} {r : ℕ} (hr : 1 ≤ r) :
    stratumA S 0 r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hb := stratumA_level_bounds hr hx
  omega

/-- A stratum element has level `j` only when `1 ≤ j ≤ q` (for `r ≥ 1`). -/
lemma stratumA_eq_empty_of_level_gt {S : NS} {j r : ℕ} (hr : 1 ≤ r) (hj : S.q < j) :
    stratumA S j r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hb := stratumA_level_bounds hr hx
  omega

/-- `β_{j,r} = 0` outside the level range `[1,q]` for `r ≥ 1`. -/
lemma betaA_eq_zero_of_level_zero {S : NS} {r : ℕ} (hr : 1 ≤ r) :
    betaA S 0 r = 0 := by
  change (stratumA S 0 r).card = 0
  rw [stratumA_eq_empty_of_level_zero hr]
  simp

/-- `β_{j,r} = 0` for `j > q` and `r ≥ 1`. -/
lemma betaA_eq_zero_of_level_gt {S : NS} {j r : ℕ} (hr : 1 ≤ r) (hj : S.q < j) :
    betaA S j r = 0 := by
  change (stratumA S j r).card = 0
  rw [stratumA_eq_empty_of_level_gt hr hj]
  simp

/-- An element of `A_{j,r}` (`r ≥ 1`) is a sum of `r` elements of
`B = Pleft \ {m}`. -/
lemma stratumA_mem_sumExact_Bset {S : NS} {j r x : ℕ} (hr : 1 ≤ r)
    (hx : x ∈ stratumA S j r) :
    x ∈ sumExact (Bset S) r := by
  have hexact := stratumA_mem_sumExact hx
  have hap := stratumA_isApery hx
  have hxge : r * S.mult ≤ x := stratumA_ge hr hx
  have hmge : S.mult ≤ x := by
    have : S.mult ≤ r * S.mult := by
      simpa using Nat.mul_le_mul_right S.mult hr
    omega
  have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro hsubm
    rcases hap.2 with hlt | hnot
    · omega
    · exact hnot hsubm.2
  exact sumExact_erase_mult (Depth5Gen.Pleft_subset_S S) hexact hnot

/-! ## Multiset counting for `B = Pleft \ {m}` -/

/-- `m` is a left primitive whenever `q ≥ 2`. -/
lemma mult_mem_Pleft {S : NS} (hq : 2 ≤ S.q) : S.mult ∈ S.Pleft :=
  mult_mem_Pleft_gen hq

/-- The cardinality of `B = Pleft \ {m}` is `n - 1`. -/
lemma card_Bset {S : NS} (hq : 2 ≤ S.q) :
    (Bset S).card = S.Pleft.card - 1 := by
  unfold Bset
  exact Finset.card_erase_of_mem (mult_mem_Pleft hq)

/-- The cardinality of the `r`-multisets from `B` equals `B_r`. -/
lemma card_sym_Bset {S : NS} (hq : 2 ≤ S.q) (r : ℕ) :
    ((Bset S).sym r).card = BandCount S r := by
  have hmP : S.mult ∈ S.Pleft := mult_mem_Pleft hq
  have hn1 : 1 ≤ S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, hmP⟩
  rw [Depth5Bands.card_sym, card_Bset hq]
  unfold BandCount gB
  congr 1
  omega

/-- Membership of a multiset sum in `sumExact`. -/
lemma symSum_mem_sumExact {A : Finset ℕ} {r : ℕ} {μ : Sym ℕ r}
    (hμ : μ ∈ A.sym r) : symSum μ ∈ sumExact A r := by
  rw [Depth5Bands.sumExact_eq_image_symSum]
  exact Finset.mem_image.mpr ⟨μ, hμ, rfl⟩

/-- Every element of an exact sumset has a representing multiset. -/
lemma exists_sym_rep {A : Finset ℕ} {r x : ℕ} (hx : x ∈ sumExact A r) :
    ∃ μ ∈ A.sym r, symSum μ = x := by
  rw [Depth5Bands.sumExact_eq_image_symSum] at hx
  rcases Finset.mem_image.mp hx with ⟨μ, hμ, hsum⟩
  exact ⟨μ, hμ, hsum⟩

/-- A single stratum count is bounded by the multiset count `B_r`. -/
lemma betaA_le_BandCount (S : NS) (hq : 2 ≤ S.q) {j r : ℕ} (hr : 1 ≤ r) :
    betaA S j r ≤ BandCount S r := by
  have hsub : stratumA S j r ⊆ sumExact (Bset S) r :=
    fun x hx => stratumA_mem_sumExact_Bset hr hx
  have h1 : (stratumA S j r).card ≤ (sumExact (Bset S) r).card :=
    Finset.card_le_card hsub
  have h2 : (sumExact (Bset S) r).card ≤ ((Bset S).sym r).card := by
    rw [Depth5Bands.sumExact_eq_image_symSum]
    exact Finset.card_image_le
  have h3 : ((Bset S).sym r).card = BandCount S r := card_sym_Bset (S := S) hq r
  exact le_trans h1 (le_trans h2 (le_of_eq h3))

/-- The equality case `β_{j,r} = B_r`: every multiset from `B` of size `r`
has its sum in `A_{j,r}`, and `symSum` is injective on `B.sym r`. -/
lemma symSum_bijection_of_card_eq (S : NS) (hq : 2 ≤ S.q) {j r : ℕ}
    (hr : 1 ≤ r) (hβ : betaA S j r = BandCount S r) :
    (∀ μ ∈ (Bset S).sym r, symSum μ ∈ stratumA S j r) ∧
    (∀ μ₁ ∈ (Bset S).sym r, ∀ μ₂ ∈ (Bset S).sym r,
      symSum μ₁ = symSum μ₂ → μ₁ = μ₂) := by
  classical
  have hsub : stratumA S j r ⊆ sumExact (Bset S) r :=
    fun x hx => stratumA_mem_sumExact_Bset hr hx
  have himg : sumExact (Bset S) r = ((Bset S).sym r).image symSum :=
    Depth5Bands.sumExact_eq_image_symSum (Bset S) r
  have hcardA : (stratumA S j r).card = ((Bset S).sym r).card := by
    calc (stratumA S j r).card = betaA S j r := rfl
      _ = BandCount S r := hβ
      _ = ((Bset S).sym r).card := (card_sym_Bset (S := S) hq r).symm
  have hAsubimg : stratumA S j r ⊆ ((Bset S).sym r).image symSum := by
    intro x hx
    rw [← himg]
    exact hsub hx
  have himgeq : ((Bset S).sym r).image symSum = stratumA S j r := by
    have hle : (((Bset S).sym r).image symSum).card ≤ (stratumA S j r).card := by
      have hc : (((Bset S).sym r).image symSum).card ≤ ((Bset S).sym r).card :=
        Finset.card_image_le
      omega
    exact (Finset.eq_of_subset_of_card_le hAsubimg hle).symm
  have hcardimg : (((Bset S).sym r).image symSum).card =
      ((Bset S).sym r).card := by
    rw [himgeq, hcardA]
  have hinj : Set.InjOn (fun μ : Sym ℕ r => symSum μ) ↑((Bset S).sym r) :=
    Finset.injOn_of_card_image_eq hcardimg
  constructor
  · intro μ hμ
    have : symSum μ ∈ ((Bset S).sym r).image symSum :=
      Finset.mem_image.mpr ⟨μ, hμ, rfl⟩
    rwa [himgeq] at this
  · intro μ₁ hμ₁ μ₂ hμ₂ heq
    exact hinj hμ₁ hμ₂ heq

/-- Total exact-`r` stratum count is bounded by `B_r` (restatement of
`sum_gbeta_le_choose_gen`). -/
lemma gT_le_BandCount (S : NS) (hq : 2 ≤ S.q) {r : ℕ} (hr : 1 ≤ r) :
    gT S r ≤ BandCount S r := by
  unfold gT BandCount gB
  exact sum_gbeta_le_choose_gen S hq hr

end

end NumericalSemigroup.Paper6Constraints

namespace NumericalSemigroup.Paper6Constraints

open scoped BigOperators
open NumericalSemigroup Section5 Depth5Gen Depth5Bands
open NumericalSemigroup.GeneralProfileBands

noncomputable section

/-! ## Sumsets and finite-set growth -/

/-- Minkowski sum of two finite subsets of `ℕ`. -/
def sumset (X Y : Finset ℕ) : Finset ℕ :=
  X.biUnion (fun a => Y.image (fun b => a + b))

/-- Membership in the Minkowski sum. -/
lemma mem_sumset {X Y : Finset ℕ} {x : ℕ} :
    x ∈ sumset X Y ↔ ∃ a ∈ X, ∃ b ∈ Y, a + b = x := by
  simp [sumset, Finset.mem_biUnion, Finset.mem_image]

/-- Iterated Minkowski sum of `k` finite subsets of `ℕ`. -/
def minkSumFin : (k : ℕ) → (Fin k → Finset ℕ) → Finset ℕ
  | 0, _ => {0}
  | k + 1, f => sumset (f 0) (minkSumFin k (fun i => f i.succ))

/-- Membership in the iterated Minkowski sum. -/
lemma mem_minkSumFin : ∀ {k : ℕ} {f : Fin k → Finset ℕ} {x : ℕ},
    x ∈ minkSumFin k f ↔
      ∃ y : Fin k → ℕ, (∀ i, y i ∈ f i) ∧ ∑ i, y i = x := by
  intro k
  induction k with
  | zero =>
      intro f x
      simp only [minkSumFin, Finset.mem_singleton]
      constructor
      · intro hx
        refine ⟨fun i => i.elim0, ?_, ?_⟩
        · intro i; exact i.elim0
        · simpa using hx.symm
      · rintro ⟨y, -, hsum⟩
        simpa using hsum.symm
  | succ k ih =>
      intro f x
      simp only [minkSumFin]
      rw [mem_sumset]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [ih] at hb
        rcases hb with ⟨y, hy, hsum⟩
        refine ⟨Fin.cons a y, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact ha
          · intro j; exact hy j
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [hsum]
      · rintro ⟨y, hy, hsum⟩
        refine ⟨y 0, hy 0, ∑ i : Fin k, y i.succ, ?_, ?_⟩
        · rw [ih]
          exact ⟨fun i => y i.succ, fun i => hy i.succ, rfl⟩
        · rw [Fin.sum_univ_succ] at hsum
          exact hsum

/-- Iterated Minkowski sum of nonempty finite sets is nonempty. -/
lemma minkSumFin_nonempty {k : ℕ} {f : Fin k → Finset ℕ}
    (hne : ∀ i, (f i).Nonempty) : (minkSumFin k f).Nonempty := by
  classical
  choose y hy using hne
  exact ⟨∑ i, y i, mem_minkSumFin.mpr ⟨y, hy, rfl⟩⟩

/-- Two-set sumset growth in `ℕ`: `|X + Y| ≥ |X| + |Y| - 1`. -/
lemma card_add_ge (X Y : Finset ℕ) (hX : X.Nonempty) (hY : Y.Nonempty) :
    X.card + Y.card ≤ (sumset X Y).card + 1 := by
  classical
  have key : ∀ n : ℕ, ∀ (Y : Finset ℕ), Y.card = n → Y.Nonempty →
      X.card + Y.card ≤ (sumset X Y).card + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y hYn hY
      by_cases hn1 : n = 1
      · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : Y.card = 1)
        subst hy
        have hXY : sumset X ({y} : Finset ℕ) = X.image (fun x => x + y) := by
          ext z
          simp only [mem_sumset, Finset.mem_singleton, Finset.mem_image]
          constructor
          · rintro ⟨a, ha, b, rfl, rfl⟩
            exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨a, ha, y, rfl, rfl⟩
        rw [hXY]
        have hcard : (X.image (fun x => x + y)).card = X.card :=
          Finset.card_image_of_injective X (fun a b hab => by omega)
        omega
      · have hn2 : 2 ≤ n := by
          have hpos : 0 < Y.card := Finset.card_pos.mpr hY
          omega
        let y := Y.max' hY
        let Y' := Y.erase y
        have hyY : y ∈ Y := Finset.max'_mem Y hY
        have hY'card : Y'.card = n - 1 := by
          rw [Finset.card_erase_of_mem hyY, hYn]
        have hY'ne : Y'.Nonempty := by
          rw [← Finset.card_pos, hY'card]
          omega
        have hY'sub : Y' ⊆ Y := Finset.erase_subset _ _
        have hsub : sumset X Y' ⊆ sumset X Y := by
          intro z hz
          rw [mem_sumset] at hz ⊢
          rcases hz with ⟨a, ha, b, hb, rfl⟩
          exact ⟨a, ha, b, hY'sub hb, rfl⟩
        have hstrict : sumset X Y' ⊂ sumset X Y := by
          rw [Finset.ssubset_iff_of_subset hsub]
          refine ⟨X.max' hX + y, ?_, ?_⟩
          · rw [mem_sumset]
            exact ⟨X.max' hX, Finset.max'_mem X hX, y, hyY, rfl⟩
          · intro hmem
            rw [mem_sumset] at hmem
            rcases hmem with ⟨a, ha, b, hb, heq⟩
            have hab : a ≤ X.max' hX := Finset.le_max' X a ha
            have hbY : b ∈ Y := hY'sub hb
            have hbne : b ≠ y := (Finset.mem_erase.mp hb).1
            have hblt : b < y := lt_of_le_of_ne (Finset.le_max' Y b hbY) hbne
            omega
        have hcardlt : (sumset X Y').card < (sumset X Y).card :=
          Finset.card_lt_card hstrict
        have hih := ih Y'.card (by omega) Y' rfl hY'ne
        omega
  exact key Y.card Y rfl hY

/-- Cardinality lower bound for the iterated Minkowski sum. -/
lemma card_minkSumFin_ge {k : ℕ} (f : Fin k → Finset ℕ)
    (hne : ∀ i, (f i).Nonempty) :
    (∑ i, (f i).card) ≤ (minkSumFin k f).card + (k - 1) := by
  induction k with
  | zero =>
      simp [minkSumFin]
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp [minkSumFin, sumset]
      · have hk1 : 1 ≤ k := by omega
        have hne' : ∀ i : Fin k, (f i.succ).Nonempty := fun i => hne i.succ
        have hM : (minkSumFin k (fun i => f i.succ)).Nonempty :=
          minkSumFin_nonempty hne'
        have hbin := card_add_ge (f 0) (minkSumFin k (fun i => f i.succ)) (hne 0) hM
        have hih := ih (fun i => f i.succ) hne'
        rw [Fin.sum_univ_succ]
        change (f 0).card + (∑ i : Fin k, (f i.succ).card) ≤
          (sumset (f 0) (minkSumFin k (fun i => f i.succ))).card + k
        omega

/-- Sums of exact-`r i` sumsets land in the exact-`(∑ r i)` sumset. -/
lemma sumExact_finset_sum_mem {B : Finset ℕ} :
    ∀ {k : ℕ} {r : Fin k → ℕ} {y : Fin k → ℕ},
      (∀ i, y i ∈ sumExact B (r i)) →
        ∑ i, y i ∈ sumExact B (∑ i, r i) := by
  intro k
  induction k with
  | zero =>
      intro r y hy
      simpa using mem_sumExact_zero.mpr rfl
  | succ k ih =>
      intro r y hy
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      exact sumExact_add_mem (hy 0)
        (ih (r := fun i => r i.succ) (y := fun i => y i.succ) (fun i => hy i.succ))

/-- Excluded level set of `lem:ckpm`. -/
def outsideLevels (U k t q : ℕ) : Finset ℕ :=
  (Finset.Icc t q).filter (fun j => j ≤ U - k ∨ U + k ≤ j)

/-- Level existence for arbitrary natural numbers. -/
lemma exists_inLevel (S : NS) (x : ℕ) : ∃ j, S.inLevel j x := by
  let j := (x + S.rho) / S.mult
  have hm := S.mult_pos
  have hdiv := Nat.div_add_mod (x + S.rho) S.mult
  have hmod := Nat.mod_lt (x + S.rho) hm
  refine ⟨j, ?_⟩
  unfold NS.inLevel
  have hj : j * S.mult + (x + S.rho) % S.mult = x + S.rho := by
    simpa [j, Nat.mul_comm] using hdiv
  rw [Nat.succ_mul]
  omega

/-- If a number is at least `m`, its level (if any) is positive. -/
lemma inLevel_pos_of_ge_mult {S : NS} {j x : ℕ} (hx : S.mult ≤ x)
    (hlev : S.inLevel j x) : 1 ≤ j := by
  by_contra h0
  have hj0 : j = 0 := by omega
  subst hj0
  unfold NS.inLevel at hlev
  simp only [zero_mul, zero_add, one_mul] at hlev
  omega

/-- The multiset count `B_t` is positive as soon as a length-`t` stratum is
nonempty (with `t ≥ 1`), giving a default multiset when needed. -/
lemma sym_Bset_nonempty_of_stratumA_nonempty (S : NS) (_hq : 2 ≤ S.q)
    {j r : ℕ} (hr : 1 ≤ r) (hne : (stratumA S j r).Nonempty) :
    ((Bset S).sym r).Nonempty := by
  classical
  rcases hne with ⟨x, hx⟩
  have hxsum := stratumA_mem_sumExact_Bset hr hx
  rcases exists_sym_rep hxsum with ⟨μ, hμ, -⟩
  exact ⟨μ, hμ⟩

/-! ## Lemma `lem:ckpm`: multi-source sumset capacity -/

/-- Paper 6, Lemma `lem:ckpm` (multi-source sumset capacity). -/
theorem lem_ckpm (S : NS) {k : ℕ} (hk : 2 ≤ k) (u r : Fin k → ℕ)
    (hu : ∀ i, 1 ≤ u i) (hr : ∀ i, 1 ≤ r i)
    (hne : ∀ i, (stratumA S (u i) (r i)).Nonempty)
    (htq : (∑ i, r i) ≤ S.q) :
    let U := ∑ i, u i
    let t := ∑ i, r i
    (∀ x ∈ minkSumFin k (fun i => stratumA S (u i) (r i)),
        x ∈ sumExact (Bset S) t ∧
        ∃ j ∈ Finset.Icc (U - k + 1) (U + k - 1), S.inLevel j x) ∧
    ((∑ i, (stratumA S (u i) (r i)).card) - (k - 1) +
        ∑ j ∈ outsideLevels U k t S.q, betaA S j t ≤
      (BandCount S t)) := by
  classical
  intro U t
  let A : Fin k → Finset ℕ := fun i => stratumA S (u i) (r i)
  let Ssum : Finset ℕ := minkSumFin k A
  have hUk : k ≤ U := by
    have h1 : ∑ _i : Fin k, 1 ≤ ∑ i, u i :=
      Finset.sum_le_sum (fun i _ => hu i)
    simpa using h1
  have ht : 1 ≤ t := by
    have h1 : ∑ _i : Fin k, 1 ≤ ∑ i, r i :=
      Finset.sum_le_sum (fun i _ => hr i)
    have h1' : k ≤ t := by simpa using h1
    omega
  have hkt : k ≤ t := by
    have h1 : ∑ _i : Fin k, 1 ≤ ∑ i, r i :=
      Finset.sum_le_sum (fun i _ => hr i)
    simpa using h1
  have hq2 : 2 ≤ S.q := le_trans (le_trans hk hkt) htq
  have hsumExactS : ∀ x ∈ Ssum, x ∈ sumExact (Bset S) t := by
    intro x hx
    rw [mem_minkSumFin] at hx
    rcases hx with ⟨y, hy, hsum⟩
    have hyexact : ∀ i, y i ∈ sumExact (Bset S) (r i) :=
      fun i => stratumA_mem_sumExact_Bset (hr i) (hy i)
    have hmem := sumExact_finset_sum_mem hyexact
    rwa [hsum] at hmem
  have hlevelWindow : ∀ x ∈ Ssum, ∀ j, S.inLevel j x →
      U - k + 1 ≤ j ∧ j ≤ U + k - 1 := by
    intro x hx j hlev
    rw [mem_minkSumFin] at hx
    rcases hx with ⟨y, hy, hsum⟩
    have hxge : S.mult ≤ x := by
      have h0 : t * S.mult ≤ x := by
        have hterm : ∀ i, (r i) * S.mult ≤ y i :=
          fun i => stratumA_ge (hr i) (hy i)
        have hsum' : ∑ i, (r i) * S.mult ≤ ∑ i, y i :=
          Finset.sum_le_sum (fun i _ => hterm i)
        rw [← Finset.sum_mul, hsum] at hsum'
        exact hsum'
      have htm : S.mult ≤ t * S.mult := by
        simpa using Nat.mul_le_mul_right S.mult ht
      omega
    have hj1 : 1 ≤ j := inLevel_pos_of_ge_mult hxge hlev
    have hj := (inLevel_iff_add (S := S) hj1).1 hlev
    have hlow_sum : (U * S.mult : ℤ) ≤ (x : ℤ) + (k : ℤ) * S.rho := by
      have hterm : ∀ i : Fin k,
          ((u i * S.mult : ℕ) : ℤ) ≤ (y i : ℤ) + S.rho := by
        intro i
        have hi := (inLevel_iff_add (S := S) (hu i)).1 (stratumA_inLevel (hy i))
        exact_mod_cast hi.1
      have hsumle : ∑ i : Fin k, ((u i * S.mult : ℕ) : ℤ) ≤
          ∑ i : Fin k, ((y i : ℤ) + S.rho) :=
        Finset.sum_le_sum (fun i _ => hterm i)
      have hleft : ∑ i : Fin k, ((u i * S.mult : ℕ) : ℤ) =
          (U : ℤ) * S.mult := by
        push_cast
        rw [← Finset.sum_mul]
        congr 1
        rw [show U = ∑ i, u i from rfl]
        push_cast
        rfl
      have hright : ∑ i : Fin k, ((y i : ℤ) + S.rho) =
          (x : ℤ) + (k : ℤ) * S.rho := by
        rw [Finset.sum_add_distrib]
        have h2 : ∑ i : Fin k, (y i : ℤ) = (x : ℤ) := by
          rw [← hsum]; push_cast; rfl
        have h3 : ∑ _i : Fin k, (S.rho : ℤ) = (k : ℤ) * S.rho := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [h2, h3]
      rw [hleft, hright] at hsumle
      exact hsumle
    have hhi_sum : (x : ℤ) + (k : ℤ) * S.rho < ((U + k : ℕ) : ℤ) * S.mult := by
      have hterm : ∀ i : Fin k,
          (y i : ℤ) + S.rho < (((u i + 1 : ℕ) : ℤ)) * S.mult := by
        intro i
        have hi := (inLevel_iff_add (S := S) (hu i)).1 (stratumA_inLevel (hy i))
        exact_mod_cast hi.2
      have huniv : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hsumlt : ∑ i : Fin k, ((y i : ℤ) + S.rho) <
          ∑ i : Fin k, (((u i + 1 : ℕ) : ℤ)) * S.mult :=
        Finset.sum_lt_sum_of_nonempty huniv (fun i _ => hterm i)
      have hleft : ∑ i : Fin k, ((y i : ℤ) + S.rho) =
          (x : ℤ) + (k : ℤ) * S.rho := by
        rw [Finset.sum_add_distrib]
        have h2 : ∑ i : Fin k, (y i : ℤ) = (x : ℤ) := by
          rw [← hsum]; push_cast; rfl
        have h3 : ∑ _i : Fin k, (S.rho : ℤ) = (k : ℤ) * S.rho := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [h2, h3]
      have hright : ∑ i : Fin k, (((u i + 1 : ℕ) : ℤ)) * S.mult =
          ((U + k : ℕ) : ℤ) * S.mult := by
        have hsumu : ∑ i : Fin k, (((u i + 1 : ℕ) : ℤ)) = ((U + k : ℕ) : ℤ) := by
          have hU_int : (∑ i : Fin k, (u i : ℤ)) = (U : ℤ) := by
            rw [show U = ∑ i, u i from rfl]
            push_cast
            rfl
          have hk_int : (∑ _i : Fin k, (1 : ℤ)) = (k : ℤ) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          calc
            ∑ i : Fin k, (((u i + 1 : ℕ) : ℤ))
                = ∑ i : Fin k, ((u i : ℤ) + 1) := by
                  apply Finset.sum_congr rfl
                  intro i _; push_cast; ring
            _ = (∑ i : Fin k, (u i : ℤ)) + ∑ _i : Fin k, (1 : ℤ) :=
                  Finset.sum_add_distrib
            _ = (U : ℤ) + (k : ℤ) := by rw [hU_int, hk_int]
            _ = ((U + k : ℕ) : ℤ) := by push_cast; ring
        rw [← Finset.sum_mul, hsumu]
      rw [hleft, hright] at hsumlt
      exact hsumlt
    have hm_pos : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
    have hρ_lt : (S.rho : ℤ) < S.mult := by exact_mod_cast S.rho_lt_mult
    have hρ_nonneg : (0 : ℤ) ≤ S.rho := by exact_mod_cast Nat.zero_le _
    have hjm : (j : ℤ) * S.mult ≤ (x : ℤ) + S.rho := by exact_mod_cast hj.1
    have hjup : (x : ℤ) + S.rho < ((j + 1 : ℕ) : ℤ) * S.mult := by
      exact_mod_cast hj.2
    have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hUk' : (k : ℤ) ≤ (U : ℤ) := by exact_mod_cast hUk
    have hlow2 : (((U - k + 1 : ℕ) : ℤ)) * S.mult ≤ (x : ℤ) + S.rho := by
      have hUcast : ((U : ℤ) - (k : ℤ) + 1) = (((U - k + 1 : ℕ) : ℤ)) := by
        omega
      nlinarith [hlow_sum]
    have hup2 : (x : ℤ) + S.rho < (((U + k - 1 : ℕ) : ℤ) + 1) * S.mult := by
      have hUcast : (((U + k - 1 : ℕ) : ℤ)) + 1 = (U : ℤ) + (k : ℤ) := by
        have : 1 ≤ U + k := by omega
        omega
      have hhi' : (x : ℤ) + (k : ℤ) * S.rho < ((U : ℤ) + (k : ℤ)) * S.mult := by
        have htmp := hhi_sum
        push_cast at htmp
        exact htmp
      rw [hUcast]
      nlinarith [hhi']
    constructor
    · by_contra hlt
      have hstep : (j : ℤ) + 1 ≤ ((U - k + 1 : ℕ) : ℤ) := by
        have : j + 1 ≤ U - k + 1 := by omega
        exact_mod_cast this
      have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt hm_pos)
      nlinarith [hlow2, hjup]
    · by_contra hgt
      have hstep : (((U + k - 1 : ℕ) : ℤ)) + 1 ≤ (j : ℤ) := by
        have : U + k - 1 + 1 ≤ j := by omega
        exact_mod_cast this
      have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt hm_pos)
      nlinarith [hup2, hjm]
  have hpart1 : ∀ x ∈ Ssum, x ∈ sumExact (Bset S) t ∧
      ∃ j ∈ Finset.Icc (U - k + 1) (U + k - 1), S.inLevel j x := by
    intro x hx
    refine ⟨hsumExactS x hx, ?_⟩
    obtain ⟨j, hj⟩ := exists_inLevel S x
    have hb := hlevelWindow x hx j hj
    exact ⟨j, Finset.mem_Icc.mpr hb, hj⟩
  refine ⟨hpart1, ?_⟩
  -- second part
  let J := outsideLevels U k t S.q
  let Tset := J.biUnion (fun j => stratumA S j t)
  have hdisj : Disjoint Ssum Tset := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    rw [Finset.mem_biUnion] at hxT
    rcases hxT with ⟨j, hjJ, hxj⟩
    have hlevj := stratumA_inLevel hxj
    obtain ⟨j', hj'win, hj'lev⟩ := (hpart1 x hxS).2
    have heq : j' = j := inLevel_unique hj'lev hlevj
    have hjJ' : j' ∈ outsideLevels U k t S.q := by simpa [heq] using hjJ
    rw [outsideLevels, Finset.mem_filter, Finset.mem_Icc] at hjJ'
    rcases Finset.mem_Icc.mp hj'win with ⟨hlo, hhi⟩
    omega
  have hcardT : Tset.card = ∑ j ∈ J, betaA S j t := by
    change (J.biUnion (fun j => stratumA S j t)).card = ∑ j ∈ J, betaA S j t
    rw [Finset.card_biUnion (by
      intro i hi j hj hij
      exact gStratum_disjoint_level hij)]
    rfl
  have hTsumExact : ∀ x ∈ Tset, x ∈ sumExact (Bset S) t := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨j, -, hxj⟩
    exact stratumA_mem_sumExact_Bset ht hxj
  -- a default multiset exists
  have hsymne : ((Bset S).sym t).Nonempty := by
    let i0 : Fin k := ⟨0, by omega⟩
    have hne0 := hne i0
    have hr0 := hr i0
    have hBne : (Bset S).Nonempty := by
      by_contra hB
      have hBempty : Bset S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      rcases hne0 with ⟨x, hx⟩
      have hxsum := stratumA_mem_sumExact_Bset hr0 hx
      rw [hBempty] at hxsum
      obtain ⟨m, hm⟩ : ∃ m, r i0 = m + 1 := ⟨r i0 - 1, by omega⟩
      rw [hm] at hxsum
      have hempty : sumExact (∅ : Finset ℕ) (m + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_sumExact_succ] at hy
        rcases hy with ⟨z, hz, a, ha, -⟩
        exact Finset.notMem_empty a ha
      rw [hempty] at hxsum
      exact Finset.notMem_empty x hxsum
    exact hBne.sym t
  have hsymne' : Nonempty (Sym ℕ t) := by
    rcases hsymne with ⟨μ, hμ⟩
    exact ⟨μ⟩
  let default : Sym ℕ t := Classical.choice hsymne'
  have hUnionExact : ∀ x ∈ Ssum ∪ Tset, x ∈ sumExact (Bset S) t := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hsumExactS x hx
    · exact hTsumExact x hx
  let F : ℕ → Sym ℕ t := fun x =>
    if hx : x ∈ Ssum ∪ Tset then
      Classical.choose (exists_sym_rep (hUnionExact x hx))
    else default
  have hFmem : ∀ x ∈ Ssum ∪ Tset, F x ∈ (Bset S).sym t := by
    intro x hx
    simp only [F, dif_pos hx]
    exact (Classical.choose_spec (exists_sym_rep (hUnionExact x hx))).1
  have hFsum : ∀ x ∈ Ssum ∪ Tset, symSum (F x) = x := by
    intro x hx
    simp only [F, dif_pos hx]
    exact (Classical.choose_spec (exists_sym_rep (hUnionExact x hx))).2
  have hFinj : Set.InjOn F ↑(Ssum ∪ Tset) := by
    intro x hx y hy hxy
    have hxsum := hFsum x hx
    have hysum := hFsum y hy
    rw [← hxsum, ← hysum, hxy]
  have hmap : Set.MapsTo F ↑(Ssum ∪ Tset) ↑((Bset S).sym t) := hFmem
  have hcard_le : (Ssum ∪ Tset).card ≤ ((Bset S).sym t).card :=
    Finset.card_le_card_of_injOn F hmap hFinj
  have hcard_union : (Ssum ∪ Tset).card = Ssum.card + Tset.card :=
    Finset.card_union_of_disjoint hdisj
  have hcard_sym : ((Bset S).sym t).card = BandCount S t := card_sym_Bset (S := S) hq2 t
  have hcard_ge : (∑ i, (stratumA S (u i) (r i)).card) ≤ Ssum.card + (k - 1) :=
    card_minkSumFin_ge A hne
  have hsum_nonneg : k - 1 ≤ ∑ i, (stratumA S (u i) (r i)).card := by
    have h1 : ∑ _i : Fin k, 1 ≤ ∑ i, (stratumA S (u i) (r i)).card :=
      Finset.sum_le_sum (fun i _ => Finset.card_pos.mpr (hne i))
    have h1' : k ≤ ∑ i, (stratumA S (u i) (r i)).card := by simpa using h1
    omega
  rw [hcardT] at hcard_union
  have hCβ : (∑ i, (stratumA S (u i) (r i)).card) +
      (∑ j ∈ J, betaA S j t) ≤ BandCount S t + (k - 1) := by
    have h1 := Nat.add_le_add_right hcard_ge (∑ j ∈ J, betaA S j t)
    have h2 : Ssum.card + (k - 1) + (∑ j ∈ J, betaA S j t) =
        (Ssum ∪ Tset).card + (k - 1) := by
      rw [hcard_union]; omega
    have h3 : (Ssum ∪ Tset).card + (k - 1) ≤ BandCount S t + (k - 1) := by
      rw [← hcard_sym]
      exact Nat.add_le_add_right hcard_le (k - 1)
    omega
  change (∑ i, (stratumA S (u i) (r i)).card) - (k - 1) +
    ∑ j ∈ J, betaA S j t ≤ BandCount S t
  omega

end

end NumericalSemigroup.Paper6Constraints
