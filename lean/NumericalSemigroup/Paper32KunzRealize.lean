import NumericalSemigroup.Paper32Core
import NumericalSemigroup.Paper32Capping
import NumericalSemigroup.Paper32Bridge
import NumericalSemigroup.Paper32BridgeVM
import NumericalSemigroup.Paper32FamiliesQ2
import NumericalSemigroup.Paper32GraphBridge

/-!
# Paper 32: realizing a special Kunz vector as a numerical semigroup

This coordinator module builds the numerical semigroup attached to a valid
special Kunz vector `k` of multiplicity `m` and depth `q`:
`S = {n | n % m = 0 ∨ (n % m) + m k_{n % m} ≤ n}`.
It proves the Kunz coordinates of `S` are `k`, the graph of `k` matches the
Eliahou graph of `S`, and transfers `thm:q2` and `thm:vm-le2` to the Kunz
hypotheses of `prop:minimal-counterexample`.
-/

namespace NumericalSemigroup
namespace Paper32

open Classical Paper32Capping

noncomputable section

/-- Carrier of the numerical semigroup attached to a Kunz vector. -/
def kunzCarrier (m : ℕ) (k : ℕ → ℕ) : Set ℕ :=
  {n : ℕ | n % m = 0 ∨ (1 ≤ n % m ∧ n % m + m * k (n % m) ≤ n)}

/-- Residue step: for two residues below `m`, their sum is the sum modulo `m`
plus an explicit carry. -/
lemma residue_step (m ra rb : ℕ) (_hm : 0 < m)
    (hra : ra < m) (hrb : rb < m) :
    ra + rb = (ra + rb) % m +
      m * (if m ≤ ra + rb then 1 else 0) := by
  by_cases h : m ≤ ra + rb
  · rw [ite_eq_left h]
    have hlt2 : ra + rb - m < m := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt2]
    omega
  · rw [ite_eq_right h]
    have hlt : ra + rb < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

lemma kunzCarrier_zero {m : ℕ} (_hm : 0 < m) (k : ℕ → ℕ) :
    0 ∈ kunzCarrier m k := by
  left
  exact Nat.zero_mod m

lemma kunzCarrier_add {m q : ℕ} {k : ℕ → ℕ} (hm : 0 < m)
    (hk : IsSpecialKunz m q k) {a b : ℕ}
    (ha : a ∈ kunzCarrier m k) (hb : b ∈ kunzCarrier m k) :
    a + b ∈ kunzCarrier m k := by
  unfold kunzCarrier at ha hb ⊢
  set ra := a % m
  set rb := b % m
  set A := a / m
  set B := b / m
  have ha_eq : a = ra + m * A := (Nat.mod_add_div a m).symm
  have hb_eq : b = rb + m * B := (Nat.mod_add_div b m).symm
  have hra_lt : ra < m := Nat.mod_lt a hm
  have hrb_lt : rb < m := Nat.mod_lt b hm
  have hsum_mod : (a + b) % m = (ra + rb) % m := by
    rw [Nat.add_mod]
  have hstep := residue_step m ra rb hm hra_lt hrb_lt
  by_cases hra0 : ra = 0
  · have hr_eq : (a + b) % m = rb := by
      rw [hsum_mod, hra0, Nat.zero_add]
      exact Nat.mod_eq_of_lt hrb_lt
    by_cases hrb0 : rb = 0
    · left
      rw [hr_eq, hrb0]
    · right
      refine ⟨by rw [hr_eq]; omega, ?_⟩
      have hbprop : rb + m * k rb ≤ b := by
        rcases hb with h0 | ⟨_, hle⟩
        · exact absurd h0 hrb0
        · exact hle
      rw [hr_eq]
      omega
  · by_cases hrb0 : rb = 0
    · have hr_eq : (a + b) % m = ra := by
        rw [hsum_mod, hrb0, Nat.add_zero]
        exact Nat.mod_eq_of_lt hra_lt
      by_cases hra0' : ra = 0
      · exact absurd hra0' hra0
      · right
        refine ⟨by rw [hr_eq]; omega, ?_⟩
        have haprop : ra + m * k ra ≤ a := by
          rcases ha with h0 | ⟨_, hle⟩
          · exact absurd h0 hra0
          · exact hle
        rw [hr_eq]
        omega
    · have hra1 : 1 ≤ ra := Nat.pos_of_ne_zero hra0
      have hrb1 : 1 ≤ rb := Nat.pos_of_ne_zero hrb0
      have haprop : ra + m * k ra ≤ a := by
        rcases ha with h0 | ⟨_, hle⟩
        · exact absurd h0 hra0
        · exact hle
      have hbprop : rb + m * k rb ≤ b := by
        rcases hb with h0 | ⟨_, hle⟩
        · exact absurd h0 hrb0
        · exact hle
      have hka : k ra ≤ A := by
        rw [ha_eq] at haprop
        have hle : m * k ra ≤ m * A := by omega
        exact Nat.le_of_mul_le_mul_left hle hm
      have hkb : k rb ≤ B := by
        rw [hb_eq] at hbprop
        have hle : m * k rb ≤ m * B := by omega
        exact Nat.le_of_mul_le_mul_left hle hm
      by_cases hr0 : (ra + rb) % m = 0
      · left
        rwa [hsum_mod]
      · right
        have hr1 : 1 ≤ (ra + rb) % m := Nat.pos_of_ne_zero hr0
        refine ⟨by rwa [hsum_mod], ?_⟩
        have hkunz := hk.kunz ra rb hra1 hra_lt hrb1 hrb_lt hr0
        have hkr : k ((ra + rb) % m) ≤
            A + B + (if m ≤ ra + rb then 1 else 0) := by omega
        have hab_eq : a + b = (ra + rb) % m +
            m * (A + B + (if m ≤ ra + rb then 1 else 0)) := by
          calc a + b = (ra + m * A) + (rb + m * B) := by rw [ha_eq, hb_eq]
            _ = (ra + rb) + m * (A + B) := by ring
            _ = ((ra + rb) % m + m * (if m ≤ ra + rb then 1 else 0)) +
                  m * (A + B) := by
                conv_lhs => rw [hstep]
            _ = (ra + rb) % m +
                  m * (A + B + (if m ≤ ra + rb then 1 else 0)) := by ring
        rw [hsum_mod]
        conv_rhs => rw [hab_eq]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left m hkr) _

lemma kunzCarrier_finite {m q : ℕ} {k : ℕ → ℕ} (hm : 0 < m)
    (hk : IsSpecialKunz m q k) :
    {n : ℕ | n ∉ kunzCarrier m k}.Finite := by
  refine Set.Finite.subset (Set.finite_lt_nat (m * (q + 1))) ?_
  intro n hn
  by_contra hnot
  have hNle : m * (q + 1) ≤ n := Nat.le_of_not_lt hnot
  have hrne : n % m ≠ 0 := by
    intro h0
    exact hn (Or.inl h0)
  have hr1 : 1 ≤ n % m := Nat.pos_of_ne_zero hrne
  have hrlt : n % m < m := Nat.mod_lt n hm
  have hkq : k (n % m) ≤ q := (hk.coord_bounds (n % m) hr1 hrlt).2
  have hle : n % m + m * k (n % m) ≤ n := by
    have h1 : n % m ≤ m - 1 := by omega
    have h2 : m * k (n % m) ≤ m * q := Nat.mul_le_mul_left m hkq
    have h3 : m * (q + 1) = m * q + m := by rw [Nat.mul_add, Nat.mul_one]
    omega
  exact hn (Or.inr ⟨hr1, hle⟩)

lemma kunzCarrier_gap {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) : (1 : ℕ) ∉ kunzCarrier m k := by
  have hm2 : 2 ≤ m := hk.two_le_mult
  have h1m : 1 < m := by omega
  have h1 : 1 % m = 1 := Nat.mod_eq_of_lt h1m
  have hk1 : 1 ≤ k 1 := by
    have := hk.coord_bounds 1 (by omega) h1m
    exact this.1
  intro h
  rcases h with h0 | ⟨_, hle⟩
  · rw [h1] at h0; exact Nat.one_ne_zero h0
  · rw [h1] at hle
    have hmul : m ≤ m * k 1 := by
      have := Nat.mul_le_mul_left m hk1
      simpa using this
    omega

/-- The numerical semigroup attached to a valid special Kunz vector. -/
noncomputable def kunzNS {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) : NS where
  carrier := kunzCarrier m k
  zero_mem := kunzCarrier_zero (by have := hk.two_le_mult; omega) k
  add_mem := fun ha hb =>
    kunzCarrier_add (by have := hk.two_le_mult; omega) hk ha hb
  finite_compl := kunzCarrier_finite (by have := hk.two_le_mult; omega) hk
  exists_gap := ⟨1, kunzCarrier_gap hk⟩

/-! ## Identifying its multiplicity, Apéry set and Kunz coordinates -/

lemma kunzNS_mult {m q : ℕ} {k : ℕ → ℕ} (hk : IsSpecialKunz m q k) :
    (kunzNS hk).mult = m := by
  have hm2 : 2 ≤ m := hk.two_le_mult
  have hm : 0 < m := by omega
  apply le_antisymm
  · apply NS.mult_le (S := kunzNS hk) (x := m)
    · show m ∈ kunzCarrier m k
      left
      exact Nat.mod_self m
    · omega
  · by_contra hlt
    have hle : (kunzNS hk).mult < m := Nat.lt_of_not_ge hlt
    have hpos : 0 < (kunzNS hk).mult := (kunzNS hk).mult_pos
    have hmem : (kunzNS hk).mult ∈ kunzCarrier m k := (kunzNS hk).mult_mem
    rcases hmem with h0 | ⟨hr1, hle2⟩
    · have hmod0 : (kunzNS hk).mult % m = (kunzNS hk).mult :=
        Nat.mod_eq_of_lt hle
      rw [hmod0] at h0
      omega
    · have hmod_eq : (kunzNS hk).mult % m = (kunzNS hk).mult :=
        Nat.mod_eq_of_lt hle
      rw [hmod_eq] at hr1 hle2
      have hkpos : 1 ≤ k (kunzNS hk).mult :=
        (hk.coord_bounds _ hr1 hle).1
      have hmul : m ≤ m * k (kunzNS hk).mult := by
        have := Nat.mul_le_mul_left m hkpos
        simpa using this
      omega

lemma kunzNS_mem_iff {m q : ℕ} {k : ℕ → ℕ} (hk : IsSpecialKunz m q k)
    (n : ℕ) :
    n ∈ kunzNS hk ↔
      n % m = 0 ∨ (1 ≤ n % m ∧ n % m + m * k (n % m) ≤ n) := by
  rfl

lemma kunzNS_w_mem {m q : ℕ} {k : ℕ → ℕ} (hk : IsSpecialKunz m q k)
    {i : ℕ} (hi : i < m) : i + m * k i ∈ kunzNS hk := by
  rw [kunzNS_mem_iff]
  have hmod : (i + m * k i) % m = i % m := by
    rw [Nat.add_mul_mod_self_left]
  rw [hmod]
  by_cases hi0 : i = 0
  · left
    rw [hi0]
    exact Nat.zero_mod m
  · right
    have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hlt : i % m = i := Nat.mod_eq_of_lt hi
    rw [hlt]
    exact ⟨hi1, le_refl _⟩

lemma kunzNS_w_sub_not_mem {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < m) :
    i + m * k i - m ∉ kunzNS hk := by
  have hm2 : 2 ≤ m := hk.two_le_mult
  have hm : 0 < m := by omega
  have hki : 1 ≤ k i := (hk.coord_bounds i hi1 hi).1
  have hsub_eq : i + m * k i - m = i + m * (k i - 1) := by
    have hk1 : k i = (k i - 1) + 1 := (Nat.sub_add_cancel hki).symm
    have hmul : m * k i = m * (k i - 1) + m := by
      have h := congrArg (fun x => m * x) hk1
      rw [Nat.mul_add, Nat.mul_one] at h
      exact h
    rw [hmul]
    omega
  have hmod : (i + m * k i - m) % m = i := by
    rw [hsub_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  intro hmem
  rw [kunzNS_mem_iff] at hmem
  rcases hmem with h0 | ⟨_, hle⟩
  · rw [hmod] at h0
    omega
  · rw [hmod] at hle
    have hmul : m ≤ m * k i := by
      have := Nat.mul_le_mul_left m hki
      simpa using this
    omega

lemma kunzNS_aperyRep_eq {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) {i : ℕ} (hi : i < m) :
    (kunzNS hk).aperyRep ⟨i, by rw [kunzNS_mult hk]; exact hi⟩ =
      i + m * k i := by
  let S := kunzNS hk
  have hmult : S.mult = m := kunzNS_mult hk
  have hiS : i < S.mult := by rw [hmult]; exact hi
  have hm2 : 2 ≤ m := hk.two_le_mult
  have hm : 0 < m := by omega
  by_cases hi0 : i = 0
  · subst i
    have hr : (⟨0, hiS⟩ : Fin S.mult) = ⟨0, S.mult_pos⟩ := Fin.ext rfl
    rw [hr, S.aperyRep_zero, hk.zero_coord, Nat.mul_zero, Nat.add_zero]
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hmemS : i + m * k i ∈ S := kunzNS_w_mem hk hi
    have hsub_not : i + m * k i - S.mult ∉ S := by
      rw [hmult]
      exact kunzNS_w_sub_not_mem hk hi1 hi
    have hki : 1 ≤ k i := (hk.coord_bounds i hi1 hi).1
    have hnotlt : ¬ i + m * k i < S.mult := by
      rw [hmult]
      have hmul : m ≤ m * k i := by
        have := Nat.mul_le_mul_left m hki
        simpa using this
      omega
    have hap : i + m * k i ∈ S.apery :=
      (S.mem_apery).mpr ⟨hmemS, Or.inr hsub_not⟩
    have hmod : (i + m * k i) % S.mult = i := by
      rw [hmult, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    have heq := S.eq_aperyRep_of_mem_apery hap
    have hidx : (⟨(i + m * k i) % S.mult, Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) =
        ⟨i, hiS⟩ := Fin.ext hmod
    rw [heq, hidx]

lemma kunzNS_kunzCoord_eq {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) {i : ℕ} (hi : i < m) :
    (kunzNS hk).kunzCoord ⟨i, by rw [kunzNS_mult hk]; exact hi⟩ = k i := by
  have hm : 0 < m := by have := hk.two_le_mult; omega
  have hrep := kunzNS_aperyRep_eq hk hi
  change (kunzNS hk).aperyRep ⟨i, _⟩ / (kunzNS hk).mult = k i
  rw [hrep, kunzNS_mult hk]
  rw [Nat.add_mul_div_left i (k i) hm]
  rw [Nat.div_eq_of_lt hi]
  omega

lemma kunzNS_kw_eq {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) {i : ℕ} (hi : i < m) :
    Paper32Families.kw (kunzNS hk) i = k i := by
  unfold Paper32Families.kw
  rw [dite_eq_left (show i < (kunzNS hk).mult by rw [kunzNS_mult hk]; exact hi)]
  exact kunzNS_kunzCoord_eq hk hi

lemma kunzNS_kunzOfNS_eq {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) {i : ℕ} (hi : i < m) :
    Paper32Bridge.kunzOfNS (kunzNS hk) i = k i := by
  rw [Paper32Bridge.kunzOfNS_eq_kw]
  exact kunzNS_kw_eq hk hi

lemma kunzNS_mem_of_ge {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) {n : ℕ} (hn : m * q ≤ n) :
    n ∈ kunzNS hk := by
  rw [kunzNS_mem_iff]
  have hm : 0 < m := by have := hk.two_le_mult; omega
  by_cases hr0 : n % m = 0
  · exact Or.inl hr0
  · right
    have hr1 : 1 ≤ n % m := Nat.pos_of_ne_zero hr0
    have hrlt : n % m < m := Nat.mod_lt n hm
    have hkq : k (n % m) ≤ q := (hk.coord_bounds (n % m) hr1 hrlt).2
    have hdiv : q ≤ n / m := by
      rw [Nat.le_div_iff_mul_le hm]
      rwa [Nat.mul_comm]
    have hdecomp := Nat.mod_add_div n m
    have h1 : n % m + m * k (n % m) ≤ n % m + m * q :=
      Nat.add_le_add_left (Nat.mul_le_mul_left m hkq) _
    have h2 : n % m + m * q ≤ n % m + m * (n / m) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left m hdiv) _
    exact ⟨hr1, le_trans h1 (le_trans h2 (le_of_eq hdecomp))⟩

lemma kunzNS_pred_not_mem {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) : m * q - 1 ∉ kunzNS hk := by
  have hm2 : 2 ≤ m := hk.two_le_mult
  have hm : 0 < m := by omega
  have hq1 : 1 ≤ q := by
    have hi1 : 1 ≤ m - 1 := by omega
    have hlt : m - 1 < m := by omega
    have h := (hk.coord_bounds (m - 1) hi1 hlt).1
    rw [hk.top_coord] at h
    exact h
  have hg_eq : m * q - 1 = (m - 1) + m * (q - 1) := by
    have hq' : q = (q - 1) + 1 := (Nat.sub_add_cancel hq1).symm
    conv_lhs => rw [hq']
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hmod : (m * q - 1) % m = m - 1 := by
    rw [hg_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  intro hmem
  rw [kunzNS_mem_iff] at hmem
  rcases hmem with h0 | ⟨_, hle⟩
  · rw [hmod] at h0
    omega
  · rw [hmod, hk.top_coord] at hle
    omega

lemma kunzNS_conductor {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) : (kunzNS hk).conductor = m * q := by
  have hm2 : 2 ≤ m := hk.two_le_mult
  have hm : 0 < m := by omega
  have hfrob_le : (kunzNS hk).frob ≤ m * q - 1 := by
    by_contra h
    have hge : m * q ≤ (kunzNS hk).frob := by omega
    exact (kunzNS hk).frob_not_mem (kunzNS_mem_of_ge hk hge)
  have hfrob_ge : m * q - 1 ≤ (kunzNS hk).frob :=
    (kunzNS hk).le_frob (kunzNS_pred_not_mem hk)
  have hfrob_eq : (kunzNS hk).frob = m * q - 1 :=
    le_antisymm hfrob_le hfrob_ge
  unfold NS.conductor
  rw [hfrob_eq]
  have hq1 : 1 ≤ q := by
    have hi1 : 1 ≤ m - 1 := by omega
    have hlt : m - 1 < m := by omega
    have h := (hk.coord_bounds (m - 1) hi1 hlt).1
    rw [hk.top_coord] at h
    exact h
  have hmq : 1 ≤ m * q := by
    have hpos : 0 < q := by omega
    exact Nat.succ_le_of_lt (Nat.mul_pos hm hpos)
  exact Nat.sub_add_cancel hmq

lemma kunzNS_q {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) : (kunzNS hk).q = q := by
  have hm2 : 2 ≤ m := hk.two_le_mult
  have hm : 0 < m := by omega
  unfold NS.q
  rw [kunzNS_conductor hk, kunzNS_mult hk]
  rw [show m * q + m - 1 = (m - 1) + m * q by omega]
  rw [Nat.add_mul_div_left (m - 1) q hm, Nat.div_eq_of_lt (by omega)]
  omega

lemma kunzNS_rho {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) : (kunzNS hk).rho = 0 := by
  unfold NS.rho
  rw [kunzNS_q hk, kunzNS_conductor hk, kunzNS_mult hk]
  rw [Nat.mul_comm q m]
  exact Nat.sub_self _

lemma kunzNS_q_eq_isSpecialKunz_depth {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) : (kunzNS hk).q = q := kunzNS_q hk

/-! ## Graph agreement with the abstract Kunz graph -/

lemma isEdge_congr_of_eq_on_lt {m : ℕ} {k1 k2 : ℕ → ℕ}
    (h : ∀ i < m, k1 i = k2 i) {i j : ℕ}
    (_hi : 1 ≤ i) (hj : j < m) (hle : i ≤ j) :
    Paper32Capping.IsEdge m k1 i j ↔ Paper32Capping.IsEdge m k2 i j := by
  have him : i < m := by omega
  have hm : 0 < m := by omega
  have htm : (i + j) % m < m := Nat.mod_lt _ hm
  have h1 := h i him
  have h2 := h j hj
  have hr := h ((i + j) % m) htm
  unfold Paper32Capping.IsEdge target carry
  constructor
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨a, b, c, d, by simpa [h1, h2, hr] using e⟩
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨a, b, c, d, by simpa [← h1, ← h2, ← hr] using e⟩

lemma edgePairs_eq_of_eq_on_lt {m : ℕ} {k1 k2 : ℕ → ℕ}
    (h : ∀ i < m, k1 i = k2 i) :
    Paper32Capping.edgePairs m k1 = Paper32Capping.edgePairs m k2 := by
  ext p
  rw [Paper32Capping.mem_edgePairs, Paper32Capping.mem_edgePairs]
  constructor
  · intro hE
    rcases hE with ⟨h1, hle, hp2, hr, heq⟩
    exact (isEdge_congr_of_eq_on_lt h h1 hp2 hle).mp ⟨h1, hle, hp2, hr, heq⟩
  · intro hE
    rcases hE with ⟨h1, hle, hp2, hr, heq⟩
    exact (isEdge_congr_of_eq_on_lt h h1 hp2 hle).mpr ⟨h1, hle, hp2, hr, heq⟩

lemma kunzNS_edgePairs_eq {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) :
    Paper32Capping.edgePairs (kunzNS hk).mult
        (Paper32Bridge.kunzOfNS (kunzNS hk)) =
      Paper32Capping.edgePairs m k := by
  have hmult : (kunzNS hk).mult = m := kunzNS_mult hk
  rw [hmult]
  exact edgePairs_eq_of_eq_on_lt (fun i hi => kunzNS_kunzOfNS_eq hk hi)

lemma kunzNS_targetSet_eq {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) :
    Paper32Capping.targetSet (kunzNS hk).mult
        (Paper32Bridge.kunzOfNS (kunzNS hk)) =
      Paper32Capping.targetSet m k := by
  unfold Paper32Capping.targetSet
  rw [kunzNS_mult hk]
  rw [edgePairs_eq_of_eq_on_lt (fun i hi => kunzNS_kunzOfNS_eq hk hi)]

lemma kunzNS_KTargets_eq {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) :
    Paper32Families.KTargets (kunzNS hk) =
      Paper32Capping.targetSet (kunzNS hk).mult
        (Paper32Bridge.kunzOfNS (kunzNS hk)) := by
  unfold Paper32Families.KTargets Paper32Families.kTargets
    Paper32Capping.targetSet
  have hE : Paper32Families.kEdgeSet (kunzNS hk).mult
      (Paper32Families.kw (kunzNS hk)) =
      Paper32Capping.edgePairs (kunzNS hk).mult
        (Paper32Bridge.kunzOfNS (kunzNS hk)) := by
    have h := Paper32Bridge.KEdges_eq_edgePairs (kunzNS hk)
    unfold Paper32Families.KEdges at h
    rwa [Paper32Bridge.kunzOfNS_eq_kw] at h
  rw [hE]
  rfl

lemma kunzNS_v_eq {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) :
    Paper32Capping.v m k = Paper32.vm (kunzNS hk) := by
  let S := kunzNS hk
  have hmult : S.mult = m := kunzNS_mult hk
  have hEP := kunzNS_edgePairs_eq hk
  have hEP' : Paper32Capping.edgePairs S.mult (Paper32Bridge.kunzOfNS S) =
      Paper32Capping.edgePairs S.mult k := by
    rw [hmult] at hEP ⊢
    exact hEP
  have hv1 : Paper32Capping.v m k =
      Paper32Capping.v S.mult (Paper32Bridge.kunzOfNS S) := by
    rw [← hmult]
    exact (Paper32Capping.v_eq_of_edgePairs_eq hEP').symm
  have hv2 : Paper32Capping.v S.mult (Paper32Bridge.kunzOfNS S) =
      Paper32Capping.vmNS S := Paper32Bridge.v_kunzOfNS_eq_vmNS S
  have hv3 : Paper32Capping.vmNS S = Paper32.vm S :=
    Paper32Bridge.vmNS_eq_core_vm S
  exact hv1.trans (hv2.trans hv3)

lemma families_XcapD_eq_core (S : NS) :
    Paper32Families.XcapD S = Paper32.XcapD S := by
  ext x
  rw [Paper32Families.mem_XcapD, Paper32.mem_XcapD]
  constructor
  · rintro ⟨hx, hdec⟩
    exact ⟨by simpa [Paper32Families.X, Paper32.Xap, Paper28MatchingBound.Xstar] using hx, hdec⟩
  · rintro ⟨hx, hdec⟩
    exact ⟨by simpa [Paper32Families.X, Paper32.Xap, Paper28MatchingBound.Xstar] using hx, hdec⟩

lemma kunzNS_D_eq {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) :
    Paper32Capping.D m k = (XcapD (kunzNS hk)).card := by
  let S := kunzNS hk
  have ht := kunzNS_targetSet_eq hk
  have hK := kunzNS_KTargets_eq hk
  unfold Paper32Capping.D
  rw [← ht, ← hK, ← Paper32Families.card_XcapD_eq_card_KTargets S,
    families_XcapD_eq_core S]

lemma kunzNS_e_eq {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) :
    Paper32Capping.e m k = (kunzNS hk).embeddingDim := by
  let S := kunzNS hk
  unfold Paper32Capping.e
  rw [kunzNS_D_eq hk]
  have hE := Paper32Families.embeddingDim_eq_mult_sub_card_XcapD S
  rw [families_XcapD_eq_core S, kunzNS_mult hk] at hE
  exact hE.symm

lemma kunzNS_M_eq {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k) :
    Paper32Capping.M m k = Paper32.margin (kunzNS hk) := by
  let S := kunzNS hk
  unfold Paper32Capping.M Paper32.margin
  rw [kunzNS_e_eq hk, kunzNS_v_eq hk, kunzNS_D_eq hk]

/-! ## Discharging the two Kunz hypotheses of `prop:minimal-counterexample` -/

theorem depthTwoBound_proved : Paper32Capping.DepthTwoBound := by
  intro m q k hk hq
  let S := kunzNS hk
  have hM : Paper32Capping.M m k = Paper32.margin S := kunzNS_M_eq hk
  rw [hM]
  have hSq : S.q = 2 := by rw [kunzNS_q hk]; exact hq
  have hsp := Paper32Families.thm_q2 S (kunzNS_rho hk) hSq
  have hsp' : 2 * (XcapD S).card ≤ S.embeddingDim * Paper32.vm S := by
    have hvm : Paper32Families.vm S = Paper32.vm S :=
      Paper32Bridge.families_vm_eq_core S
    have hX : Paper32Families.XcapD S = Paper32.XcapD S :=
      families_XcapD_eq_core S
    rw [hX, hvm] at hsp
    exact hsp
  have hcast : (2 * (XcapD S).card : ℤ) ≤
      (S.embeddingDim : ℤ) * (Paper32.vm S : ℤ) := by
    exact_mod_cast hsp'
  unfold Paper32.margin
  linarith

theorem vmLeTwoBound_proved : Paper32Capping.VmLeTwoBound := by
  intro m q k hk hv
  let S := kunzNS hk
  have hM : Paper32Capping.M m k = Paper32.margin S := kunzNS_M_eq hk
  rw [hM]
  have hvS : Paper32.vm S ≤ 2 := by
    rw [← kunzNS_v_eq hk]
    exact hv
  have hsp := Paper32.thm_vm_le2_core S hvS
  have hcast : (2 * (XcapD S).card : ℤ) ≤
      (S.embeddingDim : ℤ) * (Paper32.vm S : ℤ) := by
    exact_mod_cast hsp
  unfold Paper32.margin
  linarith

/-- Paper 32, Proposition `prop:minimal-counterexample`, without bridge
hypotheses: `thm:q2` and `thm:vm-le2` are discharged by
`depthTwoBound_proved` and `vmLeTwoBound_proved`. -/
theorem prop_minimal_counterexample_unconditional
    {m q : ℕ} {k : ℕ → ℕ}
    (hk : IsSpecialKunz m q k)
    (hneg : Paper32Capping.M m k < 0)
    (hminimal : ∀ q' k', IsSpecialKunz m q' k' → q' < q →
      0 ≤ Paper32Capping.M m k') :
    3 ≤ q ∧
    (∀ t, 2 ≤ t → t < q → 0 ≤ Paper32Capping.M m (Paper32Capping.capK k t)) ∧
    3 ≤ Paper32Capping.v m k ∧
    1 ≤ Paper32Capping.D m k -
      Paper32Capping.D m (Paper32Capping.capK k (q - 1)) ∧
    (Paper32Capping.e m k : ℤ) *
        ((Paper32Capping.v m k : ℤ) -
          (Paper32Capping.v m (Paper32Capping.capK k (q - 1)) : ℤ)) <
      ((Paper32Capping.D m k -
          Paper32Capping.D m (Paper32Capping.capK k (q - 1)) : ℕ) : ℤ) *
        ((Paper32Capping.v m (Paper32Capping.capK k (q - 1)) : ℤ) + 2) :=
  Paper32Capping.prop_minimal_counterexample depthTwoBound_proved
    vmLeTwoBound_proved hk hneg hminimal

end
end Paper32
end NumericalSemigroup
